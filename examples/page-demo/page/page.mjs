import { openBrowserOwner } from '@tendriller/core/browser-owner';
import { loadPublicConfiguration } from '@tendriller/kit/helpers/boot-fetch';
import { browserProfileId } from '@tendriller/kit/helpers/browser-profile';
import { openPageStorage } from '@tendriller/kit/helpers/page-storage';
import { mountDevices } from '@tendriller/kit/helpers/devices-view';
import { adoptDesign, badge, el, emptyState, formatAbsolute, mountAppShell, mountFieldEditor, mountSheet, shortHash, toast } from '@tendriller/kit/ui/design';
import {
  asset, capture, defineAsset, formatAmount, fromHex, HOLD_REF, ledgerClient, parseAmount, pay, placeHold, principalId, readHold, releaseExpired, toHex,
} from './ledger.mjs';

const DECIMALS = 2;
adoptDesign(document);
document.getElementById('boot')?.remove();

let session = null, configuration = null, ledger = null, view = null;

const shell = mountAppShell(document.body, {
  icon: '🪙', title: document.title, subtitle: 'Connecting…',
  menu: [{ section: 'This page' }, { label: 'Devices & access', hint: 'Invite people, add your phone', icon: 'devices', run: () => devicesSheet.open('devices') }],
});
const main = el('div.money');
shell.main.append(main);

// ── what this device knows
async function load() {
  const [status, { value: names }] = await Promise.all([ledger.status(), session.query('names', {})]);
  const me = toHex(status.me.principalId);
  const people = new Map(Object.entries(names.people).map(([key, name]) => [toHex(principalId(fromHex(key))), name]));
  const money = status.ref && names.money, admin = session.can?.('admin') ?? false;
  if (!money) return { status, me, people, admin, money: null };
  const everyone = [...new Set([me, ...people.keys()])];
  const [balances, objects] = await Promise.all([Promise.all(everyone.map(who => ledger.balances(fromHex(who)))), ledger.objects({ guard: HOLD_REF })]);
  const holds = objects.flatMap(object => {
    const terms = readHold(object), held = object.resources[0];
    return terms && held && toHex(held.resourceId) === money.resourceId ? [{ object, terms, amount: held.amount }] : [];
  }).filter(h => [h.terms.payer, h.terms.payee].some(p => toHex(p) === me));
  return { status, me, people, admin, money, holds, balances: new Map(everyone.map((who, i) => [who, balances[i].get(money.resourceId) ?? 0n])) };
}
/** An error in words for the person, which a form shows as it is. */
const says = userMessage => Object.assign(new Error(userMessage), { userMessage });
/** Run one of the page's own commands; a refusal is an error. */
async function write(name, input) {
  const result = await (await session.command(name, input)).materialized();
  if (result?.outcome && result.outcome !== 'accepted') throw says(`This was refused: ${result.rejectionCode ?? result.outcome}`);
}
const nameOf = who => (who === view.me ? 'You' : view.people.get(who) ?? shortHash(who));
const amountOf = n => `${formatAmount(n, DECIMALS)} ${view.money?.name ?? ''}`.trim();

const POWERS = { MintCap: 'issue more of it', BurnCap: 'take some of it out of circulation', SpendCap: 'spend from an account' };

// ── nothing is signed before its person has seen this
function describe(review, currency) {
  const lines = [], amount = r => ('amount' in r ? `${formatAmount(r.amount, DECIMALS)} ${currency}` : `${r.units.length} items`);
  const guarded = part => (part.rules?.module === 'hold'
    ? `${part.resources.map(amount).join(', ')} set aside by ${nameOf(toHex(part.rules.terms.payer))} for ${nameOf(toHex(part.rules.terms.payee))} until ${formatAbsolute(Number(part.rules.terms.expiresMs))}`
    : `${part.resources.map(amount).join(', ')} under rules this page does not know`);
  for (const r of review.gives) lines.push(`Your account goes down by ${amount(r)}.`);
  for (const p of review.pays) lines.push(`${nameOf(toHex(p.to))} gets ${p.resources.map(amount).join(', ')}.`);
  for (const r of review.receives) lines.push(`Your account goes up by ${amount(r)}.`);
  for (const p of review.locks) lines.push(`Sets aside: ${guarded(p)}.`);
  for (const p of review.settles) lines.push(`Ends: ${guarded(p)}.`);
  for (const p of review.powers) {
    const who = p.holder.kind === 'ownedByPrincipal' ? toHex(p.holder.principalId) : null;
    lines.push(`${who === view.me ? 'You get' : `${who ? nameOf(who) : 'Someone'} gets`} the right to ${POWERS[p.capability.spec.kind] ?? 'act on this ledger'}.`);
  }
  if (review.concerns.length) lines.push(`Not understood: ${review.concerns.map(c => c.kind).join(', ')}.`);
  return lines;
}
function ask(what, currency) {
  return review => new Promise(resolve => {
    const unknown = review.concerns.some(c => c.kind !== 'unlimited-power');
    const button = (kind, yes, label) => el(`button.ds-btn${kind}`, { type: 'button', disabled: yes && unknown, onclick: () => dialog.close(yes ? 'sign' : '') }, label);
    const dialog = el('dialog.ask', { 'aria-label': 'Check before you sign' }, el('h2', 'Check before you sign'),
      el('div.review', el('p', what), describe(review, currency).map(line => el('p', line))), el('div.actions', button('', true, 'Sign'), button('.secondary', false, 'Cancel')));
    // Escape and Cancel both mean no
    dialog.addEventListener('close', () => { dialog.remove(); resolve(dialog.returnValue === 'sign'); });
    document.body.append(dialog);
    dialog.showModal();
  });
}
const REASONS = { 'account:insufficient': 'The account does not hold that much.' };
async function send(plan, what, currency = view.money.name) {
  const result = await ledger.send(plan, ask(what, currency));
  if (!result) return false;
  if (result.outcome !== 'accepted') throw says(REASONS[result.outcome] ?? `The ledger refused this: ${result.outcome}`);
  await render();
  return true;
}
const attempt = run => async () => { try { await run(); } catch (error) { toast(error.message, { tone: 'danger' }); } };

// ── forms
const typedAmount = value => { const n = parseAmount(String(value ?? ''), DECIMALS); if (n === null) throw says(`Enter an amount such as 12.50, with at most ${DECIMALS} decimals.`); return n; };
const others = () => [...view.people].filter(([who]) => who !== view.me).map(([value, label]) => ({ value, label }));
const paySheet = mountSheet({ path: '/pay', title: 'Pay', render(_id, body) {
  if (!view?.money) return;
  if (!others().length) return void body.append(el('p.ds-muted', 'Nobody else has an account yet. People appear here once they open the page and enter their name.'));
  const editor = mountFieldEditor(body, { submitLabel: 'Continue', value: { until: '' }, fields: [
    { name: 'to', label: 'To', type: 'choice', required: true, options: others() },
    { name: 'amount', label: 'Amount', required: true, placeholder: '12.50' },
    { name: 'until', label: 'Only set aside until', type: 'datetime', hint: 'Until then the other person decides what to keep of it. After that you can take it back.' },
  ], async onSubmit(values) {
    const amount = typedAmount(values.amount), expiresMs = values.until ? new Date(values.until).getTime() : null;
    if (expiresMs !== null && !(expiresMs > Date.now())) throw says('Choose a time that is still to come.');
    const payment = { from: fromHex(view.me), to: fromHex(values.to), resourceId: fromHex(view.money.resourceId), amount };
    const done = await send(expiresMs === null ? pay(payment) : placeHold({ ...payment, expiresMs: BigInt(expiresMs) }),
      expiresMs === null ? `Pay ${nameOf(values.to)} ${amountOf(amount)}.` : `Set ${amountOf(amount)} aside for ${nameOf(values.to)}.`);
    if (done) { paySheet.close(); toast(expiresMs === null ? 'Paid' : 'Set aside'); }
  } });
  return () => editor.destroy();
} });
const devicesSheet = mountSheet({ path: '/system', title: 'Devices & access', render(_id, body) {
  if (!session) return;
  const handle = mountDevices({ root: body, session, pageUrl: location.href, configuration });
  return () => handle?.close?.();
} });

// ── the page
function nameForm() {
  const box = el('section', el('h2', 'Your name'), el('p.ds-muted', 'Others need it to pay you.'));
  mountFieldEditor(box, { submitLabel: 'Save', fields: [{ name: 'name', label: 'Name', required: true, maxlength: 60 }],
    async onSubmit({ name }) { await write('introduce', { name: String(name).trim() }); await render(); } });
  return box;
}
function setUpForm() {
  const box = el('section', el('h2', 'Set up the group\'s money'), el('p.ds-muted', 'You issue it: the first amount goes into your account. You can keep the right to issue more, and everyone can see whether you did.'));
  mountFieldEditor(box, { submitLabel: 'Continue', value: { more: true }, fields: [
    { name: 'name', label: 'What it is called', required: true, placeholder: 'points', maxlength: 40 },
    { name: 'amount', label: 'First amount', required: true, placeholder: '1000' },
    { name: 'more', label: 'Keep the right to issue more', type: 'toggle' },
  ], async onSubmit(values) {
    const amount = typedAmount(values.amount), name = String(values.name).trim();
    const status = view.status.ref ? view.status : await ledger.setUp(), me = status.me.principalId;
    const money = asset(status.ref, me, { name, decimals: DECIMALS, ...(values.more ? {} : { supply: 'fixed' }) });
    const known = (await ledger.assets()).some(a => toHex(a.definition.resourceId) === toHex(money.resourceId));
    if (!known && !(await send(defineAsset(money, [{ to: me, entry: { resourceId: money.resourceId, amount }, toAccount: true }], values.more ? { mint: { to: me } } : {}),
      `Issue ${formatAmount(amount, DECIMALS)} ${name}.`, name))) return;
    await write('money', { resourceId: toHex(money.resourceId), name });
    await render();
  } });
  return box;
}
function holdRow({ object, terms, amount }) {
  const mine = toHex(terms.payer) === view.me, expired = Number(terms.expiresMs) <= Date.now();
  const act = (label, plan, what) => el('button.ds-btn.secondary.sm', { type: 'button', onclick: attempt(async () => { if (await send(plan(), what)) toast('Done'); }) }, label);
  return el('li', el('span', mine ? `For ${nameOf(toHex(terms.payee))}` : `From ${nameOf(toHex(terms.payer))}`, el('br'), el('small.ds-muted', `until ${formatAbsolute(Number(terms.expiresMs))}`)),
    el('b', amountOf(amount)), expired ? badge('Expired', 'warn') : null,
    expired ? act('Return it', () => releaseExpired(object, terms, fromHex(view.me)), `Return ${amountOf(amount)} to ${nameOf(toHex(terms.payer))}.`)
      : mine ? null : el('span.actions', act('Keep it', () => capture(object, terms, amount), `Keep the ${amountOf(amount)} set aside for you.`),
        act('Give it back', () => capture(object, terms, 0n), `Give back the ${amountOf(amount)} set aside for you.`)));
}
let drawing = null;
async function render() {
  // One at a time: a change that arrives meanwhile is drawn after
  const next = (drawing ?? Promise.resolve()).catch(() => {}).then(draw);
  drawing = next;
  await next;
}
const joined = () => session.status?.extensions?.history !== 'awaiting-admission';
let joining = null, expiry;
function joinView() {
  const root = el('div');
  joining = mountDevices({ root, session, pageUrl: location.href, configuration });
  return el('section', el('h2', 'Join this page'), el('p.ds-muted', 'You need to be let in before you can have an account here.'), root);
}
async function draw() {
  if (!joined()) {
    if (main.dataset.step !== 'join') { main.dataset.step = 'join'; main.replaceChildren(joinView()); }
    return;
  }
  joining = void joining?.close?.();
  try { view = await load(); } catch (error) {
    main.dataset.step = 'error';
    return void main.replaceChildren(emptyState({ icon: 'alert', tone: 'error', title: 'The ledger could not be read', body: error.message, action: { label: 'Try again', run: () => void render() } }));
  }
  // Leave a form someone is filling in alone
  const step = !view.people.has(view.me) ? 'name' : !view.money ? (view.admin ? 'set-up' : 'wait') : 'money';
  if (step !== 'money' && main.dataset.step === step) return;
  main.dataset.step = step;
  if (step === 'name') return void main.replaceChildren(nameForm());
  if (step === 'set-up') return void main.replaceChildren(setUpForm());
  if (step === 'wait') return void main.replaceChildren(el('p.ds-muted', 'The page\'s owner has not set up the money yet.'));
  // Nothing is written when time runs out, so the page has to look again by itself
  clearTimeout(expiry);
  const next = Math.min(...view.holds.map(h => Number(h.terms.expiresMs) - Date.now()).filter(ms => ms > 0));
  if (next < 2 ** 31) expiry = setTimeout(() => void render(), next + 50);
  main.replaceChildren(...[
    el('section.balance', el('small', 'Your balance'), el('strong', { dataset: { balance: 'me' } }, amountOf(view.balances.get(view.me)))),
    el('div.actions', el('button.ds-btn', { type: 'button', onclick: () => paySheet.open('new') }, 'Pay someone')),
    view.holds.length ? el('section', el('h2', 'Set aside'), el('ul.rows', view.holds.map(holdRow))) : null,
    el('section', el('h2', 'Everyone'), el('ul.rows', [...view.balances].map(([who, n]) =>
      el('li', el('span', who === view.me ? `${view.people.get(who)} (you)` : nameOf(who)), el('b', amountOf(n)))))),
  ].filter(Boolean));
}

configuration = await loadPublicConfiguration({ url: new URL('./configuration.json', import.meta.url) });
const profileId = browserProfileId(configuration.applicationId), { viewId } = openPageStorage({ profileId });
const attachment = await openBrowserOwner({ workerUrl: new URL('./worker.mjs', import.meta.url), profileId, applicationId: configuration.applicationId, configuration, context: { viewId }, timeoutMs: 30_000 });
session = attachment.session;
ledger = ledgerClient(session);
shell.setSubtitle('Payments show at once and settle by themselves');
shell.bindSession(session);
session.onChange?.(() => void render());
let member = joined();
session.onStatus?.(() => { if (joined() !== member) { member = joined(); void render(); } });
await render();
