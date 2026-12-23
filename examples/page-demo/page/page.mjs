import { openBrowserOwner } from '@tendriller/core/browser-owner';
import { loadPublicConfiguration } from '@tendriller/kit/helpers/boot-fetch';
import { browserProfileId } from '@tendriller/kit/helpers/browser-profile';
import { openPageStorage } from '@tendriller/kit/helpers/page-storage';
import { mountDevices } from '@tendriller/kit/helpers/devices-view';
import { adoptDesign, badge, el, emptyState, mountAppShell, mountFieldEditor, mountSheet, shortHash, toast } from '@tendriller/kit/ui/design';
import {
  asset, capture, DAY_MS, defineAsset, formatAmount, fromHex, handBack, hold, ledgerClient, parseAmount, pay, principalId, toHex, untilDay,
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
  const asset = fromHex(money.resourceId);
  const [balances, mine, forMe] = await Promise.all([Promise.all(everyone.map(who => ledger.balances(fromHex(who)))),
    ledger.rows({ owner: fromHex(me), asset }), ledger.rows({ named: fromHex(me), asset })]);
  const holds = [...new Map([...mine, ...forMe])].flatMap(([id, row]) => {
    const { by, until } = row.laid.terms;
    return by?.kind === 'one' && until.kind === 'day' ? [{ rowId: fromHex(id), row, payer: toHex(row.owner), payee: toHex(by.principalId), endsMs: Number(until.number * DAY_MS) }] : [];
  });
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
/** Days are the same everywhere: they begin and end by UTC. */
const formatDay = ms => new Date(ms).toLocaleDateString(undefined, { dateStyle: 'medium', timeZone: 'UTC' });
const amountOf = n => `${formatAmount(n, DECIMALS)} ${view.money?.name ?? ''}`.trim();

const POWERS = { MintCap: 'issue more of it', BurnCap: 'take some of it out of circulation', SpendCap: 'spend from an account' };

// ── nothing is signed before its person has seen this
function describe(review, currency) {
  const lines = [], amount = r => `${formatAmount(r.amount, DECIMALS)} ${currency}`;
  const until = ({ kind, number }) => (kind === 'days' ? `for ${number} days` : `until ${formatDay(Number(number * DAY_MS))}`);
  const laid = part => (part.laid.terms.by?.kind === 'one' ? `${amount(part)} for ${nameOf(toHex(part.laid.terms.by.principalId))} ${until(part.laid.terms.until)}` : `${amount(part)} under terms this page does not know`);
  const guarded = part => `${part.sums.map(amount).join(', ')} under rules this page does not know`;
  for (const r of review.gives) lines.push(`Your account goes down by ${amount(r)}.`);
  for (const p of review.pays) lines.push(`${nameOf(toHex(p.to))} gets ${amount(p)}.`);
  for (const r of review.receives) lines.push(`Your account goes up by ${amount(r)}.`);
  for (const p of review.lays) lines.push(`Sets aside: ${laid(p)}.`);
  for (const p of review.locks) lines.push(`Puts away: ${guarded(p)}.`);
  for (const r of review.makes) lines.push(`Issues ${amount(r)}.`);
  for (const r of review.destroys) lines.push(`Takes ${amount(r)} out of circulation.`);
  for (const p of review.settles) lines.push(`Ends: ${guarded(p)}.`);
  for (const p of review.powers) {
    const who = p.holder.kind === 'person' ? toHex(p.holder.principalId) : null;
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
const REASONS = { 'row:too_little': 'The account does not hold that much.' };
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
    { name: 'until', label: 'Only set aside until', type: 'date', hint: 'Before that day the other person decides what to keep of it. From then on it is yours again.' },
  ], async onSubmit(values) {
    const amount = typedAmount(values.amount), until = values.until ? Date.parse(values.until) : null;
    if (until !== null && !(until > Date.now())) throw says('Choose a day that is still to come.');
    const from = fromHex(view.me), to = fromHex(values.to), sum = { resourceId: fromHex(view.money.resourceId), amount };
    const done = await send(until === null ? pay({ from, to, ...sum }) : hold({ from, to, sum, until: untilDay(BigInt(until)) }),
      until === null ? `Pay ${nameOf(values.to)} ${amountOf(amount)}.` : `Set ${amountOf(amount)} aside for ${nameOf(values.to)}.`);
    if (done) { paySheet.close(); toast(until === null ? 'Paid' : 'Set aside'); }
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
/** The rules of the ledger, which its log names from then on. Only whoever sets it up loads them from here. */
const program = async () => {
  const file = await fetch(new URL('./ledger.wasm', import.meta.url));
  if (!file.ok) throw says('The ledger\'s program could not be loaded. Try again.');
  return new Uint8Array(await file.arrayBuffer());
};
function setUpForm() {
  const box = el('section', el('h2', 'Set up the group\'s money'), el('p.ds-muted', 'You issue it: the first amount goes into your account. You can keep the right to issue more, and everyone can see whether you did.'));
  mountFieldEditor(box, { submitLabel: 'Continue', value: { more: true }, fields: [
    { name: 'name', label: 'What it is called', required: true, placeholder: 'points', maxlength: 40 },
    { name: 'amount', label: 'First amount', required: true, placeholder: '1000' },
    { name: 'more', label: 'Keep the right to issue more', type: 'toggle' },
  ], async onSubmit(values) {
    const amount = typedAmount(values.amount), name = String(values.name).trim();
    const status = view.status.ref ? view.status : await ledger.setUp(await program()), me = status.me.principalId;
    const money = asset(status.ref, me, { name, decimals: DECIMALS, ...(values.more ? {} : { supply: 'fixed' }) });
    const known = (await ledger.assets()).some(a => toHex(a.definition.resourceId) === toHex(money.resourceId));
    if (!known && !(await send(defineAsset(money, [{ to: me, amount }], values.more ? { mint: { to: me } } : {}),
      `Issue ${formatAmount(amount, DECIMALS)} ${name}.`, name))) return;
    await write('money', { resourceId: toHex(money.resourceId), name });
    await render();
  } });
  return box;
}
function holdRow({ payer, payee, endsMs, ...held }) {
  const { amount } = held.row, mine = payer === view.me, me = fromHex(view.me), ended = endsMs <= Date.now();
  const act = (label, plan, what) => el('button.ds-btn.secondary.sm', { type: 'button', onclick: attempt(async () => { if (await send(plan(), what)) toast('Done'); }) }, label);
  return el('li', el('span', mine ? `For ${nameOf(payee)}` : `From ${nameOf(payer)}`, el('br'), el('small.ds-muted', `until ${formatDay(endsMs)}`)),
    el('b', amountOf(amount)), ended ? badge('Ended', 'warn') : null,
    mine ? (ended ? act('Take it back', () => handBack(held, me), `Take ${amountOf(amount)} back into your account.`) : null)
      : ended ? null : el('span.actions', act('Keep it', () => capture(held, me, amount), `Keep the ${amountOf(amount)} set aside for you.`),
        act('Give it back', () => handBack(held, me), `Give back the ${amountOf(amount)} set aside for you.`)));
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
  const next = Math.min(...view.holds.map(h => h.endsMs - Date.now()).filter(ms => ms > 0));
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
