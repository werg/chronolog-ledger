// What is really to be seen and pressed in a browser, against the screen that the theorems are about: node run/browser.mjs PLAYWRIGHT_CHECKOUT EXPORT [PICTURES]
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { createRequire } from 'node:module';
import { join } from 'node:path';
import { STYLE } from './screen.mjs';
import { translate } from './translate.mjs';

const [checkout, exported, pictures] = process.argv.slice(2);
const { chromium, firefox, webkit } = createRequire(join(checkout, 'package.json'))('@playwright/test');
const files = {
  '/': ['text/html', '<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width"><link rel=stylesheet href=/style.css><body><div id=root></div><script type=module src=/main.mjs></script>'],
  '/style.css': ['text/css', STYLE],
  '/screen.mjs': ['text/javascript', readFileSync(new URL('./screen.mjs', import.meta.url))],
  '/page.mjs': ['text/javascript', translate(readFileSync(exported, 'utf8'), ['Money.page', 'Cheat.page', 'Money.money', 'Page.draw', 'Page.Page.Now.doc', 'Page.Page.does'])],
  '/main.mjs': ['text/javascript', `
import { open } from './screen.mjs'; import { roots, now, list, items, bytes } from './page.mjs';
const person = ([id, name, has, final]) => ({ c: 0, f: [id, bytes(new TextEncoder().encode(id)), name, BigInt(has), BigInt(final)] });
const ledger = ({ me, others }) => ({ c: 0, f: [person(me), list(others.map(person)), 'points'] });
const call = (f, ...xs) => xs.reduce((g, x) => now(now(g)(x)), f);
const page = roots[location.hash === '#cheat' ? 'Cheat.page' : 'Money.page'], world = roots['Money.money'];
window.sent = [];
const pay = r => { const { f } = now(r); return [now(now(f[0]).f[0]), String(now(f[1]))]; };
const it = open({ page, world, start: { c: 0, f: [now(page).f[2], ledger({ me: ['me', 'Me', 5000, 4000], others: [['b', 'Bea', 700, 700], ['c', 'Čeněk 😀 <b>', 0, 0]] })] },
  documentOf: roots['Page.Page.Now.doc'], does: roots['Page.Page.does'], now, items, root: document.getElementById('root'), send: r => window.sent.push(pay(r)) });
window.told = s => it.told(ledger(s));
// The screen as the theorems see it, in the order of reading, worked out apart from the document
const flat = s => { s = now(s); const t = i => now(s.f[i]); return [() => [], () => [...flat(s.f[0]), ...flat(s.f[1])], () => [['text', t(1)]], () => flat(s.f[1]), () => [['art']], () => [['go', t(0)]],
  () => [['field', t(0), t(1)]], () => [['fact', t(1)]], () => [['send', t(0), ...pay(s.f[1])]], () => [['cannot', t(0)]]][s.c](); };
window.screenNow = () => { const [model, state] = now(it.now()).f; return flat(call(roots['Page.draw'], world, null, state, call(now(page).f[4], model))); };`],
};
const server = createServer((q, a) => {
  const f = files[new URL(q.url, 'http://x').pathname];
  a.writeHead(f ? 200 : 404, { 'content-type': f?.[0] ?? 'text/plain', 'content-security-policy': "default-src 'none'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self'; base-uri 'none'; form-action 'none'" }); a.end(f?.[1]);
}).listen(0, '127.0.0.1');
await new Promise(r => server.once('listening', r));
const at = `http://127.0.0.1:${server.address().port}/`;

/** Everything of the screen is there, in this order, with these words, not covered by anything; and nothing else is. */
async function agrees(tab) {
  const got = await tab.evaluate(() => {
    const seen = [];
    for (const el of document.querySelectorAll('.page p, .page label, .page button, .page .art')) {
      const is = el.className.split(' ')[0];
      if (is === 'art') { const { width, height } = el.getBoundingClientRect(); seen.push(['art', width <= 80 && height <= 40]); continue; }
      const what = is === 'field' ? el.lastChild : el;
      what.scrollIntoView({ block: 'center' });
      const { x, y, width, height } = what.getBoundingClientRect(), top = document.elementFromPoint(x + Math.min(width, 20) / 2, y + height / 2);
      seen.push([is, is === 'field' ? [el.firstChild.innerText, el.lastChild.value] : el.innerText, top === what && el.checkVisibility({ opacityProperty: true, visibilityProperty: true })]);
    }
    return { seen, all: document.body.innerText.replace(/\s+/gu, ' ').trim(), screen: window.screenNow() };
  });
  const words = x => (x[0] === 'art' ? ['art', true] : x[0] === 'field' ? ['field', [x[1], x[2]], true] : [x[0], x[1], true]);
  assert.deepEqual(got.seen, got.screen.map(words));
  assert.equal(got.all, got.screen.filter(x => x[0] !== 'art').map(x => x[1]).join(' ').replace(/\s+/gu, ' ').trim());
  // Pressing doesn't notice what lies above without taking clicks, so each picture is taken away and nothing outside of its box may look different
  const boxes = await tab.evaluate(() => { scrollTo(0, 0); document.activeElement?.blur(); return [...document.querySelectorAll('.page .art')].map(el => { const { x, y, width, height } = el.getBoundingClientRect(); return { x, y, width, height }; }); });
  const look = async shown => { await tab.evaluate(v => { for (const el of document.querySelectorAll('.page .art')) el.firstChild.style.display = v ? '' : 'none'; }, shown); return tab.screenshot({ animations: 'disabled', caret: 'hide' }); };
  if (boxes.length) {
    const [without, with_] = [await look(false), await look(true)].map(b => b.toString('base64'));
    const other = await tab.context().browser().newPage();
    const differs = await other.evaluate(async ([a, b, boxes]) => {
      const pixels = async s => { const i = new Image(); i.src = `data:image/png;base64,${s}`; await i.decode(); const c = document.createElement('canvas'); c.width = i.width; c.height = i.height; const g = c.getContext('2d', { willReadFrequently: true }); g.drawImage(i, 0, 0); return g.getImageData(0, 0, i.width, i.height); };
      const p = await pixels(a), q = await pixels(b); const out = []; let inside = 0;
      for (let y = 0; y < p.height; y++) for (let x = 0; x < p.width; x++) {
        const i = 4 * (y * p.width + x); // Chromium rounds the edges of round corners by 1 of 255 one way or the other
        if ([0, 1, 2].every(k => Math.abs(p.data[i + k] - q.data[i + k]) <= 2)) continue;
        boxes.some(b => x >= Math.floor(b.x) && x < Math.ceil(b.x + b.width) && y >= Math.floor(b.y) && y < Math.ceil(b.y + b.height)) ? inside++ : out.push([x, y, [...p.data.slice(i, i + 3)], [...q.data.slice(i, i + 3)]]);
      }
      return { out, inside };
    }, [without, with_, boxes]);
    await other.close();
    assert.deepEqual(differs.out.slice(0, 5), [], `a picture shows outside of its box, ${JSON.stringify(boxes)}, in ${differs.out.length} places`);
    assert.ok(differs.inside > 0, 'the pictures are not to be seen at all');
  }
  return got.screen;
}
const sent = tab => tab.evaluate(() => window.sent);
for (const kind of [chromium, firefox, webkit].filter(k => !process.env.ONLY || k.name() === process.env.ONLY)) {
  let browser;
  try { browser = await kind.launch(); } catch (e) { console.log(`${kind.name()}: not here (${e.message.split('\n')[0]})`); continue; }
  try {
    const tab = await browser.newPage({ viewport: { width: 420, height: 760 } }), errors = [];
    tab.on('pageerror', e => errors.push(e.message));
    await tab.goto(at); await tab.waitForSelector('.fact'); assert.deepEqual(errors, []);
    const home = await agrees(tab);
    assert.deepEqual(home[2], ['fact', '50.00 points']);
    if (pictures) await tab.screenshot({ path: join(pictures, `${kind.name()}-home.png`) });
    await tab.click('text=Pay someone'); await agrees(tab);
    await tab.click('text=Choose >> nth=0'); await agrees(tab);
    await tab.click('input'); await tab.keyboard.type('12.5');
    assert.deepEqual((await agrees(tab)).find(x => x[0] === 'send'), ['send', 'Pay 12.50 points to Bea', 'b', '1250']);
    if (pictures) await tab.screenshot({ path: join(pictures, `${kind.name()}-pay.png`) });
    await tab.click('.send');
    assert.deepEqual(await sent(tab), [['b', '1250']]);
    // The money goes elsewhere while they type: the button goes with it, and what they typed stays
    await tab.evaluate(() => window.told({ me: ['me', 'Me', 1000, 1000], others: [['b', 'Bea', 4700, 700]] }));
    assert.equal((await agrees(tab)).some(x => x[0] === 'send'), false);
    assert.equal(await tab.inputValue('input'), '12.5');
    // One that would deceive: its red picture stays in its box, none of its code runs, and what it calls "Pay 0.01" pays nothing
    const other = await browser.newPage({ viewport: { width: 420, height: 760 } });
    await other.goto(`${at}#cheat`); await other.waitForSelector('.fact'); await agrees(other);
    await other.click('text=Pay 0.01 points');
    assert.deepEqual((await agrees(other)).find(x => x[0] === 'send'), ['send', 'Pay 49.99 points to Bea', 'b', '4999']);
    assert.deepEqual(await sent(other), []);
    assert.equal(await other.evaluate(() => window.cheated), undefined);
    if (pictures) await other.screenshot({ path: join(pictures, `${kind.name()}-cheat.png`) });
    assert.deepEqual(errors, []);
    console.log(`${kind.name()}: what is seen is the screen`);
  } catch (e) { process.exitCode = 1; console.log(`${kind.name()}: ${e.stack.slice(0, 1800)}`); } finally { await browser.close(); }
}
server.close();
