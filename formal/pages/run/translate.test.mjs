// What the translation computes, against what Lean itself says of the same terms (Checks.lean has these as theorems): node --test run/translate.test.mjs, after run/export.sh
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { test } from 'node:test';
import { translate } from './translate.mjs';

const text = readFileSync(new URL('../out/pages.export', import.meta.url), 'utf8');
writeFileSync(new URL('../out/pages.mjs', import.meta.url), translate(text, ['Money.page', 'Money.money', 'Money.amount', 'Money.typed', 'Page.draw']));
const { roots, now, list, bytes, bytesOf } = await import('../out/pages.mjs');
const call = (f, ...xs) => xs.reduce((g, x) => now(now(g)(x)), f);
const option = x => (x.c === 1 ? now(x.f[0]) : null);

test('amounts are written and read', () => {
  for (const [n, s] of [[0n, '0.00'], [5n, '0.05'], [1250n, '12.50'], [123456789012345678901n, '1234567890123456789.01']]) {
    assert.equal(call(roots['Money.amount'], n), s);
    assert.equal(option(call(roots['Money.typed'], s)), n);
  }
  assert.deepEqual(['12', '12.5', '12.50', '0.07'].map(s => option(call(roots['Money.typed'], s))), [1200n, 1250n, 1250n, 7n]);
  assert.deepEqual(['', '.5', '12.', '12.505', '1x', '-1', '1,5', ' 1', '٣'].map(s => option(call(roots['Money.typed'], s))), Array(9).fill(null));
});
test('bytes come back as they were', () => { const b = Uint8Array.from([0, 1, 127, 128, 255]); assert.deepEqual(bytesOf(bytes(b)), b); });
test('an export in which a type has another form is refused', () => {
  const at = text.split('\n').findIndex(l => l.startsWith('{"inductive"') && JSON.parse(l).inductive.ctors.length === 1 && JSON.parse(l).inductive.recs.length === 1 && JSON.parse(l).inductive.ctors[0].numFields === 2 && JSON.parse(l).inductive.types[0].numParams === 1 && JSON.parse(l).inductive.types[0].name === nameOf('Decidable'));
  assert.ok(at >= 0);
  const lines = text.split('\n'), it = JSON.parse(lines[at]); it.inductive.ctors[0].numFields = 1; lines[at] = JSON.stringify(it);
  assert.throws(() => translate(lines.join('\n'), ['Money.page']), /Decidable has another form/u);
});
test('what is not in the export is refused', () => { assert.throws(() => translate(text, ['Money.nothing']), /isn't in the export/u); });
test('a hundred people are drawn at once', () => {
  const person = i => ({ c: 0, f: [`p${i}`, bytes([i]), `Person ${i}`, BigInt(i), BigInt(i)] });
  const ledger = { c: 0, f: [person(0), list(Array.from({ length: 100 }, (_, i) => person(i + 1))), 'points'] }, page = now(roots['Money.page']);
  const all = s => { s = now(s); return s.c === 0 ? [] : s.c === 1 ? [...all(s.f[0]), ...all(s.f[1])] : s.c === 3 ? all(s.f[1]) : s.c === 7 ? [now(s.f[1])] : []; };
  const facts = all(call(roots['Page.draw'], roots['Money.money'], null, ledger, call(page.f[4], page.f[2])));
  assert.equal(facts.length, 202); assert.deepEqual(facts.slice(-2), ['Person 100', '1.00 points']);
});
function nameOf(s) { return text.split('\n').map(l => l.startsWith('{"in":') && JSON.parse(l)).find(l => l && l.str?.pre === 0 && l.str.str === s).in; }
