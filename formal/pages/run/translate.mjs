// From the terms of a Lean export, which a proof checker has read, to a JavaScript module that computes the same. This is trusted, and nothing else between the
// checked page and the browser is: Lean's compiler is not, and neither is what turned the author's text into terms.
//
// Everything is computed when it is needed. So proofs and types never are, and don't have to be told apart from the rest.
//   a function      a JavaScript function of one argument
//   a constructor   { c: its number, f: its fields }
//   Nat, String     a BigInt, a string
//   anything put off  a `Later`, which `now` computes once
const NATS = {
  'Nat.add': 'a+b', 'Nat.sub': 'a<b?0n:a-b', 'Nat.mul': 'a*b', 'Nat.div': 'b===0n?0n:a/b', 'Nat.mod': 'b===0n?a:a%b', 'Nat.pow': 'a**b',
  'Nat.beq': 'bool(a===b)', 'Nat.ble': 'bool(a<=b)', 'Nat.decEq': 'decided(a===b)', 'Nat.decLe': 'decided(a<=b)', 'Nat.decLt': 'decided(a<b)',
  'Nat.land': 'a&b', 'Nat.lor': 'a|b', 'Nat.xor': 'a^b', 'Nat.shiftLeft': 'a<<b', 'Nat.shiftRight': 'a>>b',
};
// What Lean's own library says of these is on UTF-8 bytes; the results are the same.
const STRINGS = {
  'String.append': 'a=>b=>now(a)+now(b)', 'String.ofList': 'l=>textOf(l)', 'String.toList': 's=>listOf(now(s))', 'String.decEq': 'a=>b=>decided(now(a)===now(b))',
};
const FORMS = { Bool: [0, 0], List: [0, 2], Option: [0, 1], Decidable: [2], Fin: [2], BitVec: [1], UInt8: [1], UInt32: [1], Char: [2], Array: [1], ByteArray: [1], String: [2], Nat: [0, 1] };
export const RUNTIME = `
class Later { constructor(f) { this.f = f; this.v = undefined; } }
export const now = x => {
  if (!(x instanceof Later)) return x;
  if (x.f !== null) { const f = x.f; x.f = again; try { x.v = now(f()); } catch (e) { x.f = f; throw e; } x.f = null; }
  return x.v;
};
const again = () => { throw new Error('This needs itself'); };
const later = f => new Later(f);
const none = () => { throw new Error('There is no such case'); };
const field = (x, i) => now(open(now(x)).f[i]);
`;

export function translate(text, roots) {
  const names = [''], exprs = [], levels = [{ zero: true }], decls = new Map(), ctors = new Map(), recs = new Map(), types = new Map();
  for (const line of text.split('\n')) {
    if (!line) continue;
    const it = JSON.parse(line);
    if (it.in !== undefined) names[it.in] = (it.str ? it.str.pre : it.num.pre) === 0 ? String(it.str?.str ?? it.num.i) : `${names[(it.str ?? it.num).pre]}.${it.str?.str ?? it.num.i}`;
    else if (it.ie !== undefined) exprs[it.ie] = it;
    else if (it.il !== undefined) levels[it.il] = it;
    else if (it.inductive) {
      for (const t of it.inductive.types) types.set(t.name, t);
      for (const c of it.inductive.ctors) ctors.set(c.name, c);
      for (const r of it.inductive.recs) recs.set(r.name, r);
    } else for (const kind of ['axiom', 'def', 'thm', 'opaque', 'quot']) if (it[kind]) decls.set(it[kind].name, { kind, ...it[kind] });
  }
  const byName = new Map();
  for (const m of [decls, ctors, recs, types]) for (const id of m.keys()) byName.set(names[id], id);
  // What is made or read by hand below has to be what this version of Lean says it is: the fields of each constructor
  for (const [name, fields] of Object.entries(FORMS)) {
    const t = types.get(byName.get(name));
    if (t && JSON.stringify(t.ctors.map(c => ctors.get(c).numFields)) !== JSON.stringify(fields)) throw new Error(`${name} has another form in this version of Lean`);
  }
  const out = [], made = new Map(), queue = [];
  const global = id => { if (!made.has(id)) { made.set(id, `k${made.size}`); queue.push(id); } return made.get(id); };
  const closed = new Map();
  let fresh = 0;

  const spine = e => { const args = []; let it = exprs[e]; while (it.app || it.mdata) { if (it.app) { args.push(it.app.arg); e = it.app.fn; } else e = it.mdata.expr; it = exprs[e]; } return [e, args.reverse()]; };
  // What a term is once it is computed
  const value = (e, env) => {
    const it = exprs[e];
    if (it.bvar !== undefined) return `now(${env[env.length - 1 - it.bvar]})`;
    if (it.natVal !== undefined) return `${it.natVal}n`;
    if (it.strVal !== undefined) return JSON.stringify(it.strVal);
    if (it.sort !== undefined || it.forallE) return 'null';
    if (it.const) return `now(${global(it.const.name)})`;
    if (it.mdata) return value(it.mdata.expr, env);
    if (it.lam) { const x = `x${fresh++}`; return `${x}=>${value(it.lam.body, [...env, x])}`; }
    if (it.letE) { const x = `x${fresh++}`; return `(${x}=>${value(it.letE.body, [...env, x])})(${put(it.letE.value, env)})`; }
    if (it.proj) return `field(${put(it.proj.struct, env)},${it.proj.idx})`;
    const [f, args] = spine(e);
    if (exprs[f].const && ctors.has(exprs[f].const.name)) {
      const c = ctors.get(exprs[f].const.name);
      if (args.length === c.numParams + c.numFields && !special(c)) return `({c:${c.cidx},f:[${args.slice(c.numParams).map(a => put(a, env)).join()}]})`;
    }
    return args.reduce((g, a, i) => (i === args.length - 1 ? `${g}(${put(a, env)})` : `now(${g}(${put(a, env)}))`), exprs[f].lam ? `(${value(f, env)})` : value(f, env));
  };
  // The same where it may not be needed
  const put = (e, env) => {
    const it = exprs[e];
    if (it.bvar !== undefined) return env[env.length - 1 - it.bvar];
    if (it.const) return global(it.const.name);
    if (it.mdata) return put(it.mdata.expr, env);
    if (it.lam || it.natVal !== undefined || it.strVal !== undefined || it.sort !== undefined || it.forallE) return value(e, env);
    return `later(()=>${value(e, env)})`;
  };
  const special = c => ['Nat.zero', 'Nat.succ', 'String.ofByteArray'].includes(names[c.name]);
  const curried = (n, body) => { const xs = Array.from({ length: n }, () => `x${fresh++}`); return `${xs.map(x => `${x}=>`).join('')}${body(xs)}`; };
  const inProp = t => { let e = exprs[t.type]; while (e.forallE) e = exprs[e.forallE.body]; return e.sort === 0; };
  // Of a proof only its kind is known. What of it may be used is also among what its type is about.
  const fieldsOfProof = (c, indices) => {
    let e = c.type; for (let i = 0; i < c.numParams + c.numFields; i++) e = exprs[e].forallE.body;
    const about = spine(e)[1].slice(c.numParams), fields = Array(c.numFields).fill('null');
    about.forEach((a, i) => { const b = exprs[a].bvar; if (b !== undefined && b < c.numFields) fields[c.numFields - 1 - b] = indices[i]; });
    return fields;
  };
  const recursor = r => curried(r.numParams + r.numMotives + r.numMinors + r.numIndices + 1, xs => {
    const given = xs.slice(0, r.numParams + r.numMotives + r.numMinors), indices = xs.slice(given.length, -1), major = xs.at(-1);
    const rule = (it, fields) => { const g = `r${fresh++}`; out.push(`const ${g}=later(()=>${value(it.rhs, [])});`); return `now([${[...given, ...fields].join()}].reduce((f,x)=>now(f)(x),${g}))`; };
    const about = types.get(r.all[0]);
    if (inProp(about)) return r.rules.length === 1 ? rule(r.rules[0], fieldsOfProof(ctors.get(r.rules[0].ctor), indices)) : 'none()';
    const cases = r.rules.map(it => { const c = ctors.get(it.ctor); return `case ${c.cidx}:return ${rule(it, Array.from({ length: it.nfields }, (_, i) => `m.f[${i}]`))};`; });
    return `{const m=open(now(${major}));switch(m.c){${cases.join('')}}return none();}`;
  });
  const define = id => {
    const name = names[id];
    if (NATS[name]) return `a=>b=>((a,b)=>${NATS[name]})(now(a),now(b))`;
    if (STRINGS[name]) return STRINGS[name];
    if (name === 'Nat.zero') return '0n';
    if (name === 'Nat.succ') return 'n=>now(n)+1n';
    if (name === 'String.ofByteArray') return 'b=>_=>textOfBytes(b)';
    if (ctors.has(id)) { const c = ctors.get(id); return curried(c.numParams + c.numFields, xs => `({c:${c.cidx},f:[${xs.slice(c.numParams).join()}]})`); }
    if (recs.has(id)) return recursor(recs.get(id));
    if (types.has(id)) return 'null';
    const d = decls.get(id);
    if (!d) throw new Error(`${name} isn't in the export`);
    if (d.kind === 'quot') return { 'Quot.mk': '_=>_=>a=>now(a)', 'Quot.lift': '_=>_=>_=>f=>_=>q=>now(f)(q)' }[name] ?? 'null';
    if (d.kind === 'def') return value(d.value, []);
    // Proofs and axioms are nothing to compute with. An opaque one has a value, but not one that the checker knows of.
    return d.kind === 'thm' || name === 'propext' || name === 'Quot.sound' ? 'null' : `(()=>{throw new Error(${JSON.stringify(`${name} can't be computed`)})})()`;
  };
  const entry = roots.map(r => { if (!byName.has(r)) throw new Error(`${r} isn't in the export`); return [r, global(byName.get(r))]; });
  const bools = ['Bool.true', 'Bool.false'].map(n => (byName.has(n) ? global(byName.get(n)) : 'null'));
  const defs = [];
  while (queue.length) { const id = queue.shift(); const v = define(id); defs.push(`const ${made.get(id)}=later(()=>${v}); // ${names[id]}`); }
  const helpers = `
const decided = b => ({ c: 0, f: [bool(b), null] });
const bool = b => now(b ? ${bools[0]} : ${bools[1]});
export const list = xs => xs.reduceRight((rest, x) => ({ c: 1, f: [x, rest] }), { c: 0, f: [] });
export const items = l => { const out = []; for (l = now(l); l.c === 1; l = now(l.f[1])) out.push(l.f[0]); return out; };
// A character and a byte are a number in a few wrappings, with proofs beside it
const number = x => field(field(field(x, 0), 0), 0), wrapped = n => ({ c: 0, f: [{ c: 0, f: [{ c: 0, f: [n, null] }] }] });
const textOf = l => items(l).map(c => String.fromCodePoint(Number(number(field(c, 0))))).join('');
const listOf = s => list([...s].map(c => ({ c: 0, f: [wrapped(BigInt(c.codePointAt(0))), null] })));
/// Bytes as Lean has them, and back
export const bytes = b => ({ c: 0, f: [{ c: 0, f: [list([...b].map(x => wrapped(BigInt(x))))] }] });
export const bytesOf = b => Uint8Array.from(items(field(b, 0).f[0]).map(x => Number(number(x))));
const textOfBytes = b => new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytesOf(b));
// A number or a text, looked at as what Lean says it is
const open = x => typeof x === 'bigint' ? (x === 0n ? { c: 0, f: [] } : { c: 1, f: [x - 1n] })
  : typeof x === 'string' ? { c: 0, f: [bytes(new TextEncoder().encode(x)), null] } : x;
`;
  return `${RUNTIME}${helpers}${out.join('\n')}\n${defs.join('\n')}\nexport const roots = {${entry.map(([n, k]) => `${JSON.stringify(n)}:${k}`).join()}};\n`;
}
