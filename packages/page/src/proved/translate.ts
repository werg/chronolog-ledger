/**
 * From the terms of a Lean export, which a proof checker has read, to a JavaScript module that computes the same (`Lean`). This is trusted, and nothing else between the
 * checked page and the browser is: Lean's compiler is not, and neither is what turned the author's text into terms.
 *
 * Everything is computed when it is needed. So proofs and types never are, and don't have to be told apart from the rest.
 *   a function               a JavaScript function of one argument
 *   a constructor            { c: its number, f: its fields }
 *   Nat, String, ByteArray   a bigint, a string, a Uint8Array
 *   anything put off         a `Later`, which `now` computes once
 */

/** Something that Lean computes. Only `read` says what is in it. */
export type Value = unknown
/** The module that `translate` makes. */
export interface Lean {
  /** What was asked for, by its name in Lean. */
  readonly roots: Readonly<Record<string, Value>>
  now(x: Value): any
  call(f: Value, ...xs: readonly Value[]): any
  /** A value of one of the `types`: which constructor it is of, and its fields in their order. An export doesn't keep their names. */
  read(type: string, x: Value): [is: string, ...fields: Value[]]
  make(type: string, is: string, ...fields: readonly Value[]): Value
  list(xs: readonly Value[]): Value
  items(l: Value): Value[]
}

const NATS: Readonly<Record<string, string>> = {
  'Nat.add': 'a+b', 'Nat.sub': 'a<b?0n:a-b', 'Nat.mul': 'a*b', 'Nat.div': 'b===0n?0n:a/b', 'Nat.mod': 'b===0n?a:a%b', 'Nat.pow': 'a**b',
  'Nat.beq': 'bool(a===b)', 'Nat.ble': 'bool(a<=b)', 'Nat.decEq': 'decided(a===b)', 'Nat.decLe': 'decided(a<=b)', 'Nat.decLt': 'decided(a<b)',
  'Nat.land': 'a&b', 'Nat.lor': 'a|b', 'Nat.xor': 'a^b', 'Nat.shiftLeft': 'a<<b', 'Nat.shiftRight': 'a>>b',
}
/** What Lean's own library says of these goes through each byte or element, one by one. The results are the same: a test computes them both ways. */
const QUICK: Readonly<Record<string, string>> = {
  'String.append': 'a=>b=>now(a)+now(b)', 'String.decEq': 'a=>b=>decided(now(a)===now(b))',
  'ByteArray.size': 'a=>BigInt(bytesOf(a).length)', 'ByteArray.append': 'a=>b=>joined(bytesOf(a),bytesOf(b))', 'ByteArray.push': 'a=>x=>joined(bytesOf(a),[Number(number(x))])',
  'ByteArray.toList': 'a=>now(list(Array.from(bytesOf(a),byte)))',
  // Lean's go into themselves for each element, and a browser's stack ends at some thousands
  'List.length': '_=>l=>BigInt(items(l).length)', 'List.map': '_=>_=>f=>l=>now(list(items(l).map(x=>later(()=>now(f)(x)))))',
  'List.find?': '_=>p=>l=>{for(l=now(l);l.c===1;l=now(l.f[1]))if(now(now(p)(l.f[0])).c===1)return {c:1,f:[l.f[0]]};return {c:0,f:[]};}',
  'List.all': '_=>l=>p=>{for(l=now(l);l.c===1;l=now(l.f[1]))if(now(now(p)(l.f[0])).c===0)return bool(false);return bool(true);}',
}
const TEXTS: Readonly<Record<string, string>> = { 'String.ofList': 'l=>textOf(l)', 'String.toList': 's=>now(listOf(now(s)))' }
const FORMS: Readonly<Record<string, readonly number[]>> = {
  Bool: [0, 0], List: [0, 2], Option: [0, 1], Decidable: [2], Fin: [2], BitVec: [1], UInt8: [1], UInt32: [1], Char: [2], Array: [1], ByteArray: [1], String: [2], Nat: [0, 1],
}
const RUNTIME = `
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
export const call = (f, ...xs) => xs.reduce((g, x) => now(now(g)(x)), now(f));
export const list = xs => xs.reduceRight((rest, x) => ({ c: 1, f: [x, rest] }), { c: 0, f: [] });
export const items = l => { const out = []; for (l = now(l); l.c === 1; l = now(l.f[1])) out.push(l.f[0]); return out; };
const formOf = type => { if (!Object.hasOwn(forms, type)) throw new Error(type + " wasn't asked for"); return forms[type]; };
export const read = (type, x) => { const { c, f } = open(now(x)); return [formOf(type)[c][0], ...f]; };
export const make = (type, is, ...f) => {
  const form = formOf(type), c = form.findIndex(([name]) => name === is);
  if (form[c]?.[1] !== f.length) throw new Error('This is no ' + type + ': ' + is);
  return { c, f };
};
// A character and a byte are a number in a few wrappings, with proofs beside it
const number = x => field(field(field(x, 0), 0), 0), wrapped = n => ({ c: 0, f: [{ c: 0, f: [{ c: 0, f: [n, null] }] }] }), byte = x => wrapped(BigInt(x));
const textOf = l => items(l).map(c => String.fromCodePoint(Number(number(field(c, 0))))).join('');
const listOf = s => list([...s].map(c => ({ c: 0, f: [wrapped(BigInt(c.codePointAt(0))), null] })));
const bytesOf = b => { b = now(b); return b instanceof Uint8Array ? b : Uint8Array.from(items(field(b.f[0], 0)), x => Number(number(x))); };
const joined = (a, b) => { const out = new Uint8Array(a.length + b.length); out.set(a); out.set(b, a.length); return out; };
const textOfBytes = b => new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytesOf(b));
// A number, a text or bytes, looked at as what Lean says it is
const open = x => typeof x === 'bigint' ? (x === 0n ? { c: 0, f: [] } : { c: 1, f: [x - 1n] })
  : typeof x === 'string' ? { c: 0, f: [new TextEncoder().encode(x), null] } : x instanceof Uint8Array ? { c: 0, f: [{ c: 0, f: [list(Array.from(x, byte))] }] } : x;
`

interface Ctor { readonly name: number; readonly cidx: number; readonly numParams: number; readonly numFields: number; readonly type: number }
interface Rule { readonly ctor: number; readonly nfields: number; readonly rhs: number }
interface Rec { readonly name: number; readonly all: readonly number[]; readonly numParams: number; readonly numMotives: number; readonly numMinors: number; readonly numIndices: number; readonly rules: readonly Rule[] }
interface Type { readonly name: number; readonly ctors: readonly number[]; readonly numParams: number; readonly type: number }
interface Decl { readonly kind: string; readonly name: number; readonly value: number }

/** `quick`: false computes texts and bytes as Lean's library says, one by one. */
export function translate(text: string, roots: readonly string[], types: readonly string[], { quick = true }: { readonly quick?: boolean } = {}): string {
  const names = [''], exprs: any[] = [], levels: any[] = [], decls = new Map<number, Decl>(), ctors = new Map<number, Ctor>(), recs = new Map<number, Rec>(), kinds = new Map<number, Type>()
  for (const line of text.split('\n')) {
    if (!line) continue
    const it = JSON.parse(line)
    if (it.in !== undefined) {
      const { pre, str, i } = it.str ?? it.num, last = String(str ?? i)
      names[it.in] = pre === 0 ? last : `${names[pre]}.${last}`
    } else if (it.ie !== undefined) exprs[it.ie] = it
    else if (it.il !== undefined) levels[it.il] = it
    else if (it.inductive) {
      for (const t of it.inductive.types) kinds.set(t.name, t)
      for (const c of it.inductive.ctors) ctors.set(c.name, c)
      for (const r of it.inductive.recs) recs.set(r.name, r)
    } else for (const kind of ['axiom', 'def', 'thm', 'opaque', 'quot']) if (it[kind]) decls.set(it[kind].name, { kind, ...it[kind] })
  }
  const byName = new Map<string, number>()
  for (const m of [decls, ctors, recs, kinds]) for (const id of m.keys()) byName.set(names[id]!, id)
  const idOf = (name: string): number => {
    const id = byName.get(name)
    if (id === undefined) throw new Error(`${name} isn't in the export`)
    return id
  }
  // What is made or read by hand above has to be what this version of Lean says it is: the fields of each constructor
  for (const [name, fields] of Object.entries(FORMS)) {
    const t = byName.has(name) ? kinds.get(idOf(name)) : undefined
    if (t && JSON.stringify(t.ctors.map(c => ctors.get(c)!.numFields)) !== JSON.stringify(fields)) throw new Error(`${name} has another form in this version of Lean`)
  }
  const forms = Object.fromEntries(types.map(name => {
    const t = kinds.get(idOf(name))
    if (!t) throw new Error(`${name} is no type of its own`)
    return [name, t.ctors.map(id => [names[id]!.slice(name.length + 1), ctors.get(id)!.numFields])]
  }))
  const out: string[] = [], made = new Map<number, string>(), queue: number[] = []
  const global = (id: number): string => {
    let k = made.get(id)
    if (k === undefined) { made.set(id, k = `k${made.size}`); queue.push(id) }
    return k
  }
  let fresh = 0

  const spine = (e: number): [number, number[]] => {
    const args: number[] = []
    for (let it = exprs[e]; it.app || it.mdata; it = exprs[e]) {
      if (it.app) args.push(it.app.arg)
      e = it.app ? it.app.fn : it.mdata.expr
    }
    return [e, args.reverse()]
  }
  /** What a term is once it is computed. */
  const value = (e: number, env: readonly string[]): string => {
    const it = exprs[e]
    if (it.bvar !== undefined) return `now(${env[env.length - 1 - it.bvar]})`
    if (it.natVal !== undefined) return `${it.natVal}n`
    if (it.strVal !== undefined) return JSON.stringify(it.strVal)
    if (it.sort !== undefined || it.forallE) return 'null'
    if (it.const) return `now(${global(it.const.name)})`
    if (it.mdata) return value(it.mdata.expr, env)
    if (it.lam) { const x = `x${fresh++}`; return `${x}=>${value(it.lam.body, [...env, x])}` }
    if (it.letE) { const x = `x${fresh++}`; return `(${x}=>${value(it.letE.body, [...env, x])})(${put(it.letE.value, env)})` }
    if (it.proj) return `field(${put(it.proj.struct, env)},${it.proj.idx})`
    const [f, args] = spine(e), c = exprs[f].const && ctors.get(exprs[f].const.name)
    if (c && args.length === c.numParams + c.numFields && !special(c)) return `({c:${c.cidx},f:[${args.slice(c.numParams).map(a => put(a, env)).join()}]})`
    return args.reduce((g, a, i) => (i === args.length - 1 ? `${g}(${put(a, env)})` : `now(${g}(${put(a, env)}))`), exprs[f].lam ? `(${value(f, env)})` : value(f, env))
  }
  /** The same where it may not be needed. */
  const put = (e: number, env: readonly string[]): string => {
    const it = exprs[e]
    if (it.bvar !== undefined) return env[env.length - 1 - it.bvar]!
    if (it.const) return global(it.const.name)
    if (it.mdata) return put(it.mdata.expr, env)
    if (it.lam || it.natVal !== undefined || it.strVal !== undefined || it.sort !== undefined || it.forallE) return value(e, env)
    return `later(()=>${value(e, env)})`
  }
  const special = (c: Ctor) => ['Nat.zero', 'Nat.succ', 'String.ofByteArray'].includes(names[c.name]!)
  const curried = (n: number, body: (xs: string[]) => string): string => { const xs = Array.from({ length: n }, () => `x${fresh++}`); return `${xs.map(x => `${x}=>`).join('')}${body(xs)}` }
  const inProp = (t: Type): boolean => { let e = exprs[t.type]; while (e.forallE) e = exprs[e.forallE.body]; return e.sort === 0 }
  /** Of a proof only its kind is known. What of it may be used is also among what its type is about. */
  const fieldsOfProof = (c: Ctor, indices: readonly string[]): string[] => {
    let e = c.type
    for (let i = 0; i < c.numParams + c.numFields; i++) e = exprs[e].forallE.body
    const about = spine(e)[1].slice(c.numParams), fields = Array<string>(c.numFields).fill('null')
    about.forEach((a, i) => { const b = exprs[a].bvar; if (b !== undefined && b < c.numFields) fields[c.numFields - 1 - b] = indices[i]! })
    return fields
  }
  const recursor = (r: Rec): string => curried(r.numParams + r.numMotives + r.numMinors + r.numIndices + 1, xs => {
    const given = xs.slice(0, r.numParams + r.numMotives + r.numMinors), indices = xs.slice(given.length, -1), major = xs.at(-1)!
    const rule = (it: Rule, fields: readonly string[]) => { const g = `r${fresh++}`; out.push(`const ${g}=later(()=>${value(it.rhs, [])});`); return `now([${[...given, ...fields].join()}].reduce((f,x)=>now(f)(x),${g}))` }
    if (inProp(kinds.get(r.all[0]!)!)) return r.rules.length === 1 ? rule(r.rules[0]!, fieldsOfProof(ctors.get(r.rules[0]!.ctor)!, indices)) : 'none()'
    const cases = r.rules.map(it => `case ${ctors.get(it.ctor)!.cidx}:return ${rule(it, Array.from({ length: it.nfields }, (_, i) => `m.f[${i}]`))};`)
    return `{const m=open(now(${major}));switch(m.c){${cases.join('')}}return none();}`
  })
  const define = (id: number): string => {
    const name = names[id]!
    if (Object.hasOwn(NATS, name)) return `a=>b=>((a,b)=>${NATS[name]})(now(a),now(b))`
    if (Object.hasOwn(TEXTS, name)) return TEXTS[name]!
    if (quick && Object.hasOwn(QUICK, name)) return QUICK[name]!
    if (name === 'Nat.zero') return '0n'
    if (name === 'Nat.succ') return 'n=>now(n)+1n'
    if (name === 'String.ofByteArray') return 'b=>_=>textOfBytes(b)'
    const c = ctors.get(id), r = recs.get(id), d = decls.get(id)
    if (c) return curried(c.numParams + c.numFields, xs => `({c:${c.cidx},f:[${xs.slice(c.numParams).join()}]})`)
    if (r) return recursor(r)
    if (kinds.has(id)) return 'null'
    if (!d) throw new Error(`${name} isn't in the export`)
    if (d.kind === 'quot') return ({ 'Quot.mk': '_=>_=>a=>now(a)', 'Quot.lift': '_=>_=>_=>f=>_=>q=>now(f)(q)' } as Record<string, string>)[name] ?? 'null'
    if (d.kind === 'def') return value(d.value, [])
    // Proofs and axioms are nothing to compute with. An opaque one has a value, but not one that the checker knows of.
    return d.kind === 'thm' || name === 'propext' || name === 'Quot.sound' ? 'null' : `(()=>{throw new Error(${JSON.stringify(`${name} can't be computed`)})})()`
  }
  const entry = roots.map(r => `${JSON.stringify(r)}:${global(idOf(r))}`)
  const [yes, no] = ['Bool.true', 'Bool.false'].map(n => (byName.has(n) ? global(idOf(n)) : 'null'))
  const defs: string[] = []
  for (let id = queue.shift(); id !== undefined; id = queue.shift()) { const v = define(id); defs.push(`const ${made.get(id)}=later(()=>${v}); // ${names[id]}`) }
  return `${RUNTIME}const forms = ${JSON.stringify(forms)};
const bool = b => now(b ? ${yes} : ${no}), decided = b => ({ c: 0, f: [bool(b), null] });
${out.join('\n')}\n${defs.join('\n')}\nexport const roots = {${entry.join()}};\n`
}
