/**
 * An export without what a log asks no proof of any more: of a theorem that every one of its specs has pinned only the statement is left, and what was there for its proof alone is gone. That is most
 * of an app's export. Nobody has to trust this: the two checkers of a release look at what comes of it, and at nothing else.
 */
/** These con-ron computes by itself, and takes them only with the proofs that they rest on (`lean-second`). So those stay, though they are pinned. */
const COMPUTED = ['Nat.div', 'Nat.mod', 'Nat.gcd', 'Nat.land', 'Nat.lor', 'Nat.xor', 'Nat.log2', 'Nat.shiftLeft', 'Nat.shiftRight', 'String', 'String.ofList', 'Char.ofNat']
type Row = Record<string, any>

export function pack(exported: string, specs: readonly { readonly pins: Readonly<Record<string, string | null>> }[], roots: readonly string[]): string {
  const rows = exported.split('\n').filter(Boolean).map(l => JSON.parse(l) as Row), names = [''], nameRows: Row[] = [], levels: Row[] = [], terms: Row[] = [], decl = new Map<number, Row>(), byName = new Map<string, number>()
  const inside = (r: Row): Row[] => (r['inductive'] ? [...r['inductive'].types, ...r['inductive'].ctors, ...r['inductive'].recs] : [r['def'] ?? r['thm'] ?? r['opaque'] ?? r['axiom'] ?? r['quot']])
  const declared = (r: Row) => r['in'] === undefined && r['il'] === undefined && r['ie'] === undefined && !r['meta']
  for (const r of rows) {
    if (r['in'] !== undefined) { const { pre, str, i } = r['str'] ?? r['num']; nameRows[r['in']] = r; names[r['in']] = (pre === 0 ? '' : `${names[pre]}.`) + (str ?? i) }
    else if (r['il'] !== undefined) levels[r['il']] = r
    else if (r['ie'] !== undefined) terms[r['ie']] = r
    else if (declared(r)) {
      for (const d of inside(r)) { decl.set(d['name'], r); byName.set(names[d['name']]!, d['name']) }
    }
  }
  // Fields have their names from the functions that give them, which nothing else may use
  const fields = new Map<number, number[]>()
  for (const [id, r] of decl) {
    if (!r['def']) continue
    let e = terms[r['def'].value]!
    while (e['lam']) e = terms[e['lam'].body]!
    if (e['proj']) (fields.get(e['proj'].typeName) ?? fields.set(e['proj'].typeName, []).get(e['proj'].typeName)!).push(id)
  }
  /** What is reached from these. */
  const reached = (from: readonly number[]) => {
    const keep = { in: new Set<number>(), il: new Set<number>(), ie: new Set<number>(), rows: new Set<Row>() }, left: Row[] = []
    const name = (i: number): void => { for (; i !== 0 && !keep.in.has(i); i = (nameRows[i]!['str'] ?? nameRows[i]!['num']).pre) keep.in.add(i) }
    const level = (i: number): void => {
      if (i === 0 || keep.il.has(i)) return
      keep.il.add(i)
      const l = levels[i]!
      if (l['param'] !== undefined) name(l['param']); else [l['succ'] ?? l['max'] ?? l['imax']].flat().forEach(level)
    }
    const uses = (i: number): void => { name(i); const r = decl.get(i); if (r && !keep.rows.has(r)) { keep.rows.add(r); left.push(r) } }
    const term = (root: number): void => {
      for (const stack = [root]; stack.length > 0;) {
        const i = stack.pop()!
        if (keep.ie.has(i)) continue
        keep.ie.add(i)
        const e = terms[i]!, t = e['app'] ?? e['lam'] ?? e['forallE'] ?? e['letE'] ?? e['proj'] ?? e['mdata']
        if (e['const']) { uses(e['const'].name); e['const'].us.forEach(level) } else if (e['sort'] !== undefined) level(e['sort'])
        if (t) { for (const k of ['fn', 'arg', 'type', 'value', 'body', 'struct', 'expr']) if (t[k] !== undefined) stack.push(t[k]); if (t.name !== undefined) name(t.name); if (t.typeName !== undefined) uses(t.typeName) }
      }
    }
    from.forEach(uses)
    while (left.length > 0) for (const d of inside(left.pop()!)) {
      [...d['levelParams'], ...(d['all'] ?? [])].forEach(name); [d['type'], d['value']].forEach(t => { if (t !== undefined) term(t) })
      for (const c of d['ctors'] ?? []) uses(c)
      for (const f of fields.get(d['name']) ?? []) uses(f)
      if (d['induct'] !== undefined) uses(d['induct'])
      for (const { ctor, rhs } of d['rules'] ?? []) { uses(ctor); term(rhs) }
      name(d['name'])
    }
    return keep
  }
  const whole = reached(COMPUTED.flatMap(n => byName.get(n) ?? [])).rows
  for (const r of rows) if (r['thm'] && !whole.has(r) && specs.every(({ pins }) => pins[names[r['thm'].name]!])) r['thm'].value = r['thm'].type
  const keep = reached(roots.map(r => { const i = byName.get(r); if (i === undefined) throw new Error(`${r} isn't in the export`); return i }))
  // The same rows in the same order, counted anew
  const at = { in: new Map([[0, 0]]), il: new Map([[0, 0]]), ie: new Map<number, number>() }, n = (i: number) => at.in.get(i)!, l = (i: number) => at.il.get(i)!, e = (i: number) => at.ie.get(i)!
  const said = (d: Row): Row => ({
    ...d, name: n(d['name']), type: e(d['type']), levelParams: d['levelParams'].map(n), ...(d['value'] === undefined ? {} : { value: e(d['value']) }), ...(d['all'] ? { all: d['all'].map(n) } : {}),
    ...(d['ctors'] ? { ctors: d['ctors'].map(n) } : {}), ...(d['induct'] === undefined ? {} : { induct: n(d['induct']) }), ...(d['rules'] ? { rules: d['rules'].map((r: Row) => ({ ...r, ctor: n(r['ctor']), rhs: e(r['rhs']) })) } : {}),
  })
  const out: string[] = []
  for (const r of rows) {
    const kind = (['in', 'il', 'ie'] as const).find(k => r[k] !== undefined)
    if (kind === undefined) {
      if (r['meta']) out.push(JSON.stringify(r))
      else if (keep.rows.has(r)) { const [k, d] = Object.entries(r)[0]!; out.push(JSON.stringify({ [k]: k === 'inductive' ? { types: d.types.map(said), ctors: d.ctors.map(said), recs: d.recs.map(said) } : said(d) })) }
      continue
    }
    if (!keep[kind].has(r[kind])) continue
    const i = kind === 'ie' ? at.ie.size : at[kind].size, made: Row = { [kind]: i }
    for (const [k, v] of Object.entries(r)) {
      if (k === kind) continue
      made[k] = k === 'str' || k === 'num' ? { ...v, pre: n(v.pre) } : k === 'param' ? n(v) : k === 'succ' || k === 'sort' ? l(v) : k === 'max' || k === 'imax' ? v.map(l) : k === 'const' ? { name: n(v.name), us: v.us.map(l) }
        : typeof v === 'object' ? Object.fromEntries(Object.entries(v).map(([f, x]) => [f, ['fn', 'arg', 'type', 'value', 'body', 'struct', 'expr'].includes(f) ? e(x as number) : f === 'name' || f === 'typeName' ? n(x as number) : x])) : v
    }
    at[kind].set(r[kind], i)
    out.push(JSON.stringify(made))
  }
  return `${out.join('\n')}\n`
}
