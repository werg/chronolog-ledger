import { describe, expect, it } from 'vitest'
import { assetId, contentRef, Definition, encodeGenesis, encodeUtf8LenPrefixed, GenesisName as N, prefixedHash, sha256, thingId, toHex, utf8, type GenesisForm } from '@chronolog-ledger/core'
import { LedgerState } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, encode, fixed, oracle, random } from './ledger-fixtures.js'

/**
 * What a ledger starts from, as it is written (Spec 05 §4). Lean, the rules in Rust and the module of a replica get the same bytes, and
 * have to say the same.
 */
interface Place { logId: Uint8Array; domainId: string; creator: Uint8Array }
const HERE: Place = { logId: fixed(1), domainId: 'escrow', creator: alice.principalId }
type Said = { code: string; root?: string }
function start(all: readonly (readonly [Place, Uint8Array])[]): Said[] {
  const said = oracle('genesis', all.map(([p, g]) => encode([p.logId, p.domainId, p.creator, g]))) as Said[]
  // And so does a replica
  expect(all.map(([p, g]): Said => { const is = LedgerState.start(p, p.creator, g); return typeof is === 'string' ? { code: is } : { code: 'accepted', root: toHex(is.root) } })).toEqual(said)
  return said
}
const one = (g: Uint8Array | GenesisForm, p = HERE) => start([[p, g instanceof Uint8Array ? g : encodeGenesis(g)]])[0]!
const code = (g: Uint8Array | GenesisForm) => one(g).code

type Resource = NonNullable<GenesisForm['resources']>[number]
type Thing = NonNullable<GenesisForm['things']>[number]
type State = NonNullable<Thing['state']>
// The smallest module there is: a genesis looks no further
const program = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0), PROGRAM = contentRef(program), key = utf8('it')
const asset = (name: string, more: Partial<Resource> = {}): Resource => ({ salt: sha256(utf8(name)), issuer: alice.principalId, kind: 'fungible', displayDecimals: 0,
  mintedBy: 'issuer', maxSupply: null, metadataDigest: sha256(utf8(name)), ...more })
const thing = (value: unknown = null): Thing => ({ program: PROGRAM, state: [{ key, value }] })

/** Things that issue and own what there is, with every name a genesis has. */
const EVERYTHING: GenesisForm = {
  programs: [program],
  resources: [asset('coin', { issuer: N.thing(0) }), asset('art', { issuer: N.thing(1), kind: 'non-fungible' }), asset('note', { freezer: N.thing(0) })],
  accounts: [{ owner: N.creator, resourceId: N.resource(0), amount: 105n }, { owner: N.thing(0), resourceId: N.resource(0), amount: 7n },
    ...[fixed(9), fixed(3), N.thing(2)].map(unit => ({ owner: N.creator, resourceId: N.resource(1), unit, amount: 1n }))],
  things: [thing({ log: N.log, self: N.thing(0), members: [N.creator, N.thing(1)], coin: { asset: N.resource(0) }, name: N.domain }), thing(N.resource(1)), { program: PROGRAM }],
}
/** The same with every name replaced by what it stands for, worked out here. */
function filled<T>(x: T, p: Place): T {
  const genesis = prefixedHash('chronolog-ledger/genesis/v1', p.logId, encodeUtf8LenPrefixed(p.domainId))
  const says = ([name, i]: readonly (string | number)[]): unknown => {
    switch (name) {
      case 'log': return p.logId
      case 'creator': return p.creator
      case 'domain': return p.domainId
      case 'thing': return thingId(genesis, i as number)
      default: {
        const { issuer, ...r } = EVERYTHING.resources![i as number]!
        return assetId({ freezer: null, ...r, issuerPrincipalId: walk(issuer), originLogId: p.logId, originDomainId: p.domainId } as Definition)
      }
    }
  }
  const walk = (v: unknown): unknown => v instanceof N ? says(v.parts) : v instanceof Uint8Array || v === null || typeof v !== 'object' ? v
    : Array.isArray(v) ? v.map(walk) : Object.fromEntries(Object.entries(v).map(([k, y]) => [k, walk(y)]))
  return walk(x) as T
}

describe('a genesis', () => {
  it('starts the same ledger in every log, with its names filled in', () => {
    const r = random(5), bytes = encodeGenesis(EVERYTHING)
    const places: Place[] = [HERE, ...Array.from({ length: 200 }, (_, i) => ({ logId: sha256(utf8('log ' + i)), creator: sha256(utf8('creator ' + r.below(9))),
      domainId: r.pick(['ledger', 'a', 'L2/main', 'x'.repeat(64) + '/' + 'x'.repeat(21)]) }))]
    const said = start(places.flatMap(p => [[p, bytes], [p, encodeGenesis(filled(EVERYTHING, p))]] as const))
    expect(new Set(said.map(x => x.code))).toEqual(new Set(['accepted']))
    places.forEach((_, i) => expect(said[2 * i]).toEqual(said[2 * i + 1]))
    expect(new Set(said.map(x => x.root)).size).toBe(places.length)
  }, 120_000)

  it('may be empty, and says so in one way', () => {
    expect(code({})).toBe('accepted')
    expect(toHex(encodeGenesis({}))).toBe('a466' + toHex(utf8('things')) + '8068' + toHex(utf8('accounts')) + '8068' + toHex(utf8('programs')) + '8069' + toHex(utf8('resources')) + '80')
  })

  it('puts what stands in a thing in order, and nothing in the values', () => {
    const rows: State = [{ key: utf8('b'), value: [fixed(1), fixed(2)] }, { key: utf8('a'), value: null }], of = (state: State) => ({ programs: [program], things: [{ program: PROGRAM, state }] })
    expect(one(of(rows))).toEqual(one(of([...rows].reverse())))
    expect(one(of(rows)).root).not.toBe(one(of([{ ...rows[0]!, value: [fixed(2), fixed(1)] }, rows[1]!])).root)
  })

  it('takes the name of a topic for a domain id, with 86 characters and none of 87', () => {
    const LONGEST = 'x'.repeat(64) + '/' + 'x'.repeat(21), at = (domainId: string) => () => one({}, { ...HERE, domainId })
    for (const good of [LONGEST, '0', 'A.b_c/d-e', '/', '.a', '-a', '_a', 'x'.repeat(64)]) expect(at(good)().code).toBe('accepted')
    for (const bad of [LONGEST + 'x', '', '.', '..', 'a/..', './a', ':a', 'a//b', '/a', 'a/', 'x'.repeat(65), 'a b', 'ä', 'a\n']) expect(at(bad), JSON.stringify(bad)).toThrow()
    // The writer in TypeScript, on the same edge
    const { issuer: _, ...a } = asset('a'), described = (originDomainId: string) => () => Definition.encode({ freezer: null, ...a, issuerPrincipalId: fixed(1), originLogId: fixed(1), originDomainId } as Definition)
    expect(described(LONGEST)).not.toThrow()
    expect(described(LONGEST + 'x')).toThrow('domain id')
  })

  it('is refused where a rule is broken', () => {
    const usd = asset('usd'), capped = asset('capped', { mintedBy: 'issuer', maxSupply: 50n }), gold = asset('gold', { mintedBy: 'nobody' }), art = asset('art', { kind: 'non-fungible' })
    const base = { programs: [program], resources: [usd, capped, gold, art] }
    const account = (i: number, amount: bigint, owner = alice.principalId) => ({ owner, resourceId: N.resource(i), amount })
    const unit = (amount = 1n, owner = alice.principalId) => ({ ...account(3, amount, owner), unit: fixed(1) }), of = (state: State): GenesisForm => ({ programs: [program], things: [{ program: PROGRAM, state }] })
    const long = (n: number): State => [{ key, value: new Uint8Array(n - 3) }], keyed = (key: Uint8Array): State => [{ key, value: null }]
    const cases: [string, string, GenesisForm][] = [
      ['a program that is none', 'program:invalid', { programs: [encode('x')] }],
      ['a resource twice', 'resource:already_defined', { resources: [usd, usd] }],
      ['units with decimals', 'resource:invalid_descriptor', { resources: [{ ...art, displayDecimals: 1 }] }],
      ['an account twice', 'account:malformed', { ...base, accounts: [account(0, 1n), account(0, 1n)] }],
      ['an account of nothing', 'account:malformed', { ...base, accounts: [account(0, 0n)] }],
      ['an account of a collection', 'supply:wrong_kind', { ...base, accounts: [account(3, 1n)] }],
      ['an account of what nobody defined', 'supply:unknown_resource', { ...base, accounts: [{ owner: N.creator, resourceId: fixed(9), amount: 1n }] }],
      ['an account over the cap', 'supply:too_large', { ...base, accounts: [account(1, 51n)] }],
      ['two accounts over the cap', 'supply:too_large', { ...base, accounts: [account(1, 30n), account(1, 21n, bob.principalId)] }],
      ['a unit of what has none', 'supply:wrong_kind', { ...base, accounts: [{ ...account(0, 1n), unit: fixed(1) }] }],
      ['two of a unit', 'account:malformed', { ...base, accounts: [unit(2n)] }],
      ['a unit in two accounts', 'account:malformed', { ...base, accounts: [unit(), unit(1n, bob.principalId)] }],
      ['accounts that sum to 2^128', 'supply:too_large', { ...base, accounts: [account(0, 2n ** 128n - 1n), account(0, 1n, bob.principalId)] }],
      ['accounts that sum over 2^256', 'supply:too_large', { ...base, accounts: [account(0, 2n ** 256n - 1n), account(0, 1n, bob.principalId)] }],
      ['a thing of a program the ledger lacks', 'ask:unknown_program', { things: [thing()] }],
      ['a value of 4,097 bytes', 'thing:malformed', of(long(4097))],
      // Each name takes 13 bytes as it is written and 34 once it is filled in
      ['a value that is too large once its names are filled in', 'thing:malformed', of([{ key, value: Array.from({ length: 200 }, () => N.creator) }])],
      ['a row under no key', 'thing:malformed', of(keyed(new Uint8Array()))],
      ['a key of 65 bytes', 'thing:malformed', of(keyed(new Uint8Array(65)))],
      ['a row twice', 'thing:malformed', of([...keyed(key), ...keyed(key)])],
    ]
    const said = start(cases.map(([, , g]) => [HERE, encodeGenesis(g)]))
    expect(cases.map(([name], i) => [name, said[i]!.code])).toEqual(cases.map(([name, code]) => [name, code]))
    expect([code(of(long(4096))), code(of(keyed(new Uint8Array(64)))), code(base)]).toEqual(['accepted', 'accepted', 'accepted'])
  }, 60_000)

  it('is malformed if it says anything else, or in another way', () => {
    const text = (s: string) => toHex(encode(s)), form = (parts: Record<'things' | 'accounts' | 'programs' | 'resources', string>) =>
      Uint8Array.from(Buffer.from('a4' + (['things', 'accounts', 'programs', 'resources'] as const).map(k => text(k) + parts[k]).join(''), 'hex'))
    const none = { things: '80', accounts: '80', programs: '80', resources: '80' }, tag = 'da4c454447'
    /** A thing with `hex` in its state. */
    const [before, after] = toHex(encodeGenesis({ programs: [program], things: [thing('here')] })).split(text('here')) as [string, string], data = (hex: string) => Uint8Array.from(Buffer.from(before + hex + after, 'hex'))
    const nested = (n: number, inner: string) => '81'.repeat(n) + inner
    const good = [data('f6'), data(tag + toHex(encode(['log']))), data(nested(29, 'f6')), data(nested(29, tag + toHex(encode(['log']))))]
    expect(good.map(code)).toEqual(good.map(() => 'accepted'))
    const bad: [string, Uint8Array][] = [
      ['nothing', new Uint8Array()], ['another value', encode([])], ['a byte more', Uint8Array.from([...form(none), 0])], ['a field less', encode({ things: [], accounts: [], programs: [] })],
      ['a list whose length takes more bytes than it needs', form({ ...none, things: '9800' })], ['a part that ends early', form({ ...none, resources: '81' })],
      ['another tag', data('c1' + '00')], ['the tag in more bytes', data('db000000004c454447' + toHex(encode(['log'])))], ['a name that is none', data(tag + toHex(encode(['key'])))],
      ['a name around another value', data(tag + '00')], ['a name with too much', data(tag + toHex(encode(['log', 0])))], ['a name with too little', data(tag + toHex(encode(['thing'])))],
      ['a thing that is not there', data(tag + toHex(encode(['thing', 1])))], ['a resource that is not there', data(tag + toHex(encode(['resource', 0])))],
      ['a name in a name', data(tag + '81' + tag + toHex(encode(['domain'])))], ['a name for a key', data('a1' + tag + toHex(encode(['domain'])) + 'f6')],
      ['keys in another order', data('a2' + text('b') + 'f6' + text('a') + 'f6')], ['a number in more bytes than it needs', data('1801')], ['a negative number', data('20')], ['a fraction', data('f93c00')],
      ['a value that is too deep', data(nested(30, 'f6'))], ['a name that is too deep', data(nested(30, tag + toHex(encode(['log']))))],
      ['an issuer that is a resource', encodeGenesis({ resources: [asset('a'), asset('b', { issuer: N.resource(0) })] })],
      ['a program that is no bytes', form({ ...none, programs: '81' + text('x') })],
      ['an id of 31 bytes', encodeGenesis({ accounts: [{ owner: new Uint8Array(31), resourceId: fixed(1), amount: 1n }] })],
    ]
    const said = start(bad.map(([, g]) => [HERE, g]))
    expect(bad.map(([name], i) => [name, said[i]!.code])).toEqual(bad.map(([name]) => [name, 'genesis:malformed']))
  }, 60_000)

  it('is read alike whatever is changed in it', () => {
    const bytes = encodeGenesis(EVERYTHING), r = random(11)
    const changed = Array.from({ length: 2000 }, () => {
      const out = Uint8Array.from(bytes), at = r.below(out.length)
      if (r.chance(0.2)) return out.slice(0, at)
      out[at] = r.chance(0.5) ? out[at]! ^ 1 << r.below(8) : r.below(256)
      return out
    })
    const codes = start(changed.map(g => [HERE, g])).map(x => x.code)
    expect(new Set(codes).size).toBeGreaterThan(3)
    expect(codes.filter(c => c === 'accepted').length).toBeGreaterThan(50)
  }, 120_000)

  // Only written here: Lean takes a minute to read that many
  it('may hold more accounts than a call takes arguments', () => {
    const accounts = Array.from({ length: 20_000 }, (_, i) => ({ owner: sha256(utf8('account ' + i)), resourceId: N.resource(0), amount: 1n }))
    expect(encodeGenesis({ resources: [asset('coin')], accounts }).length).toBeGreaterThan(20_000 * 32)
  })
})
