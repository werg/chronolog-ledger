import { describe, expect, it } from 'vitest'
import {
  decodeResourceDescriptor, encodeGenesis, encodeUtf8LenPrefixed, freshObjectId, GenesisName as N, objectPrincipal, prefixedHash, resourceId, sha256, toCbor,
  toHex, utf8, type GenesisForm,
} from '@chronolog-ledger/core'
import { encodeProgram, MAX_DATUM_BYTES } from '@chronolog-ledger/crl-ref'
import { alice, bob, bySort, encode, fixed, oracle, random } from './ledger-fixtures.js'
import { counting } from './ledger-scenarios.js'

/**
 * What a ledger starts from, as it is written (Spec 05 §4). Lean and the rules in Rust get the same bytes, and
 * `oracle` compares what they say.
 */
interface Place { logId: Uint8Array; domainId: string; creator: Uint8Array }
const HERE: Place = { logId: fixed(1), domainId: 'escrow', creator: alice.principalId }
type Said = { code: string; root?: string }
const start = (all: readonly (readonly [Place, Uint8Array])[]) =>
  oracle(['genesis'], all.map(([p, g]) => encode([p.logId, p.domainId, p.creator, g]))) as Said[]
const one = (g: Uint8Array | GenesisForm, p = HERE) => start([[p, g instanceof Uint8Array ? g : encodeGenesis(g)]])[0]!
const code = (g: Uint8Array | GenesisForm) => one(g).code

const program = encodeProgram(counting.program), policy = counting.ref
type Resource = NonNullable<GenesisForm['resources']>[number]
type Thing = NonNullable<GenesisForm['objects']>[number]
const asset = (name: string, more: Partial<Resource> = {}): Resource => ({ salt: sha256(utf8(name)), issuer: alice.principalId, kind: 'fungible', displayDecimals: 0,
  supplyPolicy: 'capability-controlled', maxSupply: null, policyPredicateRef: null, metadataDigest: sha256(utf8(name)), ...more })
const thing = (more: Partial<Thing> = {}): Thing => ({ datum: null, ownership: { kind: 'ownedByPrincipal', principalId: N.creator }, ...more })
const unlimited = { giver: alice.principalId, limits: { total: null, perTx: null, period: null }, temporalBound: { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null },
  minAuthorityCutMs: 0n, delegationDepth: 0, lineage: [] }
const guarded = { kind: 'sharedByPredicate', domainId: N.domain, predicateRef: policy, paramsDigest: fixed(8) } as const

/** A treasury that issues its own coin, with every name there is. */
const TREASURY: GenesisForm = {
  programs: [program],
  resources: [asset('coin', { issuer: N.account(0) }), asset('art', { issuer: N.account(0), kind: 'non-fungible' })],
  accounts: [{ owner: N.creator, resourceId: N.resource(0), amount: 100n }, { owner: N.account(0), resourceId: N.resource(0), amount: 7n }],
  objects: [
    thing({ ownership: guarded, datum: { log: N.log, self: N.object(0), members: [N.creator, N.account(1)], where: N.domainHash, coin: { asset: N.resource(0) }, name: N.domain } }),
    thing({ capability: { ...unlimited, giver: N.account(0), spec: { kind: 'MintCap', resourceIds: [N.resource(0), N.resource(1)] } } }),
    thing({ resources: [{ resourceId: N.resource(1), units: [fixed(9), fixed(3), N.object(2)] }, { resourceId: N.resource(0), amount: 5n }] }),
    thing({ capability: { ...unlimited, giver: N.account(0), spec: { kind: 'SpendCap', grantor: N.account(0), resourceIds: [N.resource(1), N.resource(0)], allowedRecipients: [N.creator, N.account(2)] } } }),
  ],
}
/** The same with every name replaced by what it stands for, worked out here. */
function filled<T>(x: T, p: Place): T {
  const genesis = prefixedHash('chronolog-ledger/genesis/v1', p.logId, encodeUtf8LenPrefixed(p.domainId)), object = (i: number) => freshObjectId(genesis, i)
  const says = ([name, i]: readonly (string | number)[]): unknown => {
    switch (name) {
      case 'log': return p.logId
      case 'creator': return p.creator
      case 'domain': return p.domainId
      case 'domainHash': return sha256(utf8(p.domainId))
      case 'object': return object(i as number)
      case 'account': return objectPrincipal(object(i as number))
      default: {
        const r = TREASURY.resources![i as number]!
        return resourceId({ ...r, issuerPrincipalId: walk(r.issuer) as Uint8Array, originLogId: p.logId, originDomainId: p.domainId } as never)
      }
    }
  }
  const walk = (v: unknown): unknown => v instanceof N ? says(v.parts) : v instanceof Uint8Array || v === null || typeof v !== 'object' ? v
    : Array.isArray(v) ? v.map(walk) : Object.fromEntries(Object.entries(v).map(([k, y]) => [k, walk(y)]))
  return walk(x) as T
}

describe('a genesis', () => {
  it('starts the same ledger in every log, with its names filled in', () => {
    const r = random(5), bytes = encodeGenesis(TREASURY)
    const places: Place[] = [HERE, ...Array.from({ length: 200 }, (_, i) => ({ logId: sha256(utf8('log ' + i)), creator: sha256(utf8('creator ' + r.below(9))),
      domainId: r.pick(['ledger', 'a', 'L2:main', 'x'.repeat(128)]) }))]
    const said = start(places.flatMap(p => [[p, bytes], [p, encodeGenesis(filled(TREASURY, p))]] as const))
    expect(new Set(said.map(x => x.code))).toEqual(new Set(['accepted']))
    places.forEach((_, i) => expect(said[2 * i]).toEqual(said[2 * i + 1]))
    expect(new Set(said.map(x => x.root)).size).toBe(places.length)
  }, 120_000)

  it('may be empty, and says so in one way', () => {
    expect(code({})).toBe('accepted')
    expect(toHex(encodeGenesis({}))).toBe('a4676f626a656374738068' + toHex(utf8('accounts')) + '8068' + toHex(utf8('programs')) + '8069' + toHex(utf8('resources')) + '80')
  })

  it('puts the ledger’s own lists in order, and nothing in a contract’s data', () => {
    const [a, b] = [asset('a'), asset('b')], units = [fixed(4), fixed(2), fixed(3)]
    const of = (flip: boolean, datum: unknown) => ({ resources: [a, b, asset('n', { kind: 'non-fungible' })], objects: [thing({ datum,
      resources: [{ resourceId: N.resource(flip ? 1 : 0), amount: 1n }, { resourceId: N.resource(flip ? 0 : 1), amount: 1n }, { resourceId: N.resource(2), units: flip ? units : [...units].sort(bySort) }] })] })
    expect(one(of(false, null))).toEqual(one(of(true, null)))
    expect(one(of(false, [fixed(1), fixed(2)])).root).not.toBe(one(of(false, [fixed(2), fixed(1)])).root)
  })

  it('takes a domain id of 128 characters and none of 129', () => {
    const at = (domainId: string) => () => one({}, { ...HERE, domainId })
    for (const good of ['x'.repeat(128), '0', 'A.b_c:d-e']) expect(at(good)().code).toBe('accepted')
    for (const bad of ['x'.repeat(129), '', '.a', '-a', ':a', '_a', 'a/b', 'a b', 'ä', 'a\n']) expect(at(bad), JSON.stringify(bad)).toThrow()
    const shared = (domainId: string) => code({ programs: [program], objects: [thing({ ownership: { ...guarded, domainId } })] })
    expect([shared('escrow'), shared('other'), shared('x'.repeat(128)), shared('x'.repeat(129)), shared('a/b')])
      .toEqual(['accepted', 'object:invalid_genesis', 'object:invalid_genesis', 'genesis:malformed', 'genesis:malformed'])
    // The reader in TypeScript, on the same edge
    const described = (originDomainId: string) => () => decodeResourceDescriptor(toCbor({ kind: 'fungible', originLogId: fixed(1), originDomainId, issuerPrincipalId: fixed(1), salt: fixed(1),
      displayDecimals: 0, supplyPolicy: 'fixed', maxSupply: null, policyPredicateRef: null, metadataDigest: fixed(1) }))
    expect(described('x'.repeat(128))).not.toThrow()
    expect(described('x'.repeat(129))).toThrow('domain id')
  })

  it('is refused where a rule is broken', () => {
    const usd = asset('usd'), capped = asset('capped', { supplyPolicy: 'capped', maxSupply: 50n }), gold = asset('gold', { supplyPolicy: 'fixed' }), art = asset('art', { kind: 'non-fungible' })
    const base = { programs: [program], resources: [usd, capped, gold, art] }, invalid = 'object:invalid_genesis'
    const account = (i: number, amount: bigint, owner = alice.principalId) => ({ owner, resourceId: N.resource(i), amount })
    const cap = (spec: object, more: object = {}) => thing({ capability: { ...unlimited, spec, ...more } as never })
    const act = { kind: 'ActCap', grantor: alice.principalId, scope: 'x', targetObjectId: null, boundDigest: null }, coin = { resourceId: N.resource(0), amount: 1n }
    const many = Array.from({ length: 17 }, (_, i) => asset('r' + i))
    const cases: [string, string, GenesisForm][] = [
      ['a program that is none', 'predicate:invalid_program', { programs: [encode('x')] }],
      ['a resource twice', 'resource:already_defined', { resources: [usd, usd] }],
      ['a capped resource without a cap', 'resource:invalid_descriptor', { resources: [{ ...usd, supplyPolicy: 'capped' }] }],
      ['a supply for a predicate to decide, and no predicate', 'resource:invalid_descriptor', { resources: [{ ...usd, supplyPolicy: 'predicate-controlled' }] }],
      ['a policy the ledger lacks', 'predicate:unknown_program', { resources: [{ ...usd, supplyPolicy: 'predicate-controlled', policyPredicateRef: policy }] }],
      ['an account twice', 'account:malformed', { ...base, accounts: [account(0, 1n), account(0, 1n)] }],
      ['an account of nothing', 'conservation:zero_dust', { ...base, accounts: [account(0, 0n)] }],
      ['an account of units', 'conservation:wrong_kind', { ...base, accounts: [account(3, 1n)] }],
      ['an account of what nobody defined', 'conservation:unknown_resource', { ...base, accounts: [{ owner: N.creator, resourceId: fixed(9), amount: 1n }] }],
      ['an account over the cap', 'conservation:cap_exceeded', { ...base, accounts: [account(1, 51n)] }],
      ['an account and an object over the cap', 'conservation:cap_exceeded', { ...base, accounts: [account(1, 30n)], objects: [thing({ resources: [{ resourceId: N.resource(1), amount: 21n }] })] }],
      ['accounts that sum to 2^128', 'conservation:supply_too_large', { ...base, accounts: [account(0, 2n ** 128n - 1n), account(0, 1n, bob.principalId)] }],
      ['accounts that sum over 2^256', 'conservation:supply_too_large', { ...base, accounts: [account(0, 2n ** 256n - 1n), account(0, 1n, bob.principalId)] }],
      ['a capability that carries value', invalid, { ...base, objects: [{ ...cap(act), resources: [coin] }] }],
      ['an object of 17 resources', invalid, { resources: many, objects: [thing({ resources: many.map((_, i) => ({ resourceId: N.resource(i), amount: 1n })) })] }],
      ['a capability with a parent', invalid, { ...base, objects: [cap(act, { lineage: [N.object(0)] })] }],
      ['a malformed capability', 'capability:malformed', { ...base, objects: [cap(act, { limits: { ...unlimited.limits, total: 0n } })] }],
      ['a mint of a fixed supply', 'capability:not_issuable', { ...base, objects: [cap({ kind: 'MintCap', resourceIds: [N.resource(2)] })] }],
      ['an object under a program the ledger lacks', 'predicate:unknown_program', { objects: [thing({ ownership: guarded })] }],
      ['one resource twice in an object', 'conservation:duplicate_resource', { ...base, objects: [thing({ resources: [coin, coin] })] }],
      ['a unit in two objects', 'conservation:unit_already_minted', { ...base, objects: [1, 2].map(() => thing({ resources: [{ resourceId: N.resource(3), units: [fixed(1)] }] })) }],
      ['data that is too large', 'codec:byte_limit', { objects: [thing({ datum: new Uint8Array(MAX_DATUM_BYTES - 2) })] }],
      // Each name takes 7 or 8 bytes as it is written and 34 once it is filled in
      ['data that is too large once its names are filled in', 'codec:byte_limit', { objects: [thing({ datum: Array.from({ length: 200 }, () => N.creator) })] }],
    ]
    const said = start(cases.map(([, , g]) => [HERE, encodeGenesis(g)]))
    expect(cases.map(([name], i) => [name, said[i]!.code])).toEqual(cases.map(([name, code]) => [name, code]))
    expect(code({ objects: [thing({ datum: new Uint8Array(MAX_DATUM_BYTES - 3) })] })).toBe('accepted')
  }, 60_000)

  it('is malformed if it says anything else, or in another way', () => {
    const text = (s: string) => toHex(encode(s)), form = (parts: Record<'objects' | 'accounts' | 'programs' | 'resources', string>) =>
      Uint8Array.from(Buffer.from('a4' + (['objects', 'accounts', 'programs', 'resources'] as const).map(k => text(k) + parts[k]).join(''), 'hex'))
    const none = { objects: '80', accounts: '80', programs: '80', resources: '80' }, tag = 'da4c454447'
    /** An object whose data is `hex`. */
    const data = (hex: string) => form({ ...none, objects: '81a4' + text('datum') + hex + toHex(encodeGenesis({ objects: [thing()] })).split(text('datum') + 'f6')[1]!.slice(0, -(2 * (9 * 3 + 1 + 3))) })
    const nested = (n: number, inner: string) => '81'.repeat(n) + inner
    const good = [data('f6'), data(tag + toHex(encode(['log']))), data(nested(31, 'f6')), data(nested(31, tag + toHex(encode(['log']))))]
    expect(good.map(code)).toEqual(good.map(() => 'accepted'))
    const bad: [string, Uint8Array][] = [
      ['nothing', new Uint8Array()], ['another value', encode([])], ['a byte more', Uint8Array.from([...form(none), 0])], ['a field less', encode({ objects: [], accounts: [], programs: [] })],
      ['a list whose length takes more bytes than it needs', form({ ...none, objects: '9800' })], ['a part that ends early', form({ ...none, resources: '81' })],
      ['another tag', data('c1' + '00')], ['the tag in more bytes', data('db000000004c454447' + toHex(encode(['log'])))], ['a name that is none', data(tag + toHex(encode(['key'])))],
      ['a name around another value', data(tag + '00')], ['a name with too much', data(tag + toHex(encode(['log', 0])))], ['a name with too little', data(tag + toHex(encode(['object'])))],
      ['an object that is not there', data(tag + toHex(encode(['object', 1])))], ['a resource that is not there', data(tag + toHex(encode(['resource', 0])))],
      ['a name in a name', data(tag + '81' + tag + toHex(encode(['domain'])))], ['a name for a key', data('a1' + tag + toHex(encode(['domain'])) + 'f6')],
      ['keys in another order', data('a2' + text('b') + 'f6' + text('a') + 'f6')], ['a number in more bytes than it needs', data('1801')], ['a negative number', data('20')], ['a fraction', data('f93c00')],
      ['data that is too deep', data(nested(32, 'f6'))], ['a name that is too deep', data(nested(32, tag + toHex(encode(['log']))))],
      ['an issuer that is a resource', encodeGenesis({ resources: [asset('a'), asset('b', { issuer: N.resource(0) })] })],
      ['a program in another spelling', form({ ...none, programs: '81' + '42' + '1801' })],
      ['data as bytes in place of a value, with an id of 31 bytes', encodeGenesis({ accounts: [{ owner: new Uint8Array(31), resourceId: fixed(1), amount: 1n }] })],
    ]
    const said = start(bad.map(([, g]) => [HERE, g]))
    expect(bad.map(([name], i) => [name, said[i]!.code])).toEqual(bad.map(([name]) => [name, 'genesis:malformed']))
  }, 60_000)

  it('is read alike whatever is changed in it', () => {
    const bytes = encodeGenesis(TREASURY), r = random(11)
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
})
