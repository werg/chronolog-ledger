import { describe, expect, it } from 'vitest'
import {
  asRecord, assetId, decodeAnswers, decodeLedgerCbor, decodeWorkUsage, encodeGenesis,
  encodeQuestions, encodeWorkUsage, equalBytes, expectTag, GenesisName, ledgerConfig, LedgerConfig,
  Payload, sha256, topic, Transaction, utf8, type CborVal, type Definition, type FeeSchedule,
  type GenesisForm, type Question, type SignedStatement,
} from '@chronolog-ledger/core'
import { buildIntent, pay, signIntent, type IntentPlan } from '@chronolog-ledger/kit'
import {
  alice, answer, bob, carol, coin, encode, fixed, fixtureVerify, LEDGER, obedient, SIGNERS,
} from './ledger-fixtures.js'
import { Program } from './rust-oracle.js'

const PLACE = {
  log: LEDGER.logId,
  domain: LEDGER.domainId,
  creator: alice.principalId,
  module: fixed(7),
}

interface RunOutcome {
  readonly code: string
  readonly stage: string
  readonly fuel: bigint
  readonly lasts: boolean
  readonly asksSeen: readonly Uint8Array[]
}

/**
 * Direct typed driver over `ledger-module.wasm` (`Program`) keeping cached topic roots in memory.
 * Exercises `start`, `bound`, `run` (with `Config.fees`), and `query`.
 */
class WasmLedger {
  readonly program = new Program()
  readonly roots = new Map<string, Uint8Array>()
  configBytes: Uint8Array
  private stepNo = 0

  constructor(config: LedgerConfig, genesis: GenesisForm) {
    this.configBytes = LedgerConfig.encode(config)
    const genesisBytes = encodeGenesis(genesis)
    const ask = this.call({ kind: 'start', place: PLACE, config: this.configBytes, genesis: genesisBytes })
    const names = expectTag(ask.names, 'array').items.map(v => expectTag(v, 'text').value)
    const done = this.call({
      kind: 'start',
      place: PLACE,
      config: this.configBytes,
      genesis: genesisBytes,
      topics: names.map(name => ({ name, keys: [] })),
    })
    expect(expectTag(done.kind, 'text').value).toBe('done')
    this.updateRoots(names, done.topics)
  }

  private call(msg: Record<string, unknown>): Record<string, CborVal> {
    const out = this.program.call(encode(msg))
    return asRecord(decodeLedgerCbor(out))
  }

  private updateRoots(names: readonly string[], topicsVal: CborVal | undefined): void {
    for (const item of expectTag(topicsVal, 'array').items) {
      const r = asRecord(item)
      const at = Number(expectTag(r.at, 'uint').value)
      const name = names[at]!
      if (r.root?.tag === 'bytes') this.roots.set(name, r.root.value)
      else this.roots.delete(name)
    }
  }

  private topicArg(name: string): Record<string, unknown> {
    const root = this.roots.get(name)
    return root ? { name, root, keys: [] } : { name, keys: [] }
  }

  private respondNeeds(
    resp: Record<string, CborVal>,
    asksSeen: Uint8Array[],
    contractAnswer?: (questionBytes: Uint8Array) => Uint8Array,
  ): Record<string, CborVal> {
    let cur = resp
    while (expectTag(cur.kind, 'text').value === 'needs') {
      const more: Record<string, unknown> = { kind: 'more' }
      if (cur.signatures?.tag === 'array') {
        more.signatures = cur.signatures.items.map(item => {
          const s = asRecord(item)
          return fixtureVerify(
            expectTag(s.by, 'bytes').value,
            expectTag(s.message, 'bytes').value,
            expectTag(s.signature, 'bytes').value,
          )
        })
      }
      if (cur.asks?.tag === 'array') {
        more.asks = cur.asks.items.map(item => {
          const a = asRecord(item)
          const qBytes = expectTag(a.message, 'bytes').value
          asksSeen.push(qBytes)
          if (contractAnswer) return contractAnswer(qBytes)
          // Default: decode `asks[i].input` matching `me` (obedient contract behavior)
          const q = asRecord(decodeLedgerCbor(qBytes))
          const me = expectTag(q.me, 'bytes').value
          const asks = expectTag(q.asks, 'array').items.map(asRecord)
          const mine = asks.find(x => equalBytes(expectTag(x.thing, 'bytes').value, me))
          return mine ? expectTag(mine.input, 'bytes').value : answer({})
        })
      }
      cur = this.call(more)
    }
    return cur
  }

  run(
    plan: Omit<IntentPlan, 'once'>,
    opts: {
      readonly atMs?: bigint
      readonly author?: Uint8Array
      readonly statements?: readonly SignedStatement[]
      readonly contractAnswer?: (questionBytes: Uint8Array) => Uint8Array
    } = {},
  ): RunOutcome {
    const idNum = this.stepNo++
    const onceBytes = sha256(utf8(`fees-once-${idNum}`))
    onceBytes.set([0xff, 0xff, 0xff, 0xff], 0)
    const body = buildIntent(
      LEDGER,
      { ...plan, once: { at: plan.signers?.[0] ?? alice.principalId, id: onceBytes } },
      alice.principalId,
    )
    const intent = signIntent(body, SIGNERS, opts.author)
    const txBytes = Transaction.encode({ intent, statements: [...(opts.statements ?? [])] })
    const payload = Payload.encode({ transaction: txBytes, evidence: [] })

    const boundResp = this.call({
      kind: 'bound',
      place: PLACE,
      config: this.configBytes,
      facts: [{ payload, seal: new Uint8Array() }],
    })
    const boundFact = asRecord(expectTag(boundResp.facts, 'array').items[0]!)
    const topicNames = expectTag(boundFact.uses, 'array').items.map(
      u => expectTag(expectTag(u, 'array').items[0], 'text').value,
    )

    const atMs = opts.atMs ?? 1_000n
    const fact: Record<string, unknown> = {
      id: sha256(utf8(`fact-${idNum}`)),
      atMs,
      payload,
      seal: new Uint8Array(),
    }
    if (opts.author) fact.author = opts.author

    const asksSeen: Uint8Array[] = []
    let resp = this.call({
      kind: 'run',
      place: PLACE,
      config: this.configBytes,
      topics: topicNames.map(n => this.topicArg(n)),
      facts: [fact],
      sinceMs: atMs,
      each: false,
    })
    resp = this.respondNeeds(resp, asksSeen, opts.contractAnswer)
    expect(expectTag(resp.kind, 'text').value).toBe('ready')

    let judged = this.respondNeeds(this.call({ kind: 'next' }), asksSeen, opts.contractAnswer)
    while (expectTag(judged.kind, 'text').value === 'ready') {
      judged = this.respondNeeds(this.call({ kind: 'next' }), asksSeen, opts.contractAnswer)
    }
    expect(expectTag(judged.kind, 'text').value).toBe('judged')

    const done = this.respondNeeds(this.call({ kind: 'next' }), asksSeen, opts.contractAnswer)
    expect(expectTag(done.kind, 'text').value).toBe('done')
    this.updateRoots(topicNames, done.topics)

    return {
      code: expectTag(judged.code, 'text').value,
      stage: expectTag(judged.stage, 'text').value,
      fuel: expectTag(judged.fuel, 'uint').value,
      lasts: judged.lasts?.tag === 'bool' ? judged.lasts.value : false,
      asksSeen,
    }
  }

  ask<const Q extends readonly Question[]>(questions: Q, extraTopics: readonly string[] = []) {
    const names = [...new Set([...this.roots.keys(), ...extraTopics])]
    const resp = this.call({
      kind: 'query',
      place: PLACE,
      config: this.configBytes,
      topics: names.map(n => this.topicArg(n)),
      interface: 'ledger/read/1',
      ask: encodeQuestions(questions),
    })
    expect(expectTag(resp.kind, 'text').value).toBe('answer')
    return decodeAnswers(questions, expectTag(resp.bytes, 'bytes').value)
  }

  balance(who: Uint8Array, asset: Uint8Array): bigint {
    const [bal] = this.ask([{ kind: 'balance', owner: who, resourceId: asset }], [topic('account', who)])
    return bal
  }

  resource(asset: Uint8Array) {
    const [res] = this.ask([{ kind: 'resource', resourceId: asset }], [topic('asset', asset), topic('supply', asset)])
    return res
  }
}

function usdGenesis(
  accounts: readonly { readonly owner: Uint8Array; readonly amount: bigint }[],
  programs: readonly Uint8Array[] = [],
  things: GenesisForm['things'] = [],
): { readonly form: GenesisForm; readonly asset: Uint8Array } {
  const salt = sha256(utf8('usd-fee-asset'))
  const metadataDigest = sha256(utf8('usd-fee-meta'))
  const def: Definition = {
    kind: 'fungible',
    originLogId: LEDGER.logId,
    originDomainId: LEDGER.domainId,
    issuerPrincipalId: alice.principalId,
    salt,
    displayDecimals: 0,
    mintedBy: 'issuer',
    maxSupply: null,
    metadataDigest,
  }
  const asset = assetId(def)
  const form: GenesisForm = {
    programs,
    things,
    resources: [{
      kind: 'fungible',
      issuer: alice.principalId,
      salt,
      displayDecimals: 0,
      mintedBy: 'issuer',
      maxSupply: null,
      metadataDigest,
    }],
    accounts: accounts.map(a => ({ owner: a.owner, resourceId: GenesisName.resource(0), amount: a.amount })),
  }
  return { form, asset }
}

describe('In-Kernel Fee Schedule (Config.fees)', () => {
  it('has one form, with fees and without', () => {
    const schedule: FeeSchedule = {
      asset: coin(alice, 'usd').resourceId,
      periodMs: 60_000n,
      collector: carol.principalId,
      baseFuelPrice: 3n,
      freeWorkPerPeriod: 12_000n,
    }
    for (const fees of [null, schedule]) {
      const config = ledgerConfig({ maxFuel: 4_000_000n, programs: 'open', checkable: null, fees })
      expect(LedgerConfig.decode(LedgerConfig.encode(config))).toEqual(config)
    }

    // WorkUsage 16-byte LE roundtrip
    const wu = encodeWorkUsage(17n, 42_000n)
    expect(wu.length).toBe(16)
    expect(decodeWorkUsage(wu)).toEqual({ bucket: 17n, used: 42_000n })
  })

  it('grants free work within freeWorkPerPeriod, bills excess to collector, and resets on period rollover', () => {
    const { form, asset } = usdGenesis([{ owner: alice.principalId, amount: 1_000_000n }])
    const freeWork = 12_000n
    const price = 5n
    const cfg = ledgerConfig({
      maxFuel: 4_000_000n,
      programs: 'genesis',
      checkable: null,
      fees: {
        asset,
        periodMs: 60_000n,
        collector: carol.principalId,
        baseFuelPrice: price,
        freeWorkPerPeriod: freeWork,
      },
    })
    const ledger = new WasmLedger(cfg, form)

    // 1. First transfer within freeWorkPerPeriod -> 0 fee charged
    const r1 = ledger.run(pay({ from: alice.principalId, to: bob.principalId, resourceId: asset, amount: 100n }), { atMs: 1_000n })
    expect(r1.code).toBe('accepted')
    expect(r1.fuel).toBeLessThanOrEqual(freeWork)
    expect(ledger.balance(alice.principalId, asset)).toBe(1_000_000n - 100n)
    expect(ledger.balance(bob.principalId, asset)).toBe(100n)
    expect(ledger.balance(carol.principalId, asset)).toBe(0n)

    // 2. Second transfer in SAME period crosses freeWorkPerPeriod -> only excess is billed!
    const r2 = ledger.run(pay({ from: alice.principalId, to: bob.principalId, resourceId: asset, amount: 50n }), { atMs: 2_000n })
    expect(r2.code).toBe('accepted')
    const workAfter2 = r1.fuel + r2.fuel
    expect(workAfter2).toBeGreaterThan(freeWork)
    const chargeable2 = (workAfter2 > freeWork ? workAfter2 - freeWork : 0n) - (r1.fuel > freeWork ? r1.fuel - freeWork : 0n)
    const fee2 = chargeable2 * price
    expect(fee2).toBeGreaterThan(0n)
    expect(ledger.balance(carol.principalId, asset)).toBe(fee2)
    expect(ledger.balance(alice.principalId, asset)).toBe(1_000_000n - 150n - fee2)
    expect(ledger.balance(bob.principalId, asset)).toBe(150n)

    // 3. Third transfer in SAME period (already above freeWork) -> entire fuel billed!
    const r3 = ledger.run(pay({ from: alice.principalId, to: bob.principalId, resourceId: asset, amount: 25n }), { atMs: 59_999n })
    expect(r3.code).toBe('accepted')
    const fee3 = r3.fuel * price
    expect(ledger.balance(carol.principalId, asset)).toBe(fee2 + fee3)
    expect(ledger.balance(alice.principalId, asset)).toBe(1_000_000n - 175n - fee2 - fee3)

    // Exact total supply conservation with collector
    const totalBalances =
      ledger.balance(alice.principalId, asset) +
      ledger.balance(bob.principalId, asset) +
      ledger.balance(carol.principalId, asset)
    expect(totalBalances).toBe(1_000_000n)

    // 4. Period rollover (atMs = 60_000n -> bucket 1) resets free allowance -> 0 fee charged!
    const carolBefore = ledger.balance(carol.principalId, asset)
    const aliceBefore = ledger.balance(alice.principalId, asset)
    const r4 = ledger.run(pay({ from: alice.principalId, to: bob.principalId, resourceId: asset, amount: 10n }), { atMs: 60_000n })
    expect(r4.code).toBe('accepted')
    expect(r4.fuel).toBeLessThanOrEqual(freeWork)
    expect(ledger.balance(carol.principalId, asset)).toBe(carolBefore)
    expect(ledger.balance(alice.principalId, asset)).toBe(aliceBefore - 10n)
  })

  it('burns excess work fees from total supply when collector is null', () => {
    const { form, asset } = usdGenesis([{ owner: alice.principalId, amount: 500_000n }])
    const price = 4n
    const cfg = ledgerConfig({
      maxFuel: 4_000_000n,
      programs: 'genesis',
      checkable: null,
      fees: {
        asset,
        periodMs: 60_000n,
        collector: null,
        baseFuelPrice: price,
        freeWorkPerPeriod: 0n,
      },
    })
    const ledger = new WasmLedger(cfg, form)

    const r = ledger.run(pay({ from: alice.principalId, to: bob.principalId, resourceId: asset, amount: 1_000n }), { atMs: 5_000n })
    expect(r.code).toBe('accepted')
    const burned = r.fuel * price
    expect(burned).toBeGreaterThan(0n)

    expect(ledger.balance(alice.principalId, asset)).toBe(500_000n - 1_000n - burned)
    expect(ledger.balance(bob.principalId, asset)).toBe(1_000n)

    const res = ledger.resource(asset)
    expect(res).not.toBeNull()
    expect(res!.supply.totalBurned).toBe(burned)
    expect(res!.supply.circulating).toBe(500_000n - burned)
    expect(res!.supply.circulating + res!.supply.totalBurned).toBe(res!.supply.totalMinted)
  })

  it('refuses atomically with fee:insufficient_balance and leaves zero state mutation', () => {
    const { form, asset } = usdGenesis([{ owner: alice.principalId, amount: 1_000n }])
    const cfg = ledgerConfig({
      maxFuel: 4_000_000n,
      programs: 'genesis',
      checkable: null,
      fees: {
        asset,
        periodMs: 60_000n,
        collector: carol.principalId,
        baseFuelPrice: 10n,
        freeWorkPerPeriod: 0n,
      },
    })
    const ledger = new WasmLedger(cfg, form)
    const rootBefore = new Map(ledger.roots)

    // Transfer 100 succeeds deal, but fee (~80,000+) exceeds remaining 900 -> fee:insufficient_balance!
    const refused = ledger.run(pay({ from: alice.principalId, to: bob.principalId, resourceId: asset, amount: 100n }), { atMs: 1_000n })
    expect(refused.code).toBe('fee:insufficient_balance')
    expect(refused.stage).toBe('deal')
    expect(refused.lasts).toBe(false)

    // Zero state mutation
    expect(ledger.balance(alice.principalId, asset)).toBe(1_000n)
    expect(ledger.balance(bob.principalId, asset)).toBe(0n)
    expect(ledger.balance(carol.principalId, asset)).toBe(0n)
    expect(ledger.roots).toEqual(rootBefore)
  })
})
