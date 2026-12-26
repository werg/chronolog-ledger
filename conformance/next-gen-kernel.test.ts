import { describe, expect, it } from 'vitest'
import {
  asRecord, contentRef, decodeLedgerCbor, encodeGenesis, encodeUtf8LenPrefixed,
  GenesisName, laneRowId, LedgerConfig, ledgerConfig, prefixedHash, sha256, thingId,
  toHex, txId, utf8, type GenesisForm, type RowTerms,
} from '@chronolog-ledger/core'
import {
  computeStaticStepBound, DEFAULT_MAX_TREE_DEPTH, forDays, laneAmounts, MAX_CHECKABLE_STEP_BYTES,
  reviewIntent, standingPurse,
} from '@chronolog-ledger/kit'
import { TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import {
  alice, answer, bob, carol, coin, encode, fixed, give, has, leanRows, LEDGER, named, obedient, oracle,
  Scenario, tell, times, type Plan,
} from './ledger-fixtures.js'
import { alike, inModule, Program } from './rust-oracle.js'

const days = (n: number): RowTerms['until'] => ({ kind: 'days', number: BigInt(n) })
const openTerms = (of: Uint8Array, more: Partial<RowTerms> = {}): RowTerms => ({
  by: null, of, least: 0n, per: 1n, only: null, from: 0n, until: days(30), bound: false, ...more,
})

function checkParity(scenarios: readonly Scenario[]) {
  const lean = leanRows(scenarios)
  for (const [i, s] of scenarios.entries()) {
    expect(named(s, lean[i]!.map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    const wasm = inModule('run', s.request()) as { code: string; stage: number; root: string }[]
    expect(named(s, wasm.map(({ code, stage, root }) => ({ code: code === 'accepted' ? code : `${code}@${stage}`, root }))))
      .toEqual(named(s, lean[i]!.map(({ code, root }) => ({ code, root }))))
    const did = alike(s.request())
    expect(did.messages).toBeGreaterThan(0)
  }
}

describe('next-generation kernel primitives (Rust native ↔ Rust Wasm ↔ Lean parity)', () => {
  it('enforces Ask.maxGives spend ceilings and surfaces them in canonical review', () => {
    const usd = coin(alice, 'usd'), gold = coin(alice, 'gold')
    const CHEST = fixed(77)
    const s = new Scenario('ask maxGives ceilings', {
      programs: [obedient.bytes],
      assets: [usd, gold],
      things: [{ thing: CHEST, program: obedient.id }],
      accounts: [has(CHEST, usd, 200n), has(CHEST, gold, 100n), has(alice, usd, 50n)],
    })

    const capped = (maxGives: readonly { of: Uint8Array; max: bigint }[] | null) =>
      tell(CHEST, {}, { maxGives })

    // 1. Under cap accepted
    s.run('under cap accepted', {
      takes: [give(capped([{ of: usd.resourceId, max: 50n }]), usd, 30n, bob)],
    })

    // 2. Exact cap across multiple takes accepted
    s.run('exact cap across two takes accepted', {
      takes: [
        give(capped([{ of: usd.resourceId, max: 50n }]), usd, 20n, bob),
        give(capped([{ of: usd.resourceId, max: 50n }]), usd, 30n, carol),
      ],
    })

    // 3. Over cap in single take refused (`ask:exceeded_cap@4`)
    s.run('over cap refused', {
      takes: [give(capped([{ of: usd.resourceId, max: 25n }]), usd, 26n, bob)],
    }, 'ask:exceeded_cap@4')

    // 4. Over cap summed across two takes refused (`ask:exceeded_cap@4`)
    s.run('summed takes over cap refused', {
      takes: [
        give(capped([{ of: usd.resourceId, max: 25n }]), usd, 15n, bob),
        give(capped([{ of: usd.resourceId, max: 25n }]), usd, 11n, carol),
      ],
    }, 'ask:exceeded_cap@4')

    // 5. Unlisted asset refused (`ask:exceeded_cap@4`)
    s.run('unlisted asset refused', {
      takes: [give(capped([{ of: usd.resourceId, max: 100n }]), gold, 1n, bob)],
    }, 'ask:exceeded_cap@4')

    // 6. Empty cap list permits zero takes, refuses any positive take
    s.run('empty maxGives allows zero gives', {
      asks: [tell(CHEST, {}, { maxGives: [] })],
    })
    s.run('empty maxGives refuses positive give', {
      takes: [give(capped([]), usd, 1n, bob)],
    }, 'ask:exceeded_cap@4')

    // 7. Stage 1 shape checks on malformed maxGives
    const sortedPair = [usd.resourceId, gold.resourceId].sort((a, b) => Buffer.compare(a, b))
    s.run('unsorted maxGives refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = [
          { of: sortedPair[1]!, max: 10n },
          { of: sortedPair[0]!, max: 10n },
        ]
      },
    })
    s.run('duplicate asset in maxGives refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = [
          { of: usd.resourceId, max: 10n },
          { of: usd.resourceId, max: 20n },
        ]
      },
    })
    s.run('maxGives > 16 entries refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = times(17, i => ({ of: sha256(utf8('cap ' + i)), max: 1n }))
          .sort((x, y) => Buffer.compare(x.of, y.of))
      },
    })
    s.run('maxGives cap >= 2^128 refused', {
      asks: [tell(CHEST)],
    }, 'ask:malformed@1', {
      edit: b => {
        b.asks[0]!.maxGives = [{ of: usd.resourceId, max: 1n << 128n }]
      },
    })

    checkParity([s])

    // Canonical review in Wasm & kit both report maxGives
    const pAlice = testSigner('r-alice'), pBob = testSigner('r-bob')
    const l = new TestLedger([pAlice, pBob], { programs: [obedient.bytes], assets: [usd], accounts: [has(pAlice, usd, 100n)] })
    const cap = [{ of: usd.resourceId, max: 42n }]
    const body = l.sign({ asks: [tell(null, {}, { maxGives: cap })], signers: [pAlice.principalId] }).transaction.intent.body
    const [wasmReview] = l.state.ask(l.rules, [{ kind: 'review', intent: body, principals: [pAlice.principalId] }])
    const kitRev = reviewIntent(body, pAlice.principalId, { row: () => null, isAccount: () => false })
    expect(wasmReview.asks[0]!.maxGives).toEqual(cap)
    expect(kitRev.asks[0]!.maxGives).toEqual(cap)
  }, 120_000)

  it('splits multi-lane laid rows with exact conservation across Rust native, Wasm, and Lean', () => {
    const usd = coin(alice, 'usd')
    const s = new Scenario('multi-lane rows', {
      programs: [obedient.bytes],
      assets: [usd],
      accounts: [has(alice, usd, 100n)],
    })

    // 1. Invalid lane counts refused at Stage 1
    s.run('lanes = 1 refused', {
      takes: [give(alice, usd, 10n, alice, { laid: { terms: openTerms(usd.resourceId), form: null, lanes: 1 } })],
    }, 'row:malformed@1')
    s.run('lanes = 17 refused', {
      takes: [give(alice, usd, 10n, alice, { laid: { terms: openTerms(usd.resourceId), form: null, lanes: 17 } })],
    }, 'row:malformed@1')
    s.run('contract Gives with lanes refused', {
      asks: [tell(null, {}, {
        input: answer({
          takes: [{
            row: 0,
            amount: 10n,
            to: { kind: 'one', principalId: bob.principalId },
            laid: { terms: openTerms(usd.resourceId), form: null, lanes: 2, standing: null },
          }],
        }),
        rows: [{ owner: alice.principalId, resourceId: usd.resourceId }],
        lays: 1,
      })],
    }, 'ask:no_answer@4')

    // 2. Lay 10 across 4 lanes -> [3, 3, 2, 2]
    const plan4: Plan = {
      takes: [give(alice, usd, 10n, alice, { laid: { terms: openTerms(usd.resourceId), form: null, lanes: 4 } })],
    }
    const tx4 = txId(s.signed(plan4).body)
    s.run('lay 10 across 4 lanes', plan4)
    const expected4 = laneAmounts(10n, 1n, 4)
    expect(expected4.map(x => x.amount)).toEqual([3n, 3n, 2n, 2n])
    let sum4 = 0n
    for (const { lane, amount } of expected4) {
      const id = laneRowId(tx4, 0, lane)
      const row = s.lying(id)
      expect(row).not.toBeNull()
      expect(row!.amount).toBe(amount)
      expect(row!.laid.lanes).toBeNull()
      sum4 += row!.amount
    }
    expect(sum4).toBe(10n)

    // 3. Take independently from lane 0 and lane 3
    s.run('bob takes from lane 0, carol takes from lane 3', {
      takes: [
        { from: { rowId: laneRowId(tx4, 0, 0), resourceId: usd.resourceId }, amount: 3n, by: bob.principalId, to: bob.principalId },
        { from: { rowId: laneRowId(tx4, 0, 3), resourceId: usd.resourceId }, amount: 1n, by: carol.principalId, to: carol.principalId },
      ],
    })
    expect(s.lying(laneRowId(tx4, 0, 0))).toBeNull()
    expect(s.lying(laneRowId(tx4, 0, 3))!.amount).toBe(1n)

    // 4. Lay 3 across 5 lanes -> only lanes 0, 1, 2 created (1 each); lanes 3, 4 skipped
    const plan5: Plan = {
      takes: [give(alice, usd, 3n, alice, { laid: { terms: openTerms(usd.resourceId), form: null, lanes: 5 } })],
    }
    const tx5 = txId(s.signed(plan5).body)
    s.run('lay 3 across 5 lanes skips zero lanes', plan5)
    for (let lane = 0; lane < 3; lane++) {
      expect(s.lying(laneRowId(tx5, 0, lane))!.amount).toBe(1n)
    }
    expect(s.lying(laneRowId(tx5, 0, 3))).toBeNull()
    expect(s.lying(laneRowId(tx5, 0, 4))).toBeNull()

    // 5. Lanes have whole pieces, so they cost what the row would have cost: 11 in pieces of 3 are 4 pieces
    const lots: Plan = {
      takes: [give(alice, usd, 11n, alice, { laid: { terms: openTerms(usd.resourceId, { per: 3n, least: 5n }), form: null, lanes: 3 } })],
    }
    const txLots = txId(s.signed(lots).body)
    s.run('lay 11 in pieces of 3 across 3 lanes', lots)
    expect([0, 1, 2].map(lane => s.lying(laneRowId(txLots, 0, lane))!.amount)).toEqual([6n, 3n, 2n])
    expect(laneAmounts(11n, 3n, 3).map(x => x.amount)).toEqual([6n, 3n, 2n])

    // 6. A price for the whole row makes it one piece: one lane has it, at that price, and no lane asks for it again
    const whole: Plan = {
      takes: [give(alice, usd, 12n, alice, { laid: { terms: openTerms(usd.resourceId, { per: null, least: 50n }), form: null, lanes: 4 } })],
    }
    const txWhole = txId(s.signed(whole).body)
    s.run('a whole-row price is not asked once for each lane', whole)
    expect([0, 1, 2, 3].map(lane => s.lying(laneRowId(txWhole, 0, lane))?.amount ?? null)).toEqual([12n, null, null, null])
    expect(s.lying(laneRowId(txWhole, 0, 0))!.laid.terms).toMatchObject({ per: 12n, least: 50n })

    // 7. Each lane would have the whole limit
    s.run('lanes with a standing order refused', {
      takes: [give(alice, usd, 10n, alice, {
        laid: { terms: openTerms(usd.resourceId), form: null, lanes: 2, standing: { periodMs: 60_000n, perPeriod: 1n, nextMs: 0n } },
      })],
    }, 'row:malformed@1')

    checkParity([s])
  }, 120_000)

  it('enforces standing-order periodic agent purses and unconditional owner reclaim across Rust and Lean', () => {
    const usd = coin(alice, 'usd')
    const s = new Scenario('standing order rows', {
      assets: [usd],
      accounts: [has(alice, usd, 200n)],
    })
    s.now = 50_000n

    // 1. Malformed standing specs refused at Stage 1
    s.run('periodMs < 60_000 refused', {
      takes: [give(alice, usd, 50n, alice, {
        laid: { terms: openTerms(usd.resourceId, { by: { kind: 'one', principalId: bob.principalId } }), form: null, standing: { periodMs: 59_999n, perPeriod: 10n, nextMs: 100_000n } },
      })],
    }, 'row:malformed@1')
    s.run('perPeriod = 0 refused', {
      takes: [give(alice, usd, 50n, alice, {
        laid: { terms: openTerms(usd.resourceId, { by: { kind: 'one', principalId: bob.principalId } }), form: null, standing: { periodMs: 60_000n, perPeriod: 0n, nextMs: 100_000n } },
      })],
    }, 'row:malformed@1')
    s.run('perPeriod >= 2^128 refused', {
      takes: [give(alice, usd, 50n, alice, {
        laid: { terms: openTerms(usd.resourceId, { by: { kind: 'one', principalId: bob.principalId } }), form: null, standing: { periodMs: 60_000n, perPeriod: 1n << 128n, nextMs: 100_000n } },
      })],
    }, 'row:malformed@1')

    // 2. Alice sets up a standing-order purse for agent Bob: 100 total, max 25 per 60s, starting at t = 100_000ms
    const [purseId] = s.run('alice lays standing purse for agent bob', standingPurse({
      from: alice.principalId,
      to: bob.principalId,
      sum: { resourceId: usd.resourceId, amount: 100n },
      periodMs: 60_000n,
      perPeriod: 25n,
      nextMs: 100_000n,
      until: forDays(30),
    })).rows as [Uint8Array]

    const draw = (amount: bigint, by = bob, to = by): Plan => ({
      takes: [{ from: { rowId: purseId, resourceId: usd.resourceId }, amount, by: by.principalId, to: to.principalId }],
    })

    // 3. Draw before nextMs refused
    s.run('draw before nextMs refused', draw(10n), 'row:not_allowed@5', { time: 99_999n })

    // 4. Draw exceeding perPeriod refused
    s.run('draw above perPeriod refused', draw(26n), 'row:not_allowed@5', { time: 100_000n })

    // 5. Split draw across two takes in one tx summing above perPeriod refused
    s.run('two takes summing above perPeriod refused', {
      takes: [
        { from: { rowId: purseId, resourceId: usd.resourceId }, amount: 15n, by: bob.principalId, to: bob.principalId },
        { from: { rowId: purseId, resourceId: usd.resourceId }, amount: 11n, by: bob.principalId, to: bob.principalId },
      ],
    }, 'row:not_allowed@5', { time: 100_000n })

    // 6. Valid draw at nextMs accepted, advances nextMs to 160_000ms
    s.run('valid period-1 draw accepted', draw(20n), 'accepted', { time: 100_000n })
    const afterDraw1 = s.lying(purseId)!
    expect(afterDraw1.amount).toBe(80n)
    expect(afterDraw1.laid.standing).toEqual({ periodMs: 60_000n, perPeriod: 25n, nextMs: 160_000n })

    // 7. Second draw in same period refused
    s.run('second draw before advanced nextMs refused', draw(5n), 'row:not_allowed@5', { time: 159_999n })

    // 8. Next period draw accepted, advances nextMs to 220_000ms
    s.run('valid period-2 draw accepted', draw(25n), 'accepted', { time: 160_000n })
    const afterDraw2 = s.lying(purseId)!
    expect(afterDraw2.amount).toBe(55n)
    expect(afterDraw2.laid.standing!.nextMs).toBe(220_000n)

    // 9. Owner unconditionally cancels & reclaims entire remaining 55 BEFORE nextMs (220_000) and ABOVE perPeriod (25)!
    s.run('owner reclaims entire remaining balance unconditionally', draw(55n, alice, alice), 'accepted', { time: 160_005n })
    expect(s.lying(purseId)).toBeNull()

    // 10. Periods in which nobody drew are gone: after ten of them there is one draw, not ten
    const [idle] = s.run('a second purse, not drawn from for ten periods', standingPurse({
      from: alice.principalId,
      to: bob.principalId,
      sum: { resourceId: usd.resourceId, amount: 100n },
      periodMs: 60_000n,
      perPeriod: 25n,
      nextMs: 160_000n,
      until: forDays(30),
    }), 'accepted', { time: 160_010n }).rows as [Uint8Array]
    const drawIdle: Plan = { takes: [{ from: { rowId: idle, resourceId: usd.resourceId }, amount: 25n, by: bob.principalId, to: bob.principalId }] }
    s.run('one draw after ten idle periods', drawIdle, 'accepted', { time: 770_000n })
    expect(s.lying(idle)!.laid.standing!.nextMs).toBe(820_000n)
    s.run('no second draw at once', drawIdle, 'row:not_allowed@5', { time: 770_001n })
    s.run('nor just before the next period', drawIdle, 'row:not_allowed@5', { time: 819_999n })
    s.run('the next period opens on its own beat', drawIdle, 'accepted', { time: 820_000n })

    checkParity([s])
  }, 120_000)

  it('declares about.adopts and handles adopt migration messages cleanly in Wasm', () => {
    const p = new Program()
    const about = asRecord(decodeLedgerCbor(p.call(encode({ kind: 'about' }))))
    expect(about.kind).toEqual({ tag: 'text', value: 'about' })
    expect(about.adopts?.tag).toBe('array')
    expect(about.adopts!.tag === 'array' ? about.adopts!.items : null).toEqual([])

    const cfg = LedgerConfig.encode(ledgerConfig({ maxFuel: 4_000_000n, programs: 'open', checkable: null }))
    const currentModule = fixed(9)
    const topicRoot = fixed(42)
    const place = { log: LEDGER.logId, domain: LEDGER.domainId, creator: alice.principalId, module: currentModule }
    const topic = { name: `account/${toHex(alice.principalId)}`, root: topicRoot, keys: [] }

    const adopt = (from: Uint8Array, config: Uint8Array = cfg) =>
      asRecord(decodeLedgerCbor(p.call(encode({ kind: 'adopt', place, config, from, was: cfg, topic }))))
    const refused = (resp: ReturnType<typeof adopt>) => {
      expect(resp.kind).toEqual({ tag: 'text', value: 'refused' })
      expect(resp.code).toEqual({ tag: 'text', value: 'PROGRAM_NOT_ADOPTED' })
    }

    // 1. A topic of this very module passes through with its root
    const okResp = adopt(currentModule)
    expect(okResp.kind).toEqual({ tag: 'text', value: 'done' })
    const topicsOut = okResp.topics?.tag === 'array' ? okResp.topics.items.map(asRecord) : []
    expect(topicsOut.length).toBe(1)
    expect(topicsOut[0]!.root).toEqual({ tag: 'bytes', value: topicRoot })

    // 2. An earlier module, whose rows this one does not read as they are, and an unknown one are refused
    const earlier = Uint8Array.from(Buffer.from('233319a73dd49cef9669cf2cf863cc38778fb116bc3c24eee8d0dd63278cf481', 'hex'))
    refused(adopt(earlier))
    refused(adopt(fixed(99)))

    // 3. A malformed target config is refused
    refused(adopt(currentModule, encode({})))
  })

  it('has the same start in Rust and Lean, whether a genesis names the creator and its things or says their ids', () => {
    const program = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0), PROGRAM = contentRef(program)
    const place = { logId: fixed(55), domainId: 'native-genesis', creator: bob.principalId }
    const genesisTx = prefixedHash('chronolog-ledger/genesis/v1', place.logId, encodeUtf8LenPrefixed(place.domainId))
    const resolvedThing0 = thingId(genesisTx, 0)

    const baseResource = {
      kind: 'fungible' as const,
      salt: sha256(utf8('hours')),
      displayDecimals: 0,
      mintedBy: 'issuer' as const,
      maxSupply: null,
      metadataDigest: sha256(utf8('hours')),
    }
    const named: GenesisForm = {
      programs: [program],
      things: [{ program: PROGRAM }],
      resources: [{ ...baseResource, issuer: GenesisName.thing(0) }],
      accounts: [{ owner: GenesisName.creator, resourceId: GenesisName.resource(0), amount: 500n }],
    }
    const concrete: GenesisForm = {
      programs: [program],
      things: [{ program: PROGRAM }],
      resources: [{ ...baseResource, issuer: resolvedThing0 }],
      accounts: [{ owner: place.creator, resourceId: GenesisName.resource(0), amount: 500n }],
    }
    const unknown: GenesisForm = {
      programs: [program],
      things: [{ program: PROGRAM }],
      resources: [{ ...baseResource, issuer: GenesisName.thing(7) }],
    }

    const said = oracle(['genesis'], [named, concrete, unknown].map(g =>
      encode([place.logId, place.domainId, place.creator, encodeGenesis(g)]))) as { code: string; root?: string }[]
    expect(said[0]!.code).toBe('accepted')
    expect(said[0]!.root).toBe(said[1]!.root)
    expect(said[2]!.code).toBe('genesis:malformed')
  })

  it('matches Spec 07 §7.2 neighbor-independent static step-size bounds with ledger limits', () => {
    const pAlice = testSigner('size-alice')
    const l = new TestLedger([pAlice])
    const [limits] = l.state.ask(l.rules, [{ kind: 'limits' }])
    expect(limits.bounds.stepBytes).toBe(MAX_CHECKABLE_STEP_BYTES)
    expect(limits.bounds.stepRowBytes).toBe(9_030n)
    expect(limits.bounds.stepTopicBytes).toBe(9_300n)

    const small = computeStaticStepBound({ readsCount: 2n, writesCount: 2n, asksCount: 1n, payloadBytes: 2_048n, maxTreeDepth: DEFAULT_MAX_TREE_DEPTH })
    expect(small.checkable).toBe(true)
    expect(small.worstCaseBytes).toBeLessThanOrEqual(limits.bounds.stepBytes!)

    const huge = computeStaticStepBound({ readsCount: 100n, writesCount: 50n, asksCount: 16n, payloadBytes: 65_536n, maxTreeDepth: DEFAULT_MAX_TREE_DEPTH })
    expect(huge.checkable).toBe(false)
    expect(huge.worstCaseBytes).toBeGreaterThan(limits.bounds.stepBytes!)
  })
})
