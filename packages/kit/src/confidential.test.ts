import { describe, expect, it } from 'vitest'
import { equalBytes, sha256, utf8 } from '@chronolog-ledger/core'
import {
  AuctionRound,
  BidSlot,
  ConfidentialTransferEnvelope,
  HiddenRowCommitment,
  AUCTION_PRICE_SCALE,
  auctionBidKey,
  auctionRoundKey,
  ceilBidCost,
  clearAuctionRound,
  commitAuctionBid,
  commitHiddenAmount,
  computeBidCommitment,
  confidentialPublicInputsHash,
  newSolverAuction,
  openAuctionRound,
  reclaimUnrevealedBid,
  revealAuctionBid,
  selectBestSolver,
  selectBestSolverOffer,
  solverIntentHash,
  verifyConservationBalanceEnvelope,
  verifyHiddenAmountOpening,
  type SolverIntent,
  type SolverOffer,
} from './confidential.js'
import { program, TestLedger, testSigner } from './testing.js'

const [seller, alice, bob, carol, dave] = ['seller', 'alice', 'bob', 'carol', 'dave'].map(testSigner) as [
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
]

describe('post-quantum confidential rows & conservation envelopes (Spec 26 §2)', () => {
  const asset = sha256(utf8('pq-usd'))
  const otherAsset = sha256(utf8('pq-eth'))
  const blind = (label: string) => sha256(utf8('blind/' + label))

  it('commits to a 64-byte hidden row record with binding and hiding properties', () => {
    const r1 = blind('r1')
    const r2 = blind('r2')
    const row1 = commitHiddenAmount(asset, 500n, r1)
    const row2 = commitHiddenAmount(asset, 500n, r2)

    // Fixed 64-byte layout: commitment (32B) || asset (32B)
    expect(row1.recordBytes.length).toBe(64)
    expect(equalBytes(row1.recordBytes.subarray(0, 32), row1.commitment)).toBe(true)
    expect(equalBytes(row1.recordBytes.subarray(32, 64), asset)).toBe(true)

    // Hiding: distinct blinding factors produce distinct commitments for the same amount
    expect(equalBytes(row1.commitment, row2.commitment)).toBe(false)

    // Binding: only the exact (asset, amount, blinding) opens the commitment
    expect(verifyHiddenAmountOpening(row1, 500n, r1)).toBe(true)
    expect(verifyHiddenAmountOpening(row1, 501n, r1)).toBe(false)
    expect(verifyHiddenAmountOpening(row1, 500n, r2)).toBe(false)
    expect(verifyHiddenAmountOpening({ ...row1, asset: otherAsset }, 500n, r1)).toBe(false)

    // Canonical CBOR roundtrip
    const decoded = HiddenRowCommitment.decode(HiddenRowCommitment.encode(row1))
    expect(verifyHiddenAmountOpening(decoded, 500n, r1)).toBe(true)
  })

  it('validates confidential transfer conservation envelopes and rejects forged or unbalanced transfers', () => {
    const in1 = commitHiddenAmount(asset, 700n, blind('in1'))
    const in2 = commitHiddenAmount(asset, 300n, blind('in2'))
    const out1 = commitHiddenAmount(asset, 650n, blind('out1'))
    const out2 = commitHiddenAmount(asset, 350n, blind('out2'))
    const nullifiers = [sha256(utf8('nf/1')), sha256(utf8('nf/2'))]

    const basePublic = {
      asset,
      inputs: [in1, in2],
      outputs: [out1, out2],
      publicDelta: 0n,
      deltaDirection: 'none' as const,
      nullifiers,
    }
    const envelope: ConfidentialTransferEnvelope = {
      ...basePublic,
      proof: {
        proofSystem: 'hash-stark-blake3-v1',
        publicInputsHash: confidentialPublicInputsHash(basePublic),
        proofBytes: sha256(utf8('stark-proof-bytes')),
      },
    }

    // Canonical CBOR roundtrip & valid conservation check (700 + 300 == 650 + 350)
    const decoded = ConfidentialTransferEnvelope.decode(ConfidentialTransferEnvelope.encode(envelope))
    expect(verifyConservationBalanceEnvelope(decoded, {
      inputs: [{ amount: 700n, blinding: blind('in1') }, { amount: 300n, blinding: blind('in2') }],
      outputs: [{ amount: 650n, blinding: blind('out1') }, { amount: 350n, blinding: blind('out2') }],
    })).toEqual({ ok: true })

    // Unbalanced output (mints 1 unit out of thin air) is rejected
    const forgedOut = commitHiddenAmount(asset, 351n, blind('out2-forged'))
    const forgedPublic = { ...basePublic, outputs: [out1, forgedOut] }
    const forgedEnvelope: ConfidentialTransferEnvelope = {
      ...forgedPublic,
      proof: { ...envelope.proof, publicInputsHash: confidentialPublicInputsHash(forgedPublic) },
    }
    expect(verifyConservationBalanceEnvelope(forgedEnvelope, {
      inputs: [{ amount: 700n, blinding: blind('in1') }, { amount: 300n, blinding: blind('in2') }],
      outputs: [{ amount: 650n, blinding: blind('out1') }, { amount: 351n, blinding: blind('out2-forged') }],
    }).ok).toBe(false)

    // Duplicate nullifiers are rejected
    const dupPublic = { ...basePublic, nullifiers: [nullifiers[0]!, nullifiers[0]!] }
    expect(verifyConservationBalanceEnvelope({
      ...dupPublic,
      proof: { ...envelope.proof, publicInputsHash: confidentialPublicInputsHash(dupPublic) },
    }).ok).toBe(false)

    // Unshield envelope (1000 hidden -> 600 hidden + 400 public) succeeds
    const outRem = commitHiddenAmount(asset, 600n, blind('out-rem'))
    const unshieldPublic = {
      asset,
      inputs: [in1, in2],
      outputs: [outRem],
      publicDelta: 400n,
      deltaDirection: 'unshield' as const,
      nullifiers,
    }
    expect(verifyConservationBalanceEnvelope({
      ...unshieldPublic,
      proof: {
        proofSystem: 'hash-stark-sha256-v1',
        publicInputsHash: confidentialPublicInputsHash(unshieldPublic),
        proofBytes: sha256(utf8('unshield-proof')),
      },
    }, {
      inputs: [{ amount: 700n, blinding: blind('in1') }, { amount: 300n, blinding: blind('in2') }],
      outputs: [{ amount: 600n, blinding: blind('out-rem') }],
    })).toEqual({ ok: true })
  })
})

describe('declarative intent solver competition (Spec 26 §4)', () => {
  it('deterministically selects the best price-improving solver regardless of offer order', () => {
    const intent: SolverIntent = {
      user: alice.principalId,
      nonce: sha256(utf8('intent-nonce-1')),
      maxIn: 1_000n,
      minOut: 500n,
      inputAsset: sha256(utf8('usdc')),
      deadlineMs: 100_000n,
      outputAsset: sha256(utf8('tok')),
    }
    const hash = solverIntentHash(intent)
    const offerA: SolverOffer = { solverId: sha256(utf8('solver-a')), intentHash: hash, inAmount: 1_000n, outAmount: 620n, routeHint: utf8('pool-1') }
    const offerB: SolverOffer = { solverId: sha256(utf8('solver-b')), intentHash: hash, inAmount: 1_000n, outAmount: 650n, routeHint: utf8('pool-2') }
    const offerC: SolverOffer = { solverId: sha256(utf8('solver-c')), intentHash: hash, inAmount: 950n, outAmount: 650n, routeHint: utf8('split-1+2') }
    const invalidOffer: SolverOffer = { solverId: sha256(utf8('solver-d')), intentHash: hash, inAmount: 1_100n, outAmount: 900n, routeHint: utf8('exceeds-maxIn') }

    // offerC wins: highest outAmount (650) with lower inAmount (950 < 1000); invalidOffer violates maxIn
    const order1 = selectBestSolverOffer(intent, [offerA, offerB, offerC, invalidOffer])
    const order2 = selectBestSolverOffer(intent, [invalidOffer, offerC, offerA, offerB])
    expect(order1).toEqual(offerC)
    expect(order2).toEqual(offerC)

    // Low-level tie-breaking by smallest solverId is also permutation-invariant
    const s1 = new Uint8Array(32).fill(1)
    const s2 = new Uint8Array(32).fill(2)
    expect(selectBestSolver(500n, [[s2, 700n], [s1, 700n]])).toEqual({ solverId: s1, outAmount: 700n })
    expect(selectBestSolver(500n, [[s1, 700n], [s2, 700n]])).toEqual({ solverId: s1, outAmount: 700n })
    expect(selectBestSolver(800n, [[s1, 700n], [s2, 700n]])).toBeNull()
  })
})

describe('anti-MEV commit-reveal uniform batch auction contract (`solver_auction.wasm`, Spec 26 §3)', () => {
  const auctionProg = program('solver_auction')

  function setupLedger() {
    const signers = [seller, alice, bob, carol, dave]
    const seed = new TestLedger(signers)
    const tok = seed.asset(seller, 'tok')
    const usd = seed.asset(seller, 'usd')
    const ledger = new TestLedger(signers, {
      programs: [auctionProg.bytes],
      assets: [tok, usd],
      accounts: [
        { owner: seller.principalId, resourceId: tok.resourceId, amount: 1_000n },
        { owner: alice.principalId, resourceId: usd.resourceId, amount: 1_000n },
        { owner: bob.principalId, resourceId: usd.resourceId, amount: 1_000n },
        { owner: carol.principalId, resourceId: usd.resourceId, amount: 1_000n },
        { owner: dave.principalId, resourceId: usd.resourceId, amount: 1_000n },
      ],
    })
    const [thing] = ledger.apply(newSolverAuction(auctionProg.id, seller.principalId))
    return { ledger, tok, usd, at: { thing: thing!, program: auctionProg.id } }
  }

  function runBatchScenario(commitOrder: readonly (readonly [ReturnType<typeof testSigner>, bigint, bigint, bigint, Uint8Array])[]) {
    const { ledger, tok, usd, at } = setupLedger()
    const roundId = sha256(utf8('round-uniform-1'))
    ledger.now = 1_000n

    ledger.apply(openAuctionRound(at, {
      roundId,
      seller: seller.principalId,
      sellAsset: tok.resourceId,
      payAsset: usd.resourceId,
      supply: 100n,
      commitEndMs: 5_000n,
      revealEndMs: 10_000n,
    }))
    expect(ledger.balance(seller, tok)).toBe(900n)
    expect(ledger.balance(at.thing, tok)).toBe(100n)

    // Phase 1: Commit bids in the specified order
    for (const [bidder, maxPriceNum, quantity, deposit, salt] of commitOrder) {
      const commitHash = computeBidCommitment(roundId, bidder.principalId, maxPriceNum, quantity, salt)
      ledger.apply(commitAuctionBid(at, {
        roundId,
        bidder: bidder.principalId,
        payAsset: usd.resourceId,
        commitHash,
        deposit,
      }))
    }

    // Phase 2: Reveal bids in reverse of commit order
    ledger.now = 6_000n
    for (const [bidder, maxPriceNum, quantity, , salt] of [...commitOrder].reverse()) {
      ledger.apply(revealAuctionBid(at, {
        roundId,
        bidder: bidder.principalId,
        maxPriceNum,
        quantity,
        salt,
      }))
    }

    // Phase 3: Permissionless uniform clearing at revealEndMs
    ledger.now = 10_000n
    const roundBefore = AuctionRound.decode(ledger.state.said(at.thing, auctionRoundKey(roundId))!)
    ledger.apply(clearAuctionRound(at, roundId, roundBefore, dave.principalId))

    const roundAfter = AuctionRound.decode(ledger.state.said(at.thing, auctionRoundKey(roundId))!)
    return {
      clearingPrice: roundAfter.clearingPrice,
      cleared: roundAfter.cleared,
      sellerTok: ledger.balance(seller, tok),
      sellerUsd: ledger.balance(seller, usd),
      aliceTok: ledger.balance(alice, tok),
      aliceUsd: ledger.balance(alice, usd),
      bobTok: ledger.balance(bob, tok),
      bobUsd: ledger.balance(bob, usd),
      carolTok: ledger.balance(carol, tok),
      carolUsd: ledger.balance(carol, usd),
      contractTok: ledger.balance(at.thing, tok),
      contractUsd: ledger.balance(at.thing, usd),
    }
  }

  it('clears at one uniform price identically under reversed commit orders (MEV order-independence)', () => {
    const bids = [
      // Alice bids 4.0 USD/TOK for 40 TOK (over-deposits 200 USD)
      [alice, 4n * AUCTION_PRICE_SCALE, 40n, 200n, sha256(utf8('salt-alice'))] as const,
      // Bob bids 2.5 USD/TOK for 60 TOK (deposits 160 USD)
      [bob, 2_500_000n, 60n, 160n, sha256(utf8('salt-bob'))] as const,
      // Carol bids 1.5 USD/TOK for 50 TOK (deposits 90 USD) -> outbid, gets 0 TOK & full 90 USD refund
      [carol, 1_500_000n, 50n, 90n, sha256(utf8('salt-carol'))] as const,
    ]

    const forward = runBatchScenario(bids)
    const reversed = runBatchScenario([...bids].reverse())

    // Strict MEV order-independence: identical clearing price & every single final balance
    expect(reversed).toEqual(forward)

    // Uniform clearing price = 2.5 USD/TOK (2_500_000); Alice gets price improvement (pays 2.5, not 4.0!)
    expect(forward.cleared).toBe(true)
    expect(forward.clearingPrice).toBe(2_500_000n)
    // Alice: 40 TOK, pays ceil(40 * 2.5) = 100 USD -> 900 USD left
    expect(forward.aliceTok).toBe(40n)
    expect(forward.aliceUsd).toBe(900n)
    // Bob: 60 TOK, pays ceil(60 * 2.5) = 150 USD -> 850 USD left
    expect(forward.bobTok).toBe(60n)
    expect(forward.bobUsd).toBe(850n)
    // Carol: 0 TOK, full refund -> 1000 USD left
    expect(forward.carolTok).toBe(0n)
    expect(forward.carolUsd).toBe(1_000n)
    // Seller: sold all 100 TOK (900 left), earned 100 + 150 = 250 USD
    expect(forward.sellerTok).toBe(900n)
    expect(forward.sellerUsd).toBe(250n)
    // Exact zero-dust conservation: auction contract retains 0 TOK and 0 USD
    expect(forward.contractTok).toBe(0n)
    expect(forward.contractUsd).toBe(0n)
  })

  it('refuses invalid reveals, refunds unrevealed and unfilled bids in full, and supports individual unrevealed reclaim', () => {
    const { ledger, tok, usd, at } = setupLedger()
    const roundId = sha256(utf8('round-edge-cases'))
    ledger.now = 1_000n

    ledger.apply(openAuctionRound(at, {
      roundId,
      seller: seller.principalId,
      sellAsset: tok.resourceId,
      payAsset: usd.resourceId,
      supply: 100n,
      commitEndMs: 5_000n,
      revealEndMs: 10_000n,
    }))

    const saltAlice = sha256(utf8('salt-a'))
    const saltBob = sha256(utf8('salt-b'))
    const saltCarol = sha256(utf8('salt-c'))

    // Alice commits valid bid for 30 TOK @ 3.0 USD (cost 90, deposits 100)
    ledger.apply(commitAuctionBid(at, {
      roundId,
      bidder: alice.principalId,
      payAsset: usd.resourceId,
      commitHash: computeBidCommitment(roundId, alice.principalId, 3n * AUCTION_PRICE_SCALE, 30n, saltAlice),
      deposit: 100n,
    }))
    // Bob commits a bid whose deposit (50) is below required cost (ceil(50 * 2.0) = 100)
    ledger.apply(commitAuctionBid(at, {
      roundId,
      bidder: bob.principalId,
      payAsset: usd.resourceId,
      commitHash: computeBidCommitment(roundId, bob.principalId, 2n * AUCTION_PRICE_SCALE, 50n, saltBob),
      deposit: 50n,
    }))
    // Carol commits and never reveals (will use ReclaimUnrevealed after revealEndMs)
    ledger.apply(commitAuctionBid(at, {
      roundId,
      bidder: carol.principalId,
      payAsset: usd.resourceId,
      commitHash: computeBidCommitment(roundId, carol.principalId, 2n * AUCTION_PRICE_SCALE, 20n, saltCarol),
      deposit: 75n,
    }))

    // Cannot reveal during commit phase
    expect(ledger.outcome(revealAuctionBid(at, {
      roundId,
      bidder: alice.principalId,
      maxPriceNum: 3n * AUCTION_PRICE_SCALE,
      quantity: 30n,
      salt: saltAlice,
    }))).toBe('ask:no(4)')

    ledger.now = 6_000n
    // Wrong salt is refused (BAD_COMMITMENT = 9)
    expect(ledger.outcome(revealAuctionBid(at, {
      roundId,
      bidder: alice.principalId,
      maxPriceNum: 3n * AUCTION_PRICE_SCALE,
      quantity: 30n,
      salt: sha256(utf8('wrong-salt')),
    }))).toBe('ask:no(9)')

    // Bob's deposit is insufficient for revealed price * qty (INSUFFICIENT_DEPOSIT = 10)
    expect(ceilBidCost(50n, 2n * AUCTION_PRICE_SCALE)).toBe(100n)
    expect(ledger.outcome(revealAuctionBid(at, {
      roundId,
      bidder: bob.principalId,
      maxPriceNum: 2n * AUCTION_PRICE_SCALE,
      quantity: 50n,
      salt: saltBob,
    }))).toBe('ask:no(10)')

    // Alice reveals validly
    ledger.apply(revealAuctionBid(at, {
      roundId,
      bidder: alice.principalId,
      maxPriceNum: 3n * AUCTION_PRICE_SCALE,
      quantity: 30n,
      salt: saltAlice,
    }))
    const aliceSlot = BidSlot.decode(ledger.state.said(at.thing, auctionBidKey(roundId, alice.principalId))!)
    expect(aliceSlot.revealed).toBe(true)

    // After revealEndMs: Carol reclaims her unrevealed deposit individually BEFORE ClearRound
    ledger.now = 10_000n
    const roundBefore = AuctionRound.decode(ledger.state.said(at.thing, auctionRoundKey(roundId))!)
    ledger.apply(reclaimUnrevealedBid(at, roundId, roundBefore, carol.principalId))
    expect(ledger.balance(carol, usd)).toBe(1_000n)

    // Reclaiming twice is refused (ALREADY_SETTLED = 13)
    expect(ledger.outcome(reclaimUnrevealedBid(at, roundId, roundBefore, carol.principalId))).toBe('ask:no(13)')

    // Now ClearRound runs: Alice gets 30 TOK & 10 USD refund, Bob (unrevealed) gets 50 USD refund,
    // Carol is skipped (already settled, no double-refund!), seller gets 90 USD proceeds & 70 unsold TOK!
    ledger.apply(clearAuctionRound(at, roundId, roundBefore, seller.principalId))
    expect(ledger.balance(alice, tok)).toBe(30n)
    expect(ledger.balance(alice, usd)).toBe(910n)
    expect(ledger.balance(bob, tok)).toBe(0n)
    expect(ledger.balance(bob, usd)).toBe(1_000n)
    expect(ledger.balance(carol, usd)).toBe(1_000n)
    expect(ledger.balance(seller, tok)).toBe(970n)
    expect(ledger.balance(seller, usd)).toBe(90n)
    expect(ledger.balance(at.thing, tok)).toBe(0n)
    expect(ledger.balance(at.thing, usd)).toBe(0n)
  })
})
