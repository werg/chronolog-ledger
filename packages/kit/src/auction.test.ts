import { describe, expect, it } from 'vitest'
import { sha256, utf8 } from '@chronolog-ledger/core'
import {
  AUCTION_MAX_BIDDERS, AuctionRound, auctionRoundKey, clearAuctionRound, commitAuctionBid,
  newSolverAuction, openAuctionRound, revealAuctionBid, SolverAuctionWish,
} from './auction.js'
import { AUCTION_PRICE_SCALE } from './sums.js'
import { program, TestLedger, testSigner } from './testing.js'
import { asAPrice } from './payouts.fixture.js'

const [seller, alice, bob, carol, dave] = ['seller', 'alice', 'bob', 'carol', 'dave'].map(testSigner) as [
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
]

/** What a bid costs that is never opened. */
const FORFEIT = 30n

describe('sealed bids at one price (Spec 26 §3)', () => {
  const auctionProg = program('solver_auction')

  function setupLedger() {
    const signers = [seller, alice, bob, carol, dave]
    const seed = new TestLedger(signers)
    const tok = seed.asset(seller, 'tok')
    const usd = seed.asset(seller, 'usd')
    const ledger = new TestLedger(signers, {
      assets: [tok, usd],
      accounts: [
        { owner: seller.principalId, resourceId: tok.resourceId, amount: 1_000n },
        { owner: alice.principalId, resourceId: usd.resourceId, amount: 1_000n },
        { owner: bob.principalId, resourceId: usd.resourceId, amount: 1_000n },
        { owner: carol.principalId, resourceId: usd.resourceId, amount: 1_000n },
        { owner: dave.principalId, resourceId: usd.resourceId, amount: 1_000n },
      ],
    })
    const [made] = ledger.apply(newSolverAuction(auctionProg.id, seller.principalId))
    return { ledger, tok, usd, auction: { at: made!, program: auctionProg.id } }
  }

  function runBatchScenario(commitOrder: readonly (readonly [ReturnType<typeof testSigner>, bigint, bigint, bigint, Uint8Array])[]) {
    const { ledger, tok, usd, auction } = setupLedger()
    const roundId = sha256(utf8('round-uniform-1'))
    ledger.now = 1_000n

    ledger.apply(openAuctionRound(auction, {
      roundId,
      seller: seller.principalId,
      sellAsset: tok.resourceId,
      payAsset: usd.resourceId,
      supply: 100n,
      commitEndMs: 5_000n,
      revealEndMs: 10_000n,
      reservePrice: 1_000_000n,
      forfeit: FORFEIT,
    }))
    expect(ledger.balance(seller, tok)).toBe(900n)
    expect(ledger.balance(auction.at, tok)).toBe(100n)

    // Phase 1: Commit bids in the specified order
    for (const [bidder, maxPriceNum, quantity, deposit, salt] of commitOrder) {
      ledger.apply(commitAuctionBid(auction, {
        roundId,
        bidder: bidder.principalId,
        round: AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!),
        bid: { maxPriceNum, quantity, salt },
        deposit,
      }))
    }

    // Phase 2: Reveal bids in reverse of commit order
    ledger.now = 6_000n
    for (const [bidder, maxPriceNum, quantity, , salt] of [...commitOrder].reverse()) {
      ledger.apply(revealAuctionBid(auction, {
        roundId,
        bidder: bidder.principalId,
        maxPriceNum,
        quantity,
        salt,
      }))
    }

    // Phase 3: Permissionless uniform clearing at revealEndMs
    ledger.now = 10_000n
    const roundBefore = AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!)
    ledger.apply(clearAuctionRound(auction, roundId, roundBefore, dave.principalId))

    const roundAfter = AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!)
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
      contractTok: ledger.balance(auction.at, tok),
      contractUsd: ledger.balance(auction.at, usd),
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

  it('refuses invalid reveals, keeps the forfeit of whoever opens nothing, and clears once', () => {
    const { ledger, tok, usd, auction } = setupLedger()
    const roundId = sha256(utf8('round-edge-cases'))
    ledger.now = 1_000n

    ledger.apply(openAuctionRound(auction, {
      roundId,
      seller: seller.principalId,
      sellAsset: tok.resourceId,
      payAsset: usd.resourceId,
      supply: 100n,
      commitEndMs: 5_000n,
      revealEndMs: 10_000n,
      reservePrice: 1_000_000n,
      forfeit: FORFEIT,
    }))

    const saltAlice = sha256(utf8('salt-a'))
    const saltBob = sha256(utf8('salt-b'))
    const saltCarol = sha256(utf8('salt-c'))

    // Alice commits valid bid for 30 TOK @ 3.0 USD (cost 90, deposits 100)
    ledger.apply(commitAuctionBid(auction, {
      roundId,
      bidder: alice.principalId,
      round: AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!),
      bid: { maxPriceNum: 3n * AUCTION_PRICE_SCALE, quantity: 30n, salt: saltAlice },
      deposit: 100n,
    }))
    // Bob commits a bid that costs 100 with a deposit of 50. The kit doesn't make one, so what it makes for 100 is changed
    const short = (deposit: bigint) => commitAuctionBid(auction, {
      roundId,
      bidder: bob.principalId,
      round: AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!),
      bid: { maxPriceNum: 2n * AUCTION_PRICE_SCALE, quantity: 50n, salt: saltBob },
      deposit,
    })
    expect(() => short(50n)).toThrow('auction: this bid costs up to 100, and the deposit is 50')
    const whole = short(100n), [asks] = whole.asks!, wish = SolverAuctionWish.decode(asks!.input as Uint8Array)
    ledger.apply({ asks: [{ ...asks!, input: SolverAuctionWish.encode({ ...wish, deposit: 50n } as SolverAuctionWish) }], gives: [{ ...whole.gives![0]!, amount: 50n }] })
    // Carol commits and never reveals 
    ledger.apply(commitAuctionBid(auction, {
      roundId,
      bidder: carol.principalId,
      round: AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!),
      bid: { maxPriceNum: 2n * AUCTION_PRICE_SCALE, quantity: 20n, salt: saltCarol },
      deposit: 75n,
    }))

    // Cannot reveal during commit phase
    expect(ledger.outcome(revealAuctionBid(auction, {
      roundId,
      bidder: alice.principalId,
      maxPriceNum: 3n * AUCTION_PRICE_SCALE,
      quantity: 30n,
      salt: saltAlice,
    }))).toBe('no:4')

    ledger.now = 6_000n
    // Wrong salt is refused (BAD_COMMITMENT = 9)
    expect(ledger.outcome(revealAuctionBid(auction, {
      roundId,
      bidder: alice.principalId,
      maxPriceNum: 3n * AUCTION_PRICE_SCALE,
      quantity: 30n,
      salt: sha256(utf8('wrong-salt')),
    }))).toBe('no:9')

    // Bob's deposit is insufficient for revealed price * qty (INSUFFICIENT_DEPOSIT = 10)
    expect(ledger.outcome(revealAuctionBid(auction, {
      roundId,
      bidder: bob.principalId,
      maxPriceNum: 2n * AUCTION_PRICE_SCALE,
      quantity: 50n,
      salt: saltBob,
    }))).toBe('no:10')

    // Alice reveals validly
    ledger.apply(revealAuctionBid(auction, {
      roundId,
      bidder: alice.principalId,
      maxPriceNum: 3n * AUCTION_PRICE_SCALE,
      quantity: 30n,
      salt: saltAlice,
    }))
    // Whoever has no bid in the round has nothing to reveal (NO_BID = 14)
    expect(ledger.outcome(revealAuctionBid(auction, { roundId, bidder: dave.principalId, maxPriceNum: 3n * AUCTION_PRICE_SCALE, quantity: 1n, salt: saltAlice }))).toBe('no:14')

    ledger.now = 10_000n
    const roundBefore = AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!)
    // Anybody may clear it, and nothing that this pays out is a price: not the seller's proceeds, not what was bought, not a deposit that goes back
    for (const [who, asset] of [[seller, usd], [alice, tok], [alice, usd]] as const) expect(asAPrice(ledger, clearAuctionRound(auction, roundId, roundBefore, dave.principalId), who, asset.resourceId)).toEqual(['accepted', 'deal:underpaid'])
    ledger.apply(clearAuctionRound(auction, roundId, roundBefore, seller.principalId))
    expect(ledger.balance(alice, tok)).toBe(30n)
    expect(ledger.balance(alice, usd)).toBe(910n)
    expect(ledger.balance(bob, tok)).toBe(0n)
    expect(ledger.balance(bob, usd)).toBe(1_000n - FORFEIT)
    expect(ledger.balance(carol, usd)).toBe(1_000n - FORFEIT)
    expect(ledger.balance(seller, tok)).toBe(970n)
    expect(ledger.balance(seller, usd)).toBe(90n + 2n * FORFEIT)
    expect(ledger.balance(auction.at, tok)).toBe(0n)
    expect(ledger.balance(auction.at, usd)).toBe(0n)
    expect(ledger.outcome(clearAuctionRound(auction, roundId, roundBefore, seller.principalId))).toBe('no:12')
  })

  it('sells nothing below the reserve, and a larger deposit takes the smallest one\'s place in a full round', () => {
    const crowd = Array.from({ length: AUCTION_MAX_BIDDERS }, (_, i) => testSigner(`crowd-${i}`))
    const signers = [seller, alice, ...crowd]
    const seed = new TestLedger(signers)
    const [tok, usd] = [seed.asset(seller, 'tok'), seed.asset(seller, 'usd')]
    const ledger = new TestLedger(signers, {
      assets: [tok, usd],
      accounts: [
        { owner: seller.principalId, resourceId: tok.resourceId, amount: 1_000n },
        ...[alice, ...crowd].map(p => ({ owner: p.principalId, resourceId: usd.resourceId, amount: 1_000n })),
      ],
    })
    const [made] = ledger.apply(newSolverAuction(auctionProg.id, seller.principalId))
    const auction = { at: made!, program: auctionProg.id }
    const roundId = sha256(utf8('crowded'))
    const round = () => AuctionRound.decode(ledger.state.said(auction.at, auctionRoundKey(roundId))!)
    const salt = sha256(utf8('salt'))
    // The kit makes no bid below the seller's least price, so those who crowd the round tell it that there is none
    const bid = (who: typeof alice, price: bigint, deposit: bigint, reservePrice = 0n) => commitAuctionBid(auction, {
      roundId, round: { ...round(), reservePrice }, bidder: who.principalId, deposit, bid: { maxPriceNum: price, quantity: 100n, salt },
    })
    ledger.now = 1_000n
    ledger.apply(openAuctionRound(auction, {
      roundId, seller: seller.principalId, sellAsset: tok.resourceId, payAsset: usd.resourceId, supply: 100n, commitEndMs: 5_000n, revealEndMs: 9_000n,
      reservePrice: 2n * AUCTION_PRICE_SCALE,
      forfeit: 0n,
    }))
    crowd.forEach((who, i) => ledger.apply(bid(who, 1n, BigInt(i + 1))))
    expect(() => bid(alice, 1n, 1n, round().reservePrice)).toThrow('auction: nobody sells below 2000000')
    expect(ledger.outcome(bid(alice, 1n, 1n))).toBe('no:7')
    ledger.apply(bid(alice, 3n * AUCTION_PRICE_SCALE, 300n))
    expect(ledger.balance(crowd[0]!, usd)).toBe(1_000n)
    expect(round().bids).toHaveLength(AUCTION_MAX_BIDDERS)

    ledger.now = 6_000n
    // One unit of money for the whole lot was the point of crowding the round (BELOW_RESERVE = 13)
    expect(ledger.outcome(revealAuctionBid(auction, { roundId, bidder: crowd[1]!.principalId, maxPriceNum: 1n, quantity: 100n, salt }))).toBe('no:13')
    ledger.apply(revealAuctionBid(auction, { roundId, bidder: alice.principalId, maxPriceNum: 3n * AUCTION_PRICE_SCALE, quantity: 100n, salt }))
    ledger.now = 9_000n
    ledger.apply(clearAuctionRound(auction, roundId, round(), alice.principalId))
    expect([ledger.balance(alice, tok), ledger.balance(seller, usd)]).toEqual([100n, 300n])
    expect(crowd.map(who => ledger.balance(who, usd))).toEqual(crowd.map(() => 1_000n))
    expect([ledger.balance(auction.at, tok), ledger.balance(auction.at, usd)]).toEqual([0n, 0n])
  })
})
