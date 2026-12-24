- Import of a laid row (claims in offers when an away ledger stops): row kind missing in imports
- standing orders: design stays in Spec 17; period limits today by ActCap `spend` on person/treasury/office
- hold/allowance/offer/order programs gone -> rows.ts; bundle -> box.ts; payOut/deposit/transfer of objects gone (no coins)
- Lean: HoldProofs, OfferProofs, Escrow etc. to redo
- root file of the Lean library is reduced; restore from $X/root-lib.lean; Oracle/Contracts from $X/contracts-part.txt

## From ade5 (via Namlu), to put into Spec 13 §5, §4.4, §4.5, §6.6, §7.1 and Spec 17 §2 — I agree with both; answer briefly when the port runs
1. Standing order holds its amount out of its device's limit as long as it stands.
   - making it renews the device's card in the same act, limit in that asset lower by the amount (only from what is not spent today); too small -> both proofs or an ask that waited, order then hangs on no device; no limit in the asset -> nothing held
   - setting off reads the order and the device's 64-byte row, never the card; "off"/"removed" -> nothing; once in a period, periods begin at midnight UTC, shortest a day; order keeps last day it laid; the day's counter isn't touched
   - ending by its own device gives the limit back (if it laid today the amount counts as spent today); ended by another device: doesn't come back by itself
   - device off: pays nothing; on again: goes on, client shows them before that step. Removed by a step: ends, unless a staying device signs and takes over out of its own limit
   - limit lowered later: order goes on. Spec 13 §4.5 sum over devices includes what orders hold
   - checking the ceiling once on the day of laying is wrong (limit 3: order 1; next day pay 3 + set off = 4)
   - searched: 576,756 states (limit 5, 3 days, up to 4 orders), /tmp/claude-1001/s/177384321354/scratchpad/people-calc/orders.py; not searched: card devices beside orders, switching on again, two assets, back-dating over midnight
   - `until` is enough, no ceiling in all. Price: amount held every day also for monthly orders; else both proofs or the wait
2. Order of refusals: (1) card hash, number, signature (2) off, right, limit (3) frozen, balance. person:over_limit before asset:frozen and account:insufficient (§7.1 before fee:not_paid). In plain.rs `judge` only the signature check moves up. General form: limit on the whole transaction stays after conservation (§7.2 item 6)
- ade5: ORDER_RECOVERY.md at 46c51468 on chronolog order-recovery (VotedSteps model; steps compared by number AND hash). Tell ade5 only if Specs 09/10 differ.
- malachite-090: two failing tests on dgx are NOT from my commit: page-observation-proof.test.ts (GENESIS_SIGNALS_INVALID) and crash-committee.test.ts "reports two at one height" (writes a commit frame by hand; batch header got fields in 8c90693a/3b9cf9c7). Tell Namlu with next message.

## Simplifications told to the user 2026-12-23 (they asked whether design/data structure is complected). Do AFTER parity runs again:
1. declaredBounds -> only the window (validFrom/validUntil); maxFuel = sum of fuel limits, maxOutputs/maxDatumBytes gone.
2. OwnershipGuard: immutable|owned|ownedByPredicate|sharedByPredicate + paramsDigest + domainId + checkOnInit -> person | program | nobody (decide what becomes of checkOnInit).
3. "happened already": consumed markers, once/{even,odd,ever}, imports, units -> one kind of mark.
4. redeemers beside what they are for (input, output, take, grant, revocation), not a list by target.
5. capabilities (limits, periods, lineage, revoker, cut bounds): try as ordinary objects/rows; not shown to work yet.
Keep: guards/holder/giver named in advance (routing); row terms, but they must not grow.
- ade5 addition, client part of Spec 13 §5 (agreed by Main): if an order would hold a large part of the device's limit (suggest from a quarter on), the dialog says so before anybody signs and offers the stronger way right there: "[Confirm with passkey and recovery code] phone's limit stays 1,000" / "[Let it count against this phone's limit]". With both proofs: hangs on no device, holds nothing, stays when the phone is off or removed, any standing device can end it (dialog says so). Without recovery code at hand: ask with one key, stands after the wait. Order larger than the limit: only the first way and the wait.

## Floats (told the user 2026-12-23)
- Submitted programs may use floats under Chronolog's NaN rewriting; amounts stay whole numbers; ledger's own rules stay float-free. Fix Spec 17 §(admission list), Spec 04 where it says floats are excluded for determinism; AGENTS.md rule 7.
- Upstream in Chronolog: pure WASM sandbox bans all SIMD; non-relaxed SIMD needs only NaN canonicalization of vector results → propose/build after the ledger port.
- a7575 (after a883987): module's 'needs' answer: each entry of judges must carry 'fact' (number of the asking fact in the call), Chronolog after df76ed6c0 on batch-session; run/judge show each fact's content; program.rs judges. a7575 writes Spec 00 §3-5, COSTS.md, README status; all other specs mine incl. effects text in Spec 00. Signers.need > 2/3; ledger-voters goes.
- Lean: add Work.room (most_rows) and compare with Rust; it decides program:work_limit, today only Rust has it
- DECISION 23 Dec: kernel laws (Accounting, AccountsSound, History, Authorization, GrantHistory, PolicySupply, GenesisSound, ImportHistory) first. Proofs of the kit's CRL contracts wait for the user's word on CRL -> WASM programs (Spec 17 §3, §10); open there: how a shown step / a foreign judge runs a program

## Free payments, open and hidden (agreed with Namlu 2026-12-24, for Spec 13 / 14 §3)
- One allowance a person and month. The account's record holds the share for open entries, set ahead, valid from the next month. Open counter gives only that; the hidden proof shows j <= F - share against the record without saying whose. Default: all hidden.
- Month by the ledger's date, named in the proof; a payment entered before the turn and ordered after neither fails nor counts twice.
- Only an account that signed can be charged with units, otherwise the entry's author.
- Hidden: a refused payment uses its number up; an invalid proof doesn't. Bound on checking proofs per connection: tell ae12 what is needed. Author = one-time key named by the proof; test owed.
- Measure the hidden proof with j on a phone.
