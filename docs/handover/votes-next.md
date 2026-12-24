# Votes: agreed with Namlu 2026-12-24, mine, for Chronolog 0.4.0
Order: light-votes (388a27d98 + tags over the relay) onto joined 18698e0f1; then as a move of their own:
1. Tags on ordinary pages (window-closing domains, few signers, private pages too: most pages are private; say so before leaving that out).
   Signed: about every 10 s while people write; once quiet; at once when a non-signer waits; for roots/certificates. Signature stands for all before it in the chain.
   Test: one-signer page whose signer is gone after voting by tag, and somebody later: they see as final what others saw or later, never something else;
   what only tags to a device that is gone confirmed must not count as final there for ever while nobody else can show it.
   If it makes ac7b's growing pause (0.5 -> 2 s after minutes) needless: take that out again.
2. One signature for several domains: the signed vote on the authority names, in a new part, the copies of the votes the same key gives at that moment on other domains,
   and stands for them as a later vote does by `after`. Chains stay separate. FORMAT CHANGE. a11b asked whether anything speaks against it (votesStanding, answer with last signatures).
3. Orderer's vote on the authority per single payment (ae12): in #openDates, for a domain with a sequence policy skip dates of #heldTimes(d) up to closed + windowMs/2, the same bound for asks(d);
   the orderer asks for an authority date itself when a batch needs one. Test: pause longer than half the window, next batch must not wait for the vote. If 2 covers it, leave out.
spend: d033d8a73 rust/core/tree/src/allowance.rs, packages/kernel/vectors/allowance-v1.json. State roots wait for a11b's `history`.
Ledger with ae12's move: members' first entries wait till the authority closed once; a batch's place replaces the generation of a command; `request` gone.
a11b's six conditions (read, not tested): (1) an answer brings the authority votes that cover the domain's votes along, per voter's last vote in every page; a missing one = ask, never refused; the service keeps an authority vote as long as it covers some domain's last vote.
(2) a vote with a root keeps its own signature. (3) before a step that changes signers everybody signs what they gave by tag; also when a key ends, a tab is hidden or closed; ac7b's `goesOn` names votes by id: need a signature too. Test: a killed tab can't sign, the others still get there, later.
(4) final by tags alone only for the signers; `show`, `out`, certificates wait for the signature; `entriesNamed` returns the domain vote with the authority vote covering it.
(5) the new part names no domain: ONE hash over the list with a random value; the list itself goes in the answer for that domain. (6) one domain due only: sign its vote directly. Must be in before the protocol number is set.

STATE 2026-12-24: 2 is built (part `signs`, light-votes f92fe8a01 + e224f6bbb: no hash, no list; V sent along over links; service index sb/<by>/<copy>).
1 (tags on ordinary pages) put off, proposed to Namlu: design = votes asked for only by co-signers go bare by tag, a signing round each intervalMs with `signs` over all that is bare; needs: the service names the asker where it is a voter (not in domains with hidden authors), companions/voters for window domains, sealed votes in SessionTags.receive, VOTES_EACH higher, sign on close and before a change of signers.
3 (orderer's vote) open, asked whether it matters.
