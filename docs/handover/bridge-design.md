# Bridge as two Rust programs (design, 2026-12-23)
home `vault`: state "vault" {asset, founder, limit, waitMs, away: Peer, claims: null | {thing, asset}, closing}; "in/<tx>" deposits {from,to,amount}.
away `claims`: issuer of the claim asset. state "claims" {vault, home: Peer, asset}; "out/<tx>" exits {to,amount}.
Peer {log, domain, trust: committee hash | null = whichever this ledger's own config believes, base: last state of the committee before | null}.
Handover: no statements of its own. A thing on the ledger keeps "next" {committee, era}, written on the word of its `keeper` (an account of the committee's members). The other side imports that row from a state signed by the committee it believes; from then on it believes `committee`, and of the old one's word only that state.
Used once: the kernel's import marks (ids don't depend on the committee).
Way out: closing with a state, anybody shows a later one for waitMs, one from after it began opens it again; then exits, balances of the claim, and deposits not minted (an `unused` row) are paid from the final state.
Needs from the kernel: the state root in what a program is shown of an import.
Then: checked vault, posts, tickets, notes on top.
