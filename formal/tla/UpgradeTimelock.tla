---------------------------- MODULE UpgradeTimelock ----------------------------
(* Protocol upgrade timelock, self-covering notice reduction, withdrawal cutoff,
   and irreversible sealing (docs/specs/12-UPGRADES.md, Spec 20).

   Proposing a shorter `nextNotice` must still wait out the `notice` active at
   the time of proposal (`SelfCover = TRUE`); leaving that rule out
   (`SelfCover = FALSE`, UpgradeTimelock-short.cfg) violates `NoticeHeld`. *)
EXTENDS Integers

CONSTANTS
  MaxTime,      \* maximum modeled logical clock tick
  InitNotice,   \* initial protocol upgrade notice window
  SelfCover     \* TRUE: proposal waits current notice; FALSE: mutant uses nextNotice immediately

VARIABLES
  now,
  notice,
  sealed,
  everSealed,
  hasPending,
  announcedAt,
  noticeAtProposal,
  effectiveAt,
  nextNotice,
  sealAfter,
  noticeOk

vars == <<now, notice, sealed, everSealed, hasPending, announcedAt,
          noticeAtProposal, effectiveAt, nextNotice, sealAfter,
          noticeOk>>

ASSUME
  /\ MaxTime \in Nat
  /\ InitNotice \in Nat
  /\ SelfCover \in BOOLEAN

Init ==
  /\ now = 0
  /\ notice = InitNotice
  /\ sealed = FALSE
  /\ everSealed = FALSE
  /\ hasPending = FALSE
  /\ announcedAt = 0
  /\ noticeAtProposal = 0
  /\ effectiveAt = 0
  /\ nextNotice = 0
  /\ sealAfter = FALSE
  /\ noticeOk = TRUE

Propose(nn, sa) ==
  /\ ~sealed
  /\ hasPending => now < effectiveAt
  /\ hasPending' = TRUE
  /\ announcedAt' = now
  /\ noticeAtProposal' = notice
  /\ nextNotice' = nn
  /\ sealAfter' = sa
  /\ effectiveAt' = IF SelfCover THEN now + notice ELSE now + nn
  /\ UNCHANGED <<now, notice, sealed, everSealed, noticeOk>>

Withdraw ==
  /\ hasPending
  /\ now < effectiveAt
  /\ hasPending' = FALSE
  /\ announcedAt' = 0
  /\ noticeAtProposal' = 0
  /\ effectiveAt' = 0
  /\ nextNotice' = 0
  /\ sealAfter' = FALSE
  /\ UNCHANGED <<now, notice, sealed, everSealed, noticeOk>>

Activate ==
  /\ ~sealed
  /\ hasPending
  /\ now >= effectiveAt
  /\ notice' = nextNotice
  /\ sealed' = (sealed \/ sealAfter)
  /\ everSealed' = (everSealed \/ sealed \/ sealAfter)
  /\ hasPending' = FALSE
  /\ announcedAt' = 0
  /\ noticeAtProposal' = 0
  /\ effectiveAt' = 0
  /\ nextNotice' = 0
  /\ sealAfter' = FALSE
  /\ noticeOk' = (noticeOk /\ (now >= announcedAt + noticeAtProposal))
  /\ UNCHANGED <<now>>

Tick ==
  /\ now < MaxTime
  /\ now' = now + 1
  /\ UNCHANGED <<notice, sealed, everSealed, hasPending, announcedAt,
                 noticeAtProposal, effectiveAt, nextNotice, sealAfter,
                 noticeOk>>

Next ==
  \/ \E nn \in 0..InitNotice, sa \in BOOLEAN : Propose(nn, sa)
  \/ Withdraw
  \/ Activate
  \/ Tick

Spec == Init /\ [][Next]_vars

\* Every activation occurs at or after announcedAt + noticeAtProposal
NoticeHeld == noticeOk

\* Once sealed, sealed remains TRUE and no pending proposal can exist
SealIrreversible == everSealed => (sealed /\ ~hasPending)

\* What has become effective can only come into force as it was announced. Nobody can withdraw or replace it any more
EffectiveStays == [][(hasPending /\ now >= effectiveAt) =>
                       \/ UNCHANGED <<hasPending, announcedAt, noticeAtProposal, effectiveAt, nextNotice, sealAfter>>
                       \/ ~hasPending' /\ notice' = nextNotice /\ sealed' = (sealed \/ sealAfter)]_vars
================================================================================
