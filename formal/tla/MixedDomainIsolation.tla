------------------------- MODULE MixedDomainIsolation ------------------------
EXTENDS Naturals, Sequences
CONSTANT Edits
VARIABLES authorityCut, authorityRoot, offline, collabFacts, escrowFacts,
          escrowAgreementDigest, escrowRoot, pinnedDocument
vars == <<authorityCut,authorityRoot,offline,collabFacts,escrowFacts,
          escrowAgreementDigest,escrowRoot,pinnedDocument>>

\* Each edit number denotes its rank in authored order (authorTime, factId).
Canonical(facts) == SelectSeq([i \in 1..Edits |-> i], LAMBDA i : i \in facts)
Document(facts) == <<"document", Canonical(facts)>>
Agreement(doc) == <<"Alice", "Bob", 100, doc>>
\* An authority cut position (the authority domain's final cut) and the state it fixes.
Authority(c) == <<"authority", c, c = 1>>
Root(facts) == <<"authored-order", facts>>
Init == /\ authorityCut = 1 /\ authorityRoot = Authority(1)
        /\ offline = {} /\ collabFacts = {} /\ escrowFacts = <<>>
        /\ escrowAgreementDigest = <<>> /\ pinnedDocument = <<>> /\ escrowRoot = Root(<<>>)

AdvanceAuthority ==
  /\ authorityCut = 1 /\ authorityCut' = 2 /\ authorityRoot' = Authority(2)
  /\ UNCHANGED <<offline,collabFacts,escrowFacts,escrowAgreementDigest,escrowRoot,pinnedDocument>>

AuthorOfflineCollabEdit ==
  /\ \E i \in (1..Edits) \ (offline \cup collabFacts) : offline' = offline \cup {i}
  /\ UNCHANGED <<authorityCut,authorityRoot,collabFacts,escrowFacts,
                escrowAgreementDigest,escrowRoot,pinnedDocument>>

RewindCollabOnLateEdit ==
  /\ \E i \in offline : /\ collabFacts' = collabFacts \cup {i}
                        /\ offline' = offline \ {i}
  /\ UNCHANGED <<authorityCut,authorityRoot,escrowFacts,escrowAgreementDigest,escrowRoot,pinnedDocument>>

FundEscrow ==
  /\ collabFacts # {} /\ escrowFacts = <<>> /\ authorityRoot[3]
  /\ pinnedDocument' = Document(collabFacts)
  /\ escrowAgreementDigest' = Agreement(pinnedDocument')
  /\ escrowFacts' = <<[action |-> "Init", auth |-> authorityRoot, agreement |-> escrowAgreementDigest']>>
  /\ escrowRoot' = Root(escrowFacts')
  /\ UNCHANGED <<authorityCut,authorityRoot,offline,collabFacts>>

ReleaseEscrow ==
  /\ Len(escrowFacts) = 1 /\ authorityRoot[3]
  /\ escrowFacts' = Append(escrowFacts,
        [action |-> "Release", auth |-> authorityRoot, agreement |-> escrowAgreementDigest])
  /\ escrowRoot' = Root(escrowFacts')
  /\ UNCHANGED <<authorityCut,authorityRoot,offline,collabFacts,escrowAgreementDigest,pinnedDocument>>

Next == AdvanceAuthority \/ AuthorOfflineCollabEdit \/ RewindCollabOnLateEdit
        \/ FundEscrow \/ ReleaseEscrow
Spec == Init /\ [][Next]_vars
CutPinnedAuthoritySafety ==
  /\ authorityRoot = Authority(authorityCut)
  /\ \A i \in DOMAIN escrowFacts : escrowFacts[i].auth = Authority(1)
DocumentBinding ==
  /\ escrowRoot = Root(escrowFacts)
  /\ Len(escrowFacts) > 0 => escrowAgreementDigest = Agreement(pinnedDocument)
  /\ \A i \in DOMAIN escrowFacts : escrowFacts[i].agreement = escrowAgreementDigest
Isolation == collabFacts' # collabFacts =>
             UNCHANGED <<escrowRoot,escrowAgreementDigest,pinnedDocument,escrowFacts>>
CollabRewindZeroImpactOnResources == [][Isolation]_vars
=============================================================================
