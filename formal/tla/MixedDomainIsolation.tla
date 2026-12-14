------------------------- MODULE MixedDomainIsolation ------------------------
EXTENDS Naturals, Sequences
CONSTANT Edits
VARIABLES authorityHeight, authorityRoot, offline, collabFacts, resourcesBatches,
          escrowAgreementDigest, escrowRoot, pinnedDocument
vars == <<authorityHeight,authorityRoot,offline,collabFacts,resourcesBatches,
          escrowAgreementDigest,escrowRoot,pinnedDocument>>

\* Each edit number denotes its rank in authored order (authorTime, factId).
Canonical(facts) == SelectSeq([i \in 1..Edits |-> i], LAMBDA i : i \in facts)
Document(facts) == <<"document", Canonical(facts)>>
Agreement(doc) == <<"Alice", "Bob", 100, doc>>
Authority(h) == <<"authority", h, h = 1>>
Root(batches) == <<"settled-sequence", batches>>
Init == /\ authorityHeight = 1 /\ authorityRoot = Authority(1)
        /\ offline = {} /\ collabFacts = {} /\ resourcesBatches = <<>>
        /\ escrowAgreementDigest = <<>> /\ pinnedDocument = <<>> /\ escrowRoot = Root(<<>>)

AdvanceAuthority ==
  /\ authorityHeight = 1 /\ authorityHeight' = 2 /\ authorityRoot' = Authority(2)
  /\ UNCHANGED <<offline,collabFacts,resourcesBatches,escrowAgreementDigest,escrowRoot,pinnedDocument>>

AuthorOfflineCollabEdit ==
  /\ \E i \in (1..Edits) \ (offline \cup collabFacts) : offline' = offline \cup {i}
  /\ UNCHANGED <<authorityHeight,authorityRoot,collabFacts,resourcesBatches,
                escrowAgreementDigest,escrowRoot,pinnedDocument>>

RewindCollabOnLateEdit ==
  /\ \E i \in offline : /\ collabFacts' = collabFacts \cup {i}
                        /\ offline' = offline \ {i}
  /\ UNCHANGED <<authorityHeight,authorityRoot,resourcesBatches,escrowAgreementDigest,escrowRoot,pinnedDocument>>

SettleResourceEscrow ==
  /\ collabFacts # {} /\ resourcesBatches = <<>> /\ authorityRoot[3]
  /\ pinnedDocument' = Document(collabFacts)
  /\ escrowAgreementDigest' = Agreement(pinnedDocument')
  /\ resourcesBatches' = <<[action |-> "Init", auth |-> authorityRoot, agreement |-> escrowAgreementDigest']>>
  /\ escrowRoot' = Root(resourcesBatches')
  /\ UNCHANGED <<authorityHeight,authorityRoot,offline,collabFacts>>

ReleaseEscrow ==
  /\ Len(resourcesBatches) = 1 /\ authorityRoot[3]
  /\ resourcesBatches' = Append(resourcesBatches,
        [action |-> "Release", auth |-> authorityRoot, agreement |-> escrowAgreementDigest])
  /\ escrowRoot' = Root(resourcesBatches')
  /\ UNCHANGED <<authorityHeight,authorityRoot,offline,collabFacts,escrowAgreementDigest,pinnedDocument>>

Next == AdvanceAuthority \/ AuthorOfflineCollabEdit \/ RewindCollabOnLateEdit
        \/ SettleResourceEscrow \/ ReleaseEscrow
Spec == Init /\ [][Next]_vars
HeightStratifiedAuthoritySafety ==
  /\ authorityRoot = Authority(authorityHeight)
  /\ \A h \in DOMAIN resourcesBatches : resourcesBatches[h].auth = Authority(1)
DocumentBinding ==
  /\ escrowRoot = Root(resourcesBatches)
  /\ Len(resourcesBatches) > 0 => escrowAgreementDigest = Agreement(pinnedDocument)
  /\ \A h \in DOMAIN resourcesBatches : resourcesBatches[h].agreement = escrowAgreementDigest
Isolation == collabFacts' # collabFacts =>
             UNCHANGED <<escrowRoot,escrowAgreementDigest,pinnedDocument,resourcesBatches>>
CollabRewindZeroImpactOnResources == [][Isolation]_vars
=============================================================================
