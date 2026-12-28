//! What the rules around the money book can do to it: refuse, or write only `frozen/<id>` topics (Spec 07 §8, Spec 03 §2.2 and §6).
mod common;
use common::*;
use rules::freezing::{self, Freeze, Frozen, FrozenState};
use rules::kernel;

struct EmptyFrozen;
impl FrozenState for EmptyFrozen {
    fn is_frozen(&self, _id: &Id) -> book::state::Rule<bool> {
        Ok(false)
    }
}

#[test]
fn rules_write_in_their_own_tables_alone() {
    // Under the 3-layer split (Spec 11 §2), `rules` owns ONLY `frozen/<id>` topics and can NEVER
    // return writes to any `book/*` topic (`account`, `asset`, `supply`, `thing`).
    let mut l = Ledger::new(&[]);
    let before_book = l.is.book_root();
    let d = Deal {
        from: vec![free(who(ALICE), gold())],
        gives: vec![give(0, 100, to(who(BOB)))],
        ..deal(ALICE, 1)
    };
    assert_eq!(l.code(ALICE, d), "accepted");
    assert_ne!(l.is.book_root(), before_book);
    assert!(l.is.state.frozen.is_empty());

    // `rules::kernel::settle` only produces `(Id, Option<Frozen>)` for `frozen/<id>`, never touching `book/*`.
    let own = Own {
        book: false,
        freezes: vec![Freeze { owner: who(BOB), resource_id: gold(), unit: None, freeze: true, reason: [1; 32] }],
        rules: None,
    };
    let own_bytes = encode(&own);
    let own_hash = sha256(&own_bytes);
    let d2 = deal(ALICE, 2);
    let input = BookInput { own: Some(own_hash), deal: d2, needs: vec![], brings: vec![], changes: vec![], statements: vec![], freeze_assets: vec![gold()] };
    let payload = encode(&Payload {
        own: Some(own_bytes.into()),
        book: Below { fuel: 5_000, input: encode(&input).into(), other: None },
        signatures: vec![],
    });
    let book_up = encode(&book::types::BookToRules { left: vec![], freezes: bytes(&[book::types::FREEZE_OK]) });
    let updates = kernel::settle(&EmptyFrozen, &payload, &book_up, 1_000).ok().unwrap();
    assert_eq!(updates.len(), 1);
    let (fid, frozen) = &updates[0];
    assert_eq!(*fid, book::ids::frozen_id(&who(BOB), &gold()));
    assert_eq!(*frozen, Some(Frozen { at_ms: 1_000, owner: who(BOB), reason: [1; 32], resource_id: gold() }));
    assert!(freezing::parse_topic(&freezing::topic_name(fid)).is_some());
}

/// Whoever writes an entry has signed all of it by that, so their place among the deal's signatures is empty. Nobody else's is, and where others check the steps, who can't see
/// who wrote an entry, everybody signs the deal itself.
#[test]
fn the_writers_signature_on_the_entry_is_their_word() {
    let pays = || deal(ALICE, 1);
    let code = |checkable: bool, author: Option<u8>, signed: bool| {
        let mut l = Ledger::new(&[]);
        l.config = config(checkable);
        let mut payload: Payload = decode(&pack_deal(pays(), vec![])).unwrap();
        if !signed {
            payload.signatures = vec![None];
        }
        let payload = encode(&payload);
        l.is.run(RULES_MOD, &l.config, l.now, sha256(&payload), author.map(who).as_ref(), &payload, &[], &DOUBLE).unwrap().code
    };
    assert_eq!([code(false, Some(ALICE), false), code(false, Some(BOB), true), code(false, None, true)], ["accepted"; 3]);
    assert_eq!([code(false, Some(BOB), false), code(false, None, false), code(true, Some(ALICE), false)], ["auth:not_signed"; 3]);
    assert_eq!([code(false, Some(ALICE), true), code(true, Some(ALICE), true)], ["auth:signed_twice", "accepted"]);
}

#[test]
fn a_rules_part_with_nothing_in_it_has_the_hash_that_the_book_names() {
    assert_eq!(sha256(&encode(&Own::default())), book::ids::NOTHING_TOLD);
}
