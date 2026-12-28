//! Canonical CBOR balance encoding (which Chronolog adds to without asking the ledger) and
//! row + step-evidence size bounds (`9,300 * topics + 80 * fuel <= 512 KiB`, Spec 07 §7.2).
use book::cbor::encode;
use book::ids::{Amount, DomainId};
use book::state::{Balance, Fault, Stop};
use book::types::{Definition, Marked, MintedBy, ResourceKind, SupplyRecord};
use book::work::{step_evidence_bound, EVIDENCE_PER_FUEL, EVIDENCE_PER_TOPIC, MAX_STEP_BYTES};

#[test]
fn no_row_of_the_book_is_larger() {
    let most = Amount::from_u128(u128::MAX);
    let definition = encode(&Definition {
        kind: ResourceKind::NonFungible,
        salt: [255; 32],
        freezer: Some([255; 32]),
        minted_by: MintedBy::Issuer,
        max_supply: Some(most),
        origin_log_id: [255; 32],
        metadata_digest: [255; 32],
        origin_domain_id: DomainId::new(&[&"a".repeat(64)[..]; 4].join("/")[..256]).unwrap(),
        display_decimals: u32::MAX,
        issuer: [255; 32],
    });
    let supply = encode(&SupplyRecord { circulating: most, total_burned: most, total_minted: most });
    let mark = encode(&Marked { tx_id: [255; 32] });
    let balance = Balance { amount: most }.row().unwrap();
    // The largest of each stays well within one topic's 9,300-byte evidence budget (Spec 07 §7.2)
    for row in [definition, supply, mark, balance] {
        assert!(row.len() < EVIDENCE_PER_TOPIC as usize);
    }
    assert_eq!(step_evidence_bound(1, 0), EVIDENCE_PER_TOPIC);
    assert_eq!(step_evidence_bound(0, 1), EVIDENCE_PER_FUEL);
    assert!(step_evidence_bound(10, 1_000) < MAX_STEP_BYTES);
}

/// Chronolog adds to a balance without asking the ledger, so both have to write the same number.
#[test]
fn a_balance_has_one_form() {
    let row = |n| Balance { amount: Amount::from_u128(n) }.row();
    for (n, bytes) in [
        (1, &[1][..]),
        (255, &[0x18, 255]),
        (256, &[0x19, 1, 0]),
        (u64::MAX.into(), &[0x1b, 255, 255, 255, 255, 255, 255, 255, 255]),
        (1 << 64, &[0xc2, 0x49, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
    ] {
        assert_eq!(row(n).unwrap(), bytes);
        assert!(Balance::read(Some(bytes)).ok().unwrap().amount.low() == n);
    }
    assert_eq!(row(u128::MAX).unwrap().len(), 18);
    assert!(row(0).is_none() && Balance::read(None).ok().unwrap().amount == Amount::ZERO);
    // Nor is there one of nothing, one written longer than it is, or one of more than there can be
    for wrong in [
        &[][..],
        &[0],
        &[0x18, 1],
        &[0xc2, 0x41, 1],
        &[0xc2, 0x49, 0, 1, 1, 1, 1, 1, 1, 1, 1],
        &[0xc2, 0x51, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        &[0x41, 1],
        &[1, 1],
    ] {
        assert!(matches!(Balance::read(Some(wrong)), Err(Stop::Fault(Fault::State("balances")))), "{wrong:?}");
    }
}
