//! Canonical transaction review inside the ledger Wasm (Spec 18 §6, Spec 19 §5).
//!
//! Computes the exact same `lines`, `leaves`, `arrives`, `asks` (with `forSigners` scope), and `unknownRows`
//! as `formal/lean/ChronologLedger/Review.lean` directly from the `IntentBody` bytes and authenticated state tree.
use crate::ask::{thing_of, GivesCap};
use crate::ids::{Amount, Id};
use crate::rows::{Goes, Laid, Lying, Source, Want};
use crate::state::{Rule, State, Table, Topic};
use crate::supply::Supply;
use crate::types::IntentBody;
use crate::{choice, record};
use alloc::{collections::BTreeMap, vec::Vec};

choice! {
    /// Where a reviewed line's value comes from.
    Origin {
        Free = "free" { owner: Id = "owner" },
        Laid = "laid" { owner: Id = "owner" },
        Made = "made" {},
    }
}

record! {
    /// One reviewed line of movement (matches `ChronologLedger.Review.Line`).
    ReviewedLine {
        to: Option<Id> = "to",
        from: Origin = "from",
        laid: Option<Laid> = "laid",
        amount: Amount = "amount",
        resource_id: Id = "resourceId",
    }
}

record! {
    /// One ask in the reviewed transaction, including whether `who`'s signature speaks to it (`forSigners`) and any spend ceiling (`maxGives`).
    ReviewedAsk {
        thing: Id = "thing",
        begins: bool = "begins",
        program: Id = "program",
        max_gives: Option<Vec<GivesCap>> = "maxGives",
        for_signers: Option<Vec<Id>> = "forSigners",
        speaks_to_who: bool = "speaksToWho",
    }
}

record! {
    /// Per-(principal, asset) leaves and arrives totals matching `ChronologLedger.Review.leaves`/`arrives`.
    ReviewedSum {
        who: Id = "who",
        leaves: Amount = "leaves",
        arrives: Amount = "arrives",
        resource_id: Id = "resourceId",
    }
}

record! {
    /// Canonical review returned by `Question::Review` over `ledger/read/1`.
    ReviewResult {
        tx: Id = "tx",
        asks: Vec<ReviewedAsk> = "asks",
        sums: Vec<ReviewedSum> = "sums",
        lines: Vec<ReviewedLine> = "lines",
        wants: Vec<Want> = "wants",
        unknown_rows: Vec<Id> = "unknownRows",
    }
}

/// Review an `IntentBody` against the ledger's state tree for principals `who`.
pub fn review_intent(state: &State, body: &IntentBody, who: &[Id]) -> Rule<ReviewResult> {
    let tx = body.tx_id();
    let mut unknown_rows = Vec::new();
    let mut resolved: Vec<Option<(Origin, Id)>> = Vec::with_capacity(body.rows.len());
    for source in &body.rows {
        match source {
            Source::Supply { unit, resource_id } => {
                let asset = Supply { resource_id: *resource_id, unit: *unit }.what();
                resolved.push(Some((Origin::Made {}, asset)));
            }
            Source::Balance { owner, resource_id } => {
                resolved.push(Some((Origin::Free { owner: *owner }, *resource_id)));
            }
            Source::Row { id } => {
                let laid: Option<Lying> = state.read(Topic::Row(*id), Table::Rows, &[])?;
                match laid {
                    Some(row) => resolved.push(Some((Origin::Laid { owner: row.owner }, row.resource_id))),
                    None => {
                        unknown_rows.push(*id);
                        resolved.push(None);
                    }
                }
            }
        }
    }

    let mut asks = Vec::with_capacity(body.asks.len());
    for (i, a) in body.asks.iter().enumerate() {
        let thing = thing_of(a, &tx, i);
        let speaks_to_who = match &a.for_signers {
            None => who.iter().any(|p| body.signers.contains(p)),
            Some(scoped) => who.iter().any(|p| scoped.contains(p)),
        };
        asks.push(ReviewedAsk {
            thing,
            begins: a.thing.is_none(),
            program: a.program,
            max_gives: a.max_gives.clone(),
            for_signers: a.for_signers.clone(),
            speaks_to_who,
        });
    }

    let mut lines = Vec::new();
    if unknown_rows.is_empty() {
        for take in &body.takes {
            let Some(Some((from, resource_id))) = resolved.get(take.row as usize) else { continue };
            let to = match &take.to {
                Goes::One { id } => Some(*id),
                Goes::Ask { index } => asks.get(*index as usize).map(|a| a.thing),
                Goes::Supply { .. } => None,
            };
            lines.push(ReviewedLine {
                to,
                from: from.clone(),
                laid: take.laid.clone(),
                amount: take.n,
                resource_id: *resource_id,
            });
        }
    }

    // Compute exact full-U256 `leaves` and `arrives` per `(who_i, resourceId)` matching `ChronologLedger.Review`.
    let max_u256 = Amount([0xff; 32]);
    let mut totals: BTreeMap<(Id, Id), (Amount, Amount)> = BTreeMap::new();
    for line in &lines {
        if let Origin::Free { owner } = &line.from {
            if who.contains(owner) {
                let entry = totals.entry((*owner, line.resource_id)).or_insert((Amount::ZERO, Amount::ZERO));
                entry.0 = entry.0.plus(line.amount).unwrap_or(max_u256);
            }
        }
        if line.laid.is_none() {
            if let Some(to) = &line.to {
                if who.contains(to) {
                    let entry = totals.entry((*to, line.resource_id)).or_insert((Amount::ZERO, Amount::ZERO));
                    entry.1 = entry.1.plus(line.amount).unwrap_or(max_u256);
                }
            }
        }
    }
    let sums = totals
        .into_iter()
        .map(|((w, resource_id), (leaves, arrives))| ReviewedSum {
            who: w,
            leaves,
            arrives,
            resource_id,
        })
        .collect();

    Ok(ReviewResult {
        tx,
        asks,
        sums,
        lines,
        wants: body.wants.clone(),
        unknown_rows,
    })
}
