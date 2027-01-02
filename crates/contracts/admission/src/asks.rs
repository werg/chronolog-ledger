//! Handlers for `begin` and every ask of the `admission` contract (§6.4, §3.2, §3.3, §3.3.1, §4, §5.4).
use crate::state::*;
use admission_rules::{
    admission_bond, apply_silence, bond_of, bond_releasable, can_challenge, can_rekey, can_vouch,
    child_bond_to_pool, complicit_parent_slash, deposit, double_earlier_penalty, epoch_of, excess,
    founder_offer_open, is_counted, price, return_place, silence_lapsed, slash_held,
    slash_other_bond, state_after_bond_end, transition_place, voucher_penalty, Ancestor,
    BondAction, DepositOutcome, PlaceEvent, APPEAL_DEPOSIT_MULTIPLE, COOLING_DEPOSIT_MULTIPLE,
    COOLING_EPOCHS, DEPOSIT_MULTIPLE, FOUNDER_CLAIM_EPOCHS, MAX_BASE, MAX_BRANCHES, MAX_DEPTH,
};
use contract::{
    can_freeze, decode, yes, Agrees, Amount, Id, Look, Mine, MineLook, No, PathStep, Question,
    Source, State, To, Word, WordExt, MALFORMED,
};
use std::rc::Rc;

/// Sum of the signers' own `gives` in `asset` directed to `me` (Spec 04 §3, Design T §3.2).
/// Used to refuse any ask with `pays` when the signers' gives to the contract exceed `pays`.
fn incoming_signer_gives(q: &Question, me: &Id, asset: &Id) -> Result<u128, No> {
    let mut sum: u128 = 0;
    for g in &q.gives {
        if g.to != (To::Account { owner: *me }) {
            continue;
        }
        let Some(src) = q.from.get(g.from as usize) else {
            continue;
        };
        let is_asset = match src {
            Source::Account { resource_id, .. } => resource_id == asset,
            Source::Supply { resource_id, unit } => unit.is_none() && resource_id == asset,
        };
        if is_asset {
            if !g.amount.is_u128() {
                return Err(OVERFLOW);
            }
            sum = sum.checked_add(g.amount.low()).ok_or(OVERFLOW)?;
        }
    }
    Ok(sum)
}

/// Initialize a fresh identity tree (writing founder offers to be claimed via `found`)
/// or a successor contract importing from a closing predecessor (§1.2, §6.4).
pub fn begin(first: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let o: Opening = decode(first).map_err(|_| MALFORMED)?;
    if can_freeze(&o.asset) {
        return Err(CAN_BE_FROZEN);
    }
    if !o.base.is_u128() || o.base.low() == 0 || o.base.low() > MAX_BASE {
        return Err(MALFORMED);
    }
    if o.epoch_ms == 0 || o.config_notice_ms == 0 || !o.pool_most.is_u128() {
        return Err(MALFORMED);
    }
    validate_judge(&o.judge)?;
    validate_pay_caps(&o.pay)?;
    validate_sink(&o.sink, &mine.me)?;
    if let Some(zk) = &o.zk {
        validate_zk_config(zk)?;
    }

    if let Some(old_id) = o.predecessor {
        if !o.founders.is_empty() || old_id == mine.me {
            return Err(MALFORMED);
        }
        let closing = mine.read::<ClosingState>(&old_id, CLOSING_KEY)?.ok_or(NOT_FOUND)?;
        if closing.next != mine.me {
            return Err(NOT_ALLOWED);
        }
        let old_tree = mine.read::<TreeState>(&old_id, TREE_KEY)?.ok_or(NOT_FOUND)?;
        let old_money = mine.read::<MoneyState>(&old_id, MONEY_KEY)?.ok_or(NOT_FOUND)?;
        let old_cfg = mine.read::<Config>(&old_id, CONFIG_KEY)?.ok_or(NOT_FOUND)?;
        if old_cfg.asset != o.asset {
            return Err(MALFORMED);
        }
        let _ = old_money.total().ok_or(OVERFLOW)?;
        // Every row counts its age in epoch numbers (§1.1). With another epoch length the count goes on
        // from the stored number, so that no bond matures at once and the number never stands still.
        let begun_ms = if o.epoch_ms == old_cfg.epoch_ms {
            old_cfg.begun_ms
        } else {
            let since = u64::from(old_tree.epoch).checked_mul(o.epoch_ms).ok_or(OVERFLOW)?;
            q.at_ms.checked_sub(since).ok_or(MALFORMED)?
        };
        let base_epoch_start = if o.base == old_cfg.base && old_cfg.base_epoch == old_tree.epoch {
            old_cfg.base_epoch_start
        } else {
            o.base
        };
        let judge_through_ms = if o.judge == old_cfg.judge {
            old_tree.judge_through_ms
        } else {
            0
        };
        let cfg = Config {
            zk: o.zk,
            pay: o.pay,
            base: o.base,
            sink: o.sink,
            asset: o.asset,
            judge: o.judge,
            begun_ms,
            epoch_ms: o.epoch_ms,
            pool_most: o.pool_most,
            base_epoch: old_tree.epoch,
            base_epoch_start,
            config_notice_ms: o.config_notice_ms,
        };
        let tree = TreeState { judge_through_ms, ..old_tree };
        state.set(CONFIG_KEY, &cfg)?;
        state.set(TREE_KEY, &tree)?;
        state.set(MONEY_KEY, &old_money)?;
        state.set(IMPORTING_KEY, &ImportState { from: old_id, imported_rows: 0 })?;
        // Successor begins with no money; funds move only in the atomic `finish` + `release` entry (§6.4).
        return Ok(yes());
    }

    if o.founders.len() < MIN_FOUNDERS || o.founders.len() > MAX_BRANCHES {
        return Err(MALFORMED);
    }
    for (i, f) in o.founders.iter().enumerate() {
        if f.who == mine.me || f.key == mine.me {
            return Err(MALFORMED);
        }
        if o.founders[..i].iter().any(|prev| prev.who == f.who || prev.key == f.key) {
            return Err(MALFORMED);
        }
    }

    // Opening only names founders; each takes their place by signing `found` within 2 epochs (§1.2, §6.4).
    let mut tree = initial_tree();
    for f in &o.founders {
        let offer = FounderOffer {
            key: f.key,
            card: f.card,
            opening: true,
            until_epoch: FOUNDER_CLAIM_EPOCHS,
        };
        set_row(state, &mut tree, &founder_key(&f.who), &offer)?;
    }

    let money = MoneyState { pool: Amount::ZERO, bonds: Amount::ZERO, deposits: Amount::ZERO };
    let cfg = Config {
        zk: o.zk,
        pay: o.pay,
        base: o.base,
        sink: o.sink,
        asset: o.asset,
        judge: o.judge,
        begun_ms: q.at_ms,
        epoch_ms: o.epoch_ms,
        pool_most: o.pool_most,
        base_epoch: 0,
        base_epoch_start: o.base,
        config_notice_ms: o.config_notice_ms,
    };
    state.set(CONFIG_KEY, &cfg)?;
    state.set(TREE_KEY, &tree)?;
    state.set(MONEY_KEY, &money)?;
    Ok(yes())
}

pub fn run(input: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    if state.has(ENDED_KEY) {
        return Err(ENDED);
    }
    let wish: Wish = decode(input).map_err(|_| MALFORMED)?;

    if let Some(imp) = state.get::<ImportState>(IMPORTING_KEY)? {
        return match wish {
            Wish::Import { keys } => handle_import(mine, state, imp, keys),
            Wish::Finish {} => handle_finish(q, mine, state, imp),
            _ => Err(IMPORTING),
        };
    }

    if let Some(closing) = state.get::<ClosingState>(CLOSING_KEY)? {
        return match wish {
            Wish::Release {} => handle_release(q, mine, state, closing),
            Wish::Resume {} => handle_resume(q, state, closing),
            _ => Err(CLOSING),
        };
    }

    if matches!(wish, Wish::Release {} | Wish::Resume {}) {
        return Err(NOT_CLOSING);
    }
    if matches!(wish, Wish::Import { .. } | Wish::Finish {}) {
        return Err(MALFORMED);
    }

    let mut cfg = state.get::<Config>(CONFIG_KEY)?.ok_or(MALFORMED)?;
    let mut tree = state.get::<TreeState>(TREE_KEY)?.ok_or(MALFORMED)?;
    let mut money = state.get::<MoneyState>(MONEY_KEY)?.ok_or(MALFORMED)?;

    if matches!(wish, Wish::Turn {}) {
        let now = epoch_of(cfg.begun_ms, cfg.epoch_ms, q.at_ms, tree.epoch);
        if now <= tree.epoch {
            return Err(EPOCH_NOT_MOVED);
        }
        run_turn(state, &mut cfg, &mut tree, now)?;
        return Ok(yes());
    }

    // Every other ask turns the epoch first if it has moved (§6.4).
    maybe_turn(state, &mut cfg, &mut tree, q.at_ms)?;

    match wish {
        Wish::Admit { pays, key, who, voucher, card } => {
            handle_admit(q, mine, state, &cfg, &mut tree, &mut money, voucher, who, key, card, pays)
        }
        Wish::Turn {} => unreachable!(),
        Wish::Settle { place } => {
            handle_settle(q, mine, state, &cfg, &mut tree, &mut money, place)
        }
        Wish::Leave { place } => {
            handle_leave(q, mine, state, &mut tree, place)
        }
        Wish::Return { place } => {
            handle_return(q, mine, state, &mut tree, place)
        }
        Wish::Mark { place } => {
            handle_mark(state, &mut tree, &mut money, place)
        }
        Wish::Adopt { pays, guard, place } => {
            handle_adopt(q, mine, state, &cfg, &mut tree, &mut money, place, guard, pays)
        }
        Wish::Fund { amount } => {
            handle_fund(q, mine, &cfg, state, &mut money, amount)
        }
        Wish::Spill {} => {
            handle_spill(q, mine, &cfg, state, &mut money)
        }
        Wish::Challenge { pays, text, payer, place, ground, by } => {
            handle_challenge(q, mine, state, &cfg, &mut tree, &mut money, place, ground, text, payer, by, pays)
        }
        Wish::Verdict { case } => {
            handle_verdict(q, mine, state, &cfg, &mut tree, &mut money, case)
        }
        Wish::Appeal { pays, case } => {
            handle_appeal(q, mine, state, &cfg, &mut tree, &mut money, case, pays)
        }
        Wish::Inspect { case } => {
            handle_inspect(q, state, &cfg, &mut tree, case)
        }
        Wish::Pay { payee, case } => {
            handle_pay(q, mine, state, &cfg, &mut tree, &mut money, case, payee)
        }
        Wish::Expire { case } => {
            handle_expire(q, mine, state, &cfg, &mut tree, &mut money, case)
        }
        Wish::Rekey { place, case, key, who } => {
            handle_rekey(q, mine, state, &cfg, &mut tree, &mut money, case, place, who, key)
        }
        Wish::Decide { n } => {
            handle_decide(q, mine, state, &mut cfg, &mut tree, n)
        }
        Wish::Found { who } => {
            handle_found(q, mine, state, &mut tree, who)
        }
        Wish::PruneMark { mark } => {
            handle_prune_mark(state, &mut tree, mark)
        }
        Wish::Release {} | Wish::Resume {} | Wish::Import { .. } | Wish::Finish {} => unreachable!(),
    }
}

/// Slash a held bond backed by a struck or complicit poster whole to the pool (§3.3.1 rules 4, 6–7).
/// If the backed place was `Left`, its ended bond turns it `Lapsed` so it cannot `return`.
/// Returns `true` iff a bond was slashed.
fn slash_bad_poster_bond(
    state: &mut State,
    tree: &mut TreeState,
    money: &mut MoneyState,
    p: &mut Place,
) -> Result<bool, No> {
    if p.bond_state != BondStatus::Held {
        return Ok(false);
    }
    let Some(poster_id) = p.guard.or(p.voucher) else {
        return Err(MALFORMED);
    };
    let mut poster = load_place(state, poster_id)?;
    if !child_bond_to_pool(poster.state.to_rules(), poster.complicit) {
        return Ok(false);
    }
    let shares = slash_other_bond(p.bond.low(), p.bond_state.to_rules());
    p.bond_state = BondStatus::Slashed;
    let next_st = PlaceStatus::from_rules(state_after_bond_end(p.state.to_rules()));
    if next_st != p.state {
        p.state = next_st;
        p.left_epoch = None;
    }
    poster.open = poster.open.checked_sub(1).ok_or(MALFORMED)?;
    save_place(state, tree, poster_id, &poster)?;
    let next_bonds = money.bonds.low().checked_sub(shares.pool).ok_or(MALFORMED)?;
    let next_pool = money.pool.low().checked_add(shares.pool).ok_or(OVERFLOW)?;
    money.bonds = Amount::from_u128(next_bonds);
    money.pool = Amount::from_u128(next_pool);
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn handle_admit(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    voucher: u32,
    who: Id,
    key: Id,
    card: Id,
    pays: Amount,
) -> Result<Word, No> {
    if !pays.is_u128() {
        return Err(MALFORMED);
    }
    // Nobody is admitted before 7 founders have taken their places (§6.4).
    if (tree.next_branches as usize) < MIN_FOUNDERS {
        return Err(TOO_FEW_FOUNDERS);
    }
    let v = load_place(state, voucher)?;
    if state.has(&who_key(&who)) {
        return Err(WHO_TAKEN);
    }
    if state.has(&key_key(&key)) {
        return Err(KEY_TAKEN);
    }
    let mut said = yes();
    // Voucher's `who`, newcomer's `who`, and newcomer's `key` must all speak (§1.4, §6.4).
    if !q.speaks(&v.who, mine, &mut said)
        || !q.speaks(&who, mine, &mut said)
        || !q.speaks(&key, mine, &mut said)
    {
        return Err(NOT_ALLOWED);
    }
    let v_orphan = is_effectively_orphan(state, &v)?;
    if !can_vouch(
        v.state.to_rules(),
        v.epoch,
        tree.epoch,
        v.voucher.is_none(),
        v.case.is_some(),
        v_orphan,
        v.barred_until,
    ) {
        return Err(CANNOT_VOUCH);
    }
    let new_depth = v.depth.checked_add(1).ok_or(TOO_DEEP)?;
    if usize::from(new_depth) > MAX_DEPTH {
        return Err(TOO_DEEP);
    }

    // Walk ancestors from voucher up to founder (at most 32 steps).
    let mut ancestors: Vec<(u32, Place)> = Vec::with_capacity(usize::from(v.depth));
    let mut anc_info: Vec<Ancestor> = Vec::with_capacity(usize::from(v.depth));
    let mut cur = Some((voucher, v));
    while let Some((id, p)) = cur {
        if ancestors.len() >= MAX_DEPTH {
            return Err(MALFORMED);
        }
        anc_info.push(Ancestor { depth: p.depth as u8, size: p.size });
        let next_id = p.voucher;
        ancestors.push((id, p));
        cur = match next_id {
            Some(pid) => Some((pid, load_place(state, pid)?)),
            None => None,
        };
    }

    let voucher_open = ancestors[0].1.open;
    let voucher_branch = ancestors[0].1.branch;
    let e = excess(new_depth as u8, tree.x, &tree.means, &anc_info, voucher_open);
    let fee = price(cfg.base.low(), e).ok_or(TOO_DEEP)?;
    // Exact payment (§3.2): `pays >= 3 * fee`, `fee` -> pool, `bond = pays - fee` (absorbing any surplus).
    let bond = admission_bond(fee, pays.low()).ok_or(PAYS_TOO_LOW)?;
    if incoming_signer_gives(q, &mine.me, &cfg.asset)? > pays.low() {
        return Err(OVERPAID);
    }

    let next_bonds = money.bonds.low().checked_add(bond).ok_or(OVERFLOW)?;
    let next_pool = money.pool.low().checked_add(fee).ok_or(OVERFLOW)?;
    let _ = next_bonds
        .checked_add(money.deposits.low())
        .and_then(|s| s.checked_add(next_pool))
        .ok_or(OVERFLOW)?;

    said.want(mine.me, cfg.asset, pays.low());

    let place_id = tree.places;
    tree.places = place_id.checked_add(1).ok_or(OVERFLOW)?;
    if new_depth > tree.max_depth {
        tree.max_depth = new_depth;
    }

    for (idx, (anc_id, mut anc)) in ancestors.into_iter().enumerate() {
        anc.size = anc.size.checked_add(1).ok_or(OVERFLOW)?;
        if idx == 0 {
            anc.open = anc.open.checked_add(1).ok_or(OVERFLOW)?;
        }
        save_place(state, tree, anc_id, &anc)?;
    }

    let now_min = minute_of(q.at_ms);
    let new_place = Place {
        fee: Amount::from_u128(fee),
        key,
        who,
        bond: Amount::from_u128(bond),
        card,
        case: None,
        open: 0,
        size: 1,
        depth: new_depth,
        epoch: tree.epoch,
        guard: None,
        state: PlaceStatus::Live,
        branch: voucher_branch,
        orphan: false,
        voucher: Some(voucher),
        bond_epoch: tree.epoch,
        bond_state: BondStatus::Held,
        complicit: false,
        confirmed: false,
        left_epoch: None,
        barred_until: 0,
        silent_since: None,
        cleared_until: 0,
        admitted_minute: now_min,
        open_challenges: 0,
        opening_founder: false,
        penalized_until: 0,
    };
    save_place(state, tree, place_id, &new_place)?;
    set_row(state, tree, &who_key(&who), &place_id)?;
    set_row(state, tree, &key_key(&key), &place_id)?;
    set_row_bytes(state, tree, &kid_key(voucher, place_id), &[])?;
    set_row(
        state,
        tree,
        &set_admitted_key(&key),
        &SetEntry { place: place_id, since_minute: now_min },
    )?;

    let fk = fresh_key(tree.epoch % 4, new_depth);
    let mut fresh = load_layer(state, &fk, tree.next_branches as usize)?;
    let b_idx = usize::from(voucher_branch);
    fresh[b_idx] = fresh[b_idx].checked_add(1).ok_or(OVERFLOW)?;
    save_layer(state, tree, &fk, &fresh)?;

    money.bonds = Amount::from_u128(next_bonds);
    money.pool = Amount::from_u128(next_pool);
    state.set(MONEY_KEY, money)?;
    state.set(TREE_KEY, tree)?;
    Ok(said)
}

fn handle_settle(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    place: u32,
) -> Result<Word, No> {
    let mut p = load_place(state, place)?;
    let mut said = yes();
    let mut changed = false;

    // §3.3.1 rules 4 & 7: never pay a bond back to a struck or complicit poster; slash it to pool first.
    if slash_bad_poster_bond(state, tree, money, &mut p)? {
        if !p.confirmed && !p.orphan {
            p.orphan = true;
        }
        changed = true;
    }

    // §3.3.1 rules 4 & 5: after 13 epochs of silence (and no open case), lapse (both Dormant and Left -> Lapsed)
    // and send any held bond to pool.
    if p.case.is_none() && silence_lapsed(p.silent_since, tree.epoch) {
        if let Some(tr) = transition_place(p.state.to_rules(), false, PlaceEvent::Lapse) {
            p.state = PlaceStatus::from_rules(tr.next_state);
            p.left_epoch = None;
            p.silent_since = apply_silence(p.silent_since, tr.silence_action, tree.epoch);
            adjust_filling(state, tree, &mut p, tr.filling_delta)?;
            if tr.bond_action == BondAction::ForfeitToPool && p.bond_state == BondStatus::Held {
                let poster_id = p.guard.or(p.voucher).ok_or(MALFORMED)?;
                let mut poster = load_place(state, poster_id)?;
                let amt = p.bond.low();
                p.bond_state = BondStatus::Slashed;
                poster.open = poster.open.checked_sub(1).ok_or(MALFORMED)?;
                save_place(state, tree, poster_id, &poster)?;
                money.bonds = Amount::from_u128(money.bonds.low().checked_sub(amt).ok_or(MALFORMED)?);
                money.pool = Amount::from_u128(money.pool.low().checked_add(amt).ok_or(OVERFLOW)?);
            }
            changed = true;
        }
    }

    // §3.2 & §3.3.1 rules 1, 4 & 5: release mature bond back to voucher/guard.
    // If the place was `Left` when its bond was paid back, it becomes `Lapsed` (cannot `return`).
    if bond_releasable(
        p.bond_state.to_rules(),
        p.bond_epoch,
        tree.epoch,
        p.case.is_some(),
        p.silent_since,
    ) {
        let poster_id = p.guard.or(p.voucher).ok_or(MALFORMED)?;
        let mut poster = load_place(state, poster_id)?;
        let amt = p.bond.low();
        p.bond_state = BondStatus::Back;
        let next_st = PlaceStatus::from_rules(state_after_bond_end(p.state.to_rules()));
        if next_st != p.state {
            p.state = next_st;
            p.left_epoch = None;
        }
        poster.open = poster.open.checked_sub(1).ok_or(MALFORMED)?;
        save_place(state, tree, poster_id, &poster)?;
        money.bonds = Amount::from_u128(money.bonds.low().checked_sub(amt).ok_or(MALFORMED)?);
        if amt > 0 {
            said.pays_out(q.mine(&mine.me, &cfg.asset)?, amt, To::Account { owner: poster.who });
        }
        changed = true;
    }

    // Sync `sets/counted` and `sets/tenured` (§1.5, §3.3.1 rule 2, §6.4).
    if sync_sets(state, tree, place, &p, q.at_ms)? {
        changed = true;
    }

    if !changed {
        return Err(NOTHING_TO_DO);
    }
    save_place(state, tree, place, &p)?;
    state.set(MONEY_KEY, money)?;
    state.set(TREE_KEY, tree)?;
    Ok(said)
}

fn handle_leave(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    tree: &mut TreeState,
    place: u32,
) -> Result<Word, No> {
    let mut p = load_place(state, place)?;
    let mut said = yes();
    if !q.speaks(&p.who, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }
    let tr = transition_place(p.state.to_rules(), p.case.is_some(), PlaceEvent::Leave)
        .ok_or(CANNOT_LEAVE)?;
    if p.state == PlaceStatus::Lapsed {
        // §3.3.1 rule 4: `leave` of a lapsed place only takes it out of `admitted`; it stays lapsed.
        let ak = set_admitted_key(&p.key);
        if !state.has(&ak) {
            return Err(NOTHING_TO_DO);
        }
        drop_all_sets(state, tree, place, &p.key)?;
        state.set(TREE_KEY, tree)?;
        return Ok(said);
    }
    p.state = PlaceStatus::from_rules(tr.next_state);
    p.left_epoch = Some(tree.epoch);
    adjust_filling(state, tree, &mut p, tr.filling_delta)?;
    drop_all_sets(state, tree, place, &p.key)?;
    // §3.3.1 rule 4 & Law 3: `who/<who>` and `key/<key>` stay bound to this place for life.
    save_place(state, tree, place, &p)?;
    state.set(TREE_KEY, tree)?;
    Ok(said)
}

fn handle_return(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    tree: &mut TreeState,
    place: u32,
) -> Result<Word, No> {
    let mut p = load_place(state, place)?;
    let mut said = yes();
    if !q.speaks(&p.who, mine, &mut said) || !q.speaks(&p.key, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }
    let res = return_place(
        p.state.to_rules(),
        p.case.is_some(),
        p.silent_since,
        p.left_epoch,
        p.epoch,
        p.bond_state.to_rules(),
        p.bond_epoch,
        p.barred_until,
        p.penalized_until,
        tree.epoch,
    )
    .ok_or(CANNOT_RETURN)?;

    p.state = PlaceStatus::from_rules(res.next_state);
    p.left_epoch = None;
    p.epoch = res.epoch;
    p.bond_epoch = res.bond_epoch;
    p.barred_until = res.barred_until;
    p.penalized_until = res.penalized_until;

    adjust_filling(state, tree, &mut p, res.filling_delta)?;
    let ak = set_admitted_key(&p.key);
    if !state.has(&ak) {
        set_row(
            state,
            tree,
            &ak,
            &SetEntry { place, since_minute: p.admitted_minute },
        )?;
    }
    save_place(state, tree, place, &p)?;
    state.set(TREE_KEY, tree)?;
    Ok(said)
}

fn handle_mark(
    state: &mut State,
    tree: &mut TreeState,
    money: &mut MoneyState,
    place: u32,
) -> Result<Word, No> {
    let mut p = load_place(state, place)?;
    if p.voucher.is_none()
        || p.state == PlaceStatus::Struck
        || (p.state == PlaceStatus::Left && p.bond_state != BondStatus::Held)
    {
        return Err(NOT_ORPHAN);
    }
    if p.confirmed {
        return Err(ALREADY_CONFIRMED);
    }
    let poster_id = p.guard.or(p.voucher).ok_or(NOT_ORPHAN)?;
    let poster = load_place(state, poster_id)?;
    if !child_bond_to_pool(poster.state.to_rules(), poster.complicit) {
        return Err(NOT_ORPHAN);
    }

    let mut changed = false;
    if !p.orphan {
        p.orphan = true;
        drop_counted_and_tenured(state, tree, place, &p.key)?;
        changed = true;
    }
    if slash_bad_poster_bond(state, tree, money, &mut p)? {
        changed = true;
    }
    if !changed {
        return Err(NOTHING_TO_DO);
    }
    save_place(state, tree, place, &p)?;
    state.set(MONEY_KEY, money)?;
    state.set(TREE_KEY, tree)?;
    Ok(yes())
}

#[allow(clippy::too_many_arguments)]
fn handle_adopt(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    place: u32,
    guard: u32,
    pays: Amount,
) -> Result<Word, No> {
    if place == guard || !pays.is_u128() {
        return Err(MALFORMED);
    }
    let mut p = load_place(state, place)?;
    if matches!(p.state, PlaceStatus::Left | PlaceStatus::Struck) {
        return Err(NOT_ORPHAN);
    }
    let g = load_place(state, guard)?;
    let mut said = yes();
    if !q.speaks(&g.who, mine, &mut said) || !q.speaks(&p.who, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }
    if !is_effectively_orphan(state, &p)? {
        return Err(NOT_ORPHAN);
    }
    let g_orphan = is_effectively_orphan(state, &g)?;
    if !can_vouch(
        g.state.to_rules(),
        g.epoch,
        tree.epoch,
        g.voucher.is_none(),
        g.case.is_some(),
        g_orphan,
        g.barred_until,
    ) {
        return Err(CANNOT_VOUCH);
    }

    let min_bond = bond_of(cfg.base.low()).ok_or(OVERFLOW)?;
    if pays.low() < min_bond {
        return Err(PAYS_TOO_LOW);
    }
    if incoming_signer_gives(q, &mine.me, &cfg.asset)? > pays.low() {
        return Err(OVERPAID);
    }

    // If the old struck/complicit poster's bond was not yet slashed by `mark`, slash it first.
    let _ = slash_bad_poster_bond(state, tree, money, &mut p)?;

    let new_bond = pays.low();
    let next_bonds = money.bonds.low().checked_add(new_bond).ok_or(OVERFLOW)?;
    let _ = next_bonds
        .checked_add(money.deposits.low())
        .and_then(|s| s.checked_add(money.pool.low()))
        .ok_or(OVERFLOW)?;

    // Re-load guard in case `slash_bad_poster_bond` modified state.
    let mut g = load_place(state, guard)?;
    g.open = g.open.checked_add(1).ok_or(OVERFLOW)?;
    save_place(state, tree, guard, &g)?;

    p.guard = Some(guard);
    p.bond = Amount::from_u128(new_bond);
    p.bond_state = BondStatus::Held;
    p.bond_epoch = tree.epoch;
    p.orphan = false;
    p.confirmed = false;
    let _ = sync_sets(state, tree, place, &p, q.at_ms)?;
    save_place(state, tree, place, &p)?;

    money.bonds = Amount::from_u128(next_bonds);
    state.set(MONEY_KEY, money)?;
    state.set(TREE_KEY, tree)?;
    said.want(mine.me, cfg.asset, new_bond);
    Ok(said)
}

fn handle_fund(
    q: &Question,
    mine: &Mine,
    cfg: &Config,
    state: &mut State,
    money: &mut MoneyState,
    amount: Amount,
) -> Result<Word, No> {
    if !amount.is_u128() || amount == Amount::ZERO {
        return Err(MALFORMED);
    }
    let next_pool = money.pool.low().checked_add(amount.low()).ok_or(OVERFLOW)?;
    let new_total = money
        .bonds
        .low()
        .checked_add(money.deposits.low())
        .and_then(|s| s.checked_add(next_pool))
        .ok_or(OVERFLOW)?;
    // §3.2: ask the book to keep `bonds + deposits + pool + amount` instead of demanding a new payment,
    // so both uncounted balances (e.g. from an account program) and concurrent payments are captured.
    let _ = q.mine(&mine.me, &cfg.asset)?;
    money.pool = Amount::from_u128(next_pool);
    state.set(MONEY_KEY, money)?;
    let mut said = yes();
    said.keep(cfg.asset, new_total);
    Ok(said)
}

fn handle_spill(
    q: &Question,
    mine: &Mine,
    cfg: &Config,
    state: &mut State,
    money: &mut MoneyState,
) -> Result<Word, No> {
    if money.pool.low() <= cfg.pool_most.low() {
        return Err(NOTHING_TO_DO);
    }
    let excess_pool = money.pool.low() - cfg.pool_most.low();
    let to = match &cfg.sink {
        Sink::Account { owner } => To::Account { owner: *owner },
        Sink::Destroy {} => To::Supply { unit: None, resource_id: cfg.asset },
    };
    let mut said = yes();
    said.pays_out(q.mine(&mine.me, &cfg.asset)?, excess_pool, to);
    money.pool = cfg.pool_most;
    state.set(MONEY_KEY, money)?;
    Ok(said)
}

#[allow(clippy::too_many_arguments)]
fn handle_challenge(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    place: u32,
    ground: Ground,
    text: Id,
    payer: Id,
    by: Challenger,
    pays: Amount,
) -> Result<Word, No> {
    if !pays.is_u128() {
        return Err(MALFORMED);
    }
    let mut target = load_place(state, place)?;
    if !can_challenge(target.state.to_rules(), target.bond_state.to_rules(), target.case.is_some()) {
        return Err(CANNOT_CHALLENGE);
    }
    // §3.3.1 rule 4 & §4.1: `double` may name any earlier place (< place), including Left and Struck.
    if let Ground::Double { other } = ground {
        if other >= place {
            return Err(MALFORMED);
        }
        let _ = load_place(state, other)?;
    }

    let mut said = yes();
    if !q.speaks(&payer, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }

    let mult = if tree.epoch < target.cleared_until {
        COOLING_DEPOSIT_MULTIPLE
    } else {
        DEPOSIT_MULTIPLE
    };
    let min_dep = cfg.base.low().checked_mul(mult).ok_or(OVERFLOW)?;
    if pays.low() < min_dep {
        return Err(DEPOSIT_TOO_LOW);
    }
    if incoming_signer_gives(q, &mine.me, &cfg.asset)? > pays.low() {
        return Err(OVERPAID);
    }
    let dep = pays.low();

    let named_challenger = match by {
        Challenger::Named { place: by_place } => {
            if by_place == place {
                return Err(MALFORMED);
            }
            let mut ch = load_place(state, by_place)?;
            if !q.speaks(&ch.who, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            let ch_orphan = is_effectively_orphan(state, &ch)?;
            if !is_counted(
                ch.state.to_rules(),
                ch.epoch,
                tree.epoch,
                ch.voucher.is_none(),
                ch_orphan,
                ch.penalized_until,
            ) {
                return Err(NOT_COUNTED);
            }
            if ch.open_challenges >= MAX_OPEN_CHALLENGES {
                return Err(TOO_MANY_CHALLENGES);
            }
            ch.open_challenges += 1;
            save_place(state, tree, by_place, &ch)?;
            Some(by_place)
        }
        Challenger::Zk { slot } => {
            let zk_cfg = cfg.zk.as_ref().ok_or(ZK_DISABLED)?;
            if slot >= MAX_ZK_SLOTS {
                return Err(TOO_MANY_CHALLENGES);
            }
            let expected_scope = challenge_scope(&mine.me, tree.epoch, slot);
            let expected_purpose = challenge_purpose(place, &ground, &text, &payer);
            let part = q.shown.iter().find(|p| p.zk.is_some()).ok_or(BAD_ZK)?;
            let zk = part.zk.as_ref().ok_or(BAD_ZK)?;
            if part.of != zk_cfg.of {
                return Err(BAD_ZK);
            }
            let through_ms = part.through_ms.ok_or(BAD_ZK)?;
            if q.at_ms > through_ms.saturating_add(zk_cfg.max_root_age_ms) {
                return Err(OLD_ZK_ROOT);
            }
            if zk.verifier != zk_cfg.verifier
                || zk.shape.as_ref() != "lasting"
                || zk.anchor_path != zk_cfg.anchor_path
                || zk.cohorts_mask.count_ones() != 1
                || zk.cohorts_mask != zk_cfg.counted_cohort_mask
                || zk.scope != expected_scope
                || zk.purpose.as_ref() != expected_purpose.as_slice()
                || zk.mark == [0u8; 32]
            {
                return Err(BAD_ZK);
            }
            // Validate both U-B age-bound fields (0xffff_ffff = not asked, else <= validAtMinute).
            if zk.secret_before_minute > ZK_NOT_ASKED
                || zk.member_since_max_minute > ZK_NOT_ASKED
                || (zk.secret_before_minute < ZK_NOT_ASKED && zk.secret_before_minute > zk.valid_at_minute)
                || (zk.member_since_max_minute < ZK_NOT_ASKED && zk.member_since_max_minute > zk.valid_at_minute)
            {
                return Err(BAD_ZK);
            }
            let mk = mark_key(&zk.mark);
            if state.has(&mk) {
                return Err(MARK_USED);
            }
            let epoch = tree.epoch;
            set_row(state, tree, &mk, &epoch)?;
            None
        }
    };

    let cid = challenge_case_id(&q.tx, place);
    let ck = case_key(&cid);
    if state.has(&ck) || state.has(&taken_key(&cid)) {
        return Err(ALREADY_TAKEN);
    }

    let next_deposits = money.deposits.low().checked_add(dep).ok_or(OVERFLOW)?;
    let _ = money
        .bonds
        .low()
        .checked_add(next_deposits)
        .and_then(|s| s.checked_add(money.pool.low()))
        .ok_or(OVERFLOW)?;

    let rec = CaseRecord {
        text: Some(text),
        payer: Some(payer),
        place,
        ground,
        deposit: Amount::from_u128(dep),
        appealed: false,
        opened_ms: q.at_ms,
        reported: true,
        challenger: named_challenger,
    };
    target.case = Some(cid);
    save_place(state, tree, place, &target)?;
    set_row(state, tree, &ck, &rec)?;
    money.deposits = Amount::from_u128(next_deposits);
    state.set(MONEY_KEY, money)?;
    state.set(TREE_KEY, tree)?;
    said.want(mine.me, cfg.asset, dep);
    Ok(said)
}

#[allow(clippy::too_many_arguments)]
fn handle_appeal(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    case: Id,
    pays: Amount,
) -> Result<Word, No> {
    if !pays.is_u128() {
        return Err(MALFORMED);
    }
    let ck = case_key(&case);
    let mut case_rec = state.get::<CaseRecord>(&ck)?.ok_or(NO_CASE)?;
    let payer = case_rec.payer.ok_or(NOT_ALLOWED)?;
    let mut said = yes();
    if !q.speaks(&payer, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }
    if case_rec.appealed {
        return Err(ALREADY_APPEALED);
    }

    let suffix = [
        PathStep::Text { value: "first".into() },
        PathStep::Bytes { value: case.as_slice().into() },
    ];
    let (first, through_ms): (ShownFirstDecision, u64) =
        read_judge_row(q, &cfg.judge, tree, &suffix)?;
    if through_ms < case_rec.opened_ms {
        return Err(STALE_ROOT);
    }
    if through_ms < first.decided_ms {
        return Err(NOT_FINAL);
    }
    if first.place != case_rec.place {
        return Err(CASE_MISMATCH);
    }
    if !matches!(first.outcome, VerdictOutcome::Stays) {
        return Err(BAD_VERDICT);
    }
    if q.at_ms > first.appeal_until_ms {
        return Err(TOO_LATE);
    }

    let min_appeal = cfg.base.low().checked_mul(APPEAL_DEPOSIT_MULTIPLE).ok_or(OVERFLOW)?;
    if pays.low() < min_appeal {
        return Err(DEPOSIT_TOO_LOW);
    }
    if incoming_signer_gives(q, &mine.me, &cfg.asset)? > pays.low() {
        return Err(OVERPAID);
    }

    let added = pays.low();
    let new_case_dep = case_rec.deposit.low().checked_add(added).ok_or(OVERFLOW)?;
    let next_deposits = money.deposits.low().checked_add(added).ok_or(OVERFLOW)?;
    let _ = money
        .bonds
        .low()
        .checked_add(next_deposits)
        .and_then(|s| s.checked_add(money.pool.low()))
        .ok_or(OVERFLOW)?;

    case_rec.deposit = Amount::from_u128(new_case_dep);
    case_rec.appealed = true;
    set_row(state, tree, &ck, &case_rec)?;
    money.deposits = Amount::from_u128(next_deposits);
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(MONEY_KEY, money)?;
    state.set(TREE_KEY, tree)?;
    said.want(mine.me, cfg.asset, added);
    Ok(said)
}

fn handle_inspect(
    q: &Question,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    case: Id,
) -> Result<Word, No> {
    let ck = case_key(&case);
    if state.has(&ck) || state.has(&taken_key(&case)) {
        return Err(ALREADY_TAKEN);
    }
    let suffix = [
        PathStep::Text { value: "inspect".into() },
        PathStep::Bytes { value: case.as_slice().into() },
    ];
    let (insp, through_ms): (ShownInspect, u64) = read_judge_row(q, &cfg.judge, tree, &suffix)?;
    if through_ms < insp.issued_ms {
        return Err(NOT_FINAL);
    }
    let mut target = load_place(state, insp.place)?;
    if !can_challenge(target.state.to_rules(), target.bond_state.to_rules(), target.case.is_some()) {
        return Err(CANNOT_CHALLENGE);
    }
    if let Ground::Double { other } = insp.ground {
        if other >= insp.place {
            return Err(MALFORMED);
        }
        let _ = load_place(state, other)?;
    }

    let rec = CaseRecord {
        text: None,
        payer: None,
        place: insp.place,
        ground: insp.ground,
        deposit: Amount::ZERO,
        appealed: false,
        opened_ms: q.at_ms,
        reported: false,
        challenger: None,
    };
    target.case = Some(case);
    save_place(state, tree, insp.place, &target)?;
    set_row(state, tree, &ck, &rec)?;
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(TREE_KEY, tree)?;
    Ok(yes())
}

#[allow(clippy::too_many_arguments)]
fn handle_verdict(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    case: Id,
) -> Result<Word, No> {
    let tk = taken_key(&case);
    if state.has(&tk) {
        return Err(ALREADY_TAKEN);
    }
    let ck = case_key(&case);
    let case_rec = state.get::<CaseRecord>(&ck)?.ok_or(NO_CASE)?;
    let suffix = [
        PathStep::Text { value: "cases".into() },
        PathStep::Bytes { value: case.as_slice().into() },
    ];
    let (v, through_ms): (ShownVerdict, u64) = read_judge_row(q, &cfg.judge, tree, &suffix)?;
    if v.round != 1 && v.round != 2 {
        return Err(MALFORMED);
    }
    if case_rec.appealed && v.round != 2 {
        return Err(BAD_VERDICT);
    }
    if through_ms < case_rec.opened_ms {
        return Err(STALE_ROOT);
    }
    if through_ms < v.final_ms || q.at_ms < v.final_ms {
        return Err(NOT_FINAL);
    }
    if v.place != case_rec.place || v.ground != case_rec.ground {
        return Err(CASE_MISMATCH);
    }
    if v.frivolous && !matches!(v.outcome, VerdictOutcome::Stays) {
        return Err(MALFORMED);
    }

    let place_id = case_rec.place;
    let mut target = load_place(state, place_id)?;
    if target.case != Some(case) {
        return Err(CASE_MISMATCH);
    }
    target.case = None;

    if let Some(ch_id) = case_rec.challenger {
        let mut ch = load_place(state, ch_id)?;
        ch.open_challenges = ch.open_challenges.checked_sub(1).ok_or(MALFORMED)?;
        save_place(state, tree, ch_id, &ch)?;
    }

    let mut said = yes();
    let mut my_source: Option<u32> = None;
    let mut pay_out = |said: &mut Word, amt: u128, to: Id| -> Result<(), No> {
        if amt == 0 {
            return Ok(());
        }
        let src = match my_source {
            Some(i) => i,
            None => {
                let i = q.mine(&mine.me, &cfg.asset)?;
                my_source = Some(i);
                i
            }
        };
        said.pays_out(src, amt, To::Account { owner: to });
        Ok(())
    };

    // Settle combined challenge + appeal deposit with one fate (§4.1, §4.2).
    let dep = case_rec.deposit.low();
    if dep > 0 {
        let dep_outcome = match v.outcome {
            VerdictOutcome::Struck => DepositOutcome::Upheld,
            VerdictOutcome::Stays if v.frivolous => DepositOutcome::Frivolous,
            VerdictOutcome::Stays | VerdictOutcome::Silent | VerdictOutcome::Answered => {
                DepositOutcome::Reasonable
            }
        };
        let ds = deposit(dep_outcome, dep);
        money.deposits = Amount::from_u128(money.deposits.low().checked_sub(dep).ok_or(MALFORMED)?);
        money.pool = Amount::from_u128(money.pool.low().checked_add(ds.pool).ok_or(OVERFLOW)?);
        if ds.challenger > 0 {
            let payer = case_rec.payer.ok_or(MALFORMED)?;
            pay_out(&mut said, ds.challenger, payer)?;
        }
        if ds.challenged > 0 {
            pay_out(&mut said, ds.challenged, target.who)?;
        }
    }

    match v.outcome {
        VerdictOutcome::Struck => {
            let tr = transition_place(target.state.to_rules(), false, PlaceEvent::Struck)
                .ok_or(MALFORMED)?;
            target.state = PlaceStatus::from_rules(tr.next_state);
            target.left_epoch = None;
            target.silent_since = apply_silence(target.silent_since, tr.silence_action, tree.epoch);

            // Apply filling delta BEFORE loading sponsor/earlier so ancestor `size` is never overwritten.
            adjust_filling(state, tree, &mut target, tr.filling_delta)?;

            // Out of all sets; `who/` and `key/` stay bound to this place for life (§3.3.1 rule 4, Law 3).
            drop_all_sets(state, tree, place_id, &target.key)?;

            // Slash target's own bond (single reporter reward only if still Held; §3.3, §3.3.1 rule 6).
            let own_was_held = target.bond_state == BondStatus::Held;
            let own_bond = target.bond.low();
            let shares = slash_held(own_bond, target.bond_state.to_rules(), case_rec.reported);
            if own_was_held {
                target.bond_state = BondStatus::Slashed;
                money.bonds =
                    Amount::from_u128(money.bonds.low().checked_sub(own_bond).ok_or(MALFORMED)?);
                money.pool =
                    Amount::from_u128(money.pool.low().checked_add(shares.pool).ok_or(OVERFLOW)?);
                if shares.reporter > 0 {
                    let payer = case_rec.payer.ok_or(MALFORMED)?;
                    pay_out(&mut said, shares.reporter, payer)?;
                }
            }
            let sponsor_opt = target.guard.or(target.voucher);
            save_place(state, tree, place_id, &target)?;

            // Apply sponsor open-bond decrement & voucher penalty (§3.3).
            if let Some(sponsor_id) = sponsor_opt {
                let mut sponsor = load_place(state, sponsor_id)?;
                if own_was_held {
                    sponsor.open = sponsor.open.checked_sub(1).ok_or(MALFORMED)?;
                }
                let vp = voucher_penalty(
                    v.voucher.to_rules(),
                    tree.epoch,
                    sponsor.barred_until,
                    sponsor.penalized_until,
                );
                sponsor.barred_until = vp.barred_until;
                sponsor.penalized_until = vp.out_of_sets_until;
                if matches!(v.voucher, VoucherTag::Complicit) {
                    // Half of sponsor's own held bond is taken once, by the first `complicit` finding (§3.3).
                    let first_finding = !sponsor.complicit;
                    sponsor.complicit = true;
                    drop_counted_and_tenured(state, tree, sponsor_id, &sponsor.key)?;
                    if first_finding
                        && vp.penalize_parent_voucher
                        && sponsor.bond_state == BondStatus::Held
                    {
                        let (to_pool, remaining) = complicit_parent_slash(sponsor.bond.low());
                        sponsor.bond = Amount::from_u128(remaining);
                        money.bonds = Amount::from_u128(
                            money.bonds.low().checked_sub(to_pool).ok_or(MALFORMED)?,
                        );
                        money.pool = Amount::from_u128(
                            money.pool.low().checked_add(to_pool).ok_or(OVERFLOW)?,
                        );
                    }
                }
                save_place(state, tree, sponsor_id, &sponsor)?;
            }

            // Two accounts of one person (§3.3): earlier stays as it is; if not struck, barred & out of sets 13 epochs.
            if let Ground::Double { other } = case_rec.ground {
                let mut earlier = load_place(state, other)?;
                if earlier.state != PlaceStatus::Struck {
                    let (new_bar, new_out) = double_earlier_penalty(
                        tree.epoch,
                        earlier.barred_until,
                        earlier.penalized_until,
                    );
                    earlier.barred_until = new_bar;
                    earlier.penalized_until = new_out;
                    drop_counted_and_tenured(state, tree, other, &earlier.key)?;
                    save_place(state, tree, other, &earlier)?;
                }
            }
        }
        VerdictOutcome::Stays => {
            let tr = transition_place(target.state.to_rules(), false, PlaceEvent::Stays)
                .ok_or(MALFORMED)?;
            target.state = PlaceStatus::from_rules(tr.next_state);
            target.silent_since = apply_silence(target.silent_since, tr.silence_action, tree.epoch);
            if target.state != PlaceStatus::Left {
                target.cleared_until =
                    target.cleared_until.max(tree.epoch.saturating_add(COOLING_EPOCHS));
                if is_effectively_orphan(state, &target)? {
                    let _ = slash_bad_poster_bond(state, tree, money, &mut target)?;
                    target.orphan = false;
                    target.confirmed = true;
                }
                if matches!(case_rec.ground, Ground::Name {}) {
                    if let Some(new_card) = v.card {
                        target.card = new_card;
                    }
                }
                let _ = sync_sets(state, tree, place_id, &target, q.at_ms)?;
            }
            save_place(state, tree, place_id, &target)?;
        }
        VerdictOutcome::Silent => {
            // A lapsed place has been silent to the end already and its bond is gone: the verdict only
            // closes the case. Refusing it would leave the case, and the deposit, waiting for `expire`.
            if target.state != PlaceStatus::Lapsed {
                let tr = transition_place(target.state.to_rules(), false, PlaceEvent::Silent)
                    .ok_or(MALFORMED)?;
                target.state = PlaceStatus::from_rules(tr.next_state);
                target.silent_since =
                    apply_silence(target.silent_since, tr.silence_action, tree.epoch);
                drop_counted_and_tenured(state, tree, place_id, &target.key)?;
            }
            save_place(state, tree, place_id, &target)?;
        }
        VerdictOutcome::Answered => {
            // §3.3.1 rule 4: `answered` brings both `Lapsed` and `Left` places back to `Live` at once.
            let tr = transition_place(target.state.to_rules(), false, PlaceEvent::Answered)
                .ok_or(CANNOT_ANSWER)?;
            target.state = PlaceStatus::from_rules(tr.next_state);
            target.left_epoch = None;
            target.silent_since = apply_silence(target.silent_since, tr.silence_action, tree.epoch);
            adjust_filling(state, tree, &mut target, tr.filling_delta)?;
            if is_effectively_orphan(state, &target)? {
                let _ = slash_bad_poster_bond(state, tree, money, &mut target)?;
                target.orphan = false;
                target.confirmed = true;
            }
            let ak = set_admitted_key(&target.key);
            if !state.has(&ak) {
                set_row(
                    state,
                    tree,
                    &ak,
                    &SetEntry { place: place_id, since_minute: target.admitted_minute },
                )?;
            }
            let _ = sync_sets(state, tree, place_id, &target, q.at_ms)?;
            save_place(state, tree, place_id, &target)?;
        }
    }

    drop_row(state, tree, &ck)?;
    set_row(state, tree, &tk, &q.at_ms)?;
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(TREE_KEY, tree)?;
    state.set(MONEY_KEY, money)?;
    Ok(said)
}

#[allow(clippy::too_many_arguments)]
fn handle_pay(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    case: Id,
    to: Id,
) -> Result<Word, No> {
    let pk = paid_key(&case, &to);
    if state.has(&pk) {
        return Err(ALREADY_PAID);
    }
    let suffix = [
        PathStep::Text { value: "pay".into() },
        PathStep::Bytes { value: case.as_slice().into() },
        PathStep::Bytes { value: to.as_slice().into() },
    ];
    let (sp, through_ms): (ShownPay, u64) = read_judge_row(q, &cfg.judge, tree, &suffix)?;
    if sp.case != case || sp.to != to || !sp.amount.is_u128() || sp.amount == Amount::ZERO {
        return Err(CASE_MISMATCH);
    }
    let cap = match sp.role {
        PayRole::Inspector => cfg.pay.inspector,
        PayRole::Juror => cfg.pay.juror,
        PayRole::Random => cfg.pay.random,
    };
    if sp.amount > cap {
        return Err(PAY_OVER_CAP);
    }
    let amt = sp.amount.low();
    if money.pool.low() < amt {
        return Err(POOL_SHORT);
    }
    money.pool = Amount::from_u128(money.pool.low() - amt);

    let mut said = yes();
    said.pays_out(q.mine(&mine.me, &cfg.asset)?, amt, To::Account { owner: to });
    set_row(state, tree, &pk, &sp.amount)?;
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(TREE_KEY, tree)?;
    state.set(MONEY_KEY, money)?;
    Ok(said)
}

fn handle_expire(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    case: Id,
) -> Result<Word, No> {
    let ck = case_key(&case);
    let case_rec = state.get::<CaseRecord>(&ck)?.ok_or(NO_CASE)?;
    if q.at_ms < case_rec.opened_ms.saturating_add(EXPIRE_MS) {
        return Err(TOO_EARLY);
    }
    let mut target = load_place(state, case_rec.place)?;
    if target.case != Some(case) {
        return Err(CASE_MISMATCH);
    }
    target.case = None;
    save_place(state, tree, case_rec.place, &target)?;

    if let Some(ch_id) = case_rec.challenger {
        let mut ch = load_place(state, ch_id)?;
        ch.open_challenges = ch.open_challenges.checked_sub(1).ok_or(MALFORMED)?;
        save_place(state, tree, ch_id, &ch)?;
    }

    let mut said = yes();
    let dep = case_rec.deposit.low();
    if dep > 0 {
        let ds = deposit(DepositOutcome::Expired, dep);
        money.deposits = Amount::from_u128(money.deposits.low().checked_sub(dep).ok_or(MALFORMED)?);
        let payer = case_rec.payer.ok_or(MALFORMED)?;
        said.pays_out(q.mine(&mine.me, &cfg.asset)?, ds.challenger, To::Account { owner: payer });
    }
    drop_row(state, tree, &ck)?;
    set_row(state, tree, &taken_key(&case), &q.at_ms)?;
    state.set(MONEY_KEY, money)?;
    state.set(TREE_KEY, tree)?;
    Ok(said)
}

#[allow(clippy::too_many_arguments)]
fn handle_rekey(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &mut TreeState,
    money: &mut MoneyState,
    case: Id,
    place: u32,
    new_who: Id,
    new_key: Id,
) -> Result<Word, No> {
    let rk = rekeyed_key(&case);
    if state.has(&rk) {
        return Err(ALREADY_TAKEN);
    }
    let mut said = yes();
    if !q.speaks(&new_who, mine, &mut said) || !q.speaks(&new_key, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }
    let suffix = [
        PathStep::Text { value: "cases".into() },
        PathStep::Bytes { value: case.as_slice().into() },
    ];
    let (v, through_ms): (ShownVerdict, u64) = read_judge_row(q, &cfg.judge, tree, &suffix)?;
    if v.round != 1 && v.round != 2 {
        return Err(MALFORMED);
    }
    if through_ms < v.final_ms || q.at_ms < v.final_ms {
        return Err(NOT_FINAL);
    }
    if !matches!(v.outcome, VerdictOutcome::Answered) {
        return Err(BAD_VERDICT);
    }
    if v.place != place {
        return Err(CASE_MISMATCH);
    }
    if v.new_who != Some(new_who) || v.new_key != Some(new_key) {
        return Err(KEY_MISMATCH);
    }

    let mut p = load_place(state, place)?;
    if !can_rekey(p.state.to_rules()) {
        return Err(CANNOT_REKEY);
    }
    if state.get::<u32>(&who_key(&new_who))?.is_some_and(|owner| owner != place) {
        return Err(WHO_TAKEN);
    }
    if state.get::<u32>(&key_key(&new_key))?.is_some_and(|owner| owner != place) {
        return Err(KEY_TAKEN);
    }

    // Move identity mappings and set rows from old keys to new keys (Law 3).
    if state.get::<u32>(&who_key(&p.who))? == Some(place) {
        drop_row(state, tree, &who_key(&p.who))?;
    }
    if state.get::<u32>(&key_key(&p.key))? == Some(place) {
        drop_row(state, tree, &key_key(&p.key))?;
        drop_all_sets(state, tree, place, &p.key)?;
    }

    p.who = new_who;
    p.key = new_key;
    if p.state != PlaceStatus::Live {
        let tr = transition_place(p.state.to_rules(), false, PlaceEvent::Answered)
            .ok_or(CANNOT_REKEY)?;
        p.state = PlaceStatus::from_rules(tr.next_state);
        p.left_epoch = None;
        p.silent_since = apply_silence(p.silent_since, tr.silence_action, tree.epoch);
        adjust_filling(state, tree, &mut p, tr.filling_delta)?;
    } else {
        p.left_epoch = None;
        p.silent_since = None;
    }
    if is_effectively_orphan(state, &p)? {
        let _ = slash_bad_poster_bond(state, tree, money, &mut p)?;
        p.orphan = false;
        p.confirmed = true;
    }

    // If this recovery answered an open deposit-free inspection case on `place`, close it cleanly.
    if p.case == Some(case) {
        let ck = case_key(&case);
        if let Some(case_rec) = state.get::<CaseRecord>(&ck)? {
            if case_rec.deposit == Amount::ZERO && case_rec.challenger.is_none() {
                p.case = None;
                drop_row(state, tree, &ck)?;
                set_row(state, tree, &taken_key(&case), &q.at_ms)?;
            }
        }
    }

    set_row(state, tree, &who_key(&new_who), &place)?;
    set_row(state, tree, &key_key(&new_key), &place)?;
    set_row(
        state,
        tree,
        &set_admitted_key(&new_key),
        &SetEntry { place, since_minute: p.admitted_minute },
    )?;
    let _ = sync_sets(state, tree, place, &p, q.at_ms)?;
    save_place(state, tree, place, &p)?;
    set_row(state, tree, &rk, &q.at_ms)?;
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(TREE_KEY, tree)?;
    state.set(MONEY_KEY, money)?;
    Ok(said)
}

/// Record decision `n` as `void`, advance `tree.last_decision` so later decisions are never blocked (§6.4).
fn mark_decision_void(
    state: &mut State,
    tree: &mut TreeState,
    n: u32,
    through_ms: u64,
) -> Result<Word, No> {
    set_row(state, tree, &decided_key(n), &DecisionStatus::Void)?;
    tree.last_decision = n;
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(TREE_KEY, tree)?;
    Ok(yes())
}

/// Check whether a `ConfigPatch` is intrinsically void by its content and current `cfg.base` (§6.4).
fn is_config_patch_void(patch: &ConfigPatch, cfg: &Config, me: &Id) -> bool {
    if patch.clear_zk && patch.zk.is_some() {
        return true;
    }
    if let Some(new_base) = patch.base {
        if !new_base.is_u128() || new_base.low() == 0 || new_base.low() > MAX_BASE {
            return true;
        }
        let cur = cfg.base.low();
        let nb = new_base.low();
        if nb.saturating_mul(2) < cur || nb > cur.saturating_mul(2) {
            return true;
        }
    }
    if let Some(sink) = &patch.sink {
        if validate_sink(sink, me).is_err() {
            return true;
        }
    }
    if let Some(pool_most) = patch.pool_most {
        if !pool_most.is_u128() {
            return true;
        }
    }
    if let Some(pay) = &patch.pay {
        if validate_pay_caps(pay).is_err() {
            return true;
        }
    }
    if patch.config_notice_ms == Some(0) {
        return true;
    }
    if !patch.clear_zk {
        if let Some(zk) = &patch.zk {
            if validate_zk_config(zk).is_err() {
                return true;
            }
        }
    }
    if let Some(judge) = &patch.judge {
        if validate_judge(judge).is_err() {
            return true;
        }
    }
    false
}

fn handle_decide(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &mut Config,
    tree: &mut TreeState,
    n: u32,
) -> Result<Word, No> {
    let expected_n = tree.last_decision.checked_add(1).ok_or(OVERFLOW)?;
    if n != expected_n {
        return Err(WRONG_DECISION);
    }
    let suffix = [
        PathStep::Text { value: "decision".into() },
        PathStep::Bytes { value: n.to_be_bytes().as_slice().into() },
    ];
    let (raw, through_ms) = read_judge_raw(q, &cfg.judge, tree, &suffix)?;

    // Something that can't be read is void and uses up its number (§6.4).
    let Ok(d) = decode::<ShownDecision>(raw) else {
        return mark_decision_void(state, tree, n, through_ms);
    };

    if through_ms < d.decided_ms {
        return Err(NOT_FINAL);
    }
    let notice = match &d.what {
        DecisionWhat::Succeed { .. } => cfg.config_notice_ms.max(SUCCEED_NOTICE_MS),
        DecisionWhat::Config { .. } | DecisionWhat::Founder { .. } => cfg.config_notice_ms,
    };
    if q.at_ms < d.decided_ms.saturating_add(notice) {
        return Err(NOT_READY);
    }

    match d.what {
        DecisionWhat::Config { patch } => {
            // Void is decided by content and prior decisions alone; carried out whole or not at all (§6.4).
            if is_config_patch_void(&patch, cfg, &mine.me) {
                return mark_decision_void(state, tree, n, through_ms);
            }
            // Within 2x of current base, but outside 2x of epoch-start base -> not void, waits for next epoch (§6.4).
            if let Some(new_base) = patch.base {
                let start = cfg.base_epoch_start.low();
                let nb = new_base.low();
                if nb.saturating_mul(2) < start || nb > start.saturating_mul(2) {
                    return Err(BASE_STEP_TOO_LARGE);
                }
            }

            if let Some(new_base) = patch.base {
                cfg.base = new_base;
            }
            if let Some(sink) = patch.sink {
                cfg.sink = sink;
            }
            if let Some(pool_most) = patch.pool_most {
                cfg.pool_most = pool_most;
            }
            if let Some(pay) = patch.pay {
                cfg.pay = pay;
            }
            if let Some(new_notice) = patch.config_notice_ms {
                cfg.config_notice_ms = new_notice;
            }
            if patch.clear_zk {
                cfg.zk = None;
            } else if let Some(zk) = patch.zk {
                cfg.zk = Some(zk);
            }
            let mut judge_changed = false;
            if let Some(judge) = patch.judge {
                if judge != cfg.judge {
                    cfg.judge = judge;
                    judge_changed = true;
                }
            }

            set_row(state, tree, &decided_key(n), &DecisionStatus::Done)?;
            tree.last_decision = n;
            // If `judge` changes, the decision numbers go on under the new one (§6.4).
            tree.judge_through_ms = if judge_changed { 0 } else { tree.judge_through_ms.max(through_ms) };
            state.set(CONFIG_KEY, cfg)?;
            state.set(TREE_KEY, tree)?;
            Ok(yes())
        }
        DecisionWhat::Founder { founder } => {
            if founder.who == mine.me || founder.key == mine.me {
                return mark_decision_void(state, tree, n, through_ms);
            }
            let offer = FounderOffer {
                key: founder.key,
                card: founder.card,
                opening: false,
                until_epoch: tree.epoch.saturating_add(FOUNDER_CLAIM_EPOCHS),
            };
            set_row(state, tree, &founder_key(&founder.who), &offer)?;
            set_row(state, tree, &decided_key(n), &DecisionStatus::Done)?;
            tree.last_decision = n;
            tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
            state.set(TREE_KEY, tree)?;
            Ok(yes())
        }
        DecisionWhat::Succeed { next } => {
            if next == mine.me || state.has(&tried_key(&next)) {
                return mark_decision_void(state, tree, n, through_ms);
            }
            set_row(state, tree, &tried_key(&next), &n)?;
            set_row(state, tree, &decided_key(n), &DecisionStatus::Done)?;
            tree.last_decision = n;
            tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
            state.set(TREE_KEY, tree)?;
            state.set(CLOSING_KEY, &ClosingState { next, since_ms: q.at_ms })?;
            Ok(yes())
        }
    }
}

fn handle_found(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    tree: &mut TreeState,
    who: Id,
) -> Result<Word, No> {
    let fk = founder_key(&who);
    let offer = state.get::<FounderOffer>(&fk)?.ok_or(NOT_FOUND)?;
    if !founder_offer_open(offer.until_epoch, tree.epoch) {
        return Err(TOO_LATE);
    }
    if tree.next_branches as usize >= MAX_BRANCHES {
        return Err(TOO_DEEP);
    }
    if state.has(&who_key(&who)) {
        return Err(WHO_TAKEN);
    }
    if state.has(&key_key(&offer.key)) {
        return Err(KEY_TAKEN);
    }
    let mut said = yes();
    if !q.speaks(&who, mine, &mut said) || !q.speaks(&offer.key, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }

    let place_id = tree.places;
    let branch = tree.next_branches as u16;
    tree.places = place_id.checked_add(1).ok_or(OVERFLOW)?;
    tree.next_branches = tree.next_branches.checked_add(1).ok_or(OVERFLOW)?;

    let now_min = minute_of(q.at_ms);
    let founder = Place {
        fee: Amount::ZERO,
        key: offer.key,
        who,
        bond: Amount::ZERO,
        card: offer.card,
        case: None,
        open: 0,
        size: 1,
        depth: 1,
        epoch: tree.epoch,
        guard: None,
        state: PlaceStatus::Live,
        branch,
        orphan: false,
        voucher: None,
        bond_epoch: tree.epoch,
        bond_state: BondStatus::Back,
        complicit: false,
        confirmed: false,
        left_epoch: None,
        barred_until: 0,
        silent_since: None,
        cleared_until: 0,
        admitted_minute: now_min,
        open_challenges: 0,
        // Founders named in the opening are tenured at once; later ones after 13 epochs (§1.2, §6.4).
        opening_founder: offer.opening,
        penalized_until: 0,
    };
    save_place(state, tree, place_id, &founder)?;
    set_row(state, tree, &who_key(&who), &place_id)?;
    set_row(state, tree, &key_key(&offer.key), &place_id)?;
    let entry = SetEntry { place: place_id, since_minute: now_min };
    set_row(state, tree, &set_admitted_key(&offer.key), &entry)?;
    set_row(state, tree, &set_counted_key(&offer.key), &entry)?;
    if offer.opening {
        set_row(state, tree, &set_tenured_key(&offer.key), &entry)?;
    }

    let mut l1 = load_layer(state, &layer_key(1), tree.next_branches as usize)?;
    l1[usize::from(branch)] = 1;
    save_layer(state, tree, &layer_key(1), &l1)?;

    drop_row(state, tree, &fk)?;
    state.set(TREE_KEY, tree)?;
    Ok(said)
}

fn handle_release(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    closing: ClosingState,
) -> Result<Word, No> {
    let mut said = yes();
    // Successor must be asked before this contract in the same entry and agree to it (§6.4).
    if !q.speaks(&closing.next, mine, &mut said) {
        return Err(NOT_ALLOWED);
    }
    let cfg = state.get::<Config>(CONFIG_KEY)?.ok_or(MALFORMED)?;
    let money = state.get::<MoneyState>(MONEY_KEY)?.ok_or(MALFORMED)?;
    let total = money.total().ok_or(OVERFLOW)?;
    if total > 0 {
        said.pays_out(q.mine(&mine.me, &cfg.asset)?, total, To::Account { owner: closing.next });
    }
    state.drop(CLOSING_KEY);
    state.set(
        ENDED_KEY,
        &EndedState { at_ms: q.at_ms, next: closing.next, total: Amount::from_u128(total) },
    )?;
    Ok(said)
}

fn handle_resume(
    q: &Question,
    state: &mut State,
    closing: ClosingState,
) -> Result<Word, No> {
    if q.at_ms < closing.since_ms.saturating_add(RESUME_WAIT_MS) {
        return Err(TOO_EARLY);
    }
    state.drop(CLOSING_KEY);
    Ok(yes())
}

fn handle_import(
    mine: &Mine,
    state: &mut State,
    mut imp: ImportState,
    keys: Vec<Rc<[u8]>>,
) -> Result<Word, No> {
    if keys.is_empty() || keys.len() > MAX_IMPORT_BATCH {
        return Err(MALFORMED);
    }
    for k in keys {
        let key: &[u8] = &k;
        if key == CONFIG_KEY
            || key == TREE_KEY
            || key == MONEY_KEY
            || key == ENDED_KEY
            || key == IMPORTING_KEY
            || key == CLOSING_KEY
        {
            return Err(MALFORMED);
        }
        if state.has(key) {
            return Err(ALREADY_TAKEN);
        }
        let val = mine.read_bytes(&imp.from, key)?.ok_or(NOT_FOUND)?;
        state.set_bytes(key, val)?;
        imp.imported_rows = imp.imported_rows.checked_add(1).ok_or(OVERFLOW)?;
    }
    state.set(IMPORTING_KEY, &imp)?;
    Ok(yes())
}

fn handle_finish(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    imp: ImportState,
) -> Result<Word, No> {
    let cfg = state.get::<Config>(CONFIG_KEY)?.ok_or(MALFORMED)?;
    let tree = state.get::<TreeState>(TREE_KEY)?.ok_or(MALFORMED)?;
    let money = state.get::<MoneyState>(MONEY_KEY)?.ok_or(MALFORMED)?;
    if imp.imported_rows != tree.rows {
        return Err(NOT_READY);
    }
    // §6.4: one entry asks first `next`: `finish`, then the predecessor: `release`.
    let my_pos = q.asks.iter().position(|a| a.at == mine.me).ok_or(MALFORMED)?;
    let old_pos = q.asks.iter().position(|a| a.at == imp.from).ok_or(NOT_ALLOWED)?;
    if old_pos <= my_pos {
        return Err(NOT_ALLOWED);
    }
    let old_ask = &q.asks[old_pos];
    if old_ask.first.is_some() {
        return Err(NOT_ALLOWED);
    }
    let old_input = old_ask.input.as_deref().ok_or(NOT_ALLOWED)?;
    let old_wish: Wish = decode(old_input).map_err(|_| NOT_ALLOWED)?;
    if !matches!(old_wish, Wish::Release {}) {
        return Err(NOT_ALLOWED);
    }

    let total = money.total().ok_or(OVERFLOW)?;
    let mut said = yes();
    if total > 0 {
        let _ = q.mine(&mine.me, &cfg.asset)?;
        said.keep(cfg.asset, total);
    }
    said.agrees = Agrees::To { accounts: vec![imp.from] };
    state.drop(IMPORTING_KEY);
    Ok(said)
}

fn handle_prune_mark(state: &mut State, tree: &mut TreeState, mark: Id) -> Result<Word, No> {
    let mk = mark_key(&mark);
    let used_epoch = state.get::<u32>(&mk)?.ok_or(NOTHING_TO_DO)?;
    if used_epoch >= tree.epoch {
        return Err(TOO_EARLY);
    }
    drop_row(state, tree, &mk)?;
    state.set(TREE_KEY, tree)?;
    Ok(yes())
}
