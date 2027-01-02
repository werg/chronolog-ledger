//! Handlers for `begin` and every ask of the `admission` contract (§6.4, §3.2, §3.3, §3.3.1, §4, §5.4).
use crate::state::*;
use admission_rules::{
    admission_bond, apply_silence, bond_of, bond_releasable, can_challenge, can_rekey, can_vouch,
    child_bond_to_pool, complicit_parent_slash, deposit, double_earlier_penalty, epoch_of, excess,
    founder_offer_open, is_counted, price, return_place, silence_lapsed, slash_held,
    slash_other_bond, state_after_bond_end, transition_place, voucher_penalty, Ancestor,
    BondAction, DepositOutcome, PlaceEvent, APPEAL_DEPOSIT_MULTIPLE, COOLING_DEPOSIT_MULTIPLE,
    COOLING_EPOCHS, DEPOSIT_MULTIPLE, FOUNDER_CLAIM_EPOCHS, MAX_BASE, MAX_BRANCHES,
    MAX_CLOCK_AHEAD_MS, MAX_DEPTH,
};
use contract::{
    can_freeze, decode, encode, yes, Amount, Id, Look, Mine, No, PathStep, Question, Source,
    State, To, Word, WordExt, MALFORMED, MAX_VALUE_BYTES,
};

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

/// Initialize an identity tree, writing founder offers to be claimed via `found` and
/// the opening judge as `judge_offer` until `seat_judge` answers (§1.2, §6.4).
pub fn begin(o: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    if can_freeze(&o.asset) {
        return Err(CAN_BE_FROZEN);
    }
    validate_judge(&o.judge)?;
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

    // The judge of the opening is an offer until `seat_judge` answers (§6.4).
    let cfg = Config {
        zk: o.zk,
        pay: o.pay,
        base: o.base,
        sink: o.sink,
        asset: o.asset,
        judge: None,
        begun_ms: q.at_ms,
        epoch_ms: o.epoch_ms,
        pool_most: o.pool_most,
        config_notice_ms: o.config_notice_ms,
    };
    validate_whole_config(&cfg, &mine.me)?;
    let cfg_bytes = encode(&cfg);
    let seated_cfg = Config { judge: Some(o.judge.clone()), ..cfg.clone() };
    if cfg_bytes.len() > MAX_VALUE_BYTES
        || encode(&seated_cfg).len() > MAX_VALUE_BYTES
        || encode(&o.judge).len() > MAX_VALUE_BYTES
    {
        return Err(MALFORMED);
    }

    // Opening only names founders and offers the judge; each founder signs `found` within 2 epochs (§1.2, §6.4).
    let tree = initial_tree(o.base);
    for f in &o.founders {
        let offer = FounderOffer {
            key: f.key,
            card: f.card,
            opening: true,
            until_epoch: FOUNDER_CLAIM_EPOCHS,
        };
        state.set(&founder_key(&f.who), &offer)?;
    }
    state.set(JUDGE_OFFER_KEY, &o.judge)?;

    let money = MoneyState { pool: Amount::ZERO, bonds: Amount::ZERO, deposits: Amount::ZERO };
    state.set_bytes(CONFIG_KEY, &cfg_bytes)?;
    state.set(TREE_KEY, &tree)?;
    state.set(MONEY_KEY, &money)?;
    Ok(yes())
}

pub fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut cfg = state.get::<Config>(CONFIG_KEY)?.ok_or(MALFORMED)?;
    let mut tree = state.get::<TreeState>(TREE_KEY)?.ok_or(MALFORMED)?;
    let mut money = state.get::<MoneyState>(MONEY_KEY)?.ok_or(MALFORMED)?;

    if matches!(wish, Wish::Turn {}) {
        let now = epoch_of(cfg.begun_ms, cfg.epoch_ms, q.at_ms, tree.epoch);
        if now <= tree.epoch {
            return Err(EPOCH_NOT_MOVED);
        }
        run_turn(state, &cfg, &mut tree, now)?;
        return Ok(yes());
    }

    // Every other ask turns the epoch first if it has moved (§6.4).
    maybe_turn(state, &cfg, &mut tree, q.at_ms)?;

    match wish {
        Wish::Admit { pays, key, who, voucher, card } => {
            handle_admit(q, mine, state, &cfg, &mut tree, &mut money, voucher, who, key, card, pays)
        }
        Wish::Settle { place } => {
            handle_settle(q, mine, state, &cfg, &tree, &mut money, place)
        }
        Wish::Leave { place } => {
            handle_leave(q, mine, state, &tree, place)
        }
        Wish::Return { place } => {
            handle_return(q, mine, state, &tree, place)
        }
        Wish::Mark { place } => {
            handle_mark(state, &mut money, place)
        }
        Wish::Adopt { pays, guard, place } => {
            handle_adopt(q, mine, state, &cfg, &tree, &mut money, place, guard, pays)
        }
        Wish::Fund { amount } => {
            handle_fund(q, mine, &cfg, state, &mut money, amount)
        }
        Wish::Spill {} => {
            handle_spill(q, mine, &cfg, state, &mut money)
        }
        Wish::Challenge { pays, text, payer, place, ground, by } => {
            handle_challenge(q, mine, state, &cfg, &tree, &mut money, place, ground, text, payer, by, pays)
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
            handle_expire(q, mine, state, &cfg, &mut money, case)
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
        Wish::SeatJudge {} => {
            handle_seat_judge(q, mine, state, &mut cfg, &mut tree)
        }
        Wish::PruneMark { mark } => {
            handle_prune_mark(state, &tree, mark)
        }
        Wish::Turn {} => unreachable!(),
    }
}

/// Slash a held bond backed by a struck or complicit poster whole to the pool (§3.3.1 rules 4, 6–7).
/// If the backed place was `Left`, its ended bond turns it `Lapsed` so it cannot `return`.
/// Returns `true` iff a bond was slashed.
fn slash_bad_poster_bond(
    state: &mut State,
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
    save_place(state, poster_id, &poster)?;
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
    // Nobody is admitted before 7 founders have taken their places and the judge has answered (§6.4).
    if (tree.next_branches as usize) < MIN_FOUNDERS {
        return Err(TOO_FEW_FOUNDERS);
    }
    if cfg.judge.is_none() {
        return Err(NO_JUDGE);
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
        save_place(state, anc_id, &anc)?;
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
    save_place(state, place_id, &new_place)?;
    state.set(&who_key(&who), &place_id)?;
    state.set(&key_key(&key), &place_id)?;
    state.set_bytes(&kid_key(voucher, place_id), &[])?;
    state.set(
        &set_admitted_key(&key),
        &SetEntry { place: place_id, since_minute: now_min },
    )?;

    let fk = fresh_key(tree.epoch % 4, new_depth);
    let mut fresh = load_layer(state, &fk, tree.next_branches as usize)?;
    let b_idx = usize::from(voucher_branch);
    fresh[b_idx] = fresh[b_idx].checked_add(1).ok_or(OVERFLOW)?;
    save_layer(state, &fk, &fresh)?;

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
    tree: &TreeState,
    money: &mut MoneyState,
    place: u32,
) -> Result<Word, No> {
    let mut p = load_place(state, place)?;
    let mut said = yes();
    let mut changed = false;

    // §3.3.1 rules 4 & 7: never pay a bond back to a struck or complicit poster; slash it to pool first.
    if slash_bad_poster_bond(state, money, &mut p)? {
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
                save_place(state, poster_id, &poster)?;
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
        save_place(state, poster_id, &poster)?;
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
    save_place(state, place, &p)?;
    state.set(MONEY_KEY, money)?;
    Ok(said)
}

fn handle_leave(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    tree: &TreeState,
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
        drop_all_sets(state, place, &p.key)?;
        return Ok(said);
    }
    p.state = PlaceStatus::from_rules(tr.next_state);
    p.left_epoch = Some(tree.epoch);
    adjust_filling(state, tree, &mut p, tr.filling_delta)?;
    drop_all_sets(state, place, &p.key)?;
    // §3.3.1 rule 4 & Law 3: `who/<who>` and `key/<key>` stay bound to this place for life.
    save_place(state, place, &p)?;
    Ok(said)
}

fn handle_return(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    tree: &TreeState,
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
        state.set(&ak, &SetEntry { place, since_minute: p.admitted_minute })?;
    }
    save_place(state, place, &p)?;
    Ok(said)
}

fn handle_mark(state: &mut State, money: &mut MoneyState, place: u32) -> Result<Word, No> {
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
        drop_counted_and_tenured(state, place, &p.key)?;
        changed = true;
    }
    if slash_bad_poster_bond(state, money, &mut p)? {
        changed = true;
    }
    if !changed {
        return Err(NOTHING_TO_DO);
    }
    save_place(state, place, &p)?;
    state.set(MONEY_KEY, money)?;
    Ok(yes())
}

#[allow(clippy::too_many_arguments)]
fn handle_adopt(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &Config,
    tree: &TreeState,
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
    let _ = slash_bad_poster_bond(state, money, &mut p)?;

    let new_bond = pays.low();
    let next_bonds = money.bonds.low().checked_add(new_bond).ok_or(OVERFLOW)?;
    let _ = next_bonds
        .checked_add(money.deposits.low())
        .and_then(|s| s.checked_add(money.pool.low()))
        .ok_or(OVERFLOW)?;

    // Re-load guard in case `slash_bad_poster_bond` modified state.
    let mut g = load_place(state, guard)?;
    g.open = g.open.checked_add(1).ok_or(OVERFLOW)?;
    save_place(state, guard, &g)?;

    p.guard = Some(guard);
    p.bond = Amount::from_u128(new_bond);
    p.bond_state = BondStatus::Held;
    p.bond_epoch = tree.epoch;
    p.orphan = false;
    p.confirmed = false;
    let _ = sync_sets(state, tree, place, &p, q.at_ms)?;
    save_place(state, place, &p)?;

    money.bonds = Amount::from_u128(next_bonds);
    state.set(MONEY_KEY, money)?;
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
    tree: &TreeState,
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
    // No money goes into a contract that nobody can judge yet (§6.4).
    if cfg.judge.is_none() {
        return Err(NO_JUDGE);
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
            save_place(state, by_place, &ch)?;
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
            // §6.4 clock guard: a root whose `through_ms` is more than 10 minutes ahead of the entry is refused.
            if through_ms > q.at_ms.saturating_add(MAX_CLOCK_AHEAD_MS) {
                return Err(FUTURE_ROOT);
            }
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
            state.set(&mk, &epoch)?;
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
    save_place(state, place, &target)?;
    state.set(&ck, &rec)?;
    money.deposits = Amount::from_u128(next_deposits);
    state.set(MONEY_KEY, money)?;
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
    let judge = cfg.judge.as_ref().ok_or(NO_JUDGE)?;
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
        read_judge_row(q, judge, Some(tree.judge_through_ms), &suffix)?;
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
    state.set(&ck, &case_rec)?;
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
    let judge = cfg.judge.as_ref().ok_or(NO_JUDGE)?;
    let ck = case_key(&case);
    if state.has(&ck) || state.has(&taken_key(&case)) {
        return Err(ALREADY_TAKEN);
    }
    let suffix = [
        PathStep::Text { value: "inspect".into() },
        PathStep::Bytes { value: case.as_slice().into() },
    ];
    let (insp, through_ms): (ShownInspect, u64) =
        read_judge_row(q, judge, Some(tree.judge_through_ms), &suffix)?;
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
    save_place(state, insp.place, &target)?;
    state.set(&ck, &rec)?;
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(TREE_KEY, tree)?;
    Ok(yes())
}

/// Apply an `answered` revival to `p` (`verdict` `Answered` or `rekey`): move to `Live`, clear
/// silence and `left_epoch`, update filling counts, confirm an orphan (slashing a bad poster's
/// held bond first), ensure `sets/admitted`, sync `sets/{counted,tenured}`, and persist `p`.
fn apply_answered_place(
    state: &mut State,
    tree: &TreeState,
    money: &mut MoneyState,
    place_id: u32,
    p: &mut Place,
    at_ms: u64,
    refusal: No,
) -> Result<(), No> {
    let tr = transition_place(p.state.to_rules(), false, PlaceEvent::Answered).ok_or(refusal)?;
    p.state = PlaceStatus::from_rules(tr.next_state);
    p.left_epoch = None;
    p.silent_since = apply_silence(p.silent_since, tr.silence_action, tree.epoch);
    adjust_filling(state, tree, p, tr.filling_delta)?;
    if is_effectively_orphan(state, p)? {
        let _ = slash_bad_poster_bond(state, money, p)?;
        p.orphan = false;
        p.confirmed = true;
    }
    let ak = set_admitted_key(&p.key);
    if !state.has(&ak) {
        state.set(&ak, &SetEntry { place: place_id, since_minute: p.admitted_minute })?;
    }
    let _ = sync_sets(state, tree, place_id, p, at_ms)?;
    save_place(state, place_id, p)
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
    let judge = cfg.judge.as_ref().ok_or(NO_JUDGE)?;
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
    let (v, through_ms): (ShownVerdict, u64) =
        read_judge_row(q, judge, Some(tree.judge_through_ms), &suffix)?;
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
        save_place(state, ch_id, &ch)?;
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
            drop_all_sets(state, place_id, &target.key)?;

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
            save_place(state, place_id, &target)?;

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
                    drop_counted_and_tenured(state, sponsor_id, &sponsor.key)?;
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
                save_place(state, sponsor_id, &sponsor)?;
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
                    drop_counted_and_tenured(state, other, &earlier.key)?;
                    save_place(state, other, &earlier)?;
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
                    let _ = slash_bad_poster_bond(state, money, &mut target)?;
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
            save_place(state, place_id, &target)?;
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
                drop_counted_and_tenured(state, place_id, &target.key)?;
            }
            save_place(state, place_id, &target)?;
        }
        VerdictOutcome::Answered => {
            // §3.3.1 rule 4: `answered` brings both `Lapsed` and `Left` places back to `Live` at once.
            apply_answered_place(state, tree, money, place_id, &mut target, q.at_ms, CANNOT_ANSWER)?;
        }
    }

    state.drop(&ck);
    state.set(&tk, &q.at_ms)?;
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
    let judge = cfg.judge.as_ref().ok_or(NO_JUDGE)?;
    let pk = paid_key(&case, &to);
    if state.has(&pk) {
        return Err(ALREADY_PAID);
    }
    let suffix = [
        PathStep::Text { value: "pay".into() },
        PathStep::Bytes { value: case.as_slice().into() },
        PathStep::Bytes { value: to.as_slice().into() },
    ];
    let (sp, through_ms): (ShownPay, u64) =
        read_judge_row(q, judge, Some(tree.judge_through_ms), &suffix)?;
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
    state.set(&pk, &sp.amount)?;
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
    save_place(state, case_rec.place, &target)?;

    if let Some(ch_id) = case_rec.challenger {
        let mut ch = load_place(state, ch_id)?;
        ch.open_challenges = ch.open_challenges.checked_sub(1).ok_or(MALFORMED)?;
        save_place(state, ch_id, &ch)?;
    }

    let mut said = yes();
    let dep = case_rec.deposit.low();
    if dep > 0 {
        let ds = deposit(DepositOutcome::Expired, dep);
        money.deposits = Amount::from_u128(money.deposits.low().checked_sub(dep).ok_or(MALFORMED)?);
        let payer = case_rec.payer.ok_or(MALFORMED)?;
        said.pays_out(q.mine(&mine.me, &cfg.asset)?, ds.challenger, To::Account { owner: payer });
    }
    state.drop(&ck);
    state.set(&taken_key(&case), &q.at_ms)?;
    state.set(MONEY_KEY, money)?;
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
    let judge = cfg.judge.as_ref().ok_or(NO_JUDGE)?;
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
    let (v, through_ms): (ShownVerdict, u64) =
        read_judge_row(q, judge, Some(tree.judge_through_ms), &suffix)?;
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
        state.drop(&who_key(&p.who));
    }
    if state.get::<u32>(&key_key(&p.key))? == Some(place) {
        state.drop(&key_key(&p.key));
        drop_all_sets(state, place, &p.key)?;
    }

    p.who = new_who;
    p.key = new_key;
    // If this recovery answered an open deposit-free inspection case on `place`, close it cleanly.
    if p.case == Some(case) {
        let ck = case_key(&case);
        if let Some(case_rec) = state.get::<CaseRecord>(&ck)? {
            if case_rec.deposit == Amount::ZERO && case_rec.challenger.is_none() {
                p.case = None;
                state.drop(&ck);
                state.set(&taken_key(&case), &q.at_ms)?;
            }
        }
    }

    state.set(&who_key(&new_who), &place)?;
    state.set(&key_key(&new_key), &place)?;
    apply_answered_place(state, tree, money, place, &mut p, q.at_ms, CANNOT_REKEY)?;
    state.set(&rk, &q.at_ms)?;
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
    state.set(&decided_key(n), &DecisionStatus::Void)?;
    tree.last_decision = n;
    tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
    state.set(TREE_KEY, tree)?;
    Ok(yes())
}

enum OfferUpdate {
    Keep,
    Drop,
    Set(Judge),
}

/// Build and validate the whole `Config` and `judge_offer` as they would be after `patch` (§6.4).
/// Returns `None` if any value is out of bounds or encoded `Config` / `judge_offer` exceeds 4,096 bytes.
fn build_next_config(
    patch: &ConfigPatch,
    cfg: &Config,
    existing_offer: Option<Judge>,
    me: &Id,
) -> Option<(Config, Vec<u8>, OfferUpdate)> {
    if patch.clear_zk && patch.zk.is_some() {
        return None;
    }
    if patch.clear_judge_offer && patch.judge.is_some() {
        return None;
    }
    if let Some(new_base) = patch.base {
        if !new_base.is_u128() || new_base.low() == 0 || new_base.low() > MAX_BASE {
            return None;
        }
        let cur = cfg.base.low();
        let nb = new_base.low();
        if nb.saturating_mul(2) < cur || nb > cur.saturating_mul(2) {
            return None;
        }
    }
    let mut next = cfg.clone();
    if let Some(new_base) = patch.base {
        next.base = new_base;
    }
    if let Some(sink) = &patch.sink {
        next.sink = sink.clone();
    }
    if let Some(pool_most) = patch.pool_most {
        next.pool_most = pool_most;
    }
    if let Some(pay) = &patch.pay {
        next.pay = pay.clone();
    }
    if let Some(new_notice) = patch.config_notice_ms {
        next.config_notice_ms = new_notice;
    }
    if patch.clear_zk {
        next.zk = None;
    } else if let Some(zk) = &patch.zk {
        next.zk = Some(zk.clone());
    }

    // Check every rule of §6.4 on the whole config as it would be afterwards.
    validate_whole_config(&next, me).ok()?;

    // A new judge answers first: write `judge_offer` (never immediately changing `cfg.judge`),
    // or take back the offer if `clear_judge_offer` is set or the current judge is re-named (§6.4).
    let (offer_update, effective_offer) = if patch.clear_judge_offer {
        (OfferUpdate::Drop, None)
    } else if let Some(j) = &patch.judge {
        validate_judge(j).ok()?;
        if next.judge.as_ref() == Some(j) {
            (OfferUpdate::Drop, None)
        } else {
            (OfferUpdate::Set(j.clone()), Some(j.clone()))
        }
    } else {
        (OfferUpdate::Keep, existing_offer)
    };

    // Encode whole config before anything is written; too large -> void (§6.4).
    let next_bytes = encode(&next);
    if next_bytes.len() > MAX_VALUE_BYTES {
        return None;
    }
    if let Some(offer) = effective_offer {
        if encode(&offer).len() > MAX_VALUE_BYTES {
            return None;
        }
        let seated = Config { judge: Some(offer), ..next.clone() };
        if encode(&seated).len() > MAX_VALUE_BYTES {
            return None;
        }
    }
    Some((next, next_bytes, offer_update))
}

fn handle_decide(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &mut Config,
    tree: &mut TreeState,
    n: u32,
) -> Result<Word, No> {
    let judge = cfg.judge.as_ref().ok_or(NO_JUDGE)?.clone();
    let expected_n = tree.last_decision.checked_add(1).ok_or(OVERFLOW)?;
    if n != expected_n {
        return Err(WRONG_DECISION);
    }
    let suffix = [
        PathStep::Text { value: "decision".into() },
        PathStep::Bytes { value: n.to_be_bytes().as_slice().into() },
    ];
    let (raw, through_ms) = read_judge_raw(q, &judge, Some(tree.judge_through_ms), &suffix)?;

    // Something that can't be read is void and uses up its number (§6.4).
    let Ok(d) = decode::<ShownDecision>(raw) else {
        return mark_decision_void(state, tree, n, through_ms);
    };

    // §6.4: `decided_ms` later than the state that shows it (`through_ms`): void at once.
    if d.decided_ms > through_ms {
        return mark_decision_void(state, tree, n, through_ms);
    }

    if q.at_ms < d.decided_ms.saturating_add(cfg.config_notice_ms) {
        return Err(NOT_READY);
    }

    match d.what {
        DecisionWhat::Config { patch } => {
            let existing_offer = state.get::<Judge>(JUDGE_OFFER_KEY)?;
            // Void is decided by content and prior decisions alone; carried out whole or not at all (§6.4).
            let Some((next_cfg, next_cfg_bytes, offer_update)) =
                build_next_config(&patch, cfg, existing_offer, &mine.me)
            else {
                return mark_decision_void(state, tree, n, through_ms);
            };
            // Within 2x of current base, but outside 2x of epoch-start base -> not void, waits for next epoch (§6.4).
            if let Some(new_base) = patch.base {
                let start = tree.base_epoch_start.low();
                let nb = new_base.low();
                if nb.saturating_mul(2) < start || nb > start.saturating_mul(2) {
                    return Err(BASE_STEP_TOO_LARGE);
                }
            }

            *cfg = next_cfg;
            match offer_update {
                OfferUpdate::Keep => {}
                OfferUpdate::Drop => state.drop(JUDGE_OFFER_KEY),
                OfferUpdate::Set(j) => state.set(JUDGE_OFFER_KEY, &j)?,
            }
            state.set(&decided_key(n), &DecisionStatus::Done)?;
            tree.last_decision = n;
            tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
            state.set_bytes(CONFIG_KEY, &next_cfg_bytes)?;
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
            state.set(&founder_key(&founder.who), &offer)?;
            state.set(&decided_key(n), &DecisionStatus::Done)?;
            tree.last_decision = n;
            tree.judge_through_ms = tree.judge_through_ms.max(through_ms);
            state.set(TREE_KEY, tree)?;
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
    save_place(state, place_id, &founder)?;
    state.set(&who_key(&who), &place_id)?;
    state.set(&key_key(&offer.key), &place_id)?;
    let entry = SetEntry { place: place_id, since_minute: now_min };
    state.set(&set_admitted_key(&offer.key), &entry)?;
    state.set(&set_counted_key(&offer.key), &entry)?;
    if offer.opening {
        state.set(&set_tenured_key(&offer.key), &entry)?;
    }

    let mut l1 = load_layer(state, &layer_key(1), tree.next_branches as usize)?;
    l1[usize::from(branch)] = 1;
    save_layer(state, &layer_key(1), &l1)?;

    state.drop(&fk);
    state.set(TREE_KEY, tree)?;
    Ok(said)
}

/// Seat the pending `judge_offer` once it shows `accepts/<contract>` under a final root (§6.4).
fn handle_seat_judge(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    cfg: &mut Config,
    tree: &mut TreeState,
) -> Result<Word, No> {
    let offered = state.get::<Judge>(JUDGE_OFFER_KEY)?.ok_or(NOT_FOUND)?;
    let suffix = [
        PathStep::Text { value: "accepts".into() },
        PathStep::Bytes { value: mine.me.as_slice().into() },
    ];
    let (_raw, through_ms) = read_judge_raw(q, &offered, None, &suffix)?;
    cfg.judge = Some(offered);
    let cfg_bytes = encode(cfg);
    if cfg_bytes.len() > MAX_VALUE_BYTES {
        return Err(MALFORMED);
    }
    state.drop(JUDGE_OFFER_KEY);
    tree.judge_through_ms = through_ms;
    state.set_bytes(CONFIG_KEY, &cfg_bytes)?;
    state.set(TREE_KEY, tree)?;
    Ok(yes())
}

fn handle_prune_mark(state: &mut State, tree: &TreeState, mark: Id) -> Result<Word, No> {
    let mk = mark_key(&mark);
    let used_epoch = state.get::<u32>(&mk)?.ok_or(NOTHING_TO_DO)?;
    if used_epoch >= tree.epoch {
        return Err(TOO_EARLY);
    }
    state.drop(&mk);
    Ok(yes())
}
