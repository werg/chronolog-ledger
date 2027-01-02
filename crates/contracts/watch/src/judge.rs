//! Step verification for `watch` using Chronolog's `verdict` host word and `chronolog-tree` (Spec 07 §3 and §3.1).
use book::imports::write_shown_parts;
use book::ids::Signature;
use book::types::{BookInput, RulesToBook};
use book::gives::Source;
use bridge::CAN_BE_FROZEN;
use book::work::MAX_STEP_BYTES;
use chronolog_tree::{layout, Edit, EditKeys, Keys, Limits, Store, What};
use contract::{
    can_freeze, choice, decode, encode, ensure, prefixed, record, state_row_at, DomainId, Fields, Id, Malformed, Map, Mine,
    MineLook, No, Question, Read, ShownFrom, ShownPart, State,
};
use crate::NOT_FOUND;
use std::rc::Rc;

const NOTHING: Id = [0; 32];
const MAX_ANSWER: usize = 65_536;

record! {
    /// What a vault / watch pins of another ledger: its money book alone (Spec 07 §3.1).
    BookOf {
        log_id: Id = "logId" as "The log of the other ledger",
        config: Rc<[u8]> = "config",
        program: Id = "program" as "The program of its money book",
        domain_id: DomainId = "domainId" as "The other ledger",
    }
}
impl BookOf {
    pub fn digest(&self) -> Id {
        prefixed("chronolog-ledger/book-of/v1", &encode(self))
    }
}

record! {
    /// A posted claim advancing the watched book's branch root from `from` to `to` in `count` steps.
    Claim {
        to: Id = "to" as "The new state",
        book: Id = "book" as "The money book",
        from: Id = "from" as "The state it goes on from",
        count: u64 = "count" as "So many steps",
        steps: Id = "steps" as "The steps",
        /// Up to when the state it goes on from has everything. So no step is dated before that.
        from_ms: u64 = "fromMs" as "From" (time),
        through_ms: u64 = "throughMs" as "Has everything up to" (time),
    }
}

record! {
    /// One step committed in a claim's Merkle tree (Spec 07 §3.1).
    StepInput {
        at_ms: u64 = "atMs",
        /// What the entry let the book take.
        fuel: u32 = "fuel",
        given: Rc<[u8]> = "given",
        input: Rc<[u8]> = "input",
        shown: Vec<ShownPart> = "shown",
        content: Vec<Id> = "content",
    }
}

record! {
    /// A transaction that home was asked to have carried out: what the book is asked, and the signatures that its rules would hand down. Without them in its name,
    /// whoever has to show that the book refuses it could bring bad ones, and without the programs that its entry declares they could leave one out, which the book
    /// can't ask then.
    Carried {
        input: Rc<[u8]> = "input",
        content: Vec<Id> = "content",
        signatures: Vec<Signature> = "signatures",
    }
}
pub fn carried_hash(encoded: &[u8]) -> Id {
    prefixed("chronolog-ledger/carried/v1", encoded)
}
pub fn step_input_hash(encoded: &[u8]) -> Id {
    prefixed("chronolog-ledger/step-input/v2", encoded)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepLeaf {
    pub input: Id,
    pub after: Id,
    pub clock_ms: u64,
    pub keys: Option<Id>,
}

fn leaf_hash(l: &StepLeaf) -> Id {
    prefixed(
        "chronolog-ledger/step/v2",
        &[&l.input[..], &l.after[..], &encode(&l.clock_ms)[..], &encode(&l.keys)[..]].concat(),
    )
}
fn node_hash(a: &Id, b: &Id) -> Id {
    prefixed("chronolog-ledger/steps/v1", &[*a, *b].concat())
}

pub fn steps_root(leaves: &[StepLeaf]) -> Id {
    let mut row: Vec<Id> = leaves.iter().map(leaf_hash).collect();
    let mut empty = NOTHING;
    while row.len() > 1 {
        row = row.chunks(2).map(|two| node_hash(&two[0], two.get(1).unwrap_or(&empty))).collect();
        empty = node_hash(&empty, &empty);
    }
    row.first().copied().unwrap_or(NOTHING)
}

pub fn is_step(root: &Id, count: u64, index: u64, leaf: &StepLeaf, path: &[Id]) -> bool {
    let wide = |levels: usize| 1u64 << levels;
    if index >= count || path.len() > 63 || wide(path.len()) < count || !path.is_empty() && wide(path.len() - 1) >= count {
        return false;
    }
    let up = |at: Id, (h, sibling): (usize, &Id)| if index >> h & 1 == 1 { node_hash(sibling, &at) } else { node_hash(&at, sibling) };
    path.iter().enumerate().fold(leaf_hash(leaf), up) == *root
}

record! { ShownStep { after: Id = "after", input: Rc<[u8]> = "input", clock_ms: u64 = "clockMs", keys: Option<Id> = "keysHash", } }
record! { Before { path: Vec<Id> = "path", after: Id = "after", input: Id = "input", clock_ms: u64 = "clockMs", keys: Option<Id> = "keysHash", } }
record! { TopicRoot { name: Rc<str> = "name", root: Option<Id> = "root", } }
record! { Above { keys: Option<Rc<[u8]>> = "keys", topics: Vec<TopicRoot> = "topics", witness: Rc<[u8]> = "witness", } }

pub fn step_keys_hash(above: Option<&Id>, topics: Option<&Id>) -> Option<Id> {
    (above.is_some() || topics.is_some())
        .then(|| prefixed("chronolog/step-keys/v1", &[*above.unwrap_or(&NOTHING), *topics.unwrap_or(&NOTHING)].concat()))
}

choice! {
    /// Evidence delivered to `watch` via `mine.brings` (`ask.brings`).
    Evidence {
        Data = "data" as "All steps" { steps: Vec<ShownStep> = "steps" },
        Step = "step" as "One step, whole" {
            path: Vec<Id> = "path",
            above: Above = "above",
            after: Id = "after",
            input: Rc<[u8]> = "input",
            before: Option<Before> = "before",
            book: BookOf = "bookOf",
            clock_ms: u64 = "clockMs",
            witness: Rc<[u8]> = "witness",
            edit_keys: Option<Rc<[u8]>> = "editKeys",
            committed: Option<Id> = "committed"
        },
        Refused = "refused" as "Why the book refuses a transaction" {
            above: Above = "above",
            book: BookOf = "bookOf",
            carried: Rc<[u8]> = "carried",
            witness: Rc<[u8]> = "witness"
        },
    }
}

enum Verdict {
    None,
    Outcome { code: String, roots: Vec<Option<Id>> },
}

fn read_verdict(bytes: &[u8]) -> Read<Verdict> {
    let mut f = Fields::open(bytes)?;
    ensure(f.text("kind")? == "verdict")?;
    let v = match f.text("says")? {
        "none" | "short" | "keys" => Verdict::None,
        "outcome" => {
            let code = f.text("code")?.to_string();
            let _stage = f.text("stage")?;
            // Who said no, where that was a contract. It is a refusal whoever said it
            let _at = f.raw("at");
            let _fuel: u64 = f.get("fuel")?;
            let answer = f.bytes("answer")?;
            ensure(answer.len() <= MAX_ANSWER)?;
            let roots = f.maps("topics", |t| t.some("root"))?;
            Verdict::Outcome { code, roots }
        }
        _ => return Err(Malformed),
    };
    f.end()?;
    Ok(v)
}

/// Topic path inside the `book` branch root: `""` -> `[""]`, `"account/..."` -> `["account", "...", ""]`.
fn branch_path(topic: &str) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    if !topic.is_empty() {
        for seg in topic.split('/') {
            out.push(layout::text(seg));
        }
    }
    out.push(layout::text(""));
    out
}

struct Branch<'a> {
    store: Store,
    tree: chronolog_tree::Id,
    above: &'a Above,
}
/// A map with nothing in it.
const EMPTY_MAP: &[u8] = &[0xa0];
impl<'a> Branch<'a> {
    fn open(root: &Id, above: &'a Above) -> Option<Self> {
        let mut store = Store::new();
        let most = above.witness.len().max(1);
        let tree = store.open_witness(root, &above.witness, Limits { bytes: most, nodes: most }).ok()?;
        let sorted = above.topics.windows(2).all(|two| two[0].name.as_bytes() < two[1].name.as_bytes());
        if !sorted {
            return None;
        }
        let mut branch = Self { store, tree, above };
        for topic in &above.topics {
            let path = branch_path(&topic.name);
            // Where nothing stands, the maps on the way there may be missing too
            let there = branch.missing(&path)?.is_none();
            if (if there { branch.store.root_at(branch.tree, &path).ok()? } else { None }) != topic.root {
                return None;
            }
        }
        Some(branch)
    }
    /// The first map on the way to this place that isn't there, by its depth. None altogether: the witness doesn't show it.
    fn missing(&mut self, path: &[Vec<u8>]) -> Option<Option<usize>> {
        for depth in 1..path.len() {
            if self.store.place(self.tree, &path[..depth]).ok()?.is_none() {
                return Some(Some(depth));
            }
        }
        Some(None)
    }
    fn edit(&mut self, path: &[Vec<u8>], what: What) -> Option<()> {
        self.tree = self.store.edit(self.tree, &[Edit { path, what }], None).ok()?;
        Some(())
    }
    /// The root of the branch once its topics have these roots. As in Chronolog's tree of a domain, the maps on the way to a topic are there as long as a topic lies below them.
    fn after(mut self, roots: &[Option<Id>], committed: Option<&Id>) -> Option<Id> {
        let above = self.above;
        let changed: Vec<_> = above.topics.iter().zip(roots).filter(|(t, r)| t.root != **r).map(|(t, r)| (branch_path(&t.name), r.as_ref())).collect();
        if self.store.is_private(self.tree) {
            return self.after_private(&changed, committed);
        }
        if above.keys.is_some() || committed.is_some() {
            return None;
        }
        for (path, root) in &changed {
            let Some(root) = root else { continue };
            if let Some(from) = self.missing(path)? {
                for depth in from..path.len() {
                    self.edit(&path[..depth], What::Value(EMPTY_MAP))?;
                }
            }
            self.edit(path, What::Known { root, private: false })?;
        }
        for (path, _) in changed.iter().filter(|(_, root)| root.is_none()) {
            self.edit(path, What::Gone)?;
            for depth in (1..path.len()).rev() {
                if !self.store.holds(self.tree, &path[..depth], EMPTY_MAP).ok()? {
                    break;
                }
                self.edit(&path[..depth], What::Gone)?;
            }
        }
        Some(self.store.digest(self.tree))
    }
    /// In a private state the keys are those of one edit, so none of the maps on the way can come or go in the same step: such a step can't be shown.
    fn after_private(mut self, changed: &[(Vec<Vec<u8>>, Option<&Id>)], committed: Option<&Id>) -> Option<Id> {
        if changed.is_empty() {
            return (self.above.keys.is_none() && committed.is_none()).then(|| self.store.digest(self.tree));
        }
        committed?;
        let keys = EditKeys::read(self.above.keys.as_ref()?).ok()?;
        let keys = Some(Keys::Edit(&keys));
        let edits: Vec<Edit> = changed.iter().map(|(path, root)| Edit { path, what: root.map_or(What::Gone, |root| What::Known { root, private: true }) }).collect();
        if !self.store.covered(self.tree, &edits, keys).ok()? {
            return None;
        }
        let after = self.store.edit(self.tree, &edits, keys).ok()?;
        Some(self.store.digest(after))
    }
}

fn judge_book_message(
    book: &BookOf,
    topics: &[TopicRoot],
    at_ms: u64,
    id: &Id,
    input: &[u8],
    given: &[u8],
    fuel: Option<u32>,
    shown: &[ShownPart],
    content: &[Id],
    witness: &[u8],
    edit_keys: Option<&[u8]>,
    committed: Option<&Id>,
) -> Vec<u8> {
    let place = Map::new()
        .bytes("log", &book.log_id)
        .text("domain", &book.domain_id)
        .bytes("creator", &NOTHING)
        .bytes("module", &book.program);
    let fact_map = Map::new()
        .bytes("id", id)
        .number("atMs", at_ms)
        .bytes("payload", input)
        .bytes("seal", &[]);
    let fact_map = if shown.is_empty() {
        fact_map
    } else {
        fact_map.put("shown", |out| write_shown_parts(shown, out))
    };
    let mut msg = Map::of("judge")
        .bytes("config", &book.config)
        .put("place", |out| place.write(out))
        .put("fact", |out| fact_map.write(out))
        .put("given", |out| {
            let given = Map::new().bytes("each", given);
            match fuel {
                Some(fuel) => given.number("fuel", u64::from(fuel)),
                None => given,
            }
            .write(out);
        })
        .list("topics", topics, |TopicRoot { name, root }, out| {
            Map::new().text("name", name).maybe("root", root.as_ref().map(|r| &r[..])).write(out);
        })
        .bytes("evidence", witness)
        .maybe("editKeys", edit_keys)
        .maybe("committed", committed.map(|c| &c[..]));
    if !content.is_empty() {
        msg = msg.list("content", content, |h, out| contract::write_bytes(out, h));
    }
    msg.encode()
}

/// Whether all that a step was shown is so here. Home can look up what a contract of its own has in its state, and nothing else: whatever else the step says it was
/// shown is only the word of those who post it, so a step that has any of it doesn't hold. What a part says of its root and its time isn't looked at.
fn all_so_at_home(q: &Question, mine: &Mine, home_source: Option<&str>, shown: &[ShownPart]) -> bool {
    shown.iter().all(|part| {
        let of_home = match &part.of {
            ShownFrom::Log { log_id, domain_id } => *log_id == q.log && *domain_id == q.domain,
            ShownFrom::Source { name } => home_source == Some(name.as_ref()),
            // `self` is the log of the ledger that is checked, whatever its domain is called
            ShownFrom::SelfDomain { .. } | ShownFrom::None {} => false,
        };
        of_home && part.zk.is_none() && !part.rows.is_empty() && part.rows.iter().all(|row| {
            let (Some((thing, key)), Some(expected), None) = (state_row_at(&q.domain, &row.path), &row.value, &row.taken) else { return false };
            mine.read_bytes(&thing, &key).ok().flatten() == Some(expected.as_ref())
        })
    })
}

/// The most that can be asked for so. Whoever shows that it was refused brings it again, beside what stood there.
const MAX_CARRIED: usize = book::work::MAX_CARRIED;
/// The most programs and other content that it may name.
const MAX_CONTENT: usize = 8;

/// Whether `brings` is this transaction, and one that any honest ledger can enter whenever it likes: else a request nobody can carry out would strike every honest post.
/// What only its rules decide about, or change with it, nobody can ask for here: nor what leaves an account in an asset that somebody can freeze, which the book lets go and
/// the rules don't.
/// One that is badly signed the book itself refuses, so that can be shown.
/// Its programs this log has to have itself (`is_here`), since it runs them once it is asked what became of it.
/// `signers`: all whose signatures it rests on. This log has their keys only if whoever asks names them.
pub fn is_carried(q: &Question, state: &State, name: &Id, brings: &[u8], signers: &[Id]) -> Result<(), No> {
    let read = || {
        let c = decode::<Carried>(brings).ok()?;
        Some((decode::<BookInput>(&c.input).ok()?, c.content))
    };
    if brings.len() > MAX_CARRIED || carried_hash(brings) != *name {
        return Err(NOT_FOUND);
    }
    let (b, content) = read().ok_or(NOT_FOUND)?;
    if b.deal.from.iter().any(|s| matches!(s, Source::Account { resource_id, .. } if can_freeze(resource_id))) {
        return Err(CAN_BE_FROZEN);
    }
    let any_time = b.deal.valid_from_ms.is_none() && b.deal.valid_until_ms.is_none() && b.deal.once.until().is_none();
    let asked = b.deal.signers.iter().chain(b.statements.iter().flat_map(|s| &s.core.signers)).chain(b.needs.iter().flat_map(|t| &t.signers));
    let same_for_all = any_time && b.deal.shows == 0 && b.own.is_none() && b.changes.is_empty() && b.freeze_assets.is_empty();
    let here = content.len() <= MAX_CONTENT && asked.into_iter().all(|who| signers.contains(who));
    if same_for_all && here && content.iter().all(|program| is_here(q, state, program)) { Ok(()) } else { Err(NOT_FOUND) }
}

/// Whether this log has the program, and the entry declares it. Chronolog's runner is asked about a step that uses no topic at all: of that any program there is says "none", without being run,
/// and one that isn't there says nothing. It costs whoever asks as much as any verdict.
fn is_here(q: &Question, state: &State, program: &Id) -> bool {
    let nowhere = BookOf { log_id: NOTHING, domain_id: q.domain.clone(), program: *program, config: [].into() };
    let msg = judge_book_message(&nowhere, &[], 0, &NOTHING, &[], &[], Some(0), &[], &[], &[], None, None);
    state.verdict(program, &msg).is_some_and(|raw| matches!(read_verdict(&raw), Ok(Verdict::None)))
}

pub fn check_data(claim: &Claim, brings: &[u8]) -> bool {
    let Ok(Evidence::Data { steps }) = decode::<Evidence>(brings) else { return false };
    let leaves: Vec<StepLeaf> = steps
        .iter()
        .map(|s| StepLeaf { input: step_input_hash(&s.input), after: s.after, clock_ms: s.clock_ms, keys: s.keys })
        .collect();
    leaves.len() as u64 == claim.count && steps_root(&leaves) == claim.steps
}

pub fn check_step(
    q: &Question,
    mine: &Mine,
    state: &State,
    home_source: Option<&str>,
    claim: &Claim,
    index: u64,
    brings: &[u8],
) -> bool {
    let Ok(Evidence::Step { book, path, above, after, input, before, clock_ms, witness, edit_keys, committed }) =
        decode::<Evidence>(brings)
    else {
        return false;
    };
    if book.digest() != claim.book {
        return false;
    }
    if (witness.len().saturating_add(above.witness.len()) as u64) > MAX_STEP_BYTES || (input.len() as u64) > MAX_STEP_BYTES {
        return false;
    }
    let Ok(over) = above.keys.as_deref().map(EditKeys::read).transpose() else { return false };
    let keys = step_keys_hash(over.map(|k| k.hash()).as_ref(), committed.as_ref());
    let leaf = StepLeaf { input: step_input_hash(&input), after, clock_ms, keys };
    if !is_step(&claim.steps, claim.count, index, &leaf, &path) {
        return false;
    }
    let (from, from_ms) = match (index.checked_sub(1), before) {
        (None, None) => (claim.from, claim.from_ms),
        (Some(i), Some(b)) => {
            let bl = StepLeaf { input: b.input, after: b.after, clock_ms: b.clock_ms, keys: b.keys };
            if !is_step(&claim.steps, claim.count, i, &bl, &b.path) {
                return false;
            }
            (b.after, b.clock_ms)
        }
        _ => return false,
    };
    let Ok(step) = decode::<StepInput>(&input) else { return false };
    let last = index + 1 == claim.count;
    if !(from_ms <= step.at_ms && step.at_ms <= claim.through_ms) || clock_ms != step.at_ms {
        return false;
    }
    if last && after != claim.to {
        return false;
    }
    if !all_so_at_home(q, mine, home_source, &step.shown) {
        return false;
    }
    let Some(branch) = Branch::open(&from, &above) else { return false };
    let fact_id = step_input_hash(&input);
    let msg = judge_book_message(
        &book,
        &above.topics,
        step.at_ms,
        &fact_id,
        &step.input,
        &step.given,
        Some(step.fuel),
        &step.shown,
        &step.content,
        &witness,
        edit_keys.as_deref(),
        committed.as_ref(),
    );
    let Some(raw) = state.verdict(&book.program, &msg) else { return false };
    match read_verdict(&raw) {
        Ok(Verdict::Outcome { code, roots }) if code == "accepted" && roots.len() == above.topics.len() => {
            branch.after(&roots, committed.as_ref()) == Some(after)
        }
        _ => false,
    }
}

pub fn check_refused(state: &State, claim: &Claim, name: &Id, brings: &[u8]) -> bool {
    let Ok(Evidence::Refused { book, above, carried, witness }) = decode::<Evidence>(brings) else { return false };
    let Ok(Carried { input, signatures, content }) = decode(&carried) else { return false };
    if book.digest() != claim.book || carried_hash(&carried) != *name || witness.len().saturating_add(above.witness.len()) as u64 > MAX_STEP_BYTES {
        return false;
    }
    if Branch::open(&claim.to, &above).is_none() {
        return false;
    }
    let given = encode(&RulesToBook { changes: Vec::new(), signatures: signatures.into_iter().map(Some).collect(), check_freezes: Vec::new() });
    let msg = judge_book_message(&book, &above.topics, claim.through_ms, name, &input, &given, None, &[], &content, &witness, None, None);
    let Some(raw) = state.verdict(&book.program, &msg) else { return false };
    matches!(read_verdict(&raw), Ok(Verdict::Outcome { code, .. }) if code != "accepted")
}
