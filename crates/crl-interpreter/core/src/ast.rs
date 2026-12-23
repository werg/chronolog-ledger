use crate::{cbor::V, ensure, Result, TYPE};
use alloc::{rc::Rc, vec, vec::Vec};

type Fields<'a> = Rc<[(&'a str, Ty<'a>)]>;

#[derive(Clone, PartialEq, Eq)]
pub enum Ty<'a> {
    Bool,
    U64,
    U256,
    Bytes32,
    Bytes(usize),
    Outcome,
    Option(Rc<Ty<'a>>),
    Vec(Rc<Ty<'a>>, usize),
    Record(Fields<'a>),
    Variant(Fields<'a>),
}
use Ty::{Bool, Bytes, Bytes32, Outcome, Record, Variant, U256, U64};

impl<'a> Ty<'a> {
    fn option(self) -> Self {
        Ty::Option(Rc::new(self))
    }
    fn vector(self, n: usize) -> Self {
        Ty::Vec(Rc::new(self), n)
    }
    pub fn fields(&self) -> Result<&[(&'a str, Self)]> {
        match self {
            Record(f) | Variant(f) => Ok(f),
            _ => Err(TYPE),
        }
    }

    fn measure(&self, depth: usize) -> Result<usize> {
        ensure(depth <= 8)?;
        Ok(match self {
            Bool => 1,
            U64 => 9,
            Bytes32 | U256 => 34,
            Bytes(n) => {
                ensure((1..=4096).contains(n))?;
                5 + n
            }
            Ty::Option(t) => 3 + t.measure(depth + 1)?,
            Ty::Vec(t, n) => {
                ensure((1..=256).contains(n))?;
                5 + n * t.measure(depth + 1)?
            }
            Record(fs) | Variant(fs) => {
                ensure((1..=32).contains(&fs.len()))?;
                let mut total = 0;
                for (i, (k, t)) in fs.iter().enumerate() {
                    ensure(i == 0 || fs[i - 1].0 < *k)?;
                    let part = 5 + k.len() + t.measure(depth + 1)?;
                    total = if matches!(self, Record(_)) {
                        total + part
                    } else {
                        total.max(part)
                    };
                }
                5 + total
            }
            Outcome => return Err(TYPE),
        })
    }
    fn checked(self) -> Result<Self> {
        ensure(self.measure(0)? <= 16384)?;
        Ok(self)
    }
    pub fn read(v: &'a V) -> Result<Self> {
        let n = v.fields()?.len();
        let tag = v.field("tag")?.string()?;
        let (ty, count) = match tag {
            "bool" => (Bool, 1),
            "u64" => (U64, 1),
            "u256" => (U256, 1),
            "bytes32" => (Bytes32, 1),
            "bytes" => (Bytes(v.field("maxLen")?.index()?), 2),
            "option" => (Self::read(v.field("inner")?)?.option(), 2),
            "vec" => (
                Self::read(v.field("elem")?)?.vector(v.field("maxLen")?.index()?),
                3,
            ),
            "record" | "variant" => {
                let record = tag == "record";
                let pairs = v.field(if record { "fields" } else { "cases" })?.items()?;
                ensure(pairs.len() <= 32)?;
                let mut fs = Vec::new();
                for pair in pairs {
                    let [k, t] = pair.items()? else {
                        return Err(TYPE);
                    };
                    fs.push((k.string()?, Self::read(t)?));
                }
                (
                    if record {
                        Record(fs.into())
                    } else {
                        Variant(fs.into())
                    },
                    2,
                )
            }
            _ => return Err(TYPE),
        };
        ensure(n == count)?;
        ty.checked()
    }

    pub fn validate(&self, v: &V) -> Result<()> {
        match self {
            Bool => {
                v.boolean()?;
            }
            U64 => {
                v.num()?;
            }
            U256 | Bytes32 => ensure(v.raw()?.len() == 32)?,
            Bytes(n) => ensure(v.raw()?.len() <= *n)?,
            Ty::Option(t) => {
                if !matches!(v, V::Null) {
                    let [V::Uint(1), x] = v.items()? else {
                        return Err(TYPE);
                    };
                    t.validate(x)?;
                }
            }
            Ty::Vec(t, n) => {
                let xs = v.items()?;
                ensure(xs.len() <= *n)?;
                for x in xs {
                    t.validate(x)?;
                }
            }
            Record(fs) => {
                ensure(v.fields()?.len() == fs.len())?;
                for (k, t) in fs.iter() {
                    t.validate(v.field(k)?)?;
                }
            }
            Variant(fs) => {
                let [name, x] = v.items()? else {
                    return Err(TYPE);
                };
                let k = name.string()?;
                fs.iter().find(|f| f.0 == k).ok_or(TYPE)?.1.validate(x)?;
            }
            Outcome => return Err(TYPE),
        }
        Ok(())
    }
}

// Order is the tuple from encodeTransitionContext, including imports before signers.
fn context_types<'a>(datum: Ty<'a>, redeemer: Ty<'a>) -> [Ty<'a>; 19] {
    let unit = Record(vec![("_unit", Bool)].into());
    let owner = Variant(
        vec![
            ("Immutable", unit.clone()),
            (
                "OwnedByPredicate",
                Record(
                    vec![
                        ("checkOnInit", Bool),
                        ("paramsDigest", Bytes32),
                        ("predicateRef", Bytes32),
                    ]
                    .into(),
                ),
            ),
            ("OwnedByPrincipal", Bytes32),
            (
                "SharedByPredicate",
                Record(
                    vec![
                        ("domainIdHash", Bytes32),
                        ("paramsDigest", Bytes32),
                        ("predicateRef", Bytes32),
                    ]
                    .into(),
                ),
            ),
        ]
        .into(),
    );
    let entry = Record(
        vec![
            ("amount", U256),
            ("resourceId", Bytes32),
            ("units", Bytes32.vector(16)),
        ]
        .into(),
    );
    let resources = entry.clone().vector(16);
    let provenance = Record(
        vec![
            ("createdTxId", Bytes32),
            ("originDomainIdHash", Bytes32),
            ("originLogId", Bytes32),
        ]
        .into(),
    );
    let identity = Variant(vec![("Fresh", unit.clone()), ("Successor", U64)].into());
    let objects = Record(
        vec![
            ("datumBytes", Bytes(4096)),
            ("datumHash", Bytes32),
            ("hasCapability", Bool),
            ("objectId", Bytes32),
            ("ownership", owner.clone()),
            ("provenance", provenance),
            ("resources", resources.clone()),
            ("version", U64),
        ]
        .into(),
    )
    .vector(32);
    let outputs = Record(
        vec![
            ("allocatedTo", U64.option()),
            ("datumBytes", Bytes(4096)),
            ("datumHash", Bytes32),
            ("hasCapability", Bool),
            ("identity", identity),
            ("objectId", Bytes32),
            ("ownership", owner.clone()),
            ("resources", resources.clone()),
            ("version", U64),
        ]
        .into(),
    )
    .vector(32);
    let delta = Record(
        vec![
            ("authorizingCapObjectId", Bytes32.option()),
            (
                "direction",
                Variant(vec![("Burn", unit.clone()), ("Mint", unit)].into()),
            ),
            ("entry", entry),
        ]
        .into(),
    );
    let target = Variant(
        vec![
            ("Grant", U64),
            ("Input", U64),
            ("OutputInit", U64),
            ("ResourceDelta", U64),
            ("Revocation", U64),
            ("Withdrawal", U64),
        ]
        .into(),
    );
    let import = Record(
        vec![
            ("committee", Bytes32),
            ("configured", Bool),
            ("importId", Bytes32),
            (
                "row",
                Variant(
                    vec![
                        (
                            "Account",
                            Record(
                                vec![
                                    ("balance", U256),
                                    ("owner", Bytes32),
                                    ("resourceId", Bytes32),
                                ]
                                .into(),
                            ),
                        ),
                        (
                            "Object",
                            Record(
                                vec![
                                    ("datumBytes", Bytes(4096)),
                                    ("datumHash", Bytes32),
                                    ("hasCapability", Bool),
                                    ("objectId", Bytes32),
                                    ("ownership", owner),
                                    ("resources", resources),
                                    ("version", U64),
                                ]
                                .into(),
                            ),
                        ),
                        (
                            "Unused",
                            Record(vec![("actor", Bytes32), ("importId", Bytes32)].into()),
                        ),
                    ]
                    .into(),
                ),
            ),
            ("sourceDomainIdHash", Bytes32),
            ("sourceLogId", Bytes32),
            ("stateRoot", Bytes32),
            ("target", target.clone()),
            ("throughMs", U64),
        ]
        .into(),
    );
    let statement = Record(
        vec![
            ("digest", Bytes32),
            ("payload", Bytes(4096)),
            ("signers", Bytes32.vector(16)),
            ("typeId", Bytes32),
        ]
        .into(),
    );
    let act = Record(
        vec![
            ("amount", U256),
            ("boundDigest", Bytes32.option()),
            ("grantor", Bytes32),
            ("holder", Bytes32.option()),
            ("scope", Bytes(64)),
            ("target", target.clone()),
            ("targetObjectId", Bytes32.option()),
        ]
        .into(),
    );
    let account = Record(
        vec![
            ("balance", U256),
            ("object", Bytes32.option()),
            ("owner", Bytes32),
            ("paidIn", U256),
            ("resourceId", Bytes32),
            ("takenOut", U256),
        ]
        .into(),
    );
    [
        target,
        redeemer,
        datum,
        Bytes32,
        Bytes32,
        Bytes32,
        Bytes32,
        Bytes32,
        U64,
        U64,
        objects.clone(),
        objects,
        outputs,
        delta.vector(16),
        import.vector(8),
        statement.vector(16),
        act.vector(16),
        account.vector(64),
        Bytes32.vector(16),
    ]
}

pub struct Node<'a> {
    pub op: &'a str,
    pub ty: Ty<'a>,
    pub args: Vec<Node<'a>>,
    pub literal: V,
    pub index: usize,
    pub max_steps: u64,
    scratch: usize,
}

struct Checker<'a> {
    stream: core::slice::Iter<'a, V>,
    nodes: usize,
    env: Vec<Ty<'a>>,
    context: [Ty<'a>; 19],
}

impl<'a> Checker<'a> {
    fn next(&mut self) -> Result<&'a V> {
        self.stream.next().ok_or(TYPE)
    }

    // Consume a complete subtree, including unselected alternatives, before execution.
    fn read(&mut self, depth: usize, folds: usize) -> Result<Node<'a>> {
        self.nodes += 1;
        ensure(self.nodes <= 4096 && depth <= 64 && folds <= 3)?;
        let op = self.next()?.string()?;
        let mut args = Vec::new();
        let mut literal = V::Null;
        let mut index = 0;
        let mut extra = 0u64;
        let mut allocation = 0;
        macro_rules! child {
            () => {{
                let node = self.read(depth + 1, folds)?;
                let t = node.ty.clone();
                args.push(node);
                t
            }};
        }
        let ty = match op {
            "litBool" | "litU64" | "litU256" | "litBytes32" | "litBytes" => {
                literal = self.next()?.clone();
                let t = match op {
                    "litBool" => Bool,
                    "litU64" => U64,
                    "litU256" => U256,
                    "litBytes32" => Bytes32,
                    _ => Bytes(self.next()?.index()?).checked()?,
                };
                t.validate(&literal)?;
                t
            }
            "var" => {
                index = self.next()?.index()?;
                self.env.iter().rev().nth(index).ok_or(TYPE)?.clone()
            }
            "letBind" => {
                let a = child!();
                ensure(a != Outcome)?;
                self.env.push(a);
                let b = child!();
                self.env.pop();
                b
            }
            "ite" => {
                ensure(child!() == Bool)?;
                let a = child!();
                ensure(child!() == a)?;
                a
            }
            "matchOption" => {
                let Ty::Option(t) = child!() else {
                    return Err(TYPE);
                };
                let a = child!();
                self.env.push((*t).clone());
                ensure(child!() == a)?;
                self.env.pop();
                a
            }
            "matchVariant" => {
                let Variant(cs) = child!() else {
                    return Err(TYPE);
                };
                ensure(self.next()?.index()? == cs.len())?;
                for (_, t) in cs.iter() {
                    self.env.push(t.clone());
                    let arm = child!();
                    self.env.pop();
                    ensure(args[1].ty == arm)?;
                }
                args[1].ty.clone()
            }
            "noneOf" => Ty::read(self.next()?)?.option().checked()?,
            "someOf" => child!().option().checked()?,
            "mkRecord" => {
                let Record(fs) = Ty::read(self.next()?)? else {
                    return Err(TYPE);
                };
                ensure(self.next()?.index()? == fs.len())?;
                for (_, t) in fs.iter() {
                    ensure(child!() == *t)?;
                }
                let t = Record(fs);
                allocation = t.measure(0)?;
                t
            }
            "getField" => {
                let Record(fs) = child!() else {
                    return Err(TYPE);
                };
                index = self.next()?.index()?;
                fs.get(index).ok_or(TYPE)?.1.clone()
            }
            "mkVariant" => {
                let Variant(cs) = Ty::read(self.next()?)? else {
                    return Err(TYPE);
                };
                index = self.next()?.index()?;
                ensure(child!() == cs.get(index).ok_or(TYPE)?.1)?;
                Variant(cs)
            }
            "emptyVec" => Ty::read(self.next()?)?
                .vector(self.next()?.index()?)
                .checked()?,
            "vecLen" | "vecGet" | "fold" => {
                let Ty::Vec(elem, n) = child!() else {
                    return Err(TYPE);
                };
                match op {
                    "vecLen" => U64,
                    "vecGet" => {
                        ensure(child!() == U64)?;
                        (*elem).clone().option().checked()?
                    }
                    _ => {
                        let init = child!();
                        ensure(init != Outcome)?;
                        self.env.push(init.clone());
                        self.env.push((*elem).clone());
                        let step = self.read(depth + 1, folds + 1)?;
                        self.env.truncate(self.env.len() - 2);
                        ensure(step.ty == init)?;
                        allocation = init.measure(0)?;
                        extra = (n as u64) * (2 + step.max_steps);
                        args.push(step);
                        init
                    }
                }
            }
            "not" => {
                ensure(child!() == Bool)?;
                Bool
            }
            "widenU64ToU256" => {
                ensure(child!() == U64)?;
                U256
            }
            "and" | "or" | "eq" | "lt" | "le" | "addChecked" | "subChecked" | "mulChecked"
            | "divFloor" | "mulDivFloor" => {
                let a = child!();
                ensure(child!() == a && a != Outcome)?;
                match op {
                    "and" | "or" => {
                        ensure(a == Bool)?;
                        Bool
                    }
                    "eq" => {
                        extra = a.measure(0)? as u64;
                        Bool
                    }
                    _ => {
                        ensure(matches!(a, U64 | U256))?;
                        if op == "mulDivFloor" {
                            ensure(child!() == a)?;
                            extra = 3;
                        }
                        if op == "lt" || op == "le" {
                            Bool
                        } else {
                            a.option()
                        }
                    }
                }
            }
            "sha256" => {
                extra = match child!() {
                    Bytes32 => 16,
                    Bytes(n) => 16 * (n.div_ceil(64) as u64 + 1),
                    _ => return Err(TYPE),
                };
                Bytes32
            }
            "encodeCanonical" => {
                allocation = child!().measure(0)?;
                ensure(allocation <= 4096)?;
                extra = allocation as u64;
                Bytes(allocation)
            }
            "decodeDatum" => {
                let t = Ty::read(self.next()?)?;
                allocation = t.measure(0)?;
                ensure(allocation <= 4096)?;
                let Bytes(n) = child!() else { return Err(TYPE) };
                extra = 2 * n as u64;
                t.option().checked()?
            }
            "ctxHasCap" => {
                ensure(child!() == Bytes32 && child!() == Bytes(64))?;
                extra = 256;
                Bool
            }
            "accept" => Outcome,
            "reject" => {
                index = self.next()?.index()?;
                Outcome
            }
            _ => {
                index = match op {
                    "ctxTarget" => 0,
                    "ctxRedeemer" => 1,
                    "ctxLogId" => 3,
                    "ctxDomainIdHash" => 4,
                    "ctxTxId" => 5,
                    "ctxPlanId" => 6,
                    "ctxProgramRef" => 7,
                    "ctxAuthorityCutMs" => 8,
                    "ctxEffectiveTimeMs" => 9,
                    "ctxInputs" => 10,
                    "ctxRefInputs" => 11,
                    "ctxOutputs" => 12,
                    "ctxResourceDeltas" => 13,
                    "ctxImports" => 14,
                    "ctxStatements" => 15,
                    "ctxActs" => 16,
                    "ctxAccounts" => 17,
                    "ctxSigners" => 18,
                    _ => return Err(TYPE),
                };
                self.context[index].clone()
            }
        };
        let mut max_steps = 1 + extra;
        let mut scratch = 32 + allocation;
        if matches!(op, "ite" | "matchOption" | "matchVariant") {
            max_steps +=
                args[0].max_steps + args[1..].iter().map(|a| a.max_steps).max().ok_or(TYPE)?;
            scratch += args[0].scratch + args[1..].iter().map(|a| a.scratch).max().ok_or(TYPE)?;
        } else {
            for (i, a) in args.iter().enumerate() {
                if op != "fold" || i != 2 {
                    max_steps += a.max_steps;
                }
                scratch += a.scratch;
            }
        }
        ensure(scratch <= 1048576)?;
        Ok(Node {
            op,
            ty,
            args,
            index,
            literal,
            max_steps,
            scratch,
        })
    }
}

/// A program apart from any context: its body, and the types of what a context gives it.
#[inline(always)]
pub fn parse(program: &V) -> Result<(Node<'_>, [Ty<'_>; 19])> {
    let [fmt, V::Uint(1), datum, redeemer, stream] = program.items()? else {
        return Err(TYPE);
    };
    ensure(fmt.string()? == "chronolog-crl-ast/v2")?;
    // MAX_ENCODED_PROGRAM_BYTES: untaken branches occupy the arena as request bytes and decoded tree.
    ensure(program.encode().len() <= 32768)?;
    let datum = Ty::read(datum)?;
    let redeemer = Ty::read(redeemer)?;
    let mut checker = Checker {
        stream: stream.items()?.iter(),
        nodes: 0,
        env: vec![datum.clone(), redeemer.clone()],
        context: context_types(datum, redeemer),
    };
    let root = checker.read(1, 0)?;
    ensure(root.ty == Outcome && checker.stream.next().is_none())?;
    Ok((root, checker.context))
}

pub fn check_program<'a>(program: &'a V, ctx: &V) -> Result<Node<'a>> {
    let (root, context) = parse(program)?;
    let xs = ctx.items()?;
    ensure(xs.len() == 20 && ctx.encode().len() <= 65536)?;
    for (t, x) in context.iter().zip(xs) {
        t.validate(x)?;
    }
    let caps = xs[19].items()?;
    ensure(caps.len() <= 256)?;
    for pair in caps {
        let [id, tag] = pair.items()? else {
            return Err(TYPE);
        };
        ensure(id.raw()?.len() == 32 && tag.raw()?.len() <= 64)?;
    }
    Ok(root)
}
