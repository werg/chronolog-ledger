//! What a module says of its own inputs (Spec 04 §5.1): the types of what it is told and keeps, with words for people. The same macros that read a record write this
//! (`record!`, `choice!`, `names!`), so it can't say something else than what the program reads.
//!
//! It lies in the module as a custom section called `words`, which no program reads. A program is named by the hash of its module, so nobody can change it under that name.
//! It is text, one thing a line and what belongs to it between tabs:
//! ```text
//! words 1
//! first <shape>                    what it begins with
//! input <shape>                    what is wanted of it
//! brings <shape>                   bytes that it alone is shown: one of these
//! statement <shape> <name>         what somebody signs for it, by the name of its type
//! row <shape> <prefix> <by> <label> a row of its state, whose key is the prefix and then what tells it from others like it
//! record                           a type, numbered from 0 in the order of these lines, and then its fields:
//! <key> <shape> <unit> <label>
//! choice                           a type, and then its cases: `=<kind> <label>`, each with its fields
//! names                            a type, and then its names: `=<name> <label>`
//! ```
//! A shape is `uint`, `flag`, `text`, `bytes`, `bytes32` (so many), `amount` (32 bytes that are a number), `any`, `empty` (no bytes at all), `raw` (bytes that are no such value), or `@4` for the type with that number, each after as many `?`
//! (or nothing) and `*` (a list of) as it takes.

/// How a value is written.
#[derive(Clone, Copy)]
pub enum Shape {
    Uint,
    Flag,
    Text,
    Bytes,
    Sized(usize),
    Amount,
    Any,
    /// No bytes at all.
    Empty,
    /// Bytes that are no such value.
    Raw,
    Maybe(&'static Shape),
    List(&'static Shape),
    Of(&'static Type),
    /// The type of that name, from inside itself (`Box`): a description can't hold itself. Whoever speaks of it names it in `also`.
    Again(&'static str),
}
/// A type of a program's own. `name` tells it from others here and isn't written.
pub struct Type {
    pub name: &'static str,
    pub form: Form,
}
pub enum Form {
    Record(&'static [Field]),
    Choice(&'static [Case]),
    Names(&'static [Case]),
}
pub struct Field {
    pub key: &'static str,
    pub shape: Shape,
    pub unit: Unit,
    pub label: &'static str,
}
pub struct Case {
    pub tag: &'static str,
    pub fields: &'static [Field],
    pub label: &'static str,
}
/// What a number or a name stands for, where its maker says so.
#[derive(Clone, Copy)]
pub enum Unit {
    None,
    /// Milliseconds since 1970.
    Time,
    /// Milliseconds.
    Span,
    /// So many of 10,000.
    Bps,
    /// The id of an asset.
    Asset,
    /// So much of the asset whose id stands in the field of that name beside it or around it, or in a row: `terms:asset`, and further in `terms:price.of`. Where that is a
    /// list, of the one at the same place in it.
    Sum(&'static str),
    /// A place in such a list, counted from 0.
    Item(&'static str),
    /// What a row with that prefix is told by.
    Row(&'static str),
    /// Bytes that are text.
    Text,
    /// Bytes that are themselves such a value.
    Holds(&'static Shape),
}
/// A row of its state: its key is `prefix` and then what tells it from others like it.
pub struct Row {
    pub prefix: &'static str,
    /// `id`: 32 bytes. `u64`, `u32`, `u16`: a number, big-endian. `rest`: whatever else. Empty: there is one such row.
    pub by: &'static str,
    pub shape: Shape,
    pub label: &'static str,
}
pub struct Statement {
    pub name: &'static str,
    pub shape: Shape,
}
pub struct Words {
    pub first: Shape,
    pub input: Shape,
    /// Each of what it may be shown.
    pub brings: &'static [Shape],
    pub statements: &'static [Statement],
    pub rows: &'static [Row],
    /// Types that hold themselves.
    pub also: &'static [Shape],
}

/// The most types that one module speaks of.
const MOST_TYPES: usize = 128;
/// The most characters in a label. A longer one nobody would read, and no window shows it.
pub const MAX_LABEL: usize = 80;

struct Writer<const N: usize> {
    out: [u8; N],
    /// How much there is, also where `out` has no room for it.
    len: usize,
    types: [Option<&'static Type>; MOST_TYPES],
}
impl<const N: usize> Writer<N> {
    const fn put(&mut self, text: &str) {
        let (bytes, mut i) = (text.as_bytes(), 0);
        while i < bytes.len() {
            if self.len < N {
                self.out[self.len] = bytes[i];
            }
            self.len += 1;
            i += 1;
        }
    }
    /// Something that has to stay in its place: no tab and no end of a line.
    const fn cell(&mut self, text: &str) {
        let (bytes, mut i) = (text.as_bytes(), 0);
        while i < bytes.len() {
            assert!(bytes[i] >= b' ', "a name or a label holds a control character");
            i += 1;
        }
        self.put("\t");
        self.put(text);
    }
    const fn label(&mut self, text: &str) {
        assert!(label_is_good(text), "no window shows such a label: at most 80 bytes of letters, single spaces and , . ' - / ? ! &");
        self.cell(text);
    }
    const fn number(&mut self, n: usize) {
        if n > 9 {
            self.number(n / 10);
        }
        self.put(["0", "1", "2", "3", "4", "5", "6", "7", "8", "9"][n % 10]);
    }
    /// The number of a type, which it gets where it is first named.
    const fn number_of(&mut self, of: &'static Type) -> usize {
        let mut i = 0;
        while i < MOST_TYPES {
            match self.types[i] {
                Some(known) if same(known.name, of.name) => return i,
                Some(_) => i += 1,
                None => {
                    self.types[i] = Some(of);
                    return i;
                }
            }
        }
        panic!("more types than a description may have")
    }
    const fn shape(&mut self, of: &Shape) {
        match of {
            Shape::Uint => self.put("uint"),
            Shape::Flag => self.put("flag"),
            Shape::Text => self.put("text"),
            Shape::Bytes => self.put("bytes"),
            Shape::Sized(n) => {
                self.put("bytes");
                self.number(*n);
            }
            Shape::Amount => self.put("amount"),
            Shape::Any => self.put("any"),
            Shape::Empty => self.put("empty"),
            Shape::Raw => self.put("raw"),
            Shape::Maybe(x) => {
                self.put("?");
                self.shape(x);
            }
            Shape::List(x) => {
                self.put("*");
                self.shape(x);
            }
            Shape::Of(t) => {
                let n = self.number_of(t);
                self.put("@");
                self.number(n);
            }
            Shape::Again(name) => {
                let mut i = 0;
                while i < MOST_TYPES {
                    match self.types[i] {
                        Some(known) if same(known.name, name) => break,
                        Some(_) => i += 1,
                        None => panic!("a type that holds itself has to stand in `also`"),
                    }
                }
                self.put("@");
                self.number(i);
            }
        }
    }
    const fn unit(&mut self, unit: &Unit) {
        self.put("\t");
        match unit {
            Unit::None => {}
            Unit::Time => self.put("time"),
            Unit::Span => self.put("span"),
            Unit::Bps => self.put("bps"),
            Unit::Asset => self.put("asset"),
            Unit::Text => self.put("text"),
            Unit::Sum(of) => {
                self.put("sum ");
                self.put(of);
            }
            Unit::Item(of) => {
                self.put("item ");
                self.put(of);
            }
            Unit::Row(name) => {
                self.put("row ");
                self.put(name);
            }
            Unit::Holds(shape) => {
                self.put("holds ");
                self.shape(shape);
            }
        }
    }
    const fn fields(&mut self, fields: &[Field]) {
        let mut i = 0;
        while i < fields.len() {
            let Field { key, shape, unit, label } = &fields[i];
            self.put(key);
            self.put("\t");
            self.shape(shape);
            self.unit(unit);
            self.label(label);
            self.put("\n");
            i += 1;
        }
    }
    const fn cases(&mut self, cases: &[Case]) {
        let mut i = 0;
        while i < cases.len() {
            self.put("=");
            self.put(cases[i].tag);
            self.label(cases[i].label);
            self.put("\n");
            self.fields(cases[i].fields);
            i += 1;
        }
    }
    const fn all(&mut self, w: &Words) {
        let mut i = 0;
        while i < w.also.len() {
            if let Shape::Of(t) = w.also[i] {
                self.number_of(t);
            }
            i += 1;
        }
        self.put("words 1\nfirst\t");
        self.shape(&w.first);
        self.put("\ninput\t");
        self.shape(&w.input);
        let mut i = 0;
        while i < w.brings.len() {
            self.put("\nbrings\t");
            self.shape(&w.brings[i]);
            i += 1;
        }
        let mut i = 0;
        while i < w.statements.len() {
            self.put("\nstatement\t");
            self.shape(&w.statements[i].shape);
            self.cell(w.statements[i].name);
            i += 1;
        }
        let mut i = 0;
        while i < w.rows.len() {
            let Row { prefix, by, shape, label } = &w.rows[i];
            self.put("\nrow\t");
            self.shape(shape);
            self.cell(prefix);
            self.cell(by);
            self.label(label);
            i += 1;
        }
        self.put("\n");
        // Whatever these name is written after them, until none is new
        let mut i = 0;
        while i < MOST_TYPES {
            let Some(of) = self.types[i] else { return };
            match &of.form {
                Form::Record(fields) => {
                    self.put("record\n");
                    self.fields(fields);
                }
                Form::Choice(cases) => {
                    self.put("choice\n");
                    self.cases(cases);
                }
                Form::Names(names) => {
                    self.put("names\n");
                    self.cases(names);
                }
            }
            i += 1;
        }
    }
}
const fn same(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}
/// What a window asks of a label (`packages/kit/src/words.ts`), as far as it is ASCII: no digit, no quote and no bracket, so that it stays in its place. The window asks for one writing too.
const fn label_is_good(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        let space = c == b' ' && i > 0 && i + 1 < bytes.len() && bytes[i - 1] != b' ';
        if !(c.is_ascii_alphabetic() || c >= 0x80 || space || matches!(c, b',' | b'.' | b'\'' | b'-' | b'/' | b'?' | b'!' | b'&')) {
            return false;
        }
        i += 1;
    }
    bytes.len() <= MAX_LABEL
}

/// How long the section is, and the section.
pub const fn size(w: &Words) -> usize {
    written::<0>(w).1
}
pub const fn write<const N: usize>(w: &Words) -> [u8; N] {
    written(w).0
}
const fn written<const N: usize>(w: &Words) -> ([u8; N], usize) {
    let mut to = Writer { out: [0; N], len: 0, types: [None; MOST_TYPES] };
    to.all(w);
    (to.out, to.len)
}

/// What a number or a name stands for, as it is written in `record!` and `choice!` after a field's key: `= "untilMs" as "Ends" (time)`.
#[macro_export]
macro_rules! unit {
    () => { $crate::described::Unit::None };
    (time) => { $crate::described::Unit::Time };
    (span) => { $crate::described::Unit::Span };
    (bps) => { $crate::described::Unit::Bps };
    (asset) => { $crate::described::Unit::Asset };
    (text) => { $crate::described::Unit::Text };
    (sum $of:literal) => { $crate::described::Unit::Sum($of) };
    (item $of:literal) => { $crate::described::Unit::Item($of) };
    (row $name:literal) => { $crate::described::Unit::Row($name) };
    (holds $of:ty) => { $crate::described::Unit::Holds(&<$of as $crate::cbor::Cbor>::SHAPE) };
}
/// The fields of a record or a case.
#[macro_export]
macro_rules! fields {
    ($($key:literal $ty:ty, ($($label:literal)?) ($($unit:tt)*);)*) => {
        &[$($crate::described::Field { key: $key, shape: <$ty as $crate::cbor::Cbor>::SHAPE, unit: $crate::unit!($($unit)*), label: concat!($($label)?) }),*]
    };
}
/// What names a type here: where it stands in the source.
#[macro_export]
macro_rules! described {
    ($name:ident, $form:expr) => {{
        static TYPE: $crate::described::Type = $crate::described::Type { name: <$name as $crate::cbor::Cbor>::NAME, form: $form };
        $crate::described::Shape::Of(&TYPE)
    }};
}
