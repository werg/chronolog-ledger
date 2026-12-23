//! What it takes a module to judge a step, for whoever reads its meter between the calls
//! (`conformance/work.test.ts`). Checking signatures is the host's work on a replica, so what they came to is
//! found out first and only looked up while the meter counts.
use crate::{judge, unhex, whole, Answer, Double, Request};
use ledger::ids::Id;
use ledger::judge::{Bench, Limited};
use ledger::state::{apply, Host, Key, Rule};
use std::cell::{Cell, RefCell};

struct Heard<'a> {
    of: &'a Double,
    known: RefCell<Vec<bool>>,
    /// How many were looked up; none while they are found out.
    next: Cell<Option<usize>>,
}
impl Host for Heard<'_> {
    fn verify(&self, key: &[u8], message: &Id, signature: &[u8]) -> bool {
        if let Some(at) = self.next.get() {
            self.next.set(Some(at + 1));
            return self.known.borrow()[at];
        }
        let good = self.of.verify(key, message, signature);
        self.known.borrow_mut().push(good);
        good
    }
    fn proves(&self, root: &Id, row: &Key, value: Option<&[u8]>, proof: &[u8]) -> bool {
        self.of.proves(root, row, value, proof)
    }
}
impl Bench for Heard<'_> {
    fn interpreter(&self) -> Id {
        self.of.interpreter()
    }
    fn witnessed<'a>(&'a self, root: &Id, witness: &[u8]) -> Rule<Box<dyn Limited + 'a>> {
        self.of.witnessed(root, witness)
    }
}

pub struct Work {
    request: Request,
    host: Heard<'static>,
    at: usize,
    pub last: Option<Answer>,
}
impl Work {
    pub fn open(line: &[u8]) -> Option<Self> {
        let request = whole(&unhex(line)?, crate::request).ok()?;
        Some(Self { request, host: Heard { of: &Double, known: RefCell::default(), next: Cell::new(None) }, at: 0, last: None })
    }
    /// Get the next step ready; false when there is none.
    pub fn ready(&mut self) -> bool {
        if self.at == self.request.steps.len() {
            return false;
        }
        self.host.known.borrow_mut().clear();
        self.host.next.set(None);
        judge(&self.request, self.at, &self.host);
        self.host.next.set(Some(0));
        true
    }
    /// The most it can count, as whoever orders asks before anything is judged.
    pub fn bound(&self) -> u64 {
        crate::bound(&self.request, self.at)
    }
    /// Judge it. Its writes are left for `done`, as a replica changes the tree once for many.
    pub fn judge(&mut self) {
        let (answer, writes) = judge(&self.request, self.at, &self.host).unwrap_or_else(|| (crate::refused("fault", 0, 0), Default::default()));
        self.last = Some(answer);
        apply(&mut self.request.rows, writes);
        self.at += 1;
    }
}
