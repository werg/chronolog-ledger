//! The way out of a fund (`../fund`), which its law names (Spec 17 §6). Once enough checkers have convicted the fund's strategy, this answers in its place: the owner
//! takes money out, or puts in another strategy that was let in under the same law. It trades with nobody.
#[path = "../../fund/src/rules.rs"]
mod rules;

contract::program!(answer);
fn answer(q: &contract::Question) -> Result<contract::Yes, contract::No> {
    rules::answer(q, |_| Err(rules::NO_DEAL))
}
