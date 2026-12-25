import PoolProof
/-! Written by whoever checks, never by whoever submits: the promise word for word, so that a theorem of the same name that says less doesn't pass.
What it leans on has to be read too: `Fair`, `product` and `part` in `Pools.lean`, and `say`, `Step`, `Course` in `PoolProof.lean`. -/
open Aeneas Aeneas.Std Result
theorem promise : ∀ {T : Type} (inst : pool.Terms T) (terms : T) {m : U64} {a : Pools.Pool} {p : pool.Pool}, 0 < m.val → m.val ≤ a.shares →
    PoolProof.Course inst terms m.val a (PoolProof.say p) →
    Pools.Fair Pools.product a (PoolProof.say p) ∧
    ∃ q out, pool.leave p m = ok (some (q, out)) ∧ ∀ i, PoolProof.at_ out.val i = Pools.part (PoolProof.say p) m.val i := PoolProof.everybody
#print axioms promise
