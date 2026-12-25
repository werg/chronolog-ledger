import PoolProof
/-! Written by whoever checks, never by whoever submits: the promise word for word, so that a theorem of the same name that says less doesn't pass.
What it leans on has to be read too: `Fair` and `part` in `Pools.lean` (the one of `contracts/pool`), and `say`, `means`, `Step`, `Days` in `PoolProof.lean`. -/
open Aeneas Aeneas.Std Result
theorem promise : ∀ {T : Type} (inst : mandate.Terms T) (terms : T) {k : mandate.Kind} {u : U64} {r : mandate.Rules} {m : U64} {d : Nat} {s : Pools.State} {d' : Nat} {p' : mandate.Pool}
    {plan' : Option (Nat × Pools.Holds)}, 0 < m.val → m.val ≤ s.pool.shares → (∀ x, s.plan = some x → d ≤ x.1) →
    PoolProof.Days inst terms k u r m.val d s d' ⟨PoolProof.say p', plan'⟩ → d' < d + r.notice.val →
    Pools.Fair (PoolProof.means k) s.pool (PoolProof.say p') ∧
    ∃ q out, mandate.leave p' m = ok (some (q, out)) ∧ ∀ i, PoolProof.at_ out.val i = Pools.part (PoolProof.say p') m.val i := PoolProof.everybody
#print axioms promise
