import CoreProofs.Lemmas.CountedBound
import Library

/-! # Shared inversion helpers for `Work` proofs

Counted-monad inversion lemmas shared across `Work` modules. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Common

section Helpers

unseal Counted.C
unseal Counted.Bounded
attribute [local implicit_reducible] Counted.C

/-- Construct a `Bounded` proof by bounding every successful `.run` cost. -/
theorem bounded_of_run {α : Type _} {t : C α} {K : Nat}
    (h : ∀ r c, t.run = ok (r, c) → c ≤ K) : Bounded t K := h

/-- Inversion for `(C.pure a).run = ok (r, c)`. -/
theorem run_pure_inv {α : Type _} {a r : α} {c : Nat}
    (h : (Counted.C.pure a).run = ok (r, c)) : r = a ∧ c = 0 := by
  simp only [Counted.C.run, Counted.C.pure, ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- Inversion for `Counted.tick.run = ok (u, c)`. -/
theorem run_tick_inv {u : PUnit} {c : Nat}
    (h : Counted.tick.run = ok (u, c)) : c = 1 := by
  simp only [Counted.C.run, Counted.tick, ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- Inversion for `(Counted.lift m).run = ok (a, c)`. -/
theorem run_lift_inv {α : Type _} {m : Result α} {a : α} {c : Nat}
    (h : (Counted.lift m).run = ok (a, c)) : m = ok a ∧ c = 0 := by
  simp only [Counted.C.run, Counted.lift] at h
  obtain ⟨x, hx, he⟩ := Counted.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at he
  exact ⟨he.1 ▸ hx, he.2.symm⟩

/-- Inversion for `(Counted.storage m).run = ok (a, c)`. -/
theorem run_storage_inv {α : Type _} {m : Result α} {a : α} {c : Nat}
    (h : (Counted.storage m).run = ok (a, c)) : m = ok a ∧ c = 1 := by
  simp only [Counted.C.run, Counted.storage, Counted.costed] at h
  obtain ⟨x, hx, he⟩ := Counted.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at he
  exact ⟨he.1 ▸ hx, he.2.symm⟩

end Helpers

/-- Inversion for a `C.bind Counted.tick k` run. -/
theorem run_tick_bind_inv {α : Type _} {k : PUnit → C α} {r : α} {c : Nat}
    (h : (C.bind Counted.tick k).run = ok (r, c)) :
    ∃ c', (k PUnit.unit).run = ok (r, c') ∧ c = 1 + c' := by
  obtain ⟨u, c1, c2, h1, h2, hc⟩ := Counted.run_bind_inv_explicit h
  cases u
  have h1' : c1 = 1 := run_tick_inv h1
  exact ⟨c2, h2, by omega⟩

/-- Inversion for a `C.bind (Counted.lift m) k` run. -/
theorem run_lift_bind_inv {α β : Type _} {m : Result α} {k : α → C β} {r : β} {c : Nat}
    (h : (C.bind (Counted.lift m) k).run = ok (r, c)) :
    ∃ a, m = ok a ∧ (k a).run = ok (r, c) := by
  obtain ⟨a, c1, c2, h1, h2, hc⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨hm, hc1⟩ := run_lift_inv h1
  exact ⟨a, hm, by rw [hc, hc1, Nat.zero_add]; exact h2⟩

end RouterProofs.Work.Common
