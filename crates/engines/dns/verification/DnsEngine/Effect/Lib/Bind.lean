import Aeneas
import Library

/-! # Reading a run of a translated `do` block

The effect proofs read a run `f … = ok r` of a translated body step by step:
`Library.bind_eq_ok` says a bind answered exactly when its first call answered and
the rest answered from that; `bind_ok_inv` is its reading direction. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Lib


/-- A bind that answered `y`: its first computation answered some `x`, and
the rest answered `y` from it. -/
theorem bind_ok_inv {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- A computation that meets a spec answers. -/
theorem ok_of_spec {α : Type _} {m : Result α} {Q : α → Prop} (h : m ⦃ Q ⦄) :
    ∃ v, m = ok v ∧ Q v := by
  cases m <;> simp_all

theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Result.ok_injective h

end DnsEffect.Lib
