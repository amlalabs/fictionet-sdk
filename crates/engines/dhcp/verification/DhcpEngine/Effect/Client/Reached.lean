import FictionetEngineDhcp.Groups.reached
import DhcpEngine.Effect.Result

/-! # `reached`, the one place proofs read it

Form: one equation lemma (`reached_eq`, `reached_eq`, `reached_eq`), since the call always answers.

`reached now t` answers whether the moment `t` has come at `now` (`rch`,
`reached_eq`). `ite_ok` reads an `if` between two answers. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

theorem ite_ok {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then (ok a : Result α) else ok b) = ok (if p then a else b) := by
  split <;> rfl

/-- `reached`: whether the moment `t` has come at `now`. -/
def rch (now : U64) (t : Option U64) : Bool :=
  match t with
  | none => false
  | some x => decide (x ≤ now)

theorem reached_eq (now : U64) (t : Option U64) : reached now t = ok (rch now t) := by
  cases t <;> rfl

theorem rch_iff (now : U64) (t : Option U64) :
    rch now t = true ↔ ∃ x, t = some x ∧ x.val ≤ now.val := by
  cases t with
  | none => simp [rch]
  | some x => simp [rch, UScalar.le_equiv]

end DhcpClientTimers

namespace DhcpClientStart

section Moved_6457


/-- Whether the moment `t` has come at `now` (`reached`). -/
def reachedB (now : U64) (t : Option U64) : Bool :=
  match t with
  | none => false
  | some t => decide (t ≤ now)

theorem reached_eq (now : U64) (t : Option U64) : reached now t = ok (reachedB now t) := by
  cases t <;> rfl

theorem reachedB_true (now : U64) (t : Option U64) (h : reachedB now t = true) :
    ∃ x, t = some x ∧ x.val ≤ now.val := by
  cases t with
  | none => simp [reachedB] at h
  | some x =>
    simp only [reachedB, decide_eq_true_eq] at h
    exact ⟨x, rfl, (UScalar.le_equiv _ _).1 h⟩

end Moved_6457

end DhcpClientStart

namespace DhcpClientStageRenew

section Moved_876


/-- `reached` as a Boolean. -/
def reachedB (now : U64) (target : Option U64) : Bool :=
  match target with
  | none => false
  | some t => decide (t ≤ now)

theorem reached_eq (now : U64) (target : Option U64) :
    reached now target = ok (reachedB now target) := by
  cases target <;> rfl

theorem reachedB_true (now : U64) (target : Option U64) (h : reachedB now target = true) :
    ∃ t, target = some t ∧ t.val ≤ now.val := by
  cases target with
  | none => cases h
  | some t =>
    refine ⟨t, rfl, ?_⟩
    have : t ≤ now := of_decide_eq_true h
    exact (UScalar.le_equiv _ _).1 this

theorem reachedB_false (now : U64) (t : U64) (h : reachedB now (some t) = false) :
    now.val < t.val := by
  have : ¬ t ≤ now := of_decide_eq_false h
  have h' : ¬ t.val ≤ now.val := fun h'' => this ((UScalar.le_equiv _ _).2 h'')
  omega

end Moved_876

end DhcpClientStageRenew
