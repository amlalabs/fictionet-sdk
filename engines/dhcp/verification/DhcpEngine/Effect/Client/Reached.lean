import FictionetEngineDhcp.Groups.reached

/-! # `reached`, the one place proofs read it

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
