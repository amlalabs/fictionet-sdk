import FictionetEngineDhcp

/-! # `table::active`, the one place proofs read it

`active b now`: the row holds a live lease that has not expired at `now`
(seconds).

Form: straight-line (one outcome). `active_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether row `b` holds a live lease at `now` seconds. -/
def activeAt (b : server.Binding) (now : Nat) : Bool :=
  match b.state with
  | .Live =>
    match b.expires_s with
    | none => true
    | some t => decide (now < t.val)
  | .Released => false

/-- The effect lemma of `table::active`. -/
theorem active_eq (b : server.Binding) (n : U64) :
    server.table.active b n = ok (activeAt b n.val) := by
  unfold server.table.active activeAt
  cases b.state <;> cases b.expires_s <;> simp

end DhcpServerEffect
