import FictionetEngineDhcp

/-! # `receive::finite_in_order`, the one place proofs read it

`finite_in_order t1 t2`: both timers are finite and T1 comes before T2.

Form: a `Bool` check. `finite_in_order_eq` is its equation lemma, with the
answer `finiteInOrder t1 t2`. It is the only proof that unfolds
`receive::finite_in_order`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- Both timers finite, T1 before T2. -/
def finiteInOrder : Option Duration → Option Duration → Bool
  | some (.Seconds x), some (.Seconds y) => decide (x < y)
  | _, _ => false

/-- The effect lemma of `receive::finite_in_order`. -/
theorem finite_in_order_eq (t1 t2 : Option Duration) :
    server.receive.finite_in_order t1 t2 = ok (finiteInOrder t1 t2) := by
  unfold server.receive.finite_in_order
  rcases t1 with _ | (x | _) <;> rcases t2 with _ | (y | _) <;> rfl

end DhcpServerRecv
