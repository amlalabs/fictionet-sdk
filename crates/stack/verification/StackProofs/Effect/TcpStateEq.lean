import FictionetStack.Groups.sockets_tcp_State_Insts_CoreCmpPartialEqState_eq

/-! # `==` of the state a TCP socket shows -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `==` answers whether the two states are the same. -/
theorem tcp_state_eq (left right : sockets.tcp.State) :
    ∃ same, sockets.tcp.State.Insts.CoreCmpPartialEqState.eq left right = ok same ∧
      (same = true ↔ left = right) := by
  unfold sockets.tcp.State.Insts.CoreCmpPartialEqState.eq
  cases left <;> cases right <;> simp [sockets.tcp.State.read_discriminant]

end StackEffect
