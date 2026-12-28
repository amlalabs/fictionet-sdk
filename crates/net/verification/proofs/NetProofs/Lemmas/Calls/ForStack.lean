import NetProofs.Acceptance.OpenCalls

/-! # The local end the stack gets -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetAccept

/-- `LocalEndpoint::for_stack` is `forStack`. -/
theorem for_stack_eq (named : LocalEnd) : fictionet_net.socket.LocalEndpoint.for_stack named = ok (forStack named) := by
  unfold fictionet_net.socket.LocalEndpoint.for_stack forStack
  cases named.port with
  | Any => rfl
  | Number port =>
    dsimp only
    split
    · rfl
    · next other => exact (congrArg ok (ite_eq_right other)).symm

/-- The stack chooses the port for `Any` alone. -/
theorem forStack_port {named : LocalEnd} {given : ListenEnd} (asks : forStack named = some given) :
    given.address = named.address ∧ (given.port = 0#u16 ↔ named.port = .Any) ∧
      ∀ port, named.port = .Number port → given.port = port := by
  unfold forStack at asks
  grind

/-- Nothing is asked of the stack for a port given as 0. -/
theorem forStack_none {named : LocalEnd} : forStack named = none ↔ named.port = .Number 0#u16 := by
  unfold forStack
  grind

end NetAccept
