import StackProofs.Acceptance.OnMemory
import Library
import FictionetStack.Groups.iface_InterfaceOf_configure

/-! # `configure` does not write the interface's clock -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- `configure` gives back an interface with the clock it had, accepted or refused. -/
theorem iface_configure_keeps_now {R MB : Usize} {s next : ifaceOn! lm R MB} {addressing : iface.Addressing}
    {answer : Bool} (ran : iface.InterfaceOf.configure lm.mem s addressing = ok (answer, next)) : next.now = s.now := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨installed, stack⟩, -, ran⟩ := Library.bind_ok_inv ran
  cases installed with
  | false => obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran; rfl
  | true => obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran; rfl

end StackEffect
