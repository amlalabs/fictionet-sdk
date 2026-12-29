import StackProofs.Acceptance.OnMemory
import Library
import FictionetStack.Groups.iface_InterfaceOf_configure

/-! # `configure` does not write the interface's clock -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- `configure` gives back an interface with the clock it had, accepted or refused. -/
theorem iface_configure_keeps_now {im : IpMemory} {s next : ifaceOn! lm im} {addressing : iface.Addressing}
    {answer : Bool} (ran : iface.InterfaceOf.configure lm.mem im.mem s addressing = ok (answer, next)) : next.now = s.now := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨installed, stack⟩, -, ran⟩ := Library.bind_ok_inv ran
  cases installed with
  | false => obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran; rfl
  | true => obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran; rfl

end StackEffect
