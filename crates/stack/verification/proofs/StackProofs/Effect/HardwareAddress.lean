import StackProofs.Acceptance.OnMemory
import FictionetStack
import Library
import LinkLayer.Top.Hardware

/-! # What the stack's calls on its hardware address do -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- The stack answers the link's address on Ethernet, and none on bare IP. -/
theorem hardware_addr_eq (s : stackOn! lm im) :
    Stack.hardware_addr lm.mem im.mem s = ok (match s.link.medium with | .Ethernet => some s.link.address | .Ip => none) := by
  unfold Stack.hardware_addr
  exact LinkHardware.hardware_addr_spec _ _

/-- A hardware address the setter took is the link's, and the link is an Ethernet. -/
theorem set_hardware_addr_taken {before after : stackOn! lm im} {address : Std.Array U8 6#usize}
    (ran : Stack.set_hardware_addr lm.mem im.mem before (some address) = ok (true, after)) :
    after.link.address = address ∧ after.link.medium = .Ethernet := by
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_spec, Std.bind_ok] at ran
  cases on : before.link.medium <;> simp only [on] at ran
  · split at ran
    · cases (Library.ok_pair_inj ran).1
    · cases (Library.ok_pair_inj ran).2; exact ⟨rfl, rfl⟩
  · cases (Library.ok_pair_inj ran).1

/-- A hardware address the setter refused changes nothing. -/
theorem set_hardware_addr_refused {before after : stackOn! lm im} {address : Option (Std.Array U8 6#usize)}
    (ran : Stack.set_hardware_addr lm.mem im.mem before address = ok (false, after)) : after = before := by
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_spec, Std.bind_ok] at ran
  split at ran <;> (try split at ran) <;>
    first | exact (Library.ok_pair_inj ran).2.symm | cases (Library.ok_pair_inj ran).1

end StackEffect
