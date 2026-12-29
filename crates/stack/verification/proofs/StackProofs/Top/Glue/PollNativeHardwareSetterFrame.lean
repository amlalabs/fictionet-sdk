import StackProofs.Acceptance.OnMemory
import FictionetStack
import Library
import LinkLayer.Top.Hardware
import StackProofs.Effect.Tx.Memory

/-! # The stack's hardware address setter writes the link's address alone

The setter and the reader return on every stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Whatever `set_hardware_addr` answers, the stack after it is the stack before with the link's
address in place of its own (`LinkHardware.set_hardware_addr_spec`). -/
theorem stack_set_hardware_addr_frame {s next : stackOn! lm im} {address : Option (Std.Array U8 6#usize)}
    {answer : Bool} (ran : Stack.set_hardware_addr lm.mem im.mem s address = ok (answer, next)) :
    ∃ x, next = { s with link := { s.link with address := x } } := by
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_spec, Std.bind_ok] at ran
  split at ran <;> (try split at ran) <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran; exact ⟨_, rfl⟩)

/-- The stack's call is the link's. -/
theorem stack_set_hardware_addr_call {s next : stackOn! lm im} {address : Option (Std.Array U8 6#usize)}
    {answer : Bool} (ran : Stack.set_hardware_addr lm.mem im.mem s address = ok (answer, next)) :
    fictionet_layer_link.Link.set_hardware_addr lm.mem s.link address = ok (answer, next.link) := by
  unfold Stack.set_hardware_addr at ran
  obtain ⟨⟨_, _⟩, set, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact set

/-- The setter returns on every stack, with any argument. -/
theorem stack_set_hardware_addr_returns (s : stackOn! lm im) (address : Option (Std.Array U8 6#usize)) :
    ∃ answer next, Stack.set_hardware_addr lm.mem im.mem s address = ok (answer, next) := by
  unfold Stack.set_hardware_addr
  rw [LinkHardware.set_hardware_addr_spec, Std.bind_ok]
  split <;> (try split) <;> exact ⟨_, _, rfl⟩

/-- The reader returns on every stack. -/
theorem stack_hardware_addr_returns (s : stackOn! lm im) : ∃ answer, Stack.hardware_addr lm.mem im.mem s = ok answer := by
  unfold Stack.hardware_addr
  exact ⟨_, LinkHardware.hardware_addr_spec _ _⟩

#print axioms stack_set_hardware_addr_frame
#print axioms stack_set_hardware_addr_returns
#print axioms stack_hardware_addr_returns

end StackGlue.Poll
