import FictionetStack.Groups.tx_Stack_needs_link_drain
import LinkLayer.Effect.Advance
import LinkLayer.Top.PrepareQuiet
import StackProofs.Acceptance.OnMemory

/-! # When the stack skips Link's `prepare`, Link had no frame to offer -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackDriven.Prepare

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

/-- With no frame owed and the cached deadline ahead, Link's `prepare` only moves its clock. -/
theorem link_prepare_when_stack_skips (s : stackOn! lm im)
    (idle : tx.Stack.needs_link_drain lm.mem im.mem s = ok false)
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (clock : s.link.now.val ≤ s.last_now.val) :
    lm.takes.LayerInst.prepare s.link s.last_now = ok (none, LinkEffect.advancedLink s.link s.last_now) := by
  unfold tx.Stack.needs_link_drain at idle
  have inactive := Library.ok_inj idle
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inactive
  have moved := LinkEffect.advancedNow_le clock (le_refl s.last_now.val)
  exact LinkLayerTop.prepare_quiet (by scalar_tac) (by scalar_tac) (by scalar_tac)

#print axioms link_prepare_when_stack_skips

end StackDriven.Prepare
