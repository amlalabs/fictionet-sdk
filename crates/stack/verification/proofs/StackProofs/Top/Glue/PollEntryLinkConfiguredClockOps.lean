import LinkLayer.Top.ReachedClock
import StackProofs.Acceptance.OnMemory

/-! # The stack prepares Link's frames alike from a Link whose clock is behind -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_link
open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The native lower prepare agrees with preparation at the staged Link
clock. Both branches replace the input Link state before continuing into IP. -/
theorem stack_prepare_lower_eq_at_link_target
    {im : IpMemory} (s : stackOn! lm im) {targetClock : U64}
    (clock : s.link.now.val ≤ targetClock.val)
    (reached : targetClock.val ≤ (Machines.callNow s.last_now).val) :
    tx.Stack.prepare_lower lm.mem im.mem s =
      tx.Stack.prepare_lower lm.mem im.mem { s with link := { s.link with now := targetClock } } := by
  have prepareEq := ReachedClock.prepare (s := s.link) clock reached
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem s.link s.last_now =
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem { s.link with now := targetClock } s.last_now at prepareEq
  have advanceEq := ReachedClock.advance (s := s.link) clock reached
  unfold tx.Stack.prepare_lower tx.Stack.needs_link_drain tx.Stack.prepare_lower_link tx.Stack.prepare_link
  simp only [prepareEq, advanceEq]

end StackGlue.Poll
