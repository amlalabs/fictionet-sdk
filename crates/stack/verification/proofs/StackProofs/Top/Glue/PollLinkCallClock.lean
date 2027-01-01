import LinkLayer.Effect.ReceiveLimit.LimitedFields
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.States

/-! # The time of what a direct call of the stack adds to Link's log -/

open Aeneas Aeneas.Std fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {s : stackOn! lm im}

/-- On Ethernet the clock of the stack. On bare IP Link's own, which the call does not move and which may be
behind the stack's. -/
def linkCallClock (s : stackOn! lm im) : U64 :=
  match s.link.medium with
  | .Ip => s.link.now
  | .Ethernet => s.last_now

theorem linkCallClock_ip (on : s.link.medium = .Ip) : linkCallClock s = s.link.now := by
  simp only [linkCallClock, on]

theorem linkCallClock_ethernet (on : s.link.medium = .Ethernet) : linkCallClock s = s.last_now := by
  simp only [linkCallClock, on]

/-- The receive limit is no matter of it. -/
theorem linkCallClock_any_limit {limit : Usize} :
    linkCallClock { s with link := LinkLayerTop.limited limit s.link } = linkCallClock s := by
  simp only [linkCallClock, LinkLayerTop.limited_medium, LinkReceiveLimit.limited_now]

theorem linkCallClock_le (behind : s.link.now.val ≤ s.last_now.val) : (linkCallClock s).val ≤ s.last_now.val := by
  cases medium : s.link.medium with
  | Ip => simpa only [linkCallClock_ip medium] using behind
  | Ethernet => simp only [linkCallClock_ethernet medium, Nat.le_refl]

end StackGlue.Poll
