import Library
import LinkLayer.Effect.ReceiveLimit.LimitedFields
import StackProofs.Acceptance.PublicProfile
import FictionetStack.Groups.iface_egress_InterfaceOf_turn

/-! State threaded through the translated egress phases. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Concrete Link/IP clock and deadline-cache readiness conditions required on
`stack` before running `InterfaceOf.lower_step`. -/
structure LowerStackReady (s : stackOn! lm im) : Prop where
  linkDue : s.link_due.val = min s.link.due.val s.link.arp_due.val
  linkClock : s.link.now.val ≤ s.last_now.val
  ipClock : s.ip.host.now.val ≤ s.last_now.val

theorem LowerStackReady.any_limit {s : stackOn! lm im} (ready : LowerStackReady s) {limit : Usize} :
    LowerStackReady { s with link := LinkLayerTop.limited limit s.link } where
  linkDue := by simpa using ready.linkDue
  linkClock := by simpa only [LinkReceiveLimit.limited_now] using ready.linkClock
  ipClock := ready.ipClock

theorem LowerStackReady.of_any_limit {s : stackOn! lm im} {limit : Usize}
    (ready : LowerStackReady { s with link := LinkLayerTop.limited limit s.link }) : LowerStackReady s where
  linkDue := by simpa using ready.linkDue
  linkClock := by simpa only [LinkReceiveLimit.limited_now] using ready.linkClock
  ipClock := ready.ipClock

end StackGlue.Poll
