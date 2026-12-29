import StackProofs.Top.Glue.PollPublicPollJoinIpLog
import StackProofs.Top.Glue.PollLowerStep

/-! # The message IP sends in one lower step

Read off the native functions `prepare_lower`, `lent` and `emit_ip`, in the order in which
`lower_step` calls them. A step sends one such message at most. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

/-- What IP writes for a plan of its own: the oldest message of its ring, with IP's clock
after the write. -/
def lowerEmitSent (s : stackOn! lm im) (plan : tx.IpOnlyPlan) (out : Slice U8) :
    Result (List (Nat × StackBoundary.Frame)) := do
  if ((plan.link_len <= plan.total) && (plan.total <= plan.frame_len)) && (plan.frame_len <= Slice.len out) then do
    let (part, _) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
      { start := plan.link_len, «end» := plan.total }
    let (after, written) ← (ipTakes im).LayerInst.emit s.ip s.last_now part
    ok (match (fictionet_layer_ip.icmp.Icmp.front (ipMem im) s.ip.host.icmp).match with
      | .ok (some found) => [(after.host.now.val, ⟨RfcFormIpReading.ipAddrOf found.requested.next_hop,
          RfcFormIpReading.ipWire written.val, found.requested.tos.val⟩)]
      | _ => [])
  else ok []

/-- The messages IP owed that one native lower step sends, with their clock. -/
def lowerStepSent (driver : device.Device D) (now : time.Instant) (s : stackOn! lm im) (dev : D) :
    Result (List (Nat × StackBoundary.Frame)) := do
  let (plan, ready) ← tx.Stack.prepare_lower lm.mem im.mem s
  match plan with
  | some (.Ip plan) => do
    let size ← tx.LowerStep.frame_len (.Ip plan)
    let (room, _) ← iface.egress.lent driver dev now size
    match room with
    | none => ok []
    | some out => lowerEmitSent ready plan out
  | _ => ok []

end StackGlue.Poll
