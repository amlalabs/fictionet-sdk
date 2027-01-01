import StackProofs.Top.Glue.PollNetTraceIpOp
import StackProofs.Top.Glue.PollLowerStep

/-! # The calls of IP that one lower step makes

Each definition follows the native function of its name, branch by branch, and lists the calls
of IP in the order they run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

local notation "Calls" => List (IpCallAt im)

/-- The retry IP is told: Link's next time, when Link has nothing to send now and knows one. -/
def lowerRetry (s : stackOn! lm im) (idle : Bool) (retry : layer.Retry) : Result layer.Retry := do
  match idle, retry with
  | true, .OnLowerProgress =>
    let wake ← lm.takes.LayerInst.wake s.link
    if wake > s.last_now then if wake != core.num.U64.MAX then ok (.At wake) else ok retry else ok retry
  | _, _ => ok retry

/-- `prepare_lower_ip`: IP's own next packet, and what IP is told when Link cannot send it. -/
def lowerIpCalls (s : stackOn! lm im) : Result Calls := do
  let (offered, prepared) ← (ipTakes im).LayerInst.prepare s.ip s.last_now
  let first : IpCallAt im := ⟨.prepare offered, s.last_now, s.ip, prepared⟩
  match offered with
  | none => ok [first]
  | some unit => do
    let (sending, _) ← lm.takes.LayerInst.header s.link unit.requested
    match sending with
    | .Now _ => ok [first]
    | .Never why => do
      let after ← (ipTakes im).LayerInst.unsent prepared s.last_now why
      ok [first, ⟨.unsent why, s.last_now, prepared, after⟩]
    | .Later => do
      let (step, waiting) ← tx.Stack.prepare_ip lm.mem im.mem s
      match step with
      | some (.DrainLink (some retry)) => do
        let (next, drained) ← tx.Stack.prepare_link lm.mem im.mem waiting
        let retry ← lowerRetry drained next.isNone retry
        let after ← (ipTakes im).LayerInst.deferred_for drained.ip drained.last_now retry
        ok [first, ⟨.deferredFor retry, drained.last_now, drained.ip, after⟩]
      | _ => ok [first]

/-- IP's turn in `prepare_lower`: its packet, or its clock alone when it has nothing to do. -/
def lowerRestCalls (s : stackOn! lm im) : Result Calls := do
  let due ← tx.Stack.needs_ip_drain lm.mem im.mem s
  if due then lowerIpCalls s
  else do
    let host ← Host.path_mtu_clock (ipMem im) s.ip.host s.last_now
    ok [⟨.pathMtuClock, s.last_now, s.ip, { s.ip with host := host }⟩]

/-- `prepare_lower`: Link first, and IP only when Link has no frame. -/
def lowerPrepareCalls (s : stackOn! lm im) : Result Calls := do
  let due ← tx.Stack.needs_link_drain lm.mem im.mem s
  if due then do
    let (plan, next) ← tx.Stack.prepare_link lm.mem im.mem s
    match plan with
    | none => lowerRestCalls next
    | some _ => ok []
  else do
    let link ← fictionet_layer_link.Link.advance lm.mem s.link s.last_now
    lowerRestCalls { s with link := link }

/-- `emit_lower`: IP hears of Link's frame, or writes its own packet. -/
def lowerEmitCalls (s : stackOn! lm im) (step : tx.LowerStep) (out : Slice U8) : Result Calls := do
  match step with
  | .Link plan =>
    if (plan.len <= plan.frame_len) && (plan.frame_len <= Slice.len out) then do
      let after ← (ipTakes im).LayerInst.lower_progress s.ip
      ok [⟨.lowerProgress, s.last_now, s.ip, after⟩]
    else ok []
  | .Ip plan =>
    if ((plan.link_len <= plan.total) && (plan.total <= plan.frame_len)) && (plan.frame_len <= Slice.len out) then do
      let (part, _) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        { start := plan.link_len, «end» := plan.total }
      let (after, written) ← (ipTakes im).LayerInst.emit s.ip s.last_now part
      ok [⟨.emit part written, s.last_now, s.ip, after⟩]
    else ok []

/-- `lower_step`: the preparation, and the write when the device lends the octets. -/
def lowerStepCalls (driver : device.Device D) (now : fictionet_core.Time) (s : stackOn! lm im) (dev : D) : Result Calls := do
  let prepare ← lowerPrepareCalls s
  let (plan, ready) ← tx.Stack.prepare_lower lm.mem im.mem s
  match plan with
  | none => ok prepare
  | some step => do
    let size ← tx.LowerStep.frame_len step
    let (room, _) ← iface.egress.lent driver dev now size
    match room with
    | none => ok prepare
    | some out => do
      let emit ← lowerEmitCalls ready step out
      ok (prepare ++ emit)

end StackGlue.Poll
