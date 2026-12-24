import StackProofs.Top.Glue.PollNetTraceSaw

/-! # The step of a call on the UDP table, with the record its native reads name

`PublicCall.StepsSaw.udpRan` is `PublicCall.Steps.udpRan` (PollNetTraceUdpRan.lean) with the step named:
the model after is the model before with `run` and `items` added, and the call's record
(`PublicCall.UdpCallsOf`, PollNetTraceUdpCalls.lean) is those. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- A call on the UDP table whose record is `run` and `items`. -/
theorem PublicCall.StepsSaw.udpRan {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem} (named : call.UdpCallsOf model (.ran run items))
    (host : UdpHostItems items)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows)
    (rooms : UdpRoomsMade p.udp next)
    (slot : next.udp.send_error = before.sockets.udp.udp.send_error ∧
      next.udp.send_error_at = before.sockets.udp.udp.send_error_at)
    (moved : ∀ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg
        model.base.udpFacts model.base.udpRows before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged
        model.udp.entries model.udp.lookups model.udp.refusal →
      ∃ q', PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
        model.base.udpRows next.udp (model.udp.ordinary ++ run)
        (model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q' tagged model.udp.entries
        model.udp.lookups model.udp.refusal)
    (passes : UdpFinishNothing items := by intro _ here; cases here)
    (ip : call.IpSteps [] := by exact rfl) :
    call.StepsSaw model :=
  let ⟨valid, there⟩ := PublicReached.udpRanExact reached host table rooms slot moved passes
  ⟨_, _, .udp call model (.ran run items) named, valid call device ip, there⟩

/-- A call on the UDP table that left the table as it was and whose record is empty. -/
theorem PublicCall.StepsSaw.udpStays {call : PublicCall p before (before.withUdp before.sockets.udp)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (named : call.UdpCallsOf model (.ran [] [])) (ip : call.IpSteps [] := by exact rfl) : call.StepsSaw model :=
  .udpRan device reached named (fun _ here => nomatch here) reached.udp.carrier.table reached.udp.rooms ⟨rfl, rfl⟩
    (fun q _ st => ⟨q, by simpa using st⟩) (ip := ip)

/-- A successful push names the same datagram in the native receipt and the model step. -/
theorem PublicCall.StepsSaw.udpPushed {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows) (rooms : UdpRoomsMade p.udp next)
    (push : UdpPushReceipt before next)
    (named : ∀ {s nextModel seen}, UdpPushReceipt.Sends before push s → UdpSendMade model s nextModel seen →
      call.UdpMadeOf model nextModel seen)
    (ip : call.IpSteps [] := by exact rfl) : call.StepsSaw model := by
  obtain ⟨s, native, checked⟩ := reached.pushExact push
  obtain ⟨pos, run, added, queue, events, holds, valid, there⟩ := checked.accepted device reached table rooms ip
  exact .made (named native ⟨run, added, pos, queue, events, holds, rfl, rfl⟩) valid there

#print axioms PublicCall.StepsSaw.udpPushed
#print axioms PublicCall.StepsSaw.udpRan
#print axioms PublicCall.StepsSaw.udpStays

end StackGlue.Poll
