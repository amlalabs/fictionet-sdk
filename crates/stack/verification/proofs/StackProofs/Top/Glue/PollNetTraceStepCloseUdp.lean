import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceUdpSaw
import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFacade

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A close finishes no datagram: the ones still queued leave later. -/
theorem udpCloseCalls_finish {U P : Type} (slot : Usize) (row : Option (fictionet_layer_udp.Socket U P)) :
    UdpFinishNothing (udpCloseCalls slot row) := by
  cases row with
  | none => exact fun _ here => nomatch here
  | some _ =>
    intro item here
    rcases List.mem_pair.mp here with rfl | rfl <;> rfl

/-- A native close of a UDP row, for any call that made it: the step is the record of the close. -/
theorem PublicCall.StepsSaw.udpClosed {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next))
    {call : PublicCall p before (before.withUdp next)} (device : call.DeviceCalls [])
    (named : ∀ record, UdpCloseRecord p.udp before.sockets.udp next handle answer record → call.UdpCallsOf model record)
    (ip : call.IpSteps [] := by exact rfl) : call.StepsSaw model := by
  obtain ⟨table, outcome⟩ :=
    udpSockets_close_outcome p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory reached.udp.carrier.table minted ran
  cases answer with
  | Err _ =>
    obtain ⟨_, rfl⟩ := outcome
    exact .udpStays device reached (named _ rfl) ip
  | Ok _ =>
    obtain ⟨slot, _, _, row, closed⟩ := outcome
    obtain ⟨q, tagged, st, ordinals⟩ := reached.udp.aligned
    obtain ⟨rows, run, refits, q', made, are, st⟩ := closed.source_state p.storage.udpLayer.rows st
    obtain rfl := Library.ok_inj (st.body.count.symm.trans table.rowCount)
    obtain ⟨valid, there⟩ := reached.udpRanExact
      (fun item here => (List.mem_append.mp here).elim (udpCloseCalls_host slot row item) (are.host item)) table .same
      (closed.rooms_made reached.udp.rooms) (by rw [closed.fields]; exact ⟨rfl, rfl, rfl⟩) ⟨q', tagged, st, ordinals⟩
      fun item here => (List.mem_append.mp here).elim (udpCloseCalls_finish slot row item) (are.finish item)
    exact ⟨_, _, .udp call model _ (named _ ⟨slot, row, run, refits, _, closed.lookup, closed.priorRow, table.rowCount, are, rfl⟩),
      valid call device ip, there⟩

/-- `closeUdp` moves a reached state to a reached state. -/
theorem PublicCall.closeUdp_stepsSaw {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.UdpTable}
      (ran : sockets.calls.UdpCallsMutAUdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.closeUdp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).StepsSaw model :=
  .udpClosed reached minted (StackEffect.udp_view_close _ ▸ ran) rfl fun _ named => named

#print axioms PublicCall.StepsSaw.udpClosed
#print axioms PublicCall.closeUdp_stepsSaw
end StackGlue.Poll
