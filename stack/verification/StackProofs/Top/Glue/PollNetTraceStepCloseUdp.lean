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

/-- `closeUdp` moves a reached state to a reached state. -/
theorem PublicCall.closeUdp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.closeUdp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).Steps model := by
  have rows := p.storage.udpLayer.rows
  obtain ⟨table, outcome⟩ :=
    udpSockets_close_outcome rows p.storage.udpEntries reached.udp.carrier.table minted ran
  cases answer with
  | Err _ =>
    obtain ⟨_, rfl⟩ := outcome
    exact .quiet rfl reached
  | Ok _ =>
    obtain ⟨slot, _, _, row, closed⟩ := outcome
    exact .udpRan (passes := udpCloseCalls_finish slot row) rfl reached (udpCloseCalls_host slot row) table (closed.rooms_made reached.udp.rooms)
      (by rw [closed.fields]; exact ⟨rfl, rfl⟩) fun _ _ st => closed.source_state rows st

#print axioms PublicCall.closeUdp_steps

end StackGlue.Poll
