import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFacade

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `addUdp` moves a reached state to a reached state. -/
theorem PublicCall.addUdp_stepsSaw {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : core.result.Result sockets.UdpHandle sockets.Full} {next : p.Sockets}
      (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (answer, next)) :
    (PublicCall.addUdp (p := p) (before := before) answer next ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  have rows := p.storage.udpLayer.rows
  obtain ⟨_, table, _, frame⟩ :=
    socketSet_add_udp_layer_frame rows p.storage.udpEntries reached.udp.carrier.table ran
  obtain ⟨us, rfl⟩ : ∃ us, next = { before.sockets with udp := us } :=
    ⟨_, (socketSet_add_udp_native_exact rows p.storage.udpEntries reached.udp.carrier.table ran).2.2⟩
  have rooms : UdpRoomsMade p.udp us := by
    obtain ⟨⟨added, us'⟩, inner, done_⟩ := Library.bind_ok_inv (show _ = _ from by
      unfold sockets.SocketSet.add_udp at ran; exact ran)
    obtain ⟨-, same_⟩ := Prod.mk.inj (Library.ok_inj done_)
    obtain rfl : us' = us := congrArg sockets.SocketSet.udp same_
    exact reached.udp.rooms.added p.storage.udpEntries
      (udpSockets_add_added p.storage.udpLayer p.storage.udpEntries reached.udp.carrier.table inner).1
  obtain ⟨valid, there⟩ := PublicReached.udpRanExact reached (run := []) (items := [])
    (fun _ here => nomatch here) table rooms (by rw [frame.fields]; exact ⟨rfl, rfl, rfl⟩)
    fun q tagged st => ⟨q, by simpa using frame.source_state rows st⟩
  exact ⟨_, _, .udp _ model (.ran [] []) rfl, valid _ rfl rfl, there⟩

theorem PublicCall.addUdp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : core.result.Result sockets.UdpHandle sockets.Full} {next : p.Sockets}
      (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (answer, next)) :
    (PublicCall.addUdp (p := p) (before := before) answer next ran : PublicCall p before
    (before.withSockets next)).Steps model :=
  (PublicCall.addUdp_stepsSaw reached ran).steps

#print axioms PublicCall.addUdp_stepsSaw
#print axioms PublicCall.addUdp_steps

end StackGlue.Poll
