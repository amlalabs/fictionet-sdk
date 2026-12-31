import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFacade

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `addUdp` moves a reached state to a reached state. -/
theorem PublicCall.addUdp_stepsSaw {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {buffers : sockets.layout.UdpBuffers}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} {next : p.Sockets}
      (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (answer, next)) :
    (PublicCall.addUdp (p := p) (before := before) buffers answer next ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  obtain ⟨add, ⟨rows, table⟩, frame⟩ :=
    socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory reached.udp.carrier.table ran
  have added := add.added
  obtain ⟨us, rfl⟩ : ∃ us, next = { before.sockets with udp := us } := ⟨_, frame⟩
  obtain ⟨q, tagged, st, ordinals⟩ := reached.udp.aligned
  obtain ⟨rows', run, refits, q', made, are, st⟩ := add.source_state p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory reached.udp.carrier.table st
  obtain rfl := Library.ok_inj (st.body.count.symm.trans table.rowCount)
  obtain ⟨valid, there⟩ := reached.udpRanExact are.host table
    ⟨Nat.le_of_eq made, Nat.le_trans table.few (Nat.le_max_right ..)⟩
    (reached.udp.rooms.added p.storage.udpEntries added) (by have layer := added.layer; dsimp only at layer; dsimp only [UdpCallKept, udpSizes]; rw [layer]; exact ⟨rfl, rfl, rfl⟩) ⟨q', tagged, st, ordinals⟩ are.finish
  exact ⟨_, _, .udp _ model (.resized run refits rows') ⟨run, refits, rows', table.rowCount, are, rfl⟩,
    valid (.addUdp _ _ _ ran) rfl rfl, there⟩

#print axioms PublicCall.addUdp_stepsSaw
end StackGlue.Poll
