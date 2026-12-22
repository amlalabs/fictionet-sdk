import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd
import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFacade
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The scan writes no entry a handle names but to free or to name it, and of a row only
the deferral mark. -/
theorem UdpTableAdded.rooms_made {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} (added : UdpTableAdded udp before after)
    (entriesLaw : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (rooms : UdpRoomsMade udp before) : UdpRoomsMade udp after := by
  refine rooms.carried fun new slot entry read here stands => ?_
  obtain ⟨old, _, readOld, _, _⟩ := entriesLaw before.entries
  obtain ⟨new', readNew, size, each⟩ := added.entries old readOld
  obtain rfl := Library.ok_inj (read.symm.trans readNew)
  have inside : slot.val < old.val.length := by
    have := (List.getElem?_eq_some_iff.1 here).1
    have size' : new.val.length = old.val.length := size
    omega
  obtain ⟨was, there⟩ : ∃ e, old.val[slot.val]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨entry', now, same_⟩ := each _ was there
  obtain rfl := Option.some.inj (here.symm.trans now)
  refine ⟨old, was, readOld, there, ?_, fun row at_ => ?_⟩
  · rcases same_ with rfl | ⟨_, none_ | ⟨_, same_⟩⟩
    · rfl
    · exact absurd none_ stands
    · exact same_
  · obtain ⟨_, next⟩ := added.some_ slot row at_
    exact ⟨_, next, rfl⟩

/-- `addUdp` moves a reached state to a reached state. It shows no step of Link, none of IP, and of
UDP none that copies the configuration. -/
theorem PublicCall.addUdp_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : core.result.Result sockets.UdpHandle sockets.Full} {next : p.Sockets}
      (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (answer, next)) :
    (PublicCall.addUdp (p := p) (before := before) answer next ran : PublicCall p before
    (before.withSockets next)).SocketSteps model := by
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
    exact (udpSockets_add_added p.storage.udpLayer p.storage.udpEntries reached.udp.carrier.table inner).1.rooms_made
      p.storage.udpEntries reached.udp.rooms
  have step : (PublicCall.addUdp (p := p) (before := before) answer _ ran).SocketSteps model := by
    obtain ⟨after, valid, there⟩ := PublicReached.udpRanShown reached (run := []) (items := [])
      (fun _ here => nomatch here) table rooms (by rw [frame.fields]; exact ⟨rfl, rfl⟩) fun q tagged st => ⟨q, by simpa using frame.source_state rows st⟩
    exact .ofUdpRan (valid _ rfl rfl) .nil there
  exact step

#print axioms PublicCall.addUdp_socket_steps

end StackGlue.Poll
