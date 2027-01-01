import StackProofs.Effect.Sockets.UdpTableReused
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls
import StackProofs.Top.Glue.PollUdpRefusalTold
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls

/-! # A returned poll holds no UDP refusal back from its socket

Whatever the sockets held when the poll was called: the poll pulls before its egress loop, and
the loop leaves no refusal noted. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {before after : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}

/-- Preparing the sockets that acquire an address notes no refusal. -/
private theorem prepare_bootstrap_told {s : ifaceOn! lm im} {active : Bool}
    {first last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (prepare : iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp s first = ok (active, last))
    (told : first.udp.udp.send_error = none) : last.udp.udp.send_error = none := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at prepare
  obtain ⟨_, _, prepare⟩ := Library.bind_ok_inv prepare
  obtain ⟨needs, _, prepare⟩ := Library.bind_ok_inv prepare
  obtain ⟨_, synced, prepare⟩ := Library.bind_ok_inv prepare
  rw [udpBootstrapRead_same prepare]
  cases needs with
  | false => cases Library.ok_inj synced; exact told
  | true => exact (sync_sockets_slow_keeps_send_error synced).trans told

/-- The egress loop of `poll` starts with none. -/
theorem poll_before_egress_told {input : PollEgressInput lm im D TM UM TE UE B G C O U P Rows Addr}
    (run : pollBeforeEgress driver tcp udp before timestamp = ok input) : input.state.sockets.udp.udp.send_error = none := by
  obtain ⟨_, _, _, _, _, _, _, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp run
  cases rest with
  | regular _ _ pull => exact pull_phase_told pull
  | bootstrap _ _ _ _ _ _ pull _ => exact pull_phase_told pull

/-- So does that of `poll_egress`. -/
theorem StandaloneEgressEntry.told {cfg final : ifaceOn! lm im}
    {first synced last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (entered : StandaloneEgressEntry tcp udp cfg first synced final last) : last.udp.udp.send_error = none := by
  cases entered with
  | matched _ pull | regular _ _ _ pull => exact pull_phase_told pull
  | acquiring _ _ _ _ _ pull prepare => exact prepare_bootstrap_told prepare (pull_phase_told pull)

variable (layer : StackEffect.StorageSliceVec.UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
  (entriesLaw : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : StackEffect.StorageSliceVec.UdpMemoryLaws udp)
include layer entriesLaw memory

theorem poll_told
    (run : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : after.sockets.udp.udp.send_error = none := by
  obtain ⟨_, _, _, _, prepared, loop, sweep, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp answer).mp run
  rw [((udpEndEgress_swept sweep).reused layer entriesLaw memory).layer]
  exact egress_loop_told loop (poll_before_egress_told prepared)

theorem poll_egress_told
    (run : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : after.sockets.udp.udp.send_error = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, calls⟩ := (standalone_egress_run_iff driver tcp udp).mp run
  rw [((udpEndEgress_swept calls.sweep).reused layer entriesLaw memory).layer]
  exact egress_loop_told calls.loop calls.entered.told

theorem poll_ingress_single_told {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : after.sockets.udp.udp.send_error = none := by
  obtain ⟨_, _, _, _, _, ready, _, calls⟩ := ingress_single_run_iff.mp run
  cases calls.receive with
  | empty _ _ finish _ =>
    have entered := calls.entry
    rw [((udpFinishPoll_swept finish).reused layer entriesLaw memory).layer]
    change ready.sockets.udp.udp.send_error = none
    generalize ready.ifaceState = s at entered
    generalize ready.sockets = ss at entered ⊢
    cases entered with
    | matched _ pull | regular _ _ _ pull => exact pull_phase_told pull
    | acquiring _ _ _ pull again => exact prepare_bootstrap_told again (pull_phase_told pull)
  | frame _ _ _ _ _ _ pull finish _ =>
    rw [((udpFinishPoll_swept finish).reused layer entriesLaw memory).layer]
    exact pull_phase_told pull

#print axioms poll_told
#print axioms poll_egress_told
#print axioms poll_ingress_single_told

end StackGlue.Poll
