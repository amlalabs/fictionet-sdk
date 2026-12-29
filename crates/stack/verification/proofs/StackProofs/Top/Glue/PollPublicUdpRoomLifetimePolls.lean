import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Top.Glue.PollPublicPollEquations
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePhases
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReceive
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets

/-! # Whole polls and syncs keep every UDP reservation

Each is `UdpTableAged`: no entry loses its reservation and no octet of a send queue
changes. No premise but the storage laws. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The end of a poll writes TCP only. -/
theorem udpFinishEgress_same {before after : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) : after.udp = before.udp := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  split at run
  · obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2; rfl
    · cases (Library.ok_pair_inj run).2; rfl
  · cases (Library.ok_pair_inj run).2; rfl

/-- So does the end of a poll that sends. -/
theorem udpEndEgress_same {before after : Socks} {swept : Bool} {now : U64}
    (run : sockets.upper.SocketSet.end_egress_poll tcp udp before now = ok (swept, after)) : after.udp = before.udp := by
  obtain ⟨_, told, sweep⟩ := StackEffect.socketSet_end_egress_poll_keeps run (I := (·.udp = before.udp)) rfl
    fun tell => by obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp tell; rfl
  exact (udpFinishEgress_same sweep).trans told

/-- And the end of a poll that takes one frame. -/
theorem udpFinishPoll_same {before after : Socks} {swept : Bool} {now : U64}
    (run : sockets.upper.SocketSet.finish_poll tcp udp before now = ok (swept, after)) : after.udp = before.udp :=
  let ⟨_, _, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp run
  (udpFinishEgress_same sweep).trans rfl

theorem udpBootstrapRead_same {before after : Socks} {active : Bool}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp before = ok (active, after)) :
    after.udp = before.udp := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2; rfl

theorem public_sync_udp_aged (storage : UdpStorageLaws (memOf udp))
    {cfg : ifaceOn! lm im} {before after : Socks}
    (ran : iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp cfg before = ok after) : UdpTableAged udp before.udp after.udp := by
  unfold iface.InterfaceOf.sync_sockets at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
  cases needs with
  | false => cases Library.ok_inj ran; exact .refl _
  | true => exact udpSyncSlow_aged storage ran

theorem tell_ip_addrs_udp_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : ifaceOn! lm im} {set set' : Socks}
    (ran : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp before set = ok (after, set')) :
    UdpTableAged udp set.udp set'.udp := by
  obtain ⟨_, _, told, pull⟩ := tell_ip_addrs_ran ran
  have synced := public_sync_udp_aged storage told
  rw [clockedSockets_udp] at synced
  exact synced.trans (udpPullPhase_aged storage entriesLaw pull)

theorem public_poll_udp_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : UdpTableAged udp before.sockets.udp after.sockets.udp := by
  obtain ⟨input, mid, _, _, entered, loop, sweep, _⟩ := (public_poll_run_iff driver tcp udp before after timestamp answer).mp ran
  obtain ⟨_, timed, cfg, synced, _, _, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp entered
  have start : UdpTableAged udp (clockedSockets before.sockets timed.stack.last_now timed.clockMicros).udp
      synced.udp := by
    cases first with
    | matched => exact .refl _
    | regular _ _ sync => exact udpSyncSlow_aged storage sync
    | @bootstrap _ needs _ _ _ sync =>
      cases needs with
      | false => cases Library.ok_inj sync; exact .refl _
      | true => exact udpSyncSlow_aged storage sync
  rw [clockedSockets_udp] at start
  have frames : UdpTableAged udp synced.udp input.state.sockets.udp := by
    cases rest with
    | regular firstPull rx pull =>
      exact ((udpPullPhase_aged storage entriesLaw firstPull).trans
        (udpReceiveFrames_aged storage entriesLaw rx)).trans (udpPullPhase_aged storage entriesLaw pull)
    | bootstrap refresh firstPull prepare _ rx _ lastPull _ =>
      have pulled := udpPullPhase_aged storage entriesLaw firstPull
      rw [udpBootstrapRead_same refresh] at pulled
      exact (pulled.trans (udpPrepareSockets_aged storage prepare)).trans
        ((udpReceiveFrames_aged storage entriesLaw rx).trans (udpPullPhase_aged storage entriesLaw lastPull))
  have ended := (start.trans frames).trans (udpEgressLoop_aged storage entriesLaw loop)
  rw [← udpEndEgress_same sweep] at ended
  exact ended

theorem public_poll_egress_udp_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : UdpTableAged udp before.sockets.udp after.sockets.udp := by
  obtain ⟨_, timed, cfg, synced, _, entry, mid, _, _, run⟩ := (standalone_egress_run_iff driver tcp udp).mp ran
  have start : UdpTableAged udp (clockedSockets before.sockets timed.stack.last_now timed.clockMicros).udp
      entry.sockets.udp := by
    have entered := run.entered
    generalize entry.ifaceState = i at entered
    generalize entry.sockets = s at entered
    cases entered with
    | matched _ pull => exact udpPullPhase_aged storage entriesLaw pull
    | regular _ _ sync pull => exact (udpSyncSlow_aged storage sync).trans (udpPullPhase_aged storage entriesLaw pull)
    | @acquiring _ needs _ _ _ _ _ _ _ _ _ _ sync refresh pull prepare =>
      have first : UdpTableAged udp (clockedSockets before.sockets timed.stack.last_now timed.clockMicros).udp
          synced.udp := by
        cases needs with
        | false => cases Library.ok_inj sync; exact .refl _
        | true => exact udpSyncSlow_aged storage sync
      have pulled := udpPullPhase_aged storage entriesLaw pull
      rw [udpBootstrapRead_same refresh] at pulled
      exact (first.trans pulled).trans (udpPrepareSockets_aged storage prepare)
  rw [clockedSockets_udp] at start
  have ended := start.trans (udpEgressLoop_aged storage entriesLaw run.loop)
  rw [← udpEndEgress_same run.sweep] at ended
  exact ended

theorem public_poll_ingress_single_udp_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : UdpTableAged udp before.sockets.udp after.sockets.udp := by
  obtain ⟨_, timed, cfg, _, _, ready, _, run⟩ := ingress_single_run_iff.mp ran
  have start : UdpTableAged udp (clockedSockets before.sockets timed.stack.last_now timed.clockMicros).udp
      ready.sockets.udp := by
    have entered := run.entry
    generalize ready.ifaceState = i at entered
    generalize ready.sockets = s at entered
    cases entered with
    | matched _ pull => exact udpPullPhase_aged storage entriesLaw pull
    | regular _ _ sync pull => exact (udpSyncSlow_aged storage sync).trans (udpPullPhase_aged storage entriesLaw pull)
    | acquiring _ _ prepare pull again =>
      exact ((udpPrepareSockets_aged storage prepare).trans (udpPullPhase_aged storage entriesLaw pull)).trans
        (udpPrepareSockets_aged storage again)
  rw [clockedSockets_udp] at start
  refine start.trans ?_
  cases run.receive with
  | empty _ _ finish _ =>
    dsimp only
    rw [udpFinishPoll_same finish]
    exact .refl _
  | frame _ _ _ deliver _ _ pull finish _ =>
    have delivered := udpDeliverFrame_aged storage entriesLaw deliver
    have pulled := udpPullPhase_aged storage entriesLaw pull
    rw [udpFinishPoll_same finish]
    exact delivered.trans pulled

end StackGlue.Poll
