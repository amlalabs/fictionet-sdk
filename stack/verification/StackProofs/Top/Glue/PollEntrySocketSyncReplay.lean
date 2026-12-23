import StackProofs.Top.Glue.PollEntrySocketSyncSpec
import StackProofs.Top.Glue.PollEntryAddressedPulls
import StackProofs.Top.Glue.PollEntrySync
import StackProofs.Top.Glue.SocketSync

/-! `InterfaceOf.sync_sockets_slow` as calls on the transports, and its replay on the joined layers,
feeding `PrefixOperations.syncSocketsSlow` and `PrefixLive.of_operations`.

The calls are UDP's new sources and addresses, its new sizes (`Udp.set_sizes`), its check of the
sources (`Udp.check_sources`), `Tcp.set_device_mtu` (skipped when `s.cx.device_ip_mtu =
ss.tcp.host.device_mtu`), and `SocketSet.unblocked_cold` (replayed by `ChainScheduleCall.unblock`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- One sync as calls on the transports: UDP is told the sources, the addresses and the sizes and
checks its sockets' sources, TCP is told the link's MTU, and both may send again. -/
structure SyncSocketsSlowSteps
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Socks)
    (addrs' : Addr) (uChecked : UdpState) (tMtu : TcpState) : Prop where
  setAddresses : udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs'
  checkSources : fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
    (syncedUdp s ss.udp.udp addrs') = ok uChecked
  setDeviceMtu : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
    ss.tcp.host s.cx.device_ip_mtu = ok tMtu
  unblocked : ∀ turn holder,
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
      ⟨tMtu, fictionet_layer_tcp.PROTOCOL, uChecked, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
      ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
        turn, holder⟩

/-- Every sync is those calls. -/
theorem sync_sockets_slow_factor
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ addrs' uChecked tMtu, SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu := by
  obtain ⟨addrs', uChecked, _, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  exact ⟨addrs', uChecked, _, sync.stored, sync.checks, rfl, fun turn holder =>
    (pair_unblocked_socket_eq tcp udp turn holder (show (socketUpper tcp udp).unblocked _ = ok ss' from sync.unblocked)).1⟩

/-- Replay native socket sync, requiring a matching input MTU when TCP sync
calls are disabled. -/
theorem sync_sockets_slow_steps_reach_with_sync_admission
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {addrs' uChecked tMtu} {allowTcp : Bool}
    (admission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial joined)
    (related : Related s ss control joined)
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial (joinedView s ss' control) := by
  unfold Related at related
  subst joined
  rcases steps with ⟨_, hchk, hmtu, hunb⟩
  let tick := s.stack.last_now
  let j0 : Layers := joinedView s ss control
  let j1 : Layers := { j0 with upper := { j0.upper with
    second := { ss.udp.udp with
      source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' } } }
  let j2 : Layers := { j1 with upper := { j1.upper with second := syncedUdp s ss.udp.udp addrs' } }
  let j3 : Layers := { j2 with upper := { j2.upper with second := uChecked } }
  let j4 : Layers := { j3 with upper := { j3.upper with first := tMtu } }
  have r1 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j1 :=
    prior.append (udp_set_sources_reaches_joined tick s.stack.sources.1 s.stack.sources.2 addrs' allowTcp)
  have r2 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j2 :=
    r1.append (udp_set_sizes_reaches_joined (joined := j1) tick (udp_set_sizes_run _ _ _ _) allowTcp)
  have r3 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j3 :=
    r2.append (udp_check_sources_reaches_joined (joined := j2) tick hchk allowTcp)
  have r4 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j4 := by
    by_cases hsame : s.cx.device_ip_mtu = ss.tcp.host.device_mtu
    · have htEq : tMtu = ss.tcp.host := (Library.ok_inj ((TcpTop.set_device_mtu_same hsame.symm).symm.trans hmtu)).symm
      have same : j4 = j3 := by dsimp only [j4, j3, j2, j1, j0, joinedView]; rw [htEq]
      rw [same]; exact r3
    · have hAllowed := admission.resolve_right hsame
      subst allowTcp
      exact r3.append (tcp_set_device_mtu_reaches_joined (joined := j3) tick hmtu)
  have hUnbStep : PollReach tcp udp (openPollApi tcp udp deviceMtu) j4 (joinedView s ss' control) :=
    Reach.call (now := tick) (q := .inr .unblock) (x := .inr true) Reach.start trivial
      (chainScheduleApi.call_unblock (hunb s.stack.turn control.holder))
  exact r4.append ((embed hUnbStep).withSocketSyncCalls allowTcp)

/-- Replay the exact component steps of native socket synchronization. -/
theorem sync_sockets_slow_steps_reach_of_lift
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {addrs' uChecked tMtu}
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp (chainSocketSyncApi tcp udp api) initial joined)
    (related : Related s ss control joined)
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api) initial (joinedView s ss' control) :=
  sync_sockets_slow_steps_reach_with_sync_admission (.inl rfl) embed prior related steps

/-- Replay `InterfaceOf.sync_sockets_slow` in `openPollSocketSyncApi`,
discharging `PrefixOperations.syncSocketsSlow`. Skips
`TcpSyncCall.setDeviceMtu` when `s.cx.device_ip_mtu = ss.tcp.host.device_mtu`,
and replays `SocketSet.unblocked_cold` through `ChainScheduleCall.unblock`. -/
theorem sync_sockets_slow_reaches_of_lift
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp (chainSocketSyncApi tcp udp api) initial joined)
    (related : Related s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    PollReach tcp udp (chainSocketSyncApi tcp udp api) initial (joinedView s ss' control) := by
  obtain ⟨_, _, _, steps⟩ := sync_sockets_slow_factor run
  exact sync_sockets_slow_steps_reach_of_lift embed prior related steps

/-- Replay native socket sync in the open poll scheduler. -/
theorem sync_sockets_slow_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial (joinedView s ss' control) :=
  sync_sockets_slow_reaches_of_lift (fun traced => traced) prior related run

/-- Full `PrefixSteps.syncSocketsSlow` postcondition combining
`sync_sockets_slow_reaches_joined` with `PollEntrySync.PrefixLive.sync`. -/
theorem sync_sockets_slow_prefix_step
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (live : PrefixLive tcp udp
      (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
      s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let j' := joinedView s ss' control
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    (ss.tcp.host.reports_owed = false → ss'.tcp.host.reports_owed = false) ∧
    ss'.udp.udp.send_error = ss.udp.udp.send_error ∧
    (sockets.udp.UdpSockets.waiting udp ss.udp = ok false →
      sockets.udp.UdpSockets.waiting udp ss'.udp = ok false) ∧
    PrefixLive tcp udp
      (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
      s ss' control j' := by
  have reached := sync_sockets_slow_reaches_joined prior related run
  exact ⟨reached, PrefixLive.sync udpRows live run reached⟩

/-- Lift `PrefixReplay` from `openPollApi` into `openPollSocketSyncApi`. -/
theorem prefixReplay_with_socket_sync
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32} :
    PrefixReplay tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial where
  reportFailedV6 := by
    intro l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
      prior hpull hdeliv hread htFail huFail herr hcb hunb
    let start : Layers := ⟨⟨l0, i0, control.networkPending⟩,
      socketPair u0 turn control.holder, control.transportPending⟩
    have step := failed_v6_report_reaches (R := R) (MB := MB) (tcp := tcp) (udp := udp)
      (initial := start) (deviceMtu := deviceMtu)
      l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
      Reach.start hpull hdeliv hread htFail huFail herr hcb hunb
    exact prior.append step.withSocketSyncCalls
  idleLink := by
    intro init joined tick next prior pull
    have step := idle_link_pull_reaches (R := R) (MB := MB) (tcp := tcp) (udp := udp)
      (initial := joined) (deviceMtu := deviceMtu) Reach.start pull
    exact prior.append step.withSocketSyncCalls
  transportReports := by
    intro init s before after control prior pull
    have step := pull_transports_addressed_reaches (R := R) (MB := MB) (tcp := tcp) (udp := udp)
      (initial := joinedView s before control) (deviceMtu := deviceMtu) Reach.start pull
    exact prior.append step.withSocketSyncCalls

/-- Construct the full `PrefixConfigBridge` for `openPollSocketSyncApi` via
`PrefixLive.of_operations`, with `syncSocketsSlow` completely discharged and
only `routesApplied` and `setAcquiring4` remaining. -/
theorem PrefixLive.of_socket_sync_operations
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (routesApplied : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
        s ss control joined →
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
      let j' := joinedView { s with changed := false, stack := s' } ss control
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
      s'.link.medium = s.stack.link.medium)
    (setAcquiring4 : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (acquiring : Bool) (control : Control) (joined : Layers),
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
        s ss control joined →
      Stack.set_acquiring4 s.stack acquiring = ok s' →
      let j' := joinedView { s with stack := s' } ss control
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j') :
    PrefixConfigBridge tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_operations tcpRows udpRows entries
    prefixReplay_with_socket_sync
    { routesApplied := routesApplied
      syncSocketsSlow := fun _ _ _ _ _ prior related _ run =>
        sync_sockets_slow_reaches_joined prior related run
      setAcquiring4 := setAcquiring4 }

#print axioms sync_sockets_slow_factor
#print axioms sync_sockets_slow_steps_reach_of_lift
#print axioms sync_sockets_slow_reaches_of_lift
#print axioms sync_sockets_slow_reaches_joined
#print axioms sync_sockets_slow_prefix_step
#print axioms prefixReplay_with_socket_sync
#print axioms PrefixLive.of_socket_sync_operations

#print axioms sync_sockets_slow_steps_reach_with_sync_admission

end StackGlue.Poll
