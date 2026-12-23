import StackProofs.Top.Glue.PollEntryUdpConfiguredSyncApi
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.ClockedSockets

/-! # Guarded native poll prefix admission for UDP synchronization

Replays `InterfaceOf.sync_sockets_slow` and the entire native `pollBeforeEgress`
prefix under `openPollGuardedConfigApi` and `ConfiguredUdpSyncAdmission`
(matching `ConfiguredSyncAdmission`'s exact shape):
- `.setSizes` and `.checkSources` are discharged unconditionally from
  `SyncSocketsSlowSteps.preDrainEmpty` and `SyncSocketsSlowSteps.postDrainEmpty`.
- `.setSources` carries the explicit caller-supplied `setSourcesAdmit` guard
  (never asserting an unproved universal source guard for all native runs).
- Concrete discharge theorems cover unchanged-source runs and empty-TX runs
  with `StackUdpSourcesValid` and `UdpAddressesLawful`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrefixGuardedAdmission

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "UdpState" => Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Guarded counterpart of `ConfiguredSyncAdmission`: at every native sync
point, supplies TCP MTU admission (when `allowTcp = false`) and the explicit
`.setSources` guard `setSourcesAdmit`. Both `.setSizes` and `.checkSources` are
discharged unconditionally by `sync_sockets_slow`'s error drains. -/
abbrev ConfiguredUdpSyncAdmission
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (allowTcp : Bool)
    (setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop) (initial : Layers) : Prop :=
  ∀ {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers},
    (allowTcp = false → s.cx.device_ip_mtu = deviceMtu) →
    PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined →
    (allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu) ∧
    (∀ addrs', udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs' →
      setSourcesAdmit ss.udp.udp s.stack.sources.1 s.stack.sources.2 addrs')

/-- Replay all 7 native `sync_sockets_slow` steps under the guarded sync API:
`.setSizes` and `.checkSources` are admitted unconditionally from `preDrainEmpty`
and `postDrainEmpty`, while `.setSources` consumes the explicit guard. -/
theorem sync_sockets_slow_steps_reach_with_guarded_sync_admission
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {addrs' uPre uSized uDrained uChecked tMtu} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    (tcpAdmission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (udpSourceAdmission : setSourcesAdmit ss.udp.udp s.stack.sources.1 s.stack.sources.2 addrs')
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp
      (chainGuardedSocketSyncApi tcp udp api allowTcp (UdpSyncCallAdmit setSourcesAdmit)) initial joined)
    (related : Related s ss control joined)
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu) :
    PollReach tcp udp
      (chainGuardedSocketSyncApi tcp udp api allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial (joinedView s ss' control) := by
  unfold Related at related; subst joined
  rcases steps with ⟨_, hpre, hpreNone, hsizes, hpost, hpostNone, hchk, hmtu, hunb⟩
  let tick := s.stack.last_now
  let j0 : Layers := joinedView s ss control
  let j1 : Layers := { j0 with upper := { j0.upper with
    second := { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' } } }
  let j2 : Layers := { j1 with upper := { j1.upper with second := uPre } }
  let j3 : Layers := { j2 with upper := { j2.upper with second := uSized } }
  let j4 : Layers := { j3 with upper := { j3.upper with second := uDrained } }
  let j5 : Layers := { j4 with upper := { j4.upper with second := uChecked } }
  let j6 : Layers := { j5 with upper := { j5.upper with first := tMtu } }
  have r1 := prior.append (udp_set_sources_guarded_reaches_joined tick s.stack.sources.1 s.stack.sources.2 addrs'
    (allowTcp := allowTcp) (udpAdmit := UdpSyncCallAdmit setSourcesAdmit) udpSourceAdmission)
  have r2 := r1.append ((embed ((udp_error_drain_reaches_joined
    (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
    (joined := j1) hpre).withScheduleCalls)).withGuardedSocketSyncCalls)
  have r3 := r2.append (udp_set_sizes_guarded_reaches_joined (joined := j2) tick (Or.inl hpreNone) hsizes)
  have r4 := r3.append ((embed ((udp_error_drain_reaches_joined
    (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
    (joined := j3) hpost).withScheduleCalls)).withGuardedSocketSyncCalls)
  have r5 := r4.append (udp_check_sources_guarded_reaches_joined (joined := j4) tick (Or.inl hpostNone) hchk)
  have r6 : PollReach tcp udp
      (chainGuardedSocketSyncApi tcp udp api allowTcp (UdpSyncCallAdmit setSourcesAdmit)) initial j6 := by
    by_cases hsame : s.cx.device_ip_mtu = ss.tcp.host.device_mtu
    · have htEq := (Library.ok_inj ((TcpTop.set_device_mtu_same hsame.symm).symm.trans hmtu)).symm
      have hj6 : j6 = j5 := by dsimp only [j6, j5, j4, j3, j2, j1, j0, joinedView]; rw [htEq]
      rw [hj6]; exact r5
    · exact r5.append (tcp_set_device_mtu_guarded_reaches_joined (joined := j5) tick
        (tcpAdmission.resolve_right hsame) hmtu)
  have hUnbStep : PollReach tcp udp (openPollApi tcp udp deviceMtu) j6 (joinedView s ss' control) :=
    Reach.call (now := tick) (q := .inr .unblock) (x := .inr true) Reach.start trivial
      (chainScheduleApi.call_unblock (hunb s.stack.turn control.holder))
  exact r6.append ((embed hUnbStep).withGuardedSocketSyncCalls)

/-- Guarded row-agreeing replay of `InterfaceOf.sync_sockets_slow`. -/
theorem sync_sockets_slow_reaches_guarded_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (rows : RowsLawful TcpRows)
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss')
    (tcpAdmission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (udpSourceAdmission : ∀ addrs', udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs' →
      setSourcesAdmit ss.udp.udp s.stack.sources.1 s.stack.sources.2 addrs') :
    ∃ final,
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      RelatedByRows TcpRows s ss' control final := by
  obtain ⟨addrs, pre, sized, drained, checked, mtuHost, steps⟩ := sync_sockets_slow_factor run
  have mtu := steps.setDeviceMtu; unfold fictionet_layer_tcp.Tcp.set_device_mtu at mtu
  have mtuEq := Library.ok_inj mtu
  have pair := steps.unblocked s.stack.turn control.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked mtuHost
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked checked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, control.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨t, tcpUnblocked, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨u, udpUnblocked, pair⟩ := Library.bind_ok_inv pair
  have pairEq := Library.ok_inj pair
  have sameTcp : t = ss'.tcp.host := congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.first) pairEq
  have sameUdp : u = ss'.udp.udp := congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) pairEq
  rw [sameTcp] at tcpUnblocked; rw [sameUdp] at udpUnblocked
  obtain ⟨written, joinedUnblocked, rowsAgree⟩ :=
    tcp_unblocked_rows rows (by rw [← mtuEq]; exact related.1) tcpUnblocked
  let beforeView : Socks := { ss with tcp := { ss.tcp with host := { ss.tcp.host with rows := joined.upper.first.rows } } }
  let afterView : Socks := { ss' with tcp := { ss'.tcp with host := { ss'.tcp.host with rows := written } } }
  have observed : SyncSocketsSlowSteps tcp udp s beforeView afterView addrs pre sized drained checked
      { mtuHost with rows := joined.upper.first.rows } := by
    refine ⟨steps.setAddresses, steps.preDrain, steps.preDrainEmpty, steps.setSizes, steps.postDrain,
      steps.postDrainEmpty, steps.checkSources, ?_, ?_⟩
    · unfold fictionet_layer_tcp.Tcp.set_device_mtu; rw [← mtuEq]
    · intro turn holder
      change (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked
        { mtuHost with rows := joined.upper.first.rows } = ok _ at joinedUnblocked
      change (do
        let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked { mtuHost with rows := joined.upper.first.rows }
        let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked checked
        ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _
      rw [Std.bind_tc_eq, joinedUnblocked, Std.bind_ok, Std.bind_tc_eq, udpUnblocked, Std.bind_ok]
  have reached := sync_sockets_slow_steps_reach_with_guarded_sync_admission
    (deviceMtu := deviceMtu) (ss := beforeView) (ss' := afterView) tcpAdmission
    (udpSourceAdmission addrs steps.setAddresses) (fun base => base.withAcquireCalls)
    Reach.start related.2 observed
  exact ⟨_, prior.append (with_addressed_transport_api reached.withRoutesCalls), rowsAgree, rfl⟩

private theorem routes_applied_reaches_in_guarded_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {ss : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next)) :
    ∃ final,
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      next.link.medium = s.stack.link.medium := by
  let view := socketWithRows ss joined.upper.first.rows
  have exact : Related s view control joined := related.2
  obtain ⟨replayed, medium⟩ := routes_applied_reaches Reach.start exact ran (tcp := tcp) (udp := udp)
    (api := chainGuardedSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp
      (UdpSyncCallAdmit setSourcesAdmit))
  exact ⟨_, prior.append (with_addressed_transport_api replayed), ⟨related.1, rfl⟩, medium⟩

private theorem set_acquiring4_reaches_in_guarded_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {ss : Socks} {control : Control} {active : Bool}
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : Stack.set_acquiring4 s.stack active = ok next) :
    ∃ final,
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      RelatedByRows TcpRows { s with stack := next } ss control final := by
  let view := socketWithRows ss joined.upper.first.rows
  have exact : Related s view control joined := related.2
  have replayed := set_acquiring4_reaches_of_lift
    (fun step => with_addressed_transport_api step.withGuardedSocketSyncCalls.withRoutesCalls) prior exact ran
  exact ⟨_, replayed, ⟨related.1, rfl⟩⟩

private theorem set_acquiring4_fields' {s : iface.InterfaceOf R MB} {stack : Stack R MB}
    {ss : Socks} {control : Control} {active : Bool}
    (run : Stack.set_acquiring4 s.stack active = ok stack) :
    stack.last_now = s.stack.last_now ∧ stack.link = s.stack.link ∧ stack.link_due = s.stack.link_due := by
  obtain ⟨write, _⟩ := set_acquiring4_related s ss active
    (control := control) (joined := joinedView s ss control) rfl
  cases Library.ok_inj (run.symm.trans write); exact ⟨rfl, rfl, rfl⟩

/-- Guarded replay of `InterfaceOf.prepare_sockets_bootstrap`. -/
theorem prepare_bootstrap_reaches_guarded_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control} {active : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next))
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (admitSync : ConfiguredUdpSyncAdmission tcp udp deviceMtu allowTcp setSourcesAdmit initial) :
    ∃ final,
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      RelatedByRows TcpRows s next control final ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst next.udp.count next.udp.udp ∧
      facade.has_aux_flag next.config_gen = ok active ∧
      next.tcp.host.too_big = ss.tcp.host.too_big ∧ next.udp.udp.too_big = ss.udp.udp.too_big := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨middle, synced, ran⟩ := Library.bind_ok_inv ran
  have kept : ∃ joined',
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial joined' ∧
      RelatedByRows TcpRows s middle control joined' ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst middle.udp.count middle.udp.udp ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧ middle.udp.udp.too_big = ss.udp.udp.too_big := by
    cases needs with
    | false => cases Library.ok_inj synced; exact ⟨joined, prior, related, ready, rfl, rfl⟩
    | true =>
      obtain ⟨hTcp, hUdp⟩ := admitSync contextMtu prior related
      obtain ⟨joined', reached, byRows⟩ :=
        sync_sockets_slow_reaches_guarded_by_rows tcpRows prior related synced hTcp hUdp
      obtain ⟨ready', count, _, _, udpNotice, tcpNotice, _, _⟩ := sync_socket_fields udpRows ready synced
      exact ⟨joined', reached, byRows, count.symm ▸ ready', tcpNotice, udpNotice⟩
  obtain ⟨joined', reached, byRows, ready', tcpNotice, udpNotice⟩ := kept
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  obtain ⟨bit, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨gen, set, flag⟩ := has_aux_flag_aux_gen_set middle.config_gen bit
  rw [set, Std.bind_ok] at ran; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨joined', reached, byRows, ready', flag, tcpNotice, udpNotice⟩

/-- Guarded replay of `InterfaceOf.pull_phase`. -/
theorem pull_phase_reaches_guarded_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {s next : iface.InterfaceOf R MB} {ss after : Socks} {control : Control} {udpEmpty : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    (linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, next, after))
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (admitSync : ConfiguredUdpSyncAdmission tcp udp deviceMtu allowTcp setSourcesAdmit initial) :
    ∃ final,
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      RelatedByRows TcpRows next after control final ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.udp.count after.udp.udp ∧
      next.now = s.now ∧ next.cx = s.cx ∧ next.changed = s.changed ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.turn = s.stack.turn ∧
      next.stack.link.medium = s.stack.link.medium ∧
      next.stack.link_due.val = min next.stack.link.due.val next.stack.link.arp_due.val ∧
      after.tcp.host.reports_owed = false ∧
      after.tcp.host.too_big = ss.tcp.host.too_big ∧ after.udp.udp.too_big = ss.udp.udp.too_big ∧
      (udpEmpty = true →
        after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) := by
  have readyAfter := PrefixUdp.pull_phase_ready udpRows ready ran
  have native := ran; unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, mStack, _⟩, maintained, _⟩ := Library.bind_ok_inv native
  obtain ⟨reached, maintainedReach, maintainedRows, clock, turn, due, reports, tcpNotice, udpNotice, udpQuiet⟩ :=
    poll_maintenance_addressed_reaches_by_rows (deviceMtu := deviceMtu) tcpRows
      Reach.start related linkDue maintained
  have medium := maintenance_keeps_medium tcp udp (self := s) maintained
  have phaseReach := prior.append (with_guarded_config_api maintainedReach)
  rw [pull_phase_eq tcp udp s ss maintained] at ran
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨reached, phaseReach, maintainedRows, readyAfter, rfl, rfl, rfl,
      clock, turn, medium, due, reports, tcpNotice, udpNotice, udpQuiet⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      exact ⟨reached, phaseReach, maintainedRows, readyAfter, rfl, rfl, rfl,
        clock, turn, medium, due, reports, tcpNotice, udpNotice, udpQuiet⟩
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
      have result := Library.ok_inj ran; simp only [Prod.mk.injEq] at result
      obtain ⟨rfl, rfl, rfl⟩ := result
      obtain ⟨hTcp, hUdp⟩ := admitSync (s := { s with stack := mStack }) contextMtu phaseReach maintainedRows
      obtain ⟨final, finalReach, finalRows⟩ :=
        sync_sockets_slow_reaches_guarded_by_rows tcpRows phaseReach maintainedRows synced hTcp hUdp
      have readyMiddle := PrefixUdp.maintenance_ready udpRows (s := s) ready maintained
      obtain ⟨_, _, _, empty, syncUdp, syncTcp, syncReports, _⟩ := sync_socket_fields udpRows readyMiddle synced
      refine ⟨final, finalReach, finalRows, readyAfter, rfl, rfl, rfl,
        clock, turn, medium, due, syncReports.trans reports, syncTcp.trans tcpNotice,
        syncUdp.trans udpNotice, fun quiet => ⟨empty, sync_preserves_waiting_false udpRows readyMiddle synced (udpQuiet quiet).2⟩⟩

/-- Guarded replay of the ordinary ingress and pull phase before egress. -/
theorem ordinary_before_egress_reaches_guarded_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {isIp : Bool} {start : State} {now : time.Instant} {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (medium : (isIp = true → start.ifaceState.stack.link.medium = .Ip) ∧
      (isIp = false → start.ifaceState.stack.link.medium = .Ethernet))
    (nowEq : start.ifaceState.now = now) (changedFalse : start.ifaceState.changed = false)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : (do
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState start.sockets
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
        driver tcp udp state now start.dev sockets
      let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
      ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (admitSync : ConfiguredUdpSyncAdmission tcp udp deviceMtu allowTcp setSourcesAdmit initial) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      EgressEntryByRows tcp udp input control control' final := by
  obtain ⟨⟨_, _, _⟩, prePulled, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _⟩, received, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, pulled, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, preReach, preRows, preReady, preNow, preContext, preChanged, preClock, _, preMedium,
    preDue, _, preTcp, preUdp, _⟩ :=
    pull_phase_reaches_guarded_config_by_rows tcpRows udpRows prior related ready inv.linkDue
      prePulled contextMtu admitSync
  obtain ⟨frames, control', _, trace, flag, rxReach, rxRows, rxTcp, rxUdp, networkPending,
    transportPending, rxNow, rxContext, rxChanged, rxClock, _, rxMedium, rxReady, rxDue⟩ :=
    receive_frames_reaches_by_rows tcpRows tcpArrival udpRows entries preReach
      (fun _ => ⟨fun ip => preMedium.trans (medium.1 ip), fun eth => preMedium.trans (medium.2 eth)⟩)
      preRows ⟨preTcp.trans quiet.1, preUdp.trans quiet.2⟩ preReady preDue received
  obtain ⟨final, reached, keptRows, keptReady, pullNow, _, pullChanged, pullClock, _, pullMedium,
    due, reports, tcpNotice, udpNotice, udpEmpty⟩ :=
    pull_phase_reaches_guarded_config_by_rows tcpRows udpRows rxReach rxRows rxReady rxDue pulled
      (fun disabled => by rw [rxContext, preContext]; exact contextMtu disabled) admitSync
  have keptMedium := pullMedium.trans (rxMedium.trans preMedium)
  exact ⟨frames, control', final, trace, flag, reached, ⟨⟨keptRows, keptReady⟩,
    ⟨by rw [pullClock, rxClock, preClock]; exact inv.lastNowLeMax,
     by rw [pullNow, rxNow, preNow, pullClock, rxClock, preClock]; exact inv.clockMicros, due⟩,
    ⟨fun ip => keptMedium.trans (medium.1 ip), fun eth => keptMedium.trans (medium.2 eth)⟩,
    pullNow.trans (rxNow.trans (preNow.trans nowEq)),
    pullChanged.trans (rxChanged.trans (preChanged.trans changedFalse)),
    ⟨tcpNotice.trans rxTcp, udpNotice.trans rxUdp⟩, reports, udpEmpty, ⟨networkPending, transportPending⟩⟩⟩

/-- Guarded replay of the acquisition ingress and pull phase before egress. -/
theorem acquisition_before_egress_reaches_guarded_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {start : State} {now : time.Instant} {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (nowEq : start.ifaceState.now = now) (changedFalse : start.ifaceState.changed = false)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : (do
      let (_, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp start.ifaceState start.sockets
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState sockets
      let (active, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp state sockets
      let stack ← Stack.set_acquiring4 state.stack active
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames false true
        driver tcp udp { state with stack } now start.dev sockets
      let stack ← Stack.set_acquiring4 state.stack false
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp { state with stack } sockets
      let isIp ← Stack.is_ip_medium state.stack
      ok ⟨⟨state, dev, sockets⟩, now, isIp, received, false⟩) = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (admitSync : ConfiguredUdpSyncAdmission tcp udp deviceMtu allowTcp setSourcesAdmit initial) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      EgressEntryByRows tcp udp input control control' final := by
  obtain ⟨⟨_, _⟩, initialBootstrap, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, state, _⟩, initialPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, refreshedBootstrap, run⟩ := Library.bind_ok_inv run
  obtain ⟨acquiring, setAcquiring, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, rxState, _, _⟩, received, run⟩ := Library.bind_ok_inv run
  obtain ⟨clear, clearAcquiring, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, finalPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mediumRead, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, firstReach, firstRows, firstReady, _, firstTcp, firstUdp⟩ :=
    prepare_bootstrap_reaches_guarded_config_by_rows tcpRows udpRows prior related ready initialBootstrap contextMtu admitSync
  obtain ⟨_, secondReach, secondRows, secondReady, pullNow, pullContext, pullChanged, pullClock,
    _, _, pullDue, _, secondTcp, secondUdp, _⟩ :=
    pull_phase_reaches_guarded_config_by_rows tcpRows udpRows firstReach firstRows firstReady
      inv.linkDue initialPull contextMtu admitSync
  obtain ⟨_, bootReach, bootRows, bootReady, _, bootTcp, bootUdp⟩ :=
    prepare_bootstrap_reaches_guarded_config_by_rows tcpRows udpRows secondReach secondRows secondReady
      refreshedBootstrap (fun disabled => by rw [pullContext]; exact contextMtu disabled) admitSync
  obtain ⟨_, beforeRxReach, beforeRxRows⟩ :=
    set_acquiring4_reaches_in_guarded_config_by_rows bootReach bootRows setAcquiring
  obtain ⟨acquiringClock, acquiringLink, acquiringDue⟩ :=
    set_acquiring4_fields' (s := state) (ss := start.sockets) (control := control) setAcquiring
  obtain ⟨frames, control', _, trace, flag, rxReach, rxRows, rxTcp, rxUdp, networkPending, transportPending,
    rxNow, rxContext, rxChanged, rxClock, _, _, rxReady, rxDue⟩ :=
    receive_frames_reaches_by_rows tcpRows tcpArrival udpRows entries beforeRxReach (fun impossible => by cases impossible)
      beforeRxRows ⟨bootTcp.trans (secondTcp.trans (firstTcp.trans quiet.1)),
        bootUdp.trans (secondUdp.trans (firstUdp.trans quiet.2))⟩ bootReady
      (by rw [acquiringDue, acquiringLink]; exact pullDue) received
  obtain ⟨_, clearedReach, clearedRows⟩ :=
    set_acquiring4_reaches_in_guarded_config_by_rows rxReach rxRows clearAcquiring
  obtain ⟨clearClock, clearLink, clearDue⟩ :=
    set_acquiring4_fields' (s := rxState) (ss := start.sockets) (control := control') clearAcquiring
  obtain ⟨final, reached, keptRows, keptReady, finalNow, _, finalChanged, finalClock, _, _, due, reports,
    tcpNotice, udpNotice, _⟩ :=
    pull_phase_reaches_guarded_config_by_rows tcpRows udpRows clearedReach clearedRows
      rxReady (by rw [clearDue, clearLink]; exact rxDue) finalPull
      (fun disabled => by rw [rxContext, pullContext]; exact contextMtu disabled) admitSync
  exact ⟨frames, control', final, trace, flag, reached, ⟨⟨keptRows, keptReady⟩,
    ⟨by rw [finalClock, clearClock, rxClock, acquiringClock, pullClock]; exact inv.lastNowLeMax,
     by rw [finalNow, rxNow, pullNow, finalClock, clearClock, rxClock, acquiringClock, pullClock]; exact inv.clockMicros,
     due⟩, is_ip_medium_spec mediumRead,
    finalNow.trans (rxNow.trans (pullNow.trans nowEq)),
    finalChanged.trans (rxChanged.trans (pullChanged.trans changedFalse)),
    ⟨tcpNotice.trans rxTcp, udpNotice.trans rxUdp⟩, reports, (fun impossible => by cases impossible),
    ⟨networkPending, transportPending⟩⟩⟩

/-- Full guarded native poll prefix (`pollBeforeEgress`) admitting all actual
`setSources`, `setSizes`, and `checkSources` events under `ConfiguredUdpSyncAdmission`. -/
theorem poll_before_egress_reaches_guarded_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {start : State} {timestamp : time.Instant} {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (admitSync : ConfiguredUdpSyncAdmission tcp udp deviceMtu allowTcp setSourcesAdmit initial) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      EgressEntryByRows tcp udp input control control' final := by
  unfold pollBeforeEgress at run
  obtain ⟨isIp, mediumRead, run⟩ := Library.bind_ok_inv run
  have medium := is_ip_medium_spec mediumRead
  obtain ⟨⟨now, timed, ss1⟩, clocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, hss1⟩ := advance_clocks_inv clocked
  let view := socketWithRows start.sockets joined.upper.first.rows
  obtain ⟨_, _, advanceExact, nowEq, _, _, sameStack, _, _, clockInv, exactTimed⟩ :=
    advance_time_related start.ifaceState timestamp view related.2
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advanceExact)
  obtain ⟨_, bounded, clock⟩ := clockInv inv.lastNowLeMax inv.clockMicros
  have timeRows : RelatedByRows TcpRows timed ss1 control joined := by rw [hss1]; exact ⟨related.1, exactTimed⟩
  have ready1 : PrefixUdp.socketReady udp ss1 := by rw [hss1]; exact ready
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  have timeDue : timed.stack.link_due.val = min timed.stack.link.due.val timed.stack.link.arp_due.val := by
    rw [sameStack]; exact inv.linkDue
  have timeMedium : (isIp = true → timed.stack.link.medium = .Ip) ∧
      (isIp = false → timed.stack.link.medium = .Ethernet) := by rw [sameStack]; exact medium
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  have cfgContext : cfg.cx = start.ifaceState.cx := by
    have timeContext := advance_time_keeps_context advance
    split at config
    · exact (routes_due_keeps_context config).trans timeContext
    · cases Library.ok_inj config; exact timeContext
  have cfgMtu : allowTcp = false → cfg.cx.device_ip_mtu = deviceMtu := fun disabled => by
    rw [cfgContext]; exact contextMtu disabled
  have configured : ∃ current,
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial current ∧
      RelatedByRows TcpRows cfg ss1 control current ∧
      PollIfaceInvariants cfg ∧ cfg.now = now ∧ cfg.changed = false ∧
      (isIp = true → cfg.stack.link.medium = .Ip) ∧ (isIp = false → cfg.stack.link.medium = .Ethernet) := by
    cases changed : timed.changed with
    | false =>
      simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at config; subst cfg
      exact ⟨joined, prior, timeRows, ⟨bounded, nowEq.symm ▸ clock, timeDue⟩, nowEq, changed, timeMedium⟩
    | true =>
      simp only [changed, ↓reduceIte] at config; unfold iface.InterfaceOf.routes_due at config
      obtain ⟨⟨applied, _⟩, wrote, config⟩ := Library.bind_ok_inv config; cases Library.ok_inj config
      obtain ⟨_, unchanged, updated, _⟩ := routes_due_related timed view wrote exactTimed
      cases applied with
      | false =>
        cases unchanged rfl
        exact ⟨joined, prior, timeRows, ⟨bounded, nowEq.symm ▸ clock, timeDue⟩, nowEq, rfl, timeMedium⟩
      | true =>
        obtain ⟨_, finalClock, finalDue, _⟩ := updated rfl
        obtain ⟨current, reached, rows, finalMedium⟩ :=
          routes_applied_reaches_in_guarded_config_by_rows prior timeRows wrote
        exact ⟨current, reached, rows, ⟨by rw [finalClock]; exact bounded,
          by rw [nowEq, finalClock]; exact clock, finalDue⟩, nowEq, rfl,
          ⟨fun ip => finalMedium.trans (timeMedium.1 ip), fun eth => finalMedium.trans (timeMedium.2 eth)⟩⟩
  obtain ⟨current, reached, cfgRows, cfgInv, cfgNow, cfgChanged, cfgMedium⟩ := configured
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨bootstrap, _, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | true =>
      exact acquisition_before_egress_reaches_guarded_config_by_rows
        (start := { start with ifaceState := cfg, sockets := ss1 }) tcpRows tcpArrival udpRows entries
        reached cfgRows ready1 cfgNow cfgChanged cfgInv quiet1 run cfgMtu admitSync
    | false =>
      obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
      obtain ⟨hTcp, hUdp⟩ := admitSync cfgMtu reached cfgRows
      obtain ⟨_, syncReach, syncRows⟩ :=
        sync_sockets_slow_reaches_guarded_by_rows tcpRows reached cfgRows sync hTcp hUdp
      obtain ⟨syncReady, count, _, _, udpNotice, tcpNotice, _, _⟩ := sync_socket_fields udpRows ready1 sync
      exact ordinary_before_egress_reaches_guarded_config_by_rows
        (start := { start with ifaceState := cfg, sockets := synced }) tcpRows tcpArrival udpRows entries
        syncReach syncRows (show PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst
          synced.udp.count synced.udp.udp from count.symm ▸ syncReady) cfgMedium cfgNow cfgChanged cfgInv
        ⟨tcpNotice.trans quiet1.1, udpNotice.trans quiet1.2⟩ run cfgMtu admitSync
  · exact ordinary_before_egress_reaches_guarded_config_by_rows
      (start := { start with ifaceState := cfg, sockets := ss1 }) tcpRows tcpArrival udpRows entries
      reached cfgRows ready1 cfgMedium cfgNow cfgChanged cfgInv quiet1 run cfgMtu admitSync

/-- Guarded counterpart of `poll_prefix_of_addressed_config`. -/
theorem poll_prefix_of_guarded_config
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop}
    {start : State} {timestamp : time.Instant} {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
      initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (admitSync : ConfiguredUdpSyncAdmission tcp udp deviceMtu allowTcp setSourcesAdmit initial) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial final ∧
      EgressEntryByRows tcp udp input control control' final :=
  poll_before_egress_reaches_guarded_config_by_rows tcpRows (tcp_arrival_rows_with_storage tcpRows)
    udpRows entries prior related ready inv quiet run contextMtu admitSync

/-- Discharge `ConfiguredUdpSyncAdmission` whenever TCP MTU is admitted and
`.setSources` is guarded by a predicate established at reached sync points
(for instance unchanged sources, or empty-TX + `StackUdpSourcesValid` +
`UdpAddressesLawful`). -/
theorem configuredUdpSyncAdmission_of_reached
    {deviceMtu : U32} {allowTcp : Bool}
    {setSourcesAdmit : UdpState → U32 → U128 → Addr → Prop} {initial : Layers}
    (tcpAdmit : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial)
    (udpAdmit : ∀ {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers},
      (allowTcp = false → s.cx.device_ip_mtu = deviceMtu) →
      PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp (UdpSyncCallAdmit setSourcesAdmit))
        initial joined →
      RelatedByRows TcpRows s ss control joined →
      ∀ addrs', udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs' →
        setSourcesAdmit ss.udp.udp s.stack.sources.1 s.stack.sources.2 addrs') :
    ConfiguredUdpSyncAdmission tcp udp deviceMtu allowTcp setSourcesAdmit initial :=
  fun hMtu hReach hRel =>
    ⟨tcpAdmit hMtu (guarded_to_open_addressed_config_api hReach) hRel, udpAdmit hMtu hReach hRel⟩

end NativePrefixGuardedAdmission

#print axioms sync_sockets_slow_steps_reach_with_guarded_sync_admission
#print axioms sync_sockets_slow_reaches_guarded_by_rows
#print axioms prepare_bootstrap_reaches_guarded_config_by_rows
#print axioms pull_phase_reaches_guarded_config_by_rows
#print axioms ordinary_before_egress_reaches_guarded_config_by_rows
#print axioms acquisition_before_egress_reaches_guarded_config_by_rows
#print axioms poll_before_egress_reaches_guarded_config_by_rows
#print axioms poll_prefix_of_guarded_config
#print axioms configuredUdpSyncAdmission_of_reached

end StackGlue.Poll
