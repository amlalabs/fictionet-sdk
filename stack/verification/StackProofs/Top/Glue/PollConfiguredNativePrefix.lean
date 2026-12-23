import StackProofs.Top.Glue.PollConfiguredNativeEntryParts

/-! # Full native `pollBeforeEgress` staged entry replay

Combines the staged entry parts (`stagedOuter_prepare_bootstrap`,
`stagedOuter_receive_frames`, `stagedOuter_pull_transports`, and
`stagedOuter_drain_link_up`) into `stagedOuter_pull_phase` and the complete
`poll_before_egress_native_admitted` replay without unrestricted
`LinkRoutesStep`, `IpRoutesStep`, `UdpSyncStep`, or `clockAligned` premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrefixFull

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-! ## Section 2: `pull_phase`, ordinary/acquisition entry, and full `pollBeforeEgress` -/

/-- Native `InterfaceOf.pull_phase` preserves `StagedOuter` across maintenance,
link/transport drains, and optional atomic `sync_sockets_slow`. -/
theorem stagedOuter_pull_phase
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    {s next : iface.InterfaceOf R MB} {ss after : Socks} {control : Control} {udpEmpty : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : LowerStackReady s.stack)
    (udpReady : PrefixUdp.socketReady udp ss)
    (linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (lastMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : StagedOuter bundle laws.linkLaws s.stack joined)
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, next, after)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows next after control final ∧
      PrefixUdp.socketReady udp after ∧
      next.now = s.now ∧ next.cx = s.cx ∧ next.changed = s.changed ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.turn = s.stack.turn ∧
      next.stack.link.medium = s.stack.link.medium ∧
      next.stack.link_due.val = min next.stack.link.due.val next.stack.link.arp_due.val ∧
      after.tcp.host.reports_owed = false ∧
      after.tcp.host.too_big = ss.tcp.host.too_big ∧ after.udp.udp.too_big = ss.udp.udp.too_big ∧
      (udpEmpty = true →
        after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) ∧
      StagedOuter bundle laws.linkLaws next.stack final := by
  have readyAfter := PrefixUdp.pull_phase_ready udpRows udpReady ran
  have readyStackAfter := (pull_phase_keeps_ready tcp udp ran ready).1
  have native := ran
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have medium := maintenance_keeps_medium tcp udp (self := s) maintained
  have maintStep : ∃ reached,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial reached ∧
      RelatedByRows TcpRows { s with stack := stack } middle control reached ∧
      stack.last_now = s.stack.last_now ∧ stack.turn = s.stack.turn ∧
      stack.link_due.val = min stack.link.due.val stack.link.arp_due.val ∧
      middle.tcp.host.reports_owed = false ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧
      middle.udp.udp.too_big = ss.udp.udp.too_big ∧
      (middle.udp_quiet = true →
        middle.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp middle.udp = ok false) ∧
      StagedOuter bundle laws.linkLaws stack reached := by
    have mEq := maintained
    rw [poll_maintenance_now_eq] at mEq
    obtain ⟨⟨lower, afterLink⟩, drain, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨afterPull, pulled, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨⟨_, synced⟩, syncedRun, mEq⟩ := Library.bind_ok_inv mEq
    have result := Library.ok_inj mEq
    simp only [Prod.mk.injEq] at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    have lowerReady : ∃ current,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current ∧
        RelatedByRows TcpRows { s with stack := lower } afterLink control current ∧
        lower.last_now = s.stack.last_now ∧ lower.turn = s.stack.turn ∧
        lower.link_due.val = min lower.link.due.val lower.link.arp_due.val ∧
        afterLink.tcp.host.too_big = ss.tcp.host.too_big ∧
        afterLink.udp.udp.too_big = ss.udp.udp.too_big ∧
        lower.link.now.val ≤ lower.last_now.val ∧
        StagedOuter bundle laws.linkLaws lower current := by
      split at drain
      · obtain ⟨cur, rCur, relCur, clk, trn, due, tNot, uNot, stCur⟩ :=
          stagedOuter_drain_link_up (linkLaws := laws.linkLaws) tcpRows prior related lastMax st drain
        have hLkClk : lower.link.now.val ≤ lower.last_now.val :=
          (drain_link_up_keeps_ready (socketUpper tcp udp) drain ready).1.linkClock
        exact ⟨cur, rCur, relCur, clk, trn, due, tNot, uNot, hLkClk, stCur⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj drain
        exact ⟨joined, prior, related, rfl, rfl, linkDue, rfl, rfl, ready.linkClock, st⟩
    obtain ⟨cur, rCur, relCur, clk, trn, due, tNot, uNot, hLkClk, stCur⟩ := lowerReady
    obtain ⟨final, rPull, relPull, stPull⟩ :=
      stagedOuter_pull_transports (linkLaws := laws.linkLaws) tcpRows rCur relCur stCur pulled
    obtain ⟨reports, tcpPull, udpPull, udpQuiet⟩ := pull_transports_facts tcp udp pulled
    obtain ⟨linkSame, ipSame, turnSame, clockSame, dueSame, _, _⟩ :=
      sync6_related { s with stack := lower } afterPull syncedRun (control := control) rfl
    refine ⟨final, rPull, ⟨relPull.1, ?_⟩, clockSame.trans clk, turnSame.trans trn,
      by rw [dueSame, linkSame]; exact due, reports, tcpPull.trans tNot, udpPull.trans uNot, udpQuiet, ?_⟩
    · calc final = _ := relPull.2
        _ = _ := by simp only [joinedView, linkSame, ipSame, turnSame]
    · rcases stPull with hOut | ⟨t₀, ht₀, hClk0⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [clockSame]; exact ht₀, hClk0⟩
  obtain ⟨reached, phaseReach, maintainedRows, clock, turn, due, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩ :=
    maintStep
  rw [pull_phase_eq tcp udp s ss maintained] at ran
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨reached, phaseReach, maintainedRows, readyAfter, rfl, rfl, rfl,
      clock, turn, medium, due, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      exact ⟨reached, phaseReach, maintainedRows, readyAfter, rfl, rfl, rfl,
        clock, turn, medium, due, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
      have result := Library.ok_inj ran
      simp only [Prod.mk.injEq] at result
      obtain ⟨rfl, rfl, rfl⟩ := result
      have readyMiddle := PrefixUdp.maintenance_ready udpRows (s := s) udpReady maintained
      obtain ⟨final, finalReach, finalRows, stFinal⟩ :=
        stagedOuter_sync_sockets_slow_atomic laws tcpRows phaseReach maintainedRows
          readyStackAfter readyMiddle contextMtu stMaint synced
      obtain ⟨_, _, _, error, syncUdp, syncTcp, syncReports, _⟩ := sync_socket_fields udpRows readyMiddle synced
      refine ⟨final, finalReach, finalRows, readyAfter, rfl, rfl, rfl,
        clock, turn, medium, due, syncReports.trans reports, syncTcp.trans tcpNotice,
        syncUdp.trans udpNotice, fun quiet => ⟨error.trans (udpQuiet quiet).1, ?_⟩, stFinal⟩
      exact sync_preserves_waiting_false udpRows readyMiddle synced (udpQuiet quiet).2

/-- Complete native `pollBeforeEgress` staged entry replay using ONLY
`NativeConfigBatchLaws` (zero `LinkRoutesStep`, zero `IpRoutesStep`, zero
`UdpSyncStep`, zero `clockAligned`, zero external `ConfiguredSyncAdmission`). -/
theorem poll_before_egress_native_admitted
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {start : State} {timestamp : time.Instant} {input : Input} {control : Control}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : LowerStackReady start.ifaceState.stack)
    (udpReady : PrefixUdp.socketReady udp start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (outer : OuterChainInv bundle joined)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      EgressEntryByRows tcp udp input control control' final ∧
      LowerStackReady input.state.ifaceState.stack ∧
      StagedOuter bundle laws.linkLaws input.state.ifaceState.stack final := by
  have tcpArrival : TcpArrivalRows tcp := tcp_arrival_rows_with_storage tcpRows
  have inputReady := (poll_before_egress_keeps_ready driver tcp udp run ready).1
  unfold pollBeforeEgress at run
  obtain ⟨isIp, mediumRead, run⟩ := Library.bind_ok_inv run
  have medium := is_ip_medium_spec mediumRead
  obtain ⟨⟨now, timed, ss1⟩, clocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, hss1⟩ := advance_clocks_inv clocked
  have timedReady := (advance_time_keeps_ready advance ready).1
  let view := socketWithRows start.sockets joined.upper.first.rows
  have exactStart : Related start.ifaceState view control joined := related.2
  obtain ⟨_, _, advanceExact, nowEq, _, _, sameStack, _, _, clockInv, exactTimed⟩ :=
    advance_time_related start.ifaceState timestamp view exactStart
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advanceExact)
  obtain ⟨_, bounded, clock⟩ := clockInv inv.lastNowLeMax inv.clockMicros
  have timeRows : RelatedByRows TcpRows timed ss1 control joined := by rw [hss1]; exact ⟨related.1, exactTimed⟩
  have udpReady1 : PrefixUdp.socketReady udp ss1 := by rw [hss1]; exact udpReady
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  have timeDue : timed.stack.link_due.val = min timed.stack.link.due.val timed.stack.link.arp_due.val := by
    rw [sameStack]; exact inv.linkDue
  have timeMedium : (isIp = true → timed.stack.link.medium = .Ip) ∧
      (isIp = false → timed.stack.link.medium = .Ethernet) := by
    rw [sameStack]; exact medium
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  have cfgContext : cfg.cx = start.ifaceState.cx := by
    have timeContext := advance_time_keeps_context advance
    split at config
    · exact (routes_due_keeps_context config).trans timeContext
    · cases Library.ok_inj config; exact timeContext
  have cfgMtu : allowTcp = false → cfg.cx.device_ip_mtu = deviceMtu := fun disabled => by
    rw [cfgContext]; exact contextMtu disabled
  have configured : ∃ current,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current ∧
      RelatedByRows TcpRows cfg ss1 control current ∧
      PollIfaceInvariants cfg ∧ LowerStackReady cfg.stack ∧
      cfg.now = now ∧ cfg.changed = false ∧
      (isIp = true → cfg.stack.link.medium = .Ip) ∧ (isIp = false → cfg.stack.link.medium = .Ethernet) ∧
      StagedOuter bundle laws.linkLaws cfg.stack current := by
    cases changed : timed.changed with
    | false =>
      simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at config
      subst cfg
      exact ⟨joined, prior, timeRows, ⟨bounded, nowEq.symm ▸ clock, timeDue⟩, timedReady,
        nowEq, changed, timeMedium.1, timeMedium.2, Or.inl outer⟩
    | true =>
      simp only [changed, ↓reduceIte] at config
      have cfgReady := (routes_due_keeps_ready config timedReady).1
      unfold iface.InterfaceOf.routes_due at config
      obtain ⟨⟨applied, stack'⟩, wrote, config⟩ := Library.bind_ok_inv config
      cases Library.ok_inj config
      obtain ⟨_, unchanged, updated, _⟩ := routes_due_related timed view wrote exactTimed
      cases applied with
      | false =>
        cases unchanged rfl
        exact ⟨joined, prior, timeRows, ⟨bounded, nowEq.symm ▸ clock, timeDue⟩, timedReady,
          nowEq, rfl, timeMedium.1, timeMedium.2, Or.inl outer⟩
      | true =>
        obtain ⟨_, finalClock, finalDue, _⟩ := updated rfl
        obtain ⟨current, reached, rows, hUpEq, finalMedium⟩ :=
          routes_applied_reaches_in_addressed_config_by_rows prior timeRows wrote
        have hLink0 : joined.lower.lower = timed.stack.link := by rw [timeRows.2]; rfl
        have hIp0 : joined.lower.upper = timed.stack.ip := by rw [timeRows.2]; rfl
        have hCurEq : current =
            { joined with lower := { joined.lower with lower := stack'.link, upper := stack'.ip } } := by
          have h1 := rows.2
          have h2 := timeRows.2
          have hTurn := (stack_configure_factor wrote).2.2.2.1
          have hRowsEq : current.upper.first.rows = joined.upper.first.rows := by rw [hUpEq]
          rw [h1, h2]
          simp [joinedView, withTcpRows, hTurn, hRowsEq]
        have hStCfg := stagedOuter_stack_configure laws hLink0 hIp0 timedReady.linkClock wrote (Or.inl outer)
        rw [← hCurEq] at hStCfg
        exact ⟨current, reached, rows, ⟨by rw [finalClock]; exact bounded,
          by rw [nowEq, finalClock]; exact clock, finalDue⟩, cfgReady, nowEq, rfl,
          fun ip => finalMedium.trans (timeMedium.1 ip),
          fun eth => finalMedium.trans (timeMedium.2 eth), hStCfg⟩
  obtain ⟨current, reached, cfgRows, cfgInv, cfgReady, cfgNow, cfgChanged, cfgMedIp, cfgMedEth, cfgSt⟩ := configured
  have runOrd : ∀ {st0 : State} {j0 : Layers},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j0 →
      RelatedByRows TcpRows st0.ifaceState st0.sockets control j0 →
      LowerStackReady st0.ifaceState.stack → PrefixUdp.socketReady udp st0.sockets →
      (isIp = true → st0.ifaceState.stack.link.medium = .Ip) →
      (isIp = false → st0.ifaceState.stack.link.medium = .Ethernet) →
      st0.ifaceState.now = now → st0.ifaceState.changed = false →
      PollIfaceInvariants st0.ifaceState →
      (st0.sockets.tcp.host.too_big = none ∧ st0.sockets.udp.udp.too_big = none) →
      (allowTcp = false → st0.ifaceState.cx.device_ip_mtu = deviceMtu) →
      StagedOuter bundle laws.linkLaws st0.ifaceState.stack j0 →
      st0.dev = start.dev →
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st0.ifaceState st0.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state now st0.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input →
      ∃ frames control' final,
        RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
        input.received = !frames.isEmpty ∧
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
        EgressEntryByRows tcp udp input control control' final ∧
        LowerStackReady input.state.ifaceState.stack ∧
        StagedOuter bundle laws.linkLaws input.state.ifaceState.stack final := by
    intro st0 j0 r0 rel0 rdy0 uRdy0 mIp mEth nEq cEq inv0 q0 mtu0 stO0 dev0 ordRun
    obtain ⟨⟨_, _, _⟩, prePulled, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _, _⟩, received, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _⟩, pulled, ordRun⟩ := Library.bind_ok_inv ordRun
    cases Library.ok_inj ordRun
    obtain ⟨_, preReach, preRows, preURdy, preNow, preCtx, preChg, preClk, _, preMed,
      preDue, _, preTcp, preUdp, _, preSt⟩ :=
      stagedOuter_pull_phase laws tcpRows udpRows r0 rel0 rdy0 uRdy0 inv0.linkDue
        inv0.lastNowLeMax mtu0 stO0 prePulled
    have preReady := (pull_phase_keeps_ready tcp udp prePulled rdy0).1
    obtain ⟨frames, control', midJ, trace, flag, rxReach, rxRows, rxTcp, rxUdp, netP, trP,
      rxNow, rxCtx, rxChg, rxClk, _, rxMed, rxURdy, rxDue, rxSt⟩ :=
      stagedOuter_receive_frames laws tcpRows tcpArrival udpRows entries preReach
        (fun _ => ⟨fun ip => preMed.trans (mIp ip), fun eth => preMed.trans (mEth eth)⟩) preRows
        ⟨preTcp.trans q0.1, preUdp.trans q0.2⟩ preURdy preDue
        (by rw [preClk]; exact inv0.lastNowLeMax) preSt received
    have rxReady := (receive_frames_keeps_ready isIp false driver tcp udp received preReady).1
    obtain ⟨final, pullReach, keptRows, keptURdy, pullNow, _, pullChg, pullClk, _, pullMed,
      due, reports, tcpNot, udpNot, udpEmp, pullSt⟩ :=
      stagedOuter_pull_phase laws tcpRows udpRows rxReach rxRows rxReady rxURdy rxDue
        (by rw [rxClk, preClk]; exact inv0.lastNowLeMax) (fun d => by rw [rxCtx, preCtx]; exact mtu0 d) rxSt pulled
    have keptMed := pullMed.trans (rxMed.trans preMed)
    refine ⟨frames, control', final, dev0 ▸ trace, flag, pullReach,
      ⟨⟨keptRows, keptURdy⟩, ⟨by rw [pullClk, rxClk, preClk]; exact inv0.lastNowLeMax,
        by rw [pullNow, rxNow, preNow, pullClk, rxClk, preClk]; exact inv0.clockMicros, due⟩,
        ⟨fun ip => keptMed.trans (mIp ip), fun eth => keptMed.trans (mEth eth)⟩,
        pullNow.trans (rxNow.trans (preNow.trans nEq)), pullChg.trans (rxChg.trans (preChg.trans cEq)),
        ⟨tcpNot.trans rxTcp, udpNot.trans rxUdp⟩, reports, udpEmp, ⟨netP, trP⟩⟩,
      inputReady, pullSt⟩
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨bootstrap, _, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | true =>
      obtain ⟨⟨_, _⟩, initBoot, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, state1, _⟩, initPull, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, refBoot, run⟩ := Library.bind_ok_inv run
      obtain ⟨acq, setAcq, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, rxState, _, _⟩, received, run⟩ := Library.bind_ok_inv run
      obtain ⟨clr, clrAcq, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _⟩, finPull, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, medRead, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨j1, r1, rel1, uRdy1, _, t1, u1, st1⟩ :=
        stagedOuter_prepare_bootstrap laws tcpRows udpRows reached cfgRows cfgReady udpReady1 cfgMtu cfgSt initBoot
      obtain ⟨j2, r2, rel2, uRdy2, pNow, pCtx, pChg, pClk, _, _, pDue, _, t2, u2, _, st2⟩ :=
        stagedOuter_pull_phase laws tcpRows udpRows r1 rel1 cfgReady uRdy1 cfgInv.linkDue
          cfgInv.lastNowLeMax cfgMtu st1 initPull
      have rdy2 := (pull_phase_keeps_ready tcp udp initPull cfgReady).1
      obtain ⟨j3, r3, rel3, uRdy3, _, t3, u3, st3⟩ :=
        stagedOuter_prepare_bootstrap laws tcpRows udpRows r2 rel2 rdy2 uRdy2
          (fun d => by rw [pCtx]; exact cfgMtu d) st2 refBoot
      obtain ⟨j4, r4, rel4, hUp4⟩ := set_acquiring4_reaches_in_addressed_config_by_rows r3 rel3 setAcq
      have hAcqF : acq.last_now = state1.stack.last_now ∧ acq.link = state1.stack.link ∧
          acq.link_due = state1.stack.link_due := by
        obtain ⟨w, _⟩ := set_acquiring4_related state1 start.sockets _ (control := control)
          (joined := joinedView state1 start.sockets control) rfl
        cases Library.ok_inj (setAcq.symm.trans w); exact ⟨rfl, rfl, rfl⟩
      have hJ4Eq : j4 = { j3 with lower := { j3.lower with upper := acq.ip } } := by
        have h1 := rel4.2; have h2 := rel3.2
        have hTurn : acq.turn = state1.stack.turn := by
          obtain ⟨w, _⟩ := set_acquiring4_related state1 start.sockets _ (control := control)
            (joined := joinedView state1 start.sockets control) rfl
          cases Library.ok_inj (setAcq.symm.trans w); rfl
        have hRowsEq : j4.upper.first.rows = j3.upper.first.rows := by rw [hUp4]
        rw [h1, h2]; simp [joinedView, withTcpRows, hAcqF.2.1, hTurn, hRowsEq]
      have st4 : StagedOuter bundle laws.linkLaws acq j4 := by
        have hL3 : j3.lower.lower = state1.stack.link := by rw [rel3.2]; rfl
        have hI3 : j3.lower.upper = state1.stack.ip := by rw [rel3.2]; rfl
        rw [hJ4Eq]
        exact stagedOuter_set_acquiring4 laws hL3 hI3 rdy2.linkClock setAcq st3
      have rdy4 := (set_acquiring4_keeps_ready setAcq rdy2).1
      have due4 : acq.link_due.val = min acq.link.due.val acq.link.arp_due.val := by
        rw [hAcqF.2.2, hAcqF.2.1]; exact pDue
      obtain ⟨frames, control', j5, trace, flag, r5, rel5, rxTcp, rxUdp, netP, trP,
        rxNow, rxCtx, rxChg, rxClk, _, _, rxURdy, rxDue, st5⟩ :=
        stagedOuter_receive_frames laws tcpRows tcpArrival udpRows entries r4
          (fun imp => by cases imp) rel4 ⟨t3.trans (t2.trans (t1.trans quiet1.1)),
            u3.trans (u2.trans (u1.trans quiet1.2))⟩ uRdy3 due4
          (by rw [hAcqF.1, pClk]; exact cfgInv.lastNowLeMax) st4 received
      have rdy5 := (receive_frames_keeps_ready false true driver tcp udp received rdy4).1
      obtain ⟨j6, r6, rel6, hUp6⟩ := set_acquiring4_reaches_in_addressed_config_by_rows r5 rel5 clrAcq
      have hClrF : clr.last_now = rxState.stack.last_now ∧ clr.link = rxState.stack.link ∧
          clr.link_due = rxState.stack.link_due := by
        obtain ⟨w, _⟩ := set_acquiring4_related rxState start.sockets false (control := control')
          (joined := joinedView rxState start.sockets control') rfl
        cases Library.ok_inj (clrAcq.symm.trans w); exact ⟨rfl, rfl, rfl⟩
      have hJ6Eq : j6 = { j5 with lower := { j5.lower with upper := clr.ip } } := by
        have h1 := rel6.2; have h2 := rel5.2
        have hTurn : clr.turn = rxState.stack.turn := by
          obtain ⟨w, _⟩ := set_acquiring4_related rxState start.sockets false (control := control')
            (joined := joinedView rxState start.sockets control') rfl
          cases Library.ok_inj (clrAcq.symm.trans w); rfl
        have hRowsEq : j6.upper.first.rows = j5.upper.first.rows := by rw [hUp6]
        rw [h1, h2]; simp [joinedView, withTcpRows, hClrF.2.1, hTurn, hRowsEq]
      have st6 : StagedOuter bundle laws.linkLaws clr j6 := by
        have hL5 : j5.lower.lower = rxState.stack.link := by rw [rel5.2]; rfl
        have hI5 : j5.lower.upper = rxState.stack.ip := by rw [rel5.2]; rfl
        rw [hJ6Eq]
        exact stagedOuter_set_acquiring4 laws hL5 hI5 rdy5.linkClock clrAcq st5
      have rdy6 := (set_acquiring4_keeps_ready clrAcq rdy5).1
      have due6 : clr.link_due.val = min clr.link.due.val clr.link.arp_due.val := by
        rw [hClrF.2.2, hClrF.2.1]; exact rxDue
      obtain ⟨final, r7, rel7, uRdy7, finNow, _, finChg, finClk, _, _, finDue, reports, tNot, uNot, _, st7⟩ :=
        stagedOuter_pull_phase laws tcpRows udpRows r6 rel6 rdy6 rxURdy due6
          (by rw [hClrF.1, rxClk, hAcqF.1, pClk]; exact cfgInv.lastNowLeMax)
          (fun d => by rw [rxCtx, pCtx]; exact cfgMtu d) st6 finPull
      refine ⟨frames, control', final, trace, flag, r7,
        ⟨⟨rel7, uRdy7⟩, ⟨by rw [finClk, hClrF.1, rxClk, hAcqF.1, pClk]; exact cfgInv.lastNowLeMax,
          by rw [finNow, rxNow, pNow, finClk, hClrF.1, rxClk, hAcqF.1, pClk]; exact cfgInv.clockMicros, finDue⟩,
          is_ip_medium_spec medRead, finNow.trans (rxNow.trans (pNow.trans cfgNow)),
          finChg.trans (rxChg.trans (pChg.trans cfgChanged)),
          ⟨tNot.trans rxTcp, uNot.trans rxUdp⟩, reports, (fun imp => by cases imp), ⟨netP, trP⟩⟩,
        inputReady, st7⟩
    | false =>
      obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
      obtain ⟨syncJ, syncReach, syncRows, syncSt⟩ :=
        stagedOuter_sync_sockets_slow_atomic laws tcpRows reached cfgRows cfgReady udpReady1 cfgMtu cfgSt sync
      obtain ⟨syncReady, count, _, _, udpNot, tcpNot, _, _⟩ := sync_socket_fields udpRows udpReady1 sync
      have hSyncReady : PrefixUdp.socketReady udp synced := by
        unfold PrefixUdp.socketReady; rw [count]; exact syncReady
      exact runOrd (st0 := { start with ifaceState := cfg, sockets := synced }) syncReach syncRows
        cfgReady hSyncReady cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv
        ⟨tcpNot.trans quiet1.1, udpNot.trans quiet1.2⟩ cfgMtu syncSt rfl run
  · exact runOrd (st0 := { start with ifaceState := cfg, sockets := ss1 }) reached cfgRows cfgReady udpReady1
      cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv quiet1 cfgMtu cfgSt rfl run

end NativePrefixFull

#print axioms stagedOuter_pull_phase
#print axioms poll_before_egress_native_admitted

end StackGlue.Poll
