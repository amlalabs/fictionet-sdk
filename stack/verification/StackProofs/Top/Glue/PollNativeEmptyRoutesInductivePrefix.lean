import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSync

/-! # Empty-route native prefix (`advance_time`, `routes_due`, `pollBeforeEgress`) and `InterfaceOf.configure`

Replays `advance_time` + `routes_due`, `pollBeforeEgress`, and completed or rejected
`InterfaceOf.configure` calls under `EmptyRouteConfigBatchLaws` and `EmptyContextRoutes`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (linkTakes ipTakes networkTakes transportsTakes)
open LinkLayerState LinkLayerTop LinkEffect
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section EmptyRoutesPrefixAndConfigure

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
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

theorem emptyRoutes_prefix_advance_and_routes
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    {before timed configured : iface.InterfaceOf R MB} {ss : Socks}
    {timestamp effective : time.Instant} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows before ss control joined)
    (native : AdmittedNativePollReady udp before ss)
    (ifaceInv : PollIfaceInvariants before)
    (emptyCtx : EmptyContextRoutes before.cx)
    (stagedIn : AdmittedStagedOuter bundle laws.linkLaws before.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (effective, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok configured) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows configured ss control final ∧
      PollIfaceInvariants configured ∧ AdmittedNativePollReady udp configured ss ∧
      configured.now = effective ∧ configured.changed = false ∧ configured.cx = before.cx ∧
      configured.stack.link.medium = before.stack.link.medium ∧
      AdmittedStagedOuter bundle laws.linkLaws configured.stack final := by
  let view := socketWithRows ss joined.upper.first.rows
  have exactBefore : Related before view control joined := related.2
  obtain ⟨_, _, advanceExact, nowEq, _, context, sameStack, _, _, clockInv, exactTimed⟩ :=
    advance_time_related before timestamp view exactBefore
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advanceExact)
  obtain ⟨_, bounded, clock⟩ := clockInv ifaceInv.lastNowLeMax ifaceInv.clockMicros
  have timedRows : RelatedByRows TcpRows timed ss control joined := ⟨related.1, exactTimed⟩
  have timedReadyPair := advance_time_keeps_ready advance native.lowerReady
  have timedReady := timedReadyPair.1
  have timedMono : before.stack.last_now.val ≤ timed.stack.last_now.val := timedReadyPair.2.1
  have timedSources : StackUdpSourcesValid timed.stack :=
    native.udpSources.of_cache_eq (by rw [sameStack]) (by rw [sameStack])
  have timedDue : timed.stack.link_due.val = min timed.stack.link.due.val timed.stack.link.arp_due.val := by
    rw [sameStack]; exact ifaceInv.linkDue
  have timedMedium : timed.stack.link.medium = before.stack.link.medium := by rw [sameStack]
  have timedStaged : AdmittedStagedOuter bundle laws.linkLaws timed.stack joined := by
    rcases stagedIn with hOut | ⟨t₀, ht₀, hClk⟩
    · exact Or.inl hOut
    · exact Or.inr ⟨t₀, ht₀.trans timedMono, hClk⟩
  cases changed : timed.changed with
  | false =>
    simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at routes
    subst configured
    exact ⟨joined, prior, timedRows, ⟨bounded, nowEq.symm ▸ clock, timedDue⟩,
      ⟨native.socketsReady, timedReady, bounded, timedSources⟩,
      nowEq, changed, context, timedMedium, timedStaged⟩
  | true =>
    simp only [changed, ↓reduceIte] at routes
    have configuredReady := (routes_due_keeps_ready routes timedReady).1
    unfold iface.InterfaceOf.routes_due at routes
    obtain ⟨⟨applied, stack⟩, wrote, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    obtain ⟨_, unchanged, updated, _⟩ := routes_due_related timed view wrote exactTimed
    cases applied with
    | false =>
      cases unchanged rfl
      exact ⟨joined, prior, timedRows, ⟨bounded, nowEq.symm ▸ clock, timedDue⟩,
        ⟨native.socketsReady, timedReady, bounded, timedSources⟩,
        nowEq, rfl, context, timedMedium, timedStaged⟩
    | true =>
      obtain ⟨_, finalClock, finalDue, _⟩ := updated rfl
      obtain ⟨current, reached, rows, upperEq, finalMedium⟩ :=
        routes_applied_reaches_in_addressed_config_by_rows prior timedRows wrote
      have linkEq : joined.lower.lower = timed.stack.link := by rw [timedRows.2]; rfl
      have ipEq : joined.lower.upper = timed.stack.ip := by rw [timedRows.2]; rfl
      have currentEq : current =
          { joined with lower := { joined.lower with lower := stack.link, upper := stack.ip } } := by
        have turn := (stack_configure_factor wrote).2.2.2.1
        have rowsEq : current.upper.first.rows = joined.upper.first.rows := by rw [upperEq]
        rw [rows.2, timedRows.2]
        simp [joinedView, withTcpRows, turn, rowsEq]
      have hTimedEmpty : EmptyRouting timed.cx.addressing.routing := by
        rw [context]; exact emptyCtx
      have staged := emptyRoutes_staged_outer_stack_configure laws linkEq ipEq
        timedReady.linkClock hTimedEmpty wrote timedStaged
      rw [← currentEq] at staged
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live staged (by rw [currentEq])
      have sources := timedSources.configure wrote (fun same copied => by
        rw [← same] at ipLive; exact copyValid ipLive copied)
      have maxBound : stack.last_now ≤ facade.MAX_INSTANT_MS := by rw [finalClock]; exact bounded
      exact ⟨current, reached, rows, ⟨maxBound, by rw [nowEq, finalClock]; exact clock, finalDue⟩,
        ⟨native.socketsReady, configuredReady, maxBound, sources⟩,
        nowEq, rfl, context, finalMedium.trans timedMedium, staged⟩

theorem emptyRoutes_poll_before_egress_native
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {start : State} {timestamp : time.Instant} {input : Input} {control : Control}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : AdmittedNativePollReady udp start.ifaceState start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (emptyCtx : EmptyContextRoutes start.ifaceState.cx)
    (stagedIn : AdmittedStagedOuter bundle laws.linkLaws start.ifaceState.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      EgressEntryByRows tcp udp input control control' final ∧
      AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
      AdmittedStagedOuter bundle laws.linkLaws input.state.ifaceState.stack final := by
  have tcpArrival : TcpArrivalRows tcp := tcp_arrival_rows_with_storage tcpRows
  unfold pollBeforeEgress at run
  obtain ⟨isIp, mediumRead, run⟩ := Library.bind_ok_inv run
  have medium := is_ip_medium_spec mediumRead
  obtain ⟨⟨now, timed, ss1⟩, clocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, hss1⟩ := advance_clocks_inv clocked
  have related1 : RelatedByRows TcpRows start.ifaceState ss1 control joined := by rw [hss1]; exact related
  have ready1 : AdmittedNativePollReady udp start.ifaceState ss1 := by
    rw [hss1]; exact ⟨ready.socketsReady, ready.lowerReady, ready.lastNowLeMax, ready.udpSources⟩
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  obtain ⟨current, reached, cfgRows, cfgInv, cfgReady, cfgNow, cfgChanged, cfgContext, cfgMedium, cfgSt⟩ :=
    emptyRoutes_prefix_advance_and_routes laws prior related1 ready1 inv emptyCtx stagedIn copyValid advance config
  have cfgMtu : allowTcp = false → cfg.cx.device_ip_mtu = deviceMtu := fun disabled => by
    rw [cfgContext]; exact contextMtu disabled
  have cfgMedIp : isIp = true → cfg.stack.link.medium = .Ip := fun ip => cfgMedium.trans (medium.1 ip)
  have cfgMedEth : isIp = false → cfg.stack.link.medium = .Ethernet := fun eth => cfgMedium.trans (medium.2 eth)
  have runOrd : ∀ {st0 : State} {j0 : Layers},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j0 →
      RelatedByRows TcpRows st0.ifaceState st0.sockets control j0 →
      AdmittedNativePollReady udp st0.ifaceState st0.sockets →
      (isIp = true → st0.ifaceState.stack.link.medium = .Ip) →
      (isIp = false → st0.ifaceState.stack.link.medium = .Ethernet) →
      st0.ifaceState.now = now → st0.ifaceState.changed = false →
      PollIfaceInvariants st0.ifaceState →
      (st0.sockets.tcp.host.too_big = none ∧ st0.sockets.udp.udp.too_big = none) →
      (allowTcp = false → st0.ifaceState.cx.device_ip_mtu = deviceMtu) →
      AdmittedStagedOuter bundle laws.linkLaws st0.ifaceState.stack j0 →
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
        AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
        AdmittedStagedOuter bundle laws.linkLaws input.state.ifaceState.stack final := by
    intro st0 j0 r0 rel0 rdy0 mIp mEth nEq cEq inv0 q0 mtu0 stO0 dev0 ordRun
    obtain ⟨⟨_, _, _⟩, prePulled, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _, _⟩, received, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _⟩, pulled, ordRun⟩ := Library.bind_ok_inv ordRun
    cases Library.ok_inj ordRun
    obtain ⟨_, preReach, preRows, preReady, preNow, preCtx, preChg, preClk, _, preMed,
      _, _, preTcp, preUdp, _, preSt⟩ :=
      emptyRoutes_staged_outer_pull_phase laws tcpRows udpRows r0 rel0 rdy0 mtu0 stO0 copyValid prePulled
    obtain ⟨frames, control', midJ, trace, flag, rxReach, rxRows, rxTcp, rxUdp, netP, trP,
      rxNow, rxCtx, rxChg, rxClk, _, rxMed, rxReady, rxSt⟩ :=
      emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries preReach
        (fun _ => ⟨fun ip => preMed.trans (mIp ip), fun eth => preMed.trans (mEth eth)⟩) preRows
        ⟨preTcp.trans q0.1, preUdp.trans q0.2⟩ preReady preSt received
    obtain ⟨final, pullReach, keptRows, pullReady, pullNow, _, pullChg, pullClk, _, pullMed,
      due, reports, tcpNot, udpNot, udpEmp, pullSt⟩ :=
      emptyRoutes_staged_outer_pull_phase laws tcpRows udpRows rxReach rxRows rxReady
        (fun d => by rw [rxCtx, preCtx]; exact mtu0 d) rxSt copyValid pulled
    have keptMed := pullMed.trans (rxMed.trans preMed)
    refine ⟨frames, control', final, dev0 ▸ trace, flag, pullReach,
      ⟨⟨keptRows, pullReady.socketsReady⟩, ⟨by rw [pullClk, rxClk, preClk]; exact inv0.lastNowLeMax,
        by rw [pullNow, rxNow, preNow, pullClk, rxClk, preClk]; exact inv0.clockMicros, due⟩,
        ⟨fun ip => keptMed.trans (mIp ip), fun eth => keptMed.trans (mEth eth)⟩,
        pullNow.trans (rxNow.trans (preNow.trans nEq)), pullChg.trans (rxChg.trans (preChg.trans cEq)),
        ⟨tcpNot.trans rxTcp, udpNot.trans rxUdp⟩, reports, udpEmp, ⟨netP, trP⟩⟩,
      pullReady, pullSt⟩
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨bootstrap, _, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | true =>
      obtain ⟨⟨_, _⟩, initBoot, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _⟩, initPull, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, refBoot, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, setAcq, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _, _⟩, received, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, clrAcq, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _⟩, finPull, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, medRead, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, r1, rel1, uRdy1, _, t1, u1, st1⟩ :=
        emptyRoutes_staged_outer_prepare_bootstrap laws tcpRows udpRows reached cfgRows
          cfgReady cfgMtu cfgSt initBoot
      obtain ⟨_, r2, rel2, ready2, pNow, pCtx, pChg, pClk, _, _, _, _, t2, u2, _, st2⟩ :=
        emptyRoutes_staged_outer_pull_phase laws tcpRows udpRows r1 rel1
          { cfgReady with socketsReady := uRdy1 } cfgMtu st1 copyValid initPull
      obtain ⟨_, r3, rel3, uRdy3, _, t3, u3, st3⟩ :=
        emptyRoutes_staged_outer_prepare_bootstrap laws tcpRows udpRows r2 rel2 ready2
          (fun d => by rw [pCtx]; exact cfgMtu d) st2 refBoot
      have acqStep : ∀ {s0 : iface.InterfaceOf R MB} {ss0 : Socks} {ctrl : Control} {j0 : Layers} {act : Bool} {nxt : Stack R MB},
          PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j0 →
          RelatedByRows TcpRows s0 ss0 ctrl j0 →
          AdmittedNativePollReady udp s0 ss0 →
          AdmittedStagedOuter bundle laws.linkLaws s0.stack j0 →
          Stack.set_acquiring4 s0.stack act = ok nxt →
          ∃ fin, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial fin ∧
            RelatedByRows TcpRows { s0 with stack := nxt } ss0 ctrl fin ∧
            AdmittedNativePollReady udp { s0 with stack := nxt } ss0 ∧
            nxt.last_now = s0.stack.last_now ∧ AdmittedStagedOuter bundle laws.linkLaws nxt fin := by
        intro s0 ss0 ctrl j0 act nxt pr rl rdy st0 ranA
        obtain ⟨fin, rch, rws, upEq⟩ := set_acquiring4_reaches_in_addressed_config_by_rows pr rl ranA
        obtain ⟨nat, _⟩ := set_acquiring4_related s0 ss0 act (control := ctrl) (joined := joinedView s0 ss0 ctrl) rfl
        have clk : nxt.last_now = s0.stack.last_now := by cases Library.ok_inj (ranA.symm.trans nat); rfl
        have finEq : fin = { j0 with lower := { j0.lower with upper := nxt.ip } } := by
          have sr : fin.upper.first.rows = j0.upper.first.rows := by rw [upEq]
          rw [rws.2, rl.2]; cases Library.ok_inj (ranA.symm.trans nat); simp [joinedView, withTcpRows, sr]
        have stA := emptyRoutes_staged_outer_set_acquiring4 laws (by rw [rl.2]; rfl) (by rw [rl.2]; rfl)
          rdy.lowerReady.linkClock ranA st0
        rw [← finEq] at stA
        have srcs : StackUdpSourcesValid nxt := by
          cases Library.ok_inj (ranA.symm.trans nat); exact rdy.udpSources.of_cache_eq rfl rfl
        exact ⟨fin, rch, rws, ⟨rdy.socketsReady, (set_acquiring4_keeps_ready ranA rdy.lowerReady).1,
          clk.symm ▸ rdy.lastNowLeMax, srcs⟩, clk, stA⟩
      obtain ⟨_, r4, rel4, ready4, acqClock, st4⟩ :=
        acqStep r3 rel3 { ready2 with socketsReady := uRdy3 } st3 setAcq
      obtain ⟨frames, control', _, trace, flag, r5, rel5, rxTcp, rxUdp, netP, trP,
        rxNow, rxCtx, rxChg, rxClk, _, _, ready5, st5⟩ :=
        emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries r4
          (fun imp => by cases imp) rel4 ⟨t3.trans (t2.trans (t1.trans quiet1.1)),
            u3.trans (u2.trans (u1.trans quiet1.2))⟩ ready4 st4 received
      obtain ⟨_, r6, rel6, ready6, clearClock, st6⟩ := acqStep r5 rel5 ready5 st5 clrAcq
      obtain ⟨final, r7, rel7, ready7, finNow, _, finChg, finClk, _, _, finDue, reports, tNot, uNot, _, st7⟩ :=
        emptyRoutes_staged_outer_pull_phase laws tcpRows udpRows r6 rel6 ready6
          (fun d => by rw [rxCtx, pCtx]; exact cfgMtu d) st6 copyValid finPull
      refine ⟨frames, control', final, trace, flag, r7,
        ⟨⟨rel7, ready7.socketsReady⟩, ⟨by rw [finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.lastNowLeMax,
          by rw [finNow, rxNow, pNow, finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.clockMicros, finDue⟩,
          is_ip_medium_spec medRead, finNow.trans (rxNow.trans (pNow.trans cfgNow)),
          finChg.trans (rxChg.trans (pChg.trans cfgChanged)),
          ⟨tNot.trans rxTcp, uNot.trans rxUdp⟩, reports, (fun imp => by cases imp), ⟨netP, trP⟩⟩,
        ready7, st7⟩
    | false =>
      obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
      obtain ⟨syncJ, syncReach, syncRows, syncSt⟩ :=
        emptyRoutes_staged_outer_sync_sockets_slow laws tcpRows reached cfgRows
          cfgReady cfgMtu cfgSt sync
      obtain ⟨syncReady, count, _, _, udpNot, tcpNot, _, _⟩ := sync_socket_fields udpRows cfgReady.socketsReady sync
      have hSyncReady : PrefixUdp.socketReady udp synced := by
        unfold PrefixUdp.socketReady; rw [count]; exact syncReady
      exact runOrd (st0 := { start with ifaceState := cfg, sockets := synced }) syncReach syncRows
        { cfgReady with socketsReady := hSyncReady } cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv
        ⟨tcpNot.trans quiet1.1, udpNot.trans quiet1.2⟩ cfgMtu syncSt rfl run
  · exact runOrd (st0 := { start with ifaceState := cfg, sockets := ss1 }) reached cfgRows cfgReady
      cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv quiet1 cfgMtu cfgSt rfl run

/-- Completed empty-route `InterfaceOf.configure` (and rejected `false` returns)
preserve `PollLiveStateByRows` over `AdmittedNativeEmptyRoutesStagedLive`. -/
theorem emptyRoutes_iface_configure_step
    {bundleInitial initial joined : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    {s after : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    {addressing : iface.Addressing} {applied : Bool}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws) initial s ss control joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (hEmpty : applied = true → EmptyRouting addressing.routing)
    (ran : iface.InterfaceOf.configure s addressing = ok (applied, after)) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws) initial after ss control final ∧
      EmptyContextRoutes after.cx := by
  cases applied with
  | false =>
    have hEq := iface_configure_false_eq ran
    subst hEq
    exact ⟨joined, stateInv, stateInv.startLive.2.2.1⟩
  | true =>
    unfold iface.InterfaceOf.configure at ran
    obtain ⟨⟨b, stack⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      cases (Library.ok_pair_inj ran).1
    | true =>
      simp only [↓reduceIte] at ran
      cases (Library.ok_pair_inj ran).2
      let sAddr : iface.InterfaceOf R MB := { s with cx := { s.cx with addressing } }
      have hRelAddr : RelatedByRows TcpRows sAddr ss control joined := stateInv.related
      have hReadyStack := stack_configure_keeps_ready wrote stateInv.startLive.1.lowerReady
      have hFields := (stack_configure_return_fields wrote).2 rfl
      obtain ⟨current, reached, rows, upperEq, _⟩ :=
        routes_applied_reaches_in_addressed_config_by_rows stateInv.prior hRelAddr wrote
      have linkEq : joined.lower.lower = s.stack.link := by rw [stateInv.related.2]; rfl
      have ipEq : joined.lower.upper = s.stack.ip := by rw [stateInv.related.2]; rfl
      have currentEq : current =
          { joined with lower := { joined.lower with lower := stack.link, upper := stack.ip } } := by
        have turn := (stack_configure_factor wrote).2.2.2.1
        have rowsEq : current.upper.first.rows = joined.upper.first.rows := by rw [upperEq]
        rw [rows.2, hRelAddr.2]
        simp [joinedView, withTcpRows, turn, rowsEq, sAddr]
      have staged := emptyRoutes_staged_outer_stack_configure laws linkEq ipEq
        stateInv.startLive.1.lowerReady.linkClock (hEmpty rfl) wrote stateInv.startLive.2.2.2
      rw [← currentEq] at staged
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live staged (by rw [currentEq])
      have sources := stateInv.startLive.1.udpSources.configure wrote (fun same copied => by
        rw [← same] at ipLive; exact copyValid ipLive copied)
      have maxBound : stack.last_now ≤ facade.MAX_INSTANT_MS :=
        hReadyStack.2.symm ▸ stateInv.ifaceInvariants.lastNowLeMax
      have clockMicros : fictionet_core.clock.micros_to_ms s.now.micros = ok stack.last_now := by
        rw [hReadyStack.2]; exact stateInv.ifaceInvariants.clockMicros
      have invAfter : PollIfaceInvariants { sAddr with stack := stack, changed := false } :=
        ⟨maxBound, clockMicros, hFields.2.2.1⟩
      have readyAfter : AdmittedNativePollReady udp { sAddr with stack := stack, changed := false } ss :=
        ⟨stateInv.startLive.1.socketsReady, hReadyStack.1, maxBound, sources⟩
      exact ⟨current, PollLiveStateByRows.of_parts rows reached invAfter stateInv.quiet
        ⟨readyAfter, stateInv.startLive.2.1, hEmpty rfl, staged⟩, hEmpty rfl⟩


end EmptyRoutesPrefixAndConfigure

#print axioms emptyRoutes_prefix_advance_and_routes
#print axioms emptyRoutes_poll_before_egress_native
#print axioms emptyRoutes_iface_configure_step

end StackGlue.Poll
