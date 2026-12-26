import StackProofs.Top.Glue.PollAdmittedClockNativeMaintenance

/-! Native poll entry through configured and clock-staged histories. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (linkTakes ipTakes networkTakes transportsTakes linkTold ipLearns)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type}
variable {driver : device.Device D}

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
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
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr

private theorem admitted_acquiring4_by_rows
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {active : Bool} {next : Stack R MB}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
    (live : AdmittedStagedOuter bundle laws.linkLaws s.stack joined)
    (ran : Stack.set_acquiring4 s.stack active = ok next) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows { s with stack := next } ss control final ∧
      AdmittedNativePollReady udp { s with stack := next } ss ∧
      next.last_now = s.stack.last_now ∧
      AdmittedStagedOuter bundle laws.linkLaws next final := by
  obtain ⟨final, reached, rows, upperEq⟩ :=
    set_acquiring4_reaches_in_addressed_config_by_rows prior related ran
  obtain ⟨native, _⟩ := set_acquiring4_related s ss active
    (control := control) (joined := joinedView s ss control) rfl
  have clock : next.last_now = s.stack.last_now := by
    cases Library.ok_inj (ran.symm.trans native)
    rfl
  have finalEq : final = { joined with lower := { joined.lower with upper := next.ip } } := by
    have sameRows : final.upper.first.rows = joined.upper.first.rows := by rw [upperEq]
    rw [rows.2, related.2]
    cases Library.ok_inj (ran.symm.trans native)
    simp [joinedView, withTcpRows, sameRows]
  have linkEq : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
  have ipEq : joined.lower.upper = s.stack.ip := by rw [related.2]; rfl
  have stage := admitted_staged_outer_set_acquiring4 laws linkEq ipEq ready.lowerReady.linkClock ran live
  rw [← finalEq] at stage
  have sources : StackUdpSourcesValid next := by
    cases Library.ok_inj (ran.symm.trans native)
    exact ready.udpSources.of_cache_eq rfl rfl
  exact ⟨final, reached, rows,
    ⟨ready.socketsReady, (set_acquiring4_keeps_ready ran ready.lowerReady).1,
      clock.symm ▸ ready.lastNowLeMax, sources⟩, clock, stage⟩

/-- Replay the exact native poll entry through both ordinary and acquisition ingress. -/
theorem admitted_poll_before_egress_native
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {start : State} {timestamp : time.Instant} {input : Input} {control : Control}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : AdmittedNativePollReady udp start.ifaceState start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (outer : AdmittedOuterChainInv bundle joined)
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
    admitted_prefix_advance_and_routes laws prior related1 ready1 inv outer copyValid advance config
  have cfgMtu : allowTcp = false → cfg.cx.device_ip_mtu = deviceMtu := fun disabled => by
    rw [cfgContext]; exact contextMtu disabled
  have cfgMedIp : isIp = true → cfg.stack.link.medium = .Ip := fun ip =>
    cfgMedium.trans (medium.1 ip)
  have cfgMedEth : isIp = false → cfg.stack.link.medium = .Ethernet := fun eth =>
    cfgMedium.trans (medium.2 eth)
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
      admitted_staged_outer_pull_phase laws tcpRows udpRows r0 rel0 rdy0 mtu0 stO0 copyValid prePulled
    obtain ⟨frames, control', midJ, trace, flag, rxReach, rxRows, rxTcp, rxUdp, netP, trP,
      rxNow, rxCtx, rxChg, rxClk, _, rxMed, rxReady, rxSt⟩ :=
      admitted_staged_outer_receive_frames laws tcpRows tcpArrival udpRows entries preReach
        (fun _ => ⟨fun ip => preMed.trans (mIp ip), fun eth => preMed.trans (mEth eth)⟩) preRows
        ⟨preTcp.trans q0.1, preUdp.trans q0.2⟩ preReady preSt received
    obtain ⟨final, pullReach, keptRows, pullReady, pullNow, _, pullChg, pullClk, _, pullMed,
      due, reports, tcpNot, udpNot, udpEmp, pullSt⟩ :=
      admitted_staged_outer_pull_phase laws tcpRows udpRows rxReach rxRows rxReady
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
        admitted_staged_outer_prepare_bootstrap laws tcpRows udpRows reached cfgRows
          cfgReady cfgMtu cfgSt initBoot
      obtain ⟨_, r2, rel2, ready2, pNow, pCtx, pChg, pClk, _, _, _, _, t2, u2, _, st2⟩ :=
        admitted_staged_outer_pull_phase laws tcpRows udpRows r1 rel1
          { cfgReady with socketsReady := uRdy1 } cfgMtu st1 copyValid initPull
      obtain ⟨_, r3, rel3, uRdy3, _, t3, u3, st3⟩ :=
        admitted_staged_outer_prepare_bootstrap laws tcpRows udpRows r2 rel2 ready2 (fun d => by rw [pCtx]; exact cfgMtu d) st2 refBoot
      obtain ⟨_, r4, rel4, ready4, acqClock, st4⟩ :=
        admitted_acquiring4_by_rows laws r3 rel3 { ready2 with socketsReady := uRdy3 } st3 setAcq
      obtain ⟨frames, control', _, trace, flag, r5, rel5, rxTcp, rxUdp, netP, trP,
        rxNow, rxCtx, rxChg, rxClk, _, _, ready5, st5⟩ :=
        admitted_staged_outer_receive_frames laws tcpRows tcpArrival udpRows entries r4
          (fun imp => by cases imp) rel4 ⟨t3.trans (t2.trans (t1.trans quiet1.1)),
            u3.trans (u2.trans (u1.trans quiet1.2))⟩ ready4 st4 received
      obtain ⟨_, r6, rel6, ready6, clearClock, st6⟩ :=
        admitted_acquiring4_by_rows laws r5 rel5 ready5 st5 clrAcq
      obtain ⟨final, r7, rel7, ready7, finNow, _, finChg, finClk, _, _, finDue, reports, tNot, uNot, _, st7⟩ :=
        admitted_staged_outer_pull_phase laws tcpRows udpRows r6 rel6 ready6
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
        admitted_staged_outer_sync_sockets_slow laws tcpRows reached cfgRows
          cfgReady cfgMtu cfgSt sync
      obtain ⟨syncReady, count, _, _, udpNot, tcpNot, _, _⟩ := sync_socket_fields udpRows cfgReady.socketsReady sync
      have hSyncReady : PrefixUdp.socketReady udp synced := by
        unfold PrefixUdp.socketReady; rw [count]; exact syncReady
      exact runOrd (st0 := { start with ifaceState := cfg, sockets := synced }) syncReach syncRows
        { cfgReady with socketsReady := hSyncReady } cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv
        ⟨tcpNot.trans quiet1.1, udpNot.trans quiet1.2⟩ cfgMtu syncSt rfl run
  · exact runOrd (st0 := { start with ifaceState := cfg, sockets := ss1 }) reached cfgRows cfgReady
      cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv quiet1 cfgMtu cfgSt rfl run

/-- Native prefix and egress receipts built from the component and device laws. -/
def AdmittedPollStepReceipts.of_native_prefix_and_egress
    {deviceMtu : U32} {bundleInitial initial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactGrants : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    : AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      bundle (AdmittedNativePollLive bundle deviceMtu) :=
  AdmittedPollStepReceipts.of_native_staged_egress laws.linkLaws tcpRows udpRows
    sizeBound ipHeaderBound exactGrants linkMediumStable ipPayloadFits bareIpMtus
    (fun live ran => by
      obtain ⟨_, control, joined, _, _, reached, entry, ready, staged⟩ :=
        admitted_poll_before_egress_native laws tcpRows udpRows entries live.prior live.related
          live.startLive.1 live.ifaceInvariants live.quiet (fun _ => live.startLive.2.1)
          live.startLive.2.2 copyValid ran
      exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv, ⟨ready, staged⟩,
        entry.pathNoticesEmpty⟩)
    (fun reached related ready _ mtu staged pulled => by
      obtain ⟨final, reached, rows, ready, _, _, _, kept, _, _, _, _, _, _, _, staged⟩ :=
        admitted_staged_outer_pull_phase laws tcpRows udpRows reached related ready (fun _ => mtu) staged copyValid pulled
      exact ⟨final, reached, rows, ready, trivial, kept, staged⟩)
    ethCoherent

/-- Public native poll sequences preserve the joined histories under the component
and device laws and the admitted constructor seed. -/
theorem admitted_native_public_poll_sequence
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : NativeConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactGrants : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativePollLive bundle s.cx.device_ip_mtu)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  let receipts := AdmittedPollStepReceipts.of_native_prefix_and_egress
    (bundle := bundle) (initial := joinedView s ss initControl) laws tcpRows udpRows entries
    copyValid sizeBound ipHeaderBound exactGrants linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  let assembly := AdmittedClockPublicPollAssembly.of_native_live ifaceNew seed receipts
  exact admitted_public_poll_sequence_headline tcpRows udpRows ifaceNew startTcp installed onDevice
    startUdp sockNew assembly seq

#print axioms admitted_poll_before_egress_native
#print axioms AdmittedPollStepReceipts.of_native_prefix_and_egress
#print axioms admitted_native_public_poll_sequence

end StackGlue.Poll
