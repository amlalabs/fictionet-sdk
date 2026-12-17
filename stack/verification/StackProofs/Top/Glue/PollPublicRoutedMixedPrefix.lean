import StackProofs.Top.Glue.PollPublicRouteLifecyclePrefix
import StackProofs.Top.Glue.PollPublicMixedLifecycleStep
import StackProofs.Top.Glue.PollCursorFreshTransportTurn

/-! # Route-capable `pollBeforeEgress` and poll-step lifting over `PollFrameInvariant`

Combines `RouteLifecycleBatchLaws` (`routeLifecycle_prefix_advance_and_routes`,
general nonempty-route `IpConfigureCommitStep` with no `EmptyRouting`
precondition) with `mixed_staged_outer_pull_phase`, `PollFrameInvariant udp
socketPred`, and `egressHistorySpec_with_poll_frame_inv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedMixedPrefix

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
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
variable {E₄ B₄ U₄ W₄ D₄ : Type}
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
local notation "RMixedBundleAt" devMtu:max init:max guard:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn Tcp devMtu)
    (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init guard
local notation "RMixedBundle" devMtu:max init:max => RMixedBundleAt devMtu init none

/-- Route-capable `pollBeforeEgress` preservation over any `PollFrameInvariant`
socket predicate using `laws.udpSyncBatch` when a slow sync occurs (zero
`EmptyRouting` or `EmptySixFitContext` precondition). -/
theorem routedMixed_poll_before_egress_with_sync
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {start : State} {timestamp : time.Instant} {control : Control} {input : Input}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : AdmittedNativePollReady udp start.ifaceState start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (hSock : socketPred start.sockets)
    (stagedIn : AdmittedStagedOuter bundle laws.linkLaws start.ifaceState.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ control' final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows input.state.ifaceState input.state.sockets control' final ∧
      PollIfaceInvariants input.state.ifaceState ∧
      AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
      socketPred input.state.sockets ∧
      AdmittedStagedOuter bundle laws.linkLaws input.state.ifaceState.stack final ∧
      input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none := by
  have tcpArrival : TcpArrivalRows tcp := tcp_arrival_rows_with_storage tcpRows
  unfold pollBeforeEgress at run
  obtain ⟨isIp, mediumRead, run⟩ := Library.bind_ok_inv run
  have medium := is_ip_medium_spec mediumRead
  obtain ⟨⟨now, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  obtain ⟨current, reached, cfgRows, cfgInv, cfgReady, cfgNow, cfgChanged, cfgContext, cfgMedium, cfgSt⟩ :=
    routeLifecycle_prefix_advance_and_routes laws prior related ready inv stagedIn copyValid advance config
  have cfgMtu : allowTcp = false → cfg.cx.device_ip_mtu = deviceMtu := fun d => by rw [cfgContext]; exact contextMtu d
  have cfgMedIp : isIp = true → cfg.stack.link.medium = .Ip := fun ip => cfgMedium.trans (medium.1 ip)
  have cfgMedEth : isIp = false → cfg.stack.link.medium = .Ethernet := fun eth => cfgMedium.trans (medium.2 eth)
  have runOrd : ∀ {st0 : State} {j0 : Layers},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j0 →
      RelatedByRows TcpRows st0.ifaceState st0.sockets control j0 →
      AdmittedNativePollReady udp st0.ifaceState st0.sockets →
      socketPred st0.sockets →
      (isIp = true → st0.ifaceState.stack.link.medium = .Ip) →
      (isIp = false → st0.ifaceState.stack.link.medium = .Ethernet) →
      st0.ifaceState.now = now → st0.ifaceState.changed = false →
      PollIfaceInvariants st0.ifaceState →
      (st0.sockets.tcp.host.too_big = none ∧ st0.sockets.udp.udp.too_big = none) →
      (allowTcp = false → st0.ifaceState.cx.device_ip_mtu = deviceMtu) →
      AdmittedStagedOuter bundle laws.linkLaws st0.ifaceState.stack j0 →
      st0.dev = start.dev →
      (do
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp st0.ifaceState now st0.dev st0.sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input →
      ∃ control' final,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
        RelatedByRows TcpRows input.state.ifaceState input.state.sockets control' final ∧
        PollIfaceInvariants input.state.ifaceState ∧
        AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
        socketPred input.state.sockets ∧
        AdmittedStagedOuter bundle laws.linkLaws input.state.ifaceState.stack final ∧
        input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none := by
    intro st0 j0 r0 rel0 rdy0 pred0 mIp mEth _ _ inv0 q0 mtu0 stO0 _ ordRun
    obtain ⟨⟨_, _, _, _⟩, received, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _⟩, pulled, ordRun⟩ := Library.bind_ok_inv ordRun
    cases Library.ok_inj ordRun
    have rxPred : socketPred _ :=
      hInvPred pred0 (receive_frames_pollFrame udpRows entries rdy0.socketsReady.readable (fun _ => ⟨mIp, mEth⟩) received)
    obtain ⟨_, control', midJ, _, _, rxReach, rxRows, rxTcp, rxUdp, _, _,
      rxNow, rxCtx, _, rxClk, _, _, rxReady, rxSt⟩ :=
      emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries r0
        (fun _ => ⟨mIp, mEth⟩) rel0 q0 rdy0 stO0 received
    obtain ⟨final, pullReach, keptRows, pullReady, pullPred, pullNow, _, _, pullClk, _, _,
      due, _, tcpNot, udpNot, _, pullSt⟩ :=
      mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries rxReach rxRows rxReady
        rxPred rxSt copyValid
        (fun _ _ _ pr rl rdy hP stS hSync =>
          routeLifecycle_staged_outer_sync_sockets_slow laws tcpRows pr rl rdy hP
            (fun d => by rw [rxCtx]; exact mtu0 d) stS hSync)
        pulled
    exact ⟨control', final, pullReach, keptRows,
      ⟨by rw [pullClk, rxClk]; exact inv0.lastNowLeMax,
       by rw [pullNow, rxNow, pullClk, rxClk]; exact inv0.clockMicros, due⟩,
      pullReady, pullPred, pullSt, tcpNot.trans rxTcp, udpNot.trans rxUdp⟩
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
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, r1, rel1, uRdy1, _, t1, u1, _, st1⟩ :=
        routeLifecycle_staged_outer_prepare_bootstrap laws tcpRows udpRows reached cfgRows
          cfgReady hSock cfgMtu cfgSt initBoot
      have hPred1 : socketPred _ :=
        hInvPred hSock (prepare_sockets_bootstrap_pollFrame udpRows cfgReady.socketsReady.readable initBoot)
      obtain ⟨_, r2, rel2, ready2, pred2, pNow, pCtx, _, pClk, _, _, _, _, t2, u2, _, st2⟩ :=
        mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries r1 rel1
          { cfgReady with socketsReady := uRdy1 } hPred1 st1 copyValid
          (fun _ _ _ pr rl rdy hP stS hSync =>
            routeLifecycle_staged_outer_sync_sockets_slow laws tcpRows pr rl rdy hP cfgMtu stS hSync)
          initPull
      obtain ⟨_, r3, rel3, uRdy3, _, t3, u3, _, st3⟩ :=
        routeLifecycle_staged_outer_prepare_bootstrap laws tcpRows udpRows r2 rel2 ready2 pred2
          (fun d => by rw [pCtx]; exact cfgMtu d) st2 refBoot
      have hPred3 : socketPred _ :=
        hInvPred pred2 (prepare_sockets_bootstrap_pollFrame udpRows ready2.socketsReady.readable refBoot)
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
        have stA := routeLifecycle_staged_outer_set_acquiring4 laws (by rw [rl.2]; rfl) (by rw [rl.2]; rfl)
          rdy.lowerReady.linkClock ranA st0
        rw [← finEq] at stA
        have srcs : StackUdpSourcesValid nxt := by
          cases Library.ok_inj (ranA.symm.trans nat); exact rdy.udpSources.of_cache_eq rfl rfl
        exact ⟨fin, rch, rws, ⟨rdy.socketsReady, (set_acquiring4_keeps_ready ranA rdy.lowerReady).1,
          clk.symm ▸ rdy.lastNowLeMax, srcs⟩, clk, stA⟩
      obtain ⟨_, r4, rel4, ready4, acqClock, st4⟩ :=
        acqStep r3 rel3 { ready2 with socketsReady := uRdy3 } st3 setAcq
      have pred5 : socketPred _ :=
        hInvPred hPred3 (receive_frames_pollFrame udpRows entries ready4.socketsReady.readable (fun imp => by cases imp) received)
      obtain ⟨_, control', _, _, _, r5, rel5, rxTcp, rxUdp, _, _,
        rxNow, rxCtx, _, rxClk, _, _, ready5, st5⟩ :=
        emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries r4
          (fun imp => by cases imp) rel4 ⟨t3.trans (t2.trans (t1.trans quiet.1)),
            u3.trans (u2.trans (u1.trans quiet.2))⟩ ready4 st4 received
      obtain ⟨_, r6, rel6, ready6, clearClock, st6⟩ := acqStep r5 rel5 ready5 st5 clrAcq
      obtain ⟨final, r7, rel7, ready7, pred7, finNow, _, _, finClk, _, _, finDue, _, tNot, uNot, _, st7⟩ :=
        mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries r6 rel6 ready6 pred5
          st6 copyValid
          (fun _ _ _ pr rl rdy hP stS hSync =>
            routeLifecycle_staged_outer_sync_sockets_slow laws tcpRows pr rl rdy hP
              (fun d => by rw [rxCtx, pCtx]; exact cfgMtu d) stS hSync)
          finPull
      exact ⟨control', final, r7, rel7,
        ⟨by rw [finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.lastNowLeMax,
         by rw [finNow, rxNow, pNow, finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.clockMicros, finDue⟩,
        ready7, pred7, st7, tNot.trans rxTcp, uNot.trans rxUdp⟩
    | false =>
      obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
      obtain ⟨syncJ, syncReach, syncRows, syncSt⟩ :=
        routeLifecycle_staged_outer_sync_sockets_slow laws tcpRows reached cfgRows
          cfgReady hSock cfgMtu cfgSt sync
      obtain ⟨syncReady, count, _, _, udpNot, tcpNot, _, _⟩ := sync_socket_fields udpRows cfgReady.socketsReady sync
      have hSyncReady : PrefixUdp.socketReady udp synced := by
        unfold PrefixUdp.socketReady; rw [count]; exact syncReady
      have hSyncPred : socketPred synced :=
        hInvPred hSock (sync_sockets_slow_pollFrame udpRows cfgReady.socketsReady.readable sync)
      exact runOrd (st0 := { start with ifaceState := cfg, sockets := synced }) syncReach syncRows
        { cfgReady with socketsReady := hSyncReady } hSyncPred
        cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv
        ⟨tcpNot.trans quiet.1, udpNot.trans quiet.2⟩ cfgMtu syncSt rfl run
  · exact runOrd (st0 := { start with ifaceState := cfg }) reached cfgRows cfgReady hSock
      cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv quiet cfgMtu cfgSt rfl run

/-- Route-capable `pollBeforeEgress` preservation for the `noSyncTriggered`
branch using `PollNoSlowSyncReceipt` with zero `udpSyncBatch` assumption. -/
theorem routedMixed_poll_before_egress_no_sync
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : RMixedBundle deviceMtu bundleInitial}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ (fun _ => False))
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {start : State} {timestamp : time.Instant} {control : Control} {input : Input}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : AdmittedNativePollReady udp start.ifaceState start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (hSock : socketPred start.sockets)
    (stagedIn : AdmittedStagedOuter bundle laws.linkLaws start.ifaceState.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (hNoSync : PollNoSlowSyncReceipt driver tcp udp start timestamp)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ control' final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows input.state.ifaceState input.state.sockets control' final ∧
      PollIfaceInvariants input.state.ifaceState ∧
      AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
      socketPred input.state.sockets ∧
      AdmittedStagedOuter bundle laws.linkLaws input.state.ifaceState.stack final ∧
      input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none := by
  have tcpArrival : TcpArrivalRows tcp := tcp_arrival_rows_with_storage tcpRows
  unfold pollBeforeEgress at run
  obtain ⟨isIp, mediumRead, run⟩ := Library.bind_ok_inv run
  have medium := is_ip_medium_spec mediumRead
  obtain ⟨⟨now, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  obtain ⟨hGenEq, hMaintNoSync⟩ := hNoSync isIp now timed cfg mediumRead advance config
  obtain ⟨current, reached, cfgRows, cfgInv, cfgReady, _, _, _, cfgMedium, cfgSt⟩ :=
    routeLifecycle_prefix_advance_and_routes laws prior related ready inv stagedIn copyValid advance config
  have cfgMedIp : isIp = true → cfg.stack.link.medium = .Ip := fun ip => cfgMedium.trans (medium.1 ip)
  have cfgMedEth : isIp = false → cfg.stack.link.medium = .Ethernet := fun eth => cfgMedium.trans (medium.2 eth)
  obtain ⟨generation, hGenRead, run⟩ := Library.bind_ok_inv run
  unfold Stack.impl.config_gen at hGenRead
  cases Library.ok_inj hGenRead
  have hNoPre : (start.sockets.config_gen != cfg.stack.config_gen) = false := by
    rw [hGenEq]; simp
  rw [hNoPre] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨_, _, _, _⟩, received, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, pulled, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have rxPred : socketPred _ :=
    hInvPred hSock (receive_frames_pollFrame udpRows entries cfgReady.socketsReady.readable
      (fun _ => ⟨cfgMedIp, cfgMedEth⟩) received)
  obtain ⟨_, control', midJ, _, _, rxReach, rxRows, rxTcp, rxUdp, _, _,
    rxNow, _, _, rxClk, _, _, rxReady, rxSt⟩ :=
    emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries reached
      (fun _ => ⟨cfgMedIp, cfgMedEth⟩) cfgRows quiet cfgReady cfgSt received
  obtain ⟨final, pullReach, keptRows, pullReady, pullPred, pullNow, _, _, pullClk, _, _,
    due, _, tcpNot, udpNot, _, pullSt⟩ :=
    mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries rxReach rxRows rxReady
      rxPred rxSt copyValid
      (fun hMaint hChg hNeeds _ _ _ _ _ _ => by
        rcases hMaintNoSync _ _ _ _ _ _ _ received hMaint with hFalse | hNo
        · cases hChg.symm.trans hFalse
        · cases Library.ok_inj (hNeeds.symm.trans hNo))
      pulled
  exact ⟨control', final, pullReach, keptRows,
    ⟨by rw [pullClk, rxClk]; exact cfgInv.lastNowLeMax,
     by rw [pullNow, rxNow, pullClk, rxClk]; exact cfgInv.clockMicros, due⟩,
    pullReady, pullPred, pullSt, tcpNot.trans rxTcp, udpNot.trans rxUdp⟩

/-- Unified single-poll step theorem over `AdmittedRouteLifecycleStagedLive`
and `PollFrameInvariant udp socketPred`, combining any prefix proof with
`egressHistorySpec_with_poll_frame_inv`, `egress_loop_history_of_recovering_lower`,
and `finish_egress_poll`. -/
theorem admitted_routedMixed_poll_step_from_prefix
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : RMixedBundle deviceMtu bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactTx : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial start.ifaceState start.sockets control joined)
    (hPrefix : ∀ {input : Input},
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ controlEntry joinedEntry,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joinedEntry ∧
        RelatedByRows TcpRows input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
        PollIfaceInvariants input.state.ifaceState ∧
        AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
        socketPred input.state.sockets ∧
        AdmittedStagedOuter bundle linkLaws input.state.ifaceState.stack joinedEntry ∧
        input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial out.ifaceState out.sockets controlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, hAns, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, hRx, hFlag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨controlEntry, joinedEntry, hEntryReach, hEntryRel, hEntryIface, hEntryReady, hEntryPred,
    hEntryStaged, hEntryQuiet⟩ := hPrefix prepared
  obtain ⟨hMidIface, _, _⟩ := egress_loop_keeps_iface_invariants egressRun hEntryIface
  have hOutIface : PollIfaceInvariants out.ifaceState := by rw [← ifaceEq]; exact hMidIface
  have exactLink : joined.lower.lower = start.ifaceState.stack.link :=
    congrArg (fun j : Layers => j.lower.lower) stateInv.related.2
  have media := pollBeforeEgress_medium_and_isIp prepared
  have medium {link log history} (reached : Rel₁ link log history) :
      link.medium = if input.isIp then .Ip else .Ethernet := by
    rw [staged_outer_link_medium_eq_sf stateInv.startLive.2.2.2 linkMediumStable reached,
      exactLink, ← media.1]
    exact media.2.2
  have hEgress : ∀ {tcpIdle : Bool},
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (fun pt => RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
          (AdmittedNativePollReady udp pt.concrete.ifaceState pt.concrete.sockets ∧
            pt.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
            OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now pt.joined) ∧
          socketPred pt.concrete.sockets) := by
    intro tcpIdle
    have hBase : EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (AdmittedStableEgressPoint bundle input.state.ifaceState.stack.last_now) := by
      apply admitted_stable_egress_history_of_turn udpRows sizeBound (exactTx input.now)
      intro _ _ _ _ _ _ _ _ cursor _ active returnedStep
      refine admitted_egress_turn_of_active_step tcpRows udpRows ?_ cursor active returnedStep
      intro turn _ _ went cursor nonIdle step
      cases went with
      | Nothing => exact (nonIdle rfl).elim
      | Retry => exact admitted_transport_retry_at_cursor (turn := turn) tcpRows udpRows ipHeaderBound cursor step
      | Full =>
        exact admitted_transport_full_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) cursor step
      | Sent =>
        exact admitted_transport_sent_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) ethCoherent (exactTx input.now) cursor step
    have hLift := egressHistorySpec_with_poll_frame_inv udpRows
      (fun pt h => h.2.1.socketsReady.readable) hInvPred hBase
    have hEq : (fun pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr =>
          AdmittedStableEgressPoint bundle input.state.ifaceState.stack.last_now pt ∧
          socketPred pt.concrete.sockets) =
        (fun pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr =>
          RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
          (AdmittedNativePollReady udp pt.concrete.ifaceState pt.concrete.sockets ∧
            pt.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
            OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now pt.joined) ∧
          socketPred pt.concrete.sockets) := by
      funext pt
      exact propext ⟨fun ⟨⟨r, n, c, o⟩, p⟩ => ⟨r, ⟨n, c, o⟩, p⟩,
        fun ⟨r, ⟨n, c, o⟩, p⟩ => ⟨⟨r, n, c, o⟩, p⟩⟩
    rwa [hEq] at hLift
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidRel, hMidLive⟩ :=
    egress_loop_history_of_recovering_lower
      (base := pollUdpCallsApi udp (tcpHostApiWithSettleOn Tcp deviceMtu))
      (start := ⟨input.state, controlEntry, joinedEntry⟩)
      (fun ran => with_addressed_config_api ran false)
      (fun _ _ => hEgress)
      (fun answerLow stackLow devLow stepLow => by
        obtain ⟨ctrl, j, frame, call, rows, ready, history⟩ :=
          recovering_first_lower_step_of_admitted_staged_outer
            (point := ⟨input.state, controlEntry, joinedEntry⟩) hEntryStaged hEntryReady hEntryRel
            sizeBound (deviceTransmitExact_of_exactTxGrant input.state.dev (exactTx input.now)) stepLow
        exact ⟨ctrl, j, frame, call, rows, ⟨ready,
          (lower_step_keeps_ready stepLow hEntryReady.lowerReady).2, history⟩, hEntryPred⟩)
      hEntryReach egressRun
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  obtain ⟨final, hFinalReach, hFinalRel, hBook, _, hFinalLayers⟩ :=
    bundle.finish_egress_poll_preserves_outerChainInvAtIpCeiling tcpRows
      (fun r => with_addressed_config_api r false) hMidReach hMidRel hMidLive.1.2.2 hSweep' hIface'
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← devEq]; exact hTxMid
  have hOutQuiet := egress_and_closing_keep_empty_notices tcpRows egressRun sweep hEntryQuiet
  have hCtxEq := public_poll_keeps_context returned
  have hOutPred : socketPred out.sockets :=
    hInvPred hMidLive.2 (by rw [hBook.udpKept]; exact .refl _)
  have hOutLive : AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred
      out.ifaceState out.sockets midPt.control final :=
    ⟨hMidLive.1.1.of_closing hIface' hBook, by rw [hCtxEq]; exact stateInv.startLive.2.1,
      hOutPred, Or.inl hFinalLayers.outerInv⟩
  have hStateOut := PollLiveStateByRows.of_parts hFinalRel hFinalReach hOutIface hOutQuiet hOutLive
  have hObs : PublicPollStepObservation driver tcp udp start out timestamp answer :=
    ⟨input, mid, changed, swept, rx, tx, prepared, hRx, hFlag, egressRun, hTx, sweep, hAns, ifaceEq, devEq⟩
  exact ⟨midPt.control, final, hObs, hObs.toPollStepTrace, hStateOut, hFinalLayers⟩

/-- The exact routed public poll runs both the ceiling prefix and the reached
egress invariants on the same native execution and device traces. -/
theorem admitted_routedMixed_poll_step_from_reached_prefix
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactTx : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial start.ifaceState start.sockets control joined)
    (hPrefix : ∀ {input : Input},
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ controlEntry joinedEntry,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joinedEntry ∧
        RelatedByRows TcpRows input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
        PollIfaceInvariants input.state.ifaceState ∧
        AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
        socketPred input.state.sockets ∧
        AdmittedStagedOuter bundle linkLaws input.state.ifaceState.stack joinedEntry ∧
        input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial out.ifaceState out.sockets controlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, hAns, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, hRx, hFlag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨controlEntry, joinedEntry, hEntryReach, hEntryRel, hEntryIface, hEntryReady, hEntryPred,
    hEntryStaged, hEntryQuiet⟩ := hPrefix prepared
  obtain ⟨hMidIface, _, _⟩ := egress_loop_keeps_iface_invariants egressRun hEntryIface
  have hOutIface : PollIfaceInvariants out.ifaceState := by rw [← ifaceEq]; exact hMidIface
  have exactLink : joined.lower.lower = start.ifaceState.stack.link :=
    congrArg (fun j : Layers => j.lower.lower) stateInv.related.2
  have media := pollBeforeEgress_medium_and_isIp prepared
  have medium {link log history} (reached : Rel₁ link log history) :
      link.medium = if input.isIp then .Ip else .Ethernet := by
    rw [staged_outer_link_medium_eq_sf stateInv.startLive.2.2.2 linkMediumStable reached,
      exactLink, ← media.1]
    exact media.2.2
  have hEgress : ∀ {tcpIdle : Bool},
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (fun pt => RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
          (AdmittedNativePollReady udp pt.concrete.ifaceState pt.concrete.sockets ∧
            pt.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
            OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now pt.joined) ∧
          socketPred pt.concrete.sockets) (some (fun s => IpPollClockReady s.ifaceState.stack)) := by
    intro tcpIdle
    have hBase := admitted_egress_history_at_reached_clock (bundle := bundle) (initial := initial)
      (tcpIdle := tcpIdle) (udpEmpty := input.udpEmpty) (tick := input.state.ifaceState.stack.last_now)
      tcpRows udpRows sizeBound ipHeaderBound (exactTx input.now) medium ipPayloadFits bareIpMtus ethCoherent
    have hLift := egressHistorySpec_with_poll_frame_inv udpRows
      (fun pt h => h.2.1.socketsReady.readable) hInvPred hBase
    have hEq : (fun pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr =>
          AdmittedStableEgressPoint bundle input.state.ifaceState.stack.last_now pt ∧
          socketPred pt.concrete.sockets) =
        (fun pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr =>
          RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
          (AdmittedNativePollReady udp pt.concrete.ifaceState pt.concrete.sockets ∧
            pt.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
            OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now pt.joined) ∧
          socketPred pt.concrete.sockets) := by
      funext pt
      exact propext ⟨fun ⟨⟨r, n, c, o⟩, p⟩ => ⟨r, ⟨n, c, o⟩, p⟩,
        fun ⟨r, ⟨n, c, o⟩, p⟩ => ⟨⟨r, n, c, o⟩, p⟩⟩
    rwa [hEq] at hLift
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidRel, hMidLive⟩ :=
    egress_loop_history_of_recovering_lower
      (base := pollUdpCallsApi udp (tcpHostApiWithSettleOn Tcp deviceMtu))
      (start := ⟨input.state, controlEntry, joinedEntry⟩)
      (fun ran => with_addressed_config_api ran false)
      (fun _ _ => hEgress)
      (fun answerLow stackLow devLow stepLow => by
        obtain ⟨ctrl, j, frame, call, rows, ready, history⟩ :=
          recovering_first_lower_step_of_admitted_staged_outer
            (point := ⟨input.state, controlEntry, joinedEntry⟩) hEntryStaged hEntryReady hEntryRel
            sizeBound (deviceTransmitExact_of_exactTxGrant input.state.dev (exactTx input.now)) stepLow
        exact ⟨ctrl, j, frame, call, rows, ⟨ready,
          (lower_step_keeps_ready stepLow hEntryReady.lowerReady).2, history⟩, hEntryPred⟩)
      hEntryReach egressRun (fun lower =>
        (IpPollClockReady.of_lower_drain_run_true lower hEntryReady.lowerReady
          (Nat.lt_of_le_of_lt hEntryReady.lastNowLeMax max_instant_lt_u64_max) rfl).2)
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  obtain ⟨final, hFinalReach, hFinalRel, hBook, _, hFinalLayers⟩ :=
    bundle.finish_egress_poll_preserves_outerChainInvAtIpCeiling tcpRows
      (fun r => with_addressed_config_api r false) hMidReach hMidRel hMidLive.1.2.2 hSweep' hIface'
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← devEq]; exact hTxMid
  have hOutQuiet := egress_and_closing_keep_empty_notices tcpRows egressRun sweep hEntryQuiet
  have hCtxEq := public_poll_keeps_context returned
  have hOutPred : socketPred out.sockets :=
    hInvPred hMidLive.2 (by rw [hBook.udpKept]; exact .refl _)
  have hOutLive : AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred
      out.ifaceState out.sockets midPt.control final :=
    ⟨hMidLive.1.1.of_closing hIface' hBook, by rw [hCtxEq]; exact stateInv.startLive.2.1,
      hOutPred, Or.inl hFinalLayers.outerInv⟩
  have hStateOut := PollLiveStateByRows.of_parts hFinalRel hFinalReach hOutIface hOutQuiet hOutLive
  have hObs : PublicPollStepObservation driver tcp udp start out timestamp answer :=
    ⟨input, mid, changed, swept, rx, tx, prepared, hRx, hFlag, egressRun, hTx, sweep, hAns, ifaceEq, devEq⟩
  exact ⟨midPt.control, final, hObs, hObs.toPollStepTrace, hStateOut, hFinalLayers⟩

/-- Compose the exact native routing and socket prefix with the reached-clock
egress and closing sweep on the same public poll. -/
theorem admitted_routedMixed_poll_step_at_reached_clock
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactTx : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred) initial start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred) initial out.ifaceState out.sockets controlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  refine admitted_routedMixed_poll_step_from_reached_prefix hInvPred tcpRows udpRows sizeBound
    ipHeaderBound exactTx linkMediumStable ipPayloadFits bareIpMtus ethCoherent stateInv ?_ returned
  intro _ prepared
  exact routedMixed_poll_before_egress_with_sync laws hInvPred tcpRows udpRows entries stateInv.prior
    stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
    (fun _ => stateInv.startLive.2.1) stateInv.startLive.2.2.1 stateInv.startLive.2.2.2 copyValid prepared

end RoutedMixedPrefix

#print axioms routedMixed_poll_before_egress_with_sync
#print axioms routedMixed_poll_before_egress_no_sync
#print axioms admitted_routedMixed_poll_step_from_prefix
#print axioms admitted_routedMixed_poll_step_from_reached_prefix
#print axioms admitted_routedMixed_poll_step_at_reached_clock

end StackGlue.Poll
