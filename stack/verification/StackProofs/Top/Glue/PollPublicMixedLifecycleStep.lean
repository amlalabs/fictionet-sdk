import StackProofs.Top.Glue.PollPublicMixedLifecycleReceipts
import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedOps
import StackProofs.Top.Glue.PollPublicUdpLifecycleSequence
import StackProofs.Effect.Stack.ConfigGen

/-! # Mixed poll-step dispatch and TCP/UDP step lifts over `UdpSocketTableInv`

1. Proves `mixed_poll_before_egress_with_sync` (for `zeroNamed`, `emptyTx`, and
   step-local `retainedSourceCompatible` via `PollFrameInvariant`) and
   `mixed_poll_before_egress_no_sync` (for `noSyncTriggered` using
   `PollNoSlowSyncReceipt` with zero `udpSyncBatch` call).
2. Combines all four `MixedPollSyncAdmission` branches into a single step
   theorem `admitted_mixed_poll_step_exact_tx` preserving
   `AdmittedEmptySixFitStagedLive` over `UdpSocketTableInv udp ss.udp ∧ extraPred ss`.
3. Lifts public UDP lifecycle operations (`add_udp`, `udp_facade_stutter`,
   `permit_ipv4_bootstrap`, `end_ipv4_bootstrap`, `udp_layer_call`) to
   `AdmittedEmptySixFitStagedLive` with `UdpSocketTableInv udp ss.udp`,
   automatically deriving `PrefixUdp.socketReady` via
   `UdpSocketTableInv.toSocketReady`. -/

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

section MixedPollStepDispatch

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
local notation "StepBundle" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn Tcp devMtu)
    (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init

/-- Generalized `pollBeforeEgress` preservation over any `PollFrameInvariant`
socket predicate using `laws.udpSyncBatch` when a slow sync occurs. -/
theorem mixed_poll_before_egress_with_sync
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : StepBundle deviceMtu bundleInitial}
    (laws : EmptySixFitBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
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
    (sixFitCtx : EmptySixFitContext start.ifaceState.cx)
    (hSock : socketPred start.sockets)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = start.ifaceState.cx.device_ip_mtu.val)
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
  obtain ⟨⟨now, timed, ss1⟩, clocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, hss1⟩ := advance_clocks_inv clocked
  have related1 : RelatedByRows TcpRows start.ifaceState ss1 control joined := by rw [hss1]; exact related
  have ready1 : AdmittedNativePollReady udp start.ifaceState ss1 := by
    rw [hss1]; exact ⟨ready.socketsReady, ready.lowerReady, ready.lastNowLeMax, ready.udpSources⟩
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  have hSock1 : socketPred ss1 := hInvPred hSock (by rw [hss1]; exact UdpSocketsPollFrame.refl _)
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  obtain ⟨current, reached, cfgRows, cfgInv, cfgReady, cfgNow, cfgChanged, cfgContext, cfgMedium, cfgSt⟩ :=
    emptySixFit_prefix_advance_and_routes laws prior related1 ready1 inv sixFitCtx ipMtuEq stagedIn copyValid advance config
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
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st0.ifaceState st0.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state now st0.dev sockets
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
    obtain ⟨⟨_, _, _⟩, prePulled, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _, _⟩, received, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _⟩, pulled, ordRun⟩ := Library.bind_ok_inv ordRun
    cases Library.ok_inj ordRun
    obtain ⟨_, preReach, preRows, preReady, prePred, preNow, preCtx, _, preClk, _, preMed,
      _, _, preTcp, preUdp, _, preSt⟩ :=
      mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries r0 rel0 rdy0
        pred0 stO0 copyValid
        (fun _ _ _ pr rl rdy hP stS hSync =>
          emptySixFit_staged_outer_sync_sockets_slow laws tcpRows pr rl rdy hP mtu0 stS hSync)
        prePulled
    have rxPred : socketPred _ :=
      hInvPred prePred (receive_frames_pollFrame udpRows entries preReady.socketsReady.readable
        (fun _ => ⟨fun ip => preMed.trans (mIp ip), fun eth => preMed.trans (mEth eth)⟩) received)
    obtain ⟨_, control', midJ, _, _, rxReach, rxRows, rxTcp, rxUdp, _, _,
      rxNow, rxCtx, _, rxClk, _, _, rxReady, rxSt⟩ :=
      emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries preReach
        (fun _ => ⟨fun ip => preMed.trans (mIp ip), fun eth => preMed.trans (mEth eth)⟩) preRows
        ⟨preTcp.trans q0.1, preUdp.trans q0.2⟩ preReady preSt received
    obtain ⟨final, pullReach, keptRows, pullReady, pullPred, pullNow, _, _, pullClk, _, _,
      due, _, tcpNot, udpNot, _, pullSt⟩ :=
      mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries rxReach rxRows rxReady
        rxPred rxSt copyValid
        (fun _ _ _ pr rl rdy hP stS hSync =>
          emptySixFit_staged_outer_sync_sockets_slow laws tcpRows pr rl rdy hP
            (fun d => by rw [rxCtx, preCtx]; exact mtu0 d) stS hSync)
        pulled
    exact ⟨control', final, pullReach, keptRows,
      ⟨by rw [pullClk, rxClk, preClk]; exact inv0.lastNowLeMax,
       by rw [pullNow, rxNow, preNow, pullClk, rxClk, preClk]; exact inv0.clockMicros, due⟩,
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
        emptySixFit_staged_outer_prepare_bootstrap laws tcpRows udpRows reached cfgRows
          cfgReady hSock1 cfgMtu cfgSt initBoot
      have hPred1 : socketPred _ :=
        hInvPred hSock1 (prepare_sockets_bootstrap_pollFrame udpRows entries cfgReady.socketsReady.readable initBoot)
      obtain ⟨_, r2, rel2, ready2, pred2, pNow, pCtx, _, pClk, _, _, _, _, t2, u2, _, st2⟩ :=
        mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries r1 rel1
          { cfgReady with socketsReady := uRdy1 } hPred1 st1 copyValid
          (fun _ _ _ pr rl rdy hP stS hSync =>
            emptySixFit_staged_outer_sync_sockets_slow laws tcpRows pr rl rdy hP cfgMtu stS hSync)
          initPull
      obtain ⟨_, r3, rel3, uRdy3, _, t3, u3, _, st3⟩ :=
        emptySixFit_staged_outer_prepare_bootstrap laws tcpRows udpRows r2 rel2 ready2 pred2
          (fun d => by rw [pCtx]; exact cfgMtu d) st2 refBoot
      have hPred3 : socketPred _ :=
        hInvPred pred2 (prepare_sockets_bootstrap_pollFrame udpRows entries ready2.socketsReady.readable refBoot)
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
        have stA := emptySixFit_staged_outer_set_acquiring4 laws (by rw [rl.2]; rfl) (by rw [rl.2]; rfl)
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
          (fun imp => by cases imp) rel4 ⟨t3.trans (t2.trans (t1.trans quiet1.1)),
            u3.trans (u2.trans (u1.trans quiet1.2))⟩ ready4 st4 received
      obtain ⟨_, r6, rel6, ready6, clearClock, st6⟩ := acqStep r5 rel5 ready5 st5 clrAcq
      obtain ⟨final, r7, rel7, ready7, pred7, finNow, _, _, finClk, _, _, finDue, _, tNot, uNot, _, st7⟩ :=
        mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries r6 rel6 ready6 pred5
          st6 copyValid
          (fun _ _ _ pr rl rdy hP stS hSync =>
            emptySixFit_staged_outer_sync_sockets_slow laws tcpRows pr rl rdy hP
              (fun d => by rw [rxCtx, pCtx]; exact cfgMtu d) stS hSync)
          finPull
      exact ⟨control', final, r7, rel7,
        ⟨by rw [finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.lastNowLeMax,
         by rw [finNow, rxNow, pNow, finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.clockMicros, finDue⟩,
        ready7, pred7, st7, tNot.trans rxTcp, uNot.trans rxUdp⟩
    | false =>
      obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
      obtain ⟨syncJ, syncReach, syncRows, syncSt⟩ :=
        emptySixFit_staged_outer_sync_sockets_slow laws tcpRows reached cfgRows
          cfgReady hSock1 cfgMtu cfgSt sync
      obtain ⟨syncReady, count, _, _, udpNot, tcpNot, _, _⟩ := sync_socket_fields udpRows cfgReady.socketsReady sync
      have hSyncReady : PrefixUdp.socketReady udp synced := by
        unfold PrefixUdp.socketReady; rw [count]; exact syncReady
      have hSyncPred : socketPred synced :=
        hInvPred hSock1 (sync_sockets_slow_pollFrame udpRows entries cfgReady.socketsReady.readable sync)
      exact runOrd (st0 := { start with ifaceState := cfg, sockets := synced }) syncReach syncRows
        { cfgReady with socketsReady := hSyncReady } hSyncPred
        cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv
        ⟨tcpNot.trans quiet1.1, udpNot.trans quiet1.2⟩ cfgMtu syncSt rfl run
  · exact runOrd (st0 := { start with ifaceState := cfg, sockets := ss1 }) reached cfgRows cfgReady hSock1
      cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv quiet1 cfgMtu cfgSt rfl run

/-- Dedicated `pollBeforeEgress` preservation for the `noSyncTriggered` branch:
uses the native `PollNoSlowSyncReceipt` to rule out `sync_sockets_slow` both
before ingress and inside post-ingress maintenance `pull_phase`, requiring
ZERO `udpSyncBatch` assumption. -/
theorem mixed_poll_before_egress_no_sync
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : StepBundle deviceMtu bundleInitial}
    (laws : EmptySixFitBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ (fun _ => False))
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
    (sixFitCtx : EmptySixFitContext start.ifaceState.cx)
    (hSock : socketPred start.sockets)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = start.ifaceState.cx.device_ip_mtu.val)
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
  obtain ⟨⟨now, timed, ss1⟩, clocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, hss1⟩ := advance_clocks_inv clocked
  have related1 : RelatedByRows TcpRows start.ifaceState ss1 control joined := by rw [hss1]; exact related
  have ready1 : AdmittedNativePollReady udp start.ifaceState ss1 := by
    rw [hss1]; exact ⟨ready.socketsReady, ready.lowerReady, ready.lastNowLeMax, ready.udpSources⟩
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  have hSock1 : socketPred ss1 := hInvPred hSock (by rw [hss1]; exact UdpSocketsPollFrame.refl _)
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  obtain ⟨hGenEq, hPreMaintNoSync, hMaintNoSync⟩ := hNoSync isIp now timed cfg mediumRead advance config
  rw [← hss1] at hPreMaintNoSync hMaintNoSync
  obtain ⟨current, reached, cfgRows, cfgInv, cfgReady, _, _, _, cfgMedium, cfgSt⟩ :=
    emptySixFit_prefix_advance_and_routes laws prior related1 ready1 inv sixFitCtx ipMtuEq stagedIn copyValid advance config
  have cfgMedIp : isIp = true → cfg.stack.link.medium = .Ip := fun ip => cfgMedium.trans (medium.1 ip)
  have cfgMedEth : isIp = false → cfg.stack.link.medium = .Ethernet := fun eth => cfgMedium.trans (medium.2 eth)
  obtain ⟨generation, hGenRead, run⟩ := Library.bind_ok_inv run
  simp only [StackEffect.config_gen_eq] at hGenRead
  cases Library.ok_inj hGenRead
  subst hss1
  have hNoPre : ((clockedSockets start.sockets timed.stack.last_now).config_gen != cfg.stack.config_gen) = false := by
    rw [clockedSockets_config_gen, hGenEq]; simp
  rw [hNoPre] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨_, _, _⟩, prePulled, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _⟩, received, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, pulled, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, preReach, preRows, preReady, prePred, preNow, _, _, preClk, _, preMed,
    _, _, preTcp, preUdp, _, preSt⟩ :=
    mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries reached cfgRows cfgReady
      hSock1 cfgSt copyValid
      (fun hMaint hChg hNeeds _ _ _ _ _ _ => by
        rcases hPreMaintNoSync _ _ _ hMaint with hFalse | hNo
        · cases hChg.symm.trans hFalse
        · cases Library.ok_inj (hNeeds.symm.trans hNo))
      prePulled
  have rxPred : socketPred _ :=
    hInvPred prePred (receive_frames_pollFrame udpRows entries preReady.socketsReady.readable
      (fun _ => ⟨fun ip => preMed.trans (cfgMedIp ip), fun eth => preMed.trans (cfgMedEth eth)⟩) received)
  obtain ⟨_, control', midJ, _, _, rxReach, rxRows, rxTcp, rxUdp, _, _,
    rxNow, _, _, rxClk, _, _, rxReady, rxSt⟩ :=
    emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries preReach
      (fun _ => ⟨fun ip => preMed.trans (cfgMedIp ip), fun eth => preMed.trans (cfgMedEth eth)⟩) preRows
      ⟨preTcp.trans quiet1.1, preUdp.trans quiet1.2⟩ preReady preSt received
  obtain ⟨final, pullReach, keptRows, pullReady, pullPred, pullNow, _, _, pullClk, _, _,
    due, _, tcpNot, udpNot, _, pullSt⟩ :=
    mixed_staged_outer_pull_phase laws.linkLaws hInvPred tcpRows udpRows entries rxReach rxRows rxReady
      rxPred rxSt copyValid
      (fun hMaint hChg hNeeds _ _ _ _ _ _ => by
        rcases hMaintNoSync _ _ _ _ _ _ _ _ _ _ prePulled received hMaint with hFalse | hNo
        · cases hChg.symm.trans hFalse
        · cases Library.ok_inj (hNeeds.symm.trans hNo))
      pulled
  exact ⟨control', final, pullReach, keptRows,
    ⟨by rw [pullClk, rxClk, preClk]; exact cfgInv.lastNowLeMax,
     by rw [pullNow, rxNow, preNow, pullClk, rxClk, preClk]; exact cfgInv.clockMicros, due⟩,
    pullReady, pullPred, pullSt, tcpNot.trans rxTcp, udpNot.trans rxUdp⟩

/-- Unified single-poll step theorem dispatching all four
`MixedPollSyncAdmission` witnesses (`zeroNamed`, `emptyTx`, `noSyncTriggered`,
`retainedSourceCompatible`) over `UdpConfiguredStableRel` and any
`PollFrameInvariant udp socketPred` (in particular `UdpSocketTableInv udp ss.udp`). -/
theorem admitted_mixed_poll_step_dispatch
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial joined : Layers} {deviceMtu : U32}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel Udp c facts n) al₄ ev₄ bundleInitial}
    (lawsNoSync : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel Udp c facts n) (fun _ => False))
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = deviceMtu.val)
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
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws socketPred)
      initial start.ifaceState start.sockets control joined)
    (syncAdm : MixedPollSyncAdmission driver tcp udp start timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws socketPred)
        initial out.ifaceState out.sockets controlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  have hMtuStart : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = start.ifaceState.cx.device_ip_mtu.val :=
    fun rel => by rw [stateInv.startLive.2.1]; exact ipMtuEq rel
  refine admitted_mixed_poll_step_from_prefix hInvPred tcpRows udpLaws.rows entries sizeBound ipHeaderBound
    exactTx linkMediumStable ipPayloadFits bareIpMtus ethCoherent stateInv (fun {input} prepared => ?_) returned
  cases syncAdm with
  | zeroNamed hZero =>
    let P : Socks → Prop := fun sk => socketPred sk ∧ sk.udp.count = 0#usize
    have hPInv : PollFrameInvariant udp P :=
      hInvPred.and (PollFrameInvariant.of_udpCountInvariant udpCountInvariant_zero_named)
    let lawsZ : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
        (UdpConfiguredStableRel Udp c facts n) P :=
      { event := lawsNoSync.event, ipAcquire := lawsNoSync.ipAcquire,
        ipConfigureEmptySixFit := lawsNoSync.ipConfigureEmptySixFit,
        linkLaws := lawsNoSync.linkLaws, fixedTcp := lawsNoSync.fixedTcp, tcpSync := lawsNoSync.tcpSync,
        udpSyncBatch := fun low sock ⟨src, _, hZ⟩ live ran =>
          stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses layerFacts low sock ⟨src, hZ⟩ live ran }
    obtain ⟨c', f', rch, rel, invI, rdy, hPOut, stOut, qOut⟩ :=
      mixed_poll_before_egress_with_sync lawsZ hPInv tcpRows udpLaws.rows entries
        stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
        (fun _ => stateInv.startLive.2.1) stateInv.startLive.2.2.1 ⟨stateInv.startLive.2.2.2.1, hZero⟩
        hMtuStart stateInv.startLive.2.2.2.2 copyValid prepared
    exact ⟨c', f', rch, rel, invI, rdy, hPOut.1, stOut, qOut⟩
  | emptyTx hEmpty =>
    let P : Socks → Prop := fun sk => socketPred sk ∧ UdpAllRowsTxEmpty udp sk.udp.udp
    have hPInv : PollFrameInvariant udp P :=
      hInvPred.and (PollFrameInvariant.of_allRowsTxEmpty udp)
    let lawsE : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
        (UdpConfiguredStableRel Udp c facts n) P :=
      { event := lawsNoSync.event, ipAcquire := lawsNoSync.ipAcquire,
        ipConfigureEmptySixFit := lawsNoSync.ipConfigureEmptySixFit,
        linkLaws := lawsNoSync.linkLaws, fixedTcp := lawsNoSync.fixedTcp, tcpSync := lawsNoSync.tcpSync,
        udpSyncBatch := fun low sock ⟨src, _, hE⟩ live ran =>
          stagedUdpSyncBatchStep_of_empty_tx udpLaws udpAddresses layerFacts low sock ⟨src, hE⟩ live ran }
    obtain ⟨c', f', rch, rel, invI, rdy, hPOut, stOut, qOut⟩ :=
      mixed_poll_before_egress_with_sync lawsE hPInv tcpRows udpLaws.rows entries
        stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
        (fun _ => stateInv.startLive.2.1) stateInv.startLive.2.2.1 ⟨stateInv.startLive.2.2.2.1, hEmpty⟩
        hMtuStart stateInv.startLive.2.2.2.2 copyValid prepared
    exact ⟨c', f', rch, rel, invI, rdy, hPOut.1, stOut, qOut⟩
  | noSyncTriggered hNoSync =>
    exact mixed_poll_before_egress_no_sync lawsNoSync hInvPred tcpRows udpLaws.rows entries
      stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
      stateInv.startLive.2.2.1 stateInv.startLive.2.2.2.1 hMtuStart stateInv.startLive.2.2.2.2
      copyValid hNoSync prepared
  | retainedSourceCompatible hCompat =>
    let lawsC : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
        (UdpConfiguredStableRel Udp c facts n) socketPred :=
      { event := lawsNoSync.event, ipAcquire := lawsNoSync.ipAcquire,
        ipConfigureEmptySixFit := lawsNoSync.ipConfigureEmptySixFit,
        linkLaws := lawsNoSync.linkLaws, fixedTcp := lawsNoSync.fixedTcp, tcpSync := lawsNoSync.tcpSync,
        udpSyncBatch := fun low sock ⟨src, _⟩ ⟨log, stable⟩ ran => by
          obtain ⟨events, reports, kept, _⟩ :=
            sync_sockets_slow_preserves_evolved_udp_survivors udpLaws layerFacts stable
              (fun _ wrote => udpAddresses _ _ _ wrote)
              (fun state => src.targetCfgOk state.body.sim.config.cfg_ok.min_receive_buffer)
              (fun state hSteps hRel' hPend hSub =>
                hCompat c facts n layerFacts low sock src state hSteps hRel' hPend hSub)
              initControl ran
          exact ⟨reports, log ++ events, kept⟩ }
    exact mixed_poll_before_egress_with_sync lawsC hInvPred tcpRows udpLaws.rows entries
      stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
      (fun _ => stateInv.startLive.2.1) stateInv.startLive.2.2.1 stateInv.startLive.2.2.2.1
      hMtuStart stateInv.startLive.2.2.2.2 copyValid prepared

/-! ### UDP lifecycle lifts over `AdmittedEmptySixFitStagedLive` with `UdpSocketTableInv` -/

/-- Lift any UDP facade stutter operation (`ss'.tcp = ss.tcp`, `ss'.udp.udp = ss.udp.udp`,
preserving `socketPred` and `PrefixUdp.socketReady`) into `AdmittedEmptySixFitStagedLive`. -/
theorem public_mixed_udp_stutter_preserves_live
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : StepBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (hTcp : ss'.tcp = ss.tcp) (hUdp : ss'.udp.udp = ss.udp.udp)
    (hReady : PrefixUdp.socketReady udp ss') (hPred : socketPred ss') :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws socketPred) initial s ss' control joined := by
  have hEmpty : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined :=
    PollLiveStateByRows.of_parts live.related live.prior live.ifaceInvariants live.quiet
      ⟨live.startLive.1, live.startLive.2.1, live.startLive.2.2.1.1, live.startLive.2.2.2.2⟩
  have hOut := pollLiveState_udp_stutter_step hEmpty hTcp hUdp hReady
  exact PollLiveStateByRows.of_parts hOut.related hOut.prior hOut.ifaceInvariants hOut.quiet
    ⟨hOut.startLive.1, hOut.startLive.2.1, live.startLive.2.2.1, hPred, hOut.startLive.2.2.2⟩

/-- Lift any matched `Udp.call` operation (`ss'.tcp = ss.tcp`,
`ss'.udp.udp.too_big = none`, preserving `socketPred` and `PrefixUdp.socketReady`)
into `AdmittedEmptySixFitStagedLive`. -/
theorem public_mixed_udp_matched_call_preserves_live
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : StepBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control} {now : U64}
    {cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)}
    {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (hTcp : ss'.tcp = ss.tcp) (hTooBig : ss'.udp.udp.too_big = none)
    (hReady : PrefixUdp.socketReady udp ss') (hPred : socketPred ss')
    (hCall : Udp.call Udp ss.udp.udp now cmd scratch = ok (ans, ss'.udp.udp, scratch')) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws socketPred) initial s ss' control
      { joined with upper := { joined.upper with second := ss'.udp.udp } } := by
  have hEmpty : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined :=
    PollLiveStateByRows.of_parts live.related live.prior live.ifaceInvariants live.quiet
      ⟨live.startLive.1, live.startLive.2.1, live.startLive.2.2.1.1, live.startLive.2.2.2.2⟩
  have hOut := pollLiveState_udp_matched_call_step hEmpty hTcp hTooBig hReady hCall
  exact PollLiveStateByRows.of_parts hOut.related hOut.prior hOut.ifaceInvariants hOut.quiet
    ⟨hOut.startLive.1, hOut.startLive.2.1, live.startLive.2.2.1, hPred, hOut.startLive.2.2.2⟩

/-- Lift `SocketSet.add_udp` (both `.Ok h` and `.Err .Full` refusal) directly
over `UdpSocketTableInv udp ss.udp`, deriving `PrefixUdp.socketReady`
automatically. -/
theorem public_mixed_udp_add_preserves_live
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : StepBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {res : core.result.Result sockets.UdpHandle sockets.Full}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined)
    (ran : sockets.SocketSet.add_udp tcp udp ss = ok (res, ss')) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss' control joined := by
  obtain ⟨hUdp, hTcp, _, hInv', _⟩ := socketSet_add_udp_spec entries live.startLive.2.2.2.1 ran
  exact public_mixed_udp_stutter_preserves_live live hTcp hUdp (hInv'.toSocketReady (_tcp := tcp)) hInv'

/-- Lift `SocketSet.permit_ipv4_bootstrap` (both `.Ok ()` and `.Err` refusal)
directly over `UdpSocketTableInv udp ss.udp`. -/
theorem public_mixed_udp_permit_bootstrap_preserves_live
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : StepBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (udpRows : RowsLawful UdpRows)
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {h : sockets.UdpHandle} {res : core.result.Result Unit sockets.udp.BootstrapError}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined)
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ∃ final, PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss' control final := by
  obtain ⟨hTcp, _, _, hTooBigEq, _, hInv'⟩ :=
    socketSet_permit_ipv4_bootstrap_preserves_tableInv udpRows live.startLive.2.2.2.1 ran
  have hTooBig : ss'.udp.udp.too_big = none := hTooBigEq.trans live.quiet.2
  obtain ⟨_, hCase⟩ := socketSet_permit_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
  rcases hCase with hSame | ⟨slot, ans, _, hCall⟩
  · exact ⟨joined, public_mixed_udp_stutter_preserves_live live hTcp hSame
      (hInv'.toSocketReady (_tcp := tcp)) hInv'⟩
  · exact ⟨_, public_mixed_udp_matched_call_preserves_live live hTcp hTooBig
      (hInv'.toSocketReady (_tcp := tcp)) hInv' hCall⟩

/-- Lift `SocketSet.end_ipv4_bootstrap` (both `.Ok ()` and `.Err .InvalidHandle`
refusal) directly over `UdpSocketTableInv udp ss.udp`. -/
theorem public_mixed_udp_end_bootstrap_preserves_live
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : StepBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {h : sockets.UdpHandle} {res : core.result.Result Unit sockets.InvalidHandle}
    (hNz : h.tag ≠ 0#u64)
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined)
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ∃ final, PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss' control final := by
  obtain ⟨hTcp, _, _, hTooBigEq, _, hInv'⟩ :=
    socketSet_end_ipv4_bootstrap_preserves_tableInv udpRows entries live.startLive.2.2.2.1 hNz ran
  have hTooBig : ss'.udp.udp.too_big = none := hTooBigEq.trans live.quiet.2
  obtain ⟨_, hCase⟩ := socketSet_end_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
  rcases hCase with hSame | ⟨slot, ans, _, hCall⟩
  · exact ⟨joined, public_mixed_udp_stutter_preserves_live live hTcp hSame
      (hInv'.toSocketReady (_tcp := tcp)) hInv'⟩
  · exact ⟨_, public_mixed_udp_matched_call_preserves_live live hTcp hTooBig
      (hInv'.toSocketReady (_tcp := tcp)) hInv' hCall⟩

end MixedPollStepDispatch

#print axioms mixed_poll_before_egress_with_sync
#print axioms mixed_poll_before_egress_no_sync
#print axioms admitted_mixed_poll_step_dispatch
#print axioms public_mixed_udp_stutter_preserves_live
#print axioms public_mixed_udp_matched_call_preserves_live
#print axioms public_mixed_udp_add_preserves_live
#print axioms public_mixed_udp_permit_bootstrap_preserves_live
#print axioms public_mixed_udp_end_bootstrap_preserves_live

end StackGlue.Poll
