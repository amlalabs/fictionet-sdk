import StackProofs.Top.Glue.PollConfiguredSequenceHeadline
import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollRecoveringEgressHistory

/-! # Core staged public poll observations and parameterized assembly interface

Provides exact public single-call and sequence observations preserving the
actual returned `iface.PollResult` alongside chronological RX-before-TX device
traces, single-poll and multi-poll induction over staged `PollStepReceiptsOf`
(including `PollStepReceiptsOf.of_staged_recovering_egress` built on
`egress_loop_history_of_recovering_lower`), and the open
`ConfiguredPublicPollAssembly` interface accepting arbitrary-clock constructor
seeds (`OuterChainInv bundle (joinedView s ss initControl)`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)

set_option autoImplicit false

namespace StackGlue.Poll

section PublicObservations

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Exact observation of one completed `InterfaceOf::poll` call, recording the
chronological RX-before-TX device traces, egress run, closing sweep, state
writeback, and actual returned `iface.PollResult`. -/
def PublicPollStepObservation
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start out : State) (timestamp : time.Instant) (answer : iface.PollResult) : Prop :=
  ∃ (input : Input) (mid : State) (changed swept : Bool)
    (rx : List (Slice U8)) (tx : List (FrameOp D)),
    pollBeforeEgress driver tcp udp start timestamp = ok input ∧
    RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
    input.received = !rx.isEmpty ∧
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state mid input.received changed ∧
    TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
    sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
    iface.poll_result_of (changed || swept) = ok answer ∧
    mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev

/-- Project a `PublicPollStepObservation` to the ordered RX/TX `PollStepTrace`. -/
theorem PublicPollStepObservation.toPollStepTrace
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (obs : PublicPollStepObservation driver tcp udp start out timestamp answer) :
    PollStepTrace driver tcp udp start out timestamp := by
  obtain ⟨input, _, _, _, rx, tx, hPrep, hRx, hFlag, _, hTx, _, _, _, _⟩ := obs
  exact ⟨input, rx, tx, hPrep, hRx, hFlag, hTx⟩

/-- Complete per-poll public observations paired with a `PollSequence`, preserving
each returned `iface.PollResult` and chronological RX/TX trace in order. -/
inductive PublicPollSequenceObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List (time.Instant × iface.PollResult) → State → Prop where
  | nil (s : State) : PublicPollSequenceObservations driver tcp udp s [] s
  | cons {s mid out : State} {ts : time.Instant} {ans : iface.PollResult}
      {rest : List (time.Instant × iface.PollResult)}
      (obs : PublicPollStepObservation driver tcp udp s mid ts ans)
      (tail : PublicPollSequenceObservations driver tcp udp mid rest out) :
      PublicPollSequenceObservations driver tcp udp s ((ts, ans) :: rest) out

/-- Project `PublicPollSequenceObservations` to `PollSequenceTraces`. -/
theorem PublicPollSequenceObservations.toPollSequenceTraces
    {start out : State} {calls : List (time.Instant × iface.PollResult)}
    (obs : PublicPollSequenceObservations driver tcp udp start calls out) :
    PollSequenceTraces driver tcp udp start calls out := by
  induction obs with
  | nil s => exact .nil s
  | cons head _ ih => exact .cons head.toPollStepTrace ih

/-- Single-poll step preservation over staged `PollStepReceiptsOf`: preserves
the exact returned `iface.PollResult`, chronological RX/TX device trace,
`PollLiveStateByRows` (`RelatedByRows` + `PollReach`), and any target property
derived from the reached live state. -/
theorem public_poll_step_of_staged_receipts
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {Q A : Type} {api : Api Layers Q A}
    {deviceMtu : U32} {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (embedClosing : ∀ {before after},
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) before after →
      PollReach tcp udp api before after)
    (receipts : PollStepReceiptsOf driver tcp udp api initial live)
    (conclude : ∀ {s' ss' c' j'},
      PollLiveStateByRows tcp udp api live initial s' ss' c' j' → rfc s' ss' c' j')
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc out.ifaceState out.sockets controlOut final := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, hAns, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, hRx, hFlag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨controlEntry, joinedEntry, hEntryReach, hEntryRel, hEntryIface, hEntryLive, hEntryQuiet⟩ :=
    receipts.prefixByRows stateInv prepared
  obtain ⟨hMidIface, _, _⟩ := egress_loop_keeps_iface_invariants egressRun hEntryIface
  have hOutIface : PollIfaceInvariants out.ifaceState := by rw [← ifaceEq]; exact hMidIface
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidLive⟩ :=
    receipts.egressHistory stateInv prepared hEntryReach hEntryRel hEntryLive egressRun
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by
    simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  obtain ⟨final, hFinalReach, _, hFinalRel, hBook⟩ :=
    finish_egress_poll_reaches_with_lifted_calls hTRows embedClosing hMidReach hMidLive.1 hSweep' hIface'
  have hDev' : midPt.concrete.dev = out.dev := by rw [hMidConc, devEq]
  have hEgressRun' : EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state midPt.concrete input.received changed := by
    simpa only [hMidConc] using egressRun
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← devEq]; exact hTxMid
  obtain ⟨hTooBigTcp, hUdpEq⟩ := finish_egress_poll_keeps_too_big hTRows sweep
  obtain ⟨hMidQuietTcp, hMidQuietUdp⟩ :=
    receipts.egressTooBigQuiet hEgressRun' hEntryQuiet hMidLive.2
  have hOutQuiet : out.sockets.tcp.host.too_big = none ∧ out.sockets.udp.udp.too_big = none :=
    ⟨hTooBigTcp.trans (by simpa only [hMidConc] using hMidQuietTcp),
      by rw [hUdpEq]; simpa only [hMidConc] using hMidQuietUdp⟩
  have hOutLive : live out.ifaceState out.sockets midPt.control final :=
    receipts.liveAfterClosing stateInv.startLive (public_poll_keeps_context returned)
      hMidLive.2 hMidLive.1 hFinalReach hFinalRel hBook hIface' hDev'
  have hStateOut : PollLiveStateByRows tcp udp api live initial
      out.ifaceState out.sockets midPt.control final :=
    PollLiveStateByRows.of_parts hFinalRel hFinalReach hOutIface hOutQuiet hOutLive
  have hObs : PublicPollStepObservation driver tcp udp start out timestamp answer :=
    ⟨input, mid, changed, swept, rx, tx, prepared, hRx, hFlag, egressRun, hTx, sweep, hAns, ifaceEq, devEq⟩
  exact ⟨midPt.control, final, hObs, hObs.toPollStepTrace, hStateOut, conclude hStateOut⟩

/-- Multi-poll induction over staged `PollStepReceiptsOf`, accumulating exact
per-poll `PublicPollSequenceObservations` (including every returned
`iface.PollResult`) and `PollSequenceTraces`. -/
theorem public_poll_sequence_of_staged_receipts
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {Q A : Type} {api : Api Layers Q A}
    {deviceMtu : U32} {initial joined : Layers} {start out : State} {control : Control}
    {calls : List (time.Instant × iface.PollResult)}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (embedClosing : ∀ {before after},
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) before after →
      PollReach tcp udp api before after)
    (receipts : PollStepReceiptsOf driver tcp udp api initial live)
    (conclude : ∀ {s' ss' c' j'},
      PollLiveStateByRows tcp udp api live initial s' ss' c' j' → rfc s' ss' c' j')
    (seq : PollSequence driver tcp udp start calls out)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined) :
    ∃ controlOut final,
      PublicPollSequenceObservations driver tcp udp start calls out ∧
      PollSequenceTraces driver tcp udp start calls out ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc out.ifaceState out.sockets controlOut final := by
  induction seq generalizing control joined with
  | nil s =>
    exact ⟨control, joined, .nil s, .nil s, stateInv, conclude stateInv⟩
  | cons step _ ih =>
    obtain ⟨controlMid, joinedMid, hObs, _, hMidInv, _⟩ :=
      public_poll_step_of_staged_receipts hTRows embedClosing receipts conclude stateInv step
    obtain ⟨controlOut, final, hTailObs, _, hOutInv, hRfc⟩ := ih hMidInv
    have hAllObs : PublicPollSequenceObservations driver tcp udp _ _ _ := .cons hObs hTailObs
    exact ⟨controlOut, final, hAllObs, hAllObs.toPollSequenceTraces, hOutInv, hRfc⟩

/-- Build `PollStepReceiptsOf` for `openPollAddressedConfigApi` from a staged
prefix predicate (`egressPrefixLive`) that recovers into `egressLive` on the
first native lower step via `egress_loop_history_of_recovering_lower`. -/
def PollStepReceiptsOf.of_staged_recovering_egress
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (egressLive egressPrefixLive : State → time.Instant → Input → Point → Prop)
    (prefixByRows : ∀ {start : State} {timestamp : time.Instant} {control : Control} {joined : Layers}
      {input : Input},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ controlEntry joinedEntry,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joinedEntry ∧
        RelatedByRows rowOps input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
        PollIfaceInvariants input.state.ifaceState ∧
        egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ ∧
        input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none)
    (stableEgress : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {control : Control} {joined : Layers} (udpEmpty tcpIdle : Bool),
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
        (fun point => RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets
            point.control point.joined ∧
          egressLive start timestamp input point))
    (recoverLower : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {control : Control} {joined : Layers} {point : Point},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined →
      egressPrefixLive start timestamp input point →
      LowerRecovers driver input.now tcp udp
        (fun point => RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets
            point.control point.joined ∧
          egressLive start timestamp input point) point)
    (enterPull : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {control : Control} {joined : Layers} {point : Point} {quiet : Bool} {face : iface.InterfaceOf R MB}
      {set : Sockets},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial point.joined →
      RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined →
      egressLive start timestamp input point →
      point.concrete.ifaceState.cx = start.ifaceState.cx →
      iface.InterfaceOf.pull_phase tcp udp point.concrete.ifaceState point.concrete.sockets = ok (quiet, face, set) →
      ∃ control joined,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined ∧
        RelatedByRows rowOps face set control joined ∧
        egressPrefixLive start timestamp input ⟨⟨face, point.concrete.dev, set⟩, control, joined⟩)
    (egressTooBigQuiet : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {mid : Point} {changed : Bool},
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid.concrete
        input.received changed →
      (input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none) →
      egressLive start timestamp input mid →
      mid.concrete.sockets.tcp.host.too_big = none ∧ mid.concrete.sockets.udp.udp.too_big = none)
    (liveAfterClosing : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
      {mid : Point} {swept : Bool} {control : Control} {joined final : Layers},
      live start.ifaceState start.sockets control joined →
      out.ifaceState.cx = start.ifaceState.cx →
      egressLive start timestamp input mid →
      RelatedByRows rowOps mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final →
      RelatedByRows rowOps out.ifaceState out.sockets mid.control final →
      ClosingSweepBookkeeping tcp mid.concrete.sockets swept out.sockets →
      mid.concrete.ifaceState = out.ifaceState →
      mid.concrete.dev = out.dev →
      live out.ifaceState out.sockets mid.control final) :
    PollStepReceiptsOf driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial live where
  egressLive := egressLive
  egressPrefixLive := egressPrefixLive
  prefixByRows := prefixByRows
  egressHistory := by
    intro start out timestamp input control controlEntry joined joinedEntry changed
      state prepared reached related prefixReady run
    exact egress_loop_history_of_recovering_lower
      (base := pollUdpCallsApi udp (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu))
      (start := ⟨input.state, controlEntry, joinedEntry⟩)
      (fun ran => with_addressed_config_api ran allowTcp)
      (fun _ _ => stableEgress _ _ state prepared)
      (recoverLower state prepared related prefixReady)
      (fun live same reached pulled => by
        obtain ⟨control, joined, reached, related, enters⟩ := enterPull state prepared reached live.1 live.2
          (same.trans (poll_before_egress_settles prepared).1) pulled
        exact ⟨⟨_, control, joined⟩, rfl, reached, recoverLower state prepared related enters⟩)
      reached run
  egressTooBigQuiet := egressTooBigQuiet
  liveAfterClosing := liveAfterClosing

end PublicObservations

/-! ## Section 2: Open parameterized public assembly interface -/

/-- Parameterized configured public poll assembly for a constructed interface
and socket set at fixed `deviceMtu = s.cx.device_ip_mtu` (`allowTcp = false`).

Accepts an arbitrary pre-advance `bundleInitial` together with its constructor
`OuterChainInv` seed at `joinedView s ss initControl`, staged egress receipts
(`PollStepReceiptsOf`), and a local `live → LayerStatesLive` extractor. Kept
explicitly open pending integration of the concrete admitted prefix, exact
device-grant contracts, and evolved layer witnesses. -/
structure ConfiguredPublicPollAssembly
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (bundleInitial : Joined R MB TM UM B G C O U P Rows Addr)
    (bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial) : Type 1 where
  live : iface.InterfaceOf R MB → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr →
    Control → Joined R MB TM UM B G C O U P Rows Addr → Prop
  seedOuter : OuterChainInv bundle (joinedView s ss initControl)
  initLive : PrefixUdp.socketReady udp ss → live s ss initControl (joinedView s ss initControl)
  receipts : PollStepReceiptsOf driver tcp udp
    (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (joinedView s ss initControl) live
  liveToLayers : ∀ {s' ss' c' j'}, live s' ss' c' j' → LayerStatesLive bundle j'

/-- Build a `ConfiguredPublicPollAssembly` from a global reach extractor
(`PollReach → LayerStatesLive`) and compatible `PollStepReceiptsOf`. -/
def ConfiguredPublicPollAssembly.of_extract
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {baseLive : iface.InterfaceOf R MB → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr →
      Control → Joined R MB TM UM B G C O U P Rows Addr → Prop}
    (seedOuter : OuterChainInv bundle (joinedView s ss initControl))
    (initBase : PrefixUdp.socketReady udp ss → baseLive s ss initControl (joinedView s ss initControl))
    (receipts : PollStepReceiptsOf driver tcp udp
      (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
      (joinedView s ss initControl) baseLive)
    (extract : ∀ {final},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final →
      LayerStatesLive bundle final) :
    ConfiguredPublicPollAssembly driver tcp udp s ss bundleInitial bundle where
  live := fun s' ss' c' j' => baseLive s' ss' c' j' ∧ LayerStatesLive bundle j'
  seedOuter := seedOuter
  initLive := fun hReady => ⟨initBase hReady, layerStatesLive_of_outerChainInv seedOuter⟩
  receipts :=
    { egressLive := receipts.egressLive
      egressPrefixLive := receipts.egressPrefixLive
      prefixByRows := fun state run => receipts.prefixByRows (state.map_live fun h => h.1) run
      egressHistory := fun state prepared reached related ready run =>
        receipts.egressHistory (state.map_live fun h => h.1) prepared reached related ready run
      egressTooBigQuiet := receipts.egressTooBigQuiet
      liveAfterClosing := fun startLive cx midLive midRel finalReach finalRel book ifaceEq devEq =>
        ⟨receipts.liveAfterClosing startLive.1 cx midLive midRel finalReach finalRel book ifaceEq devEq,
          extract finalReach⟩ }
  liveToLayers := fun h => h.2

#print axioms PublicPollStepObservation.toPollStepTrace
#print axioms PublicPollSequenceObservations.toPollSequenceTraces
#print axioms public_poll_step_of_staged_receipts
#print axioms public_poll_sequence_of_staged_receipts
#print axioms PollStepReceiptsOf.of_staged_recovering_egress
#print axioms ConfiguredPublicPollAssembly.of_extract

end StackGlue.Poll
