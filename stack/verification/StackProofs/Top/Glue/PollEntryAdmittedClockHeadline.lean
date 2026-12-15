import StackProofs.Top.Glue.PollEntryAdmittedClockEgress
import StackProofs.Top.Glue.PollConfiguredPublicHeadlineCore
import StackProofs.Top.Glue.PollEgressLowerReadiness

/-! # Admitted-clock public poll assembly and headlines (zero caller clock assumption)

Closes the admitted-time public poll headline assembly over
`AdmittedClockJoinedBundle` (`IpAdmittedClockSpec`) and the unmodified native
four-layer machine:
1. Automatic tick-ceiling derivation (`admitted_tick_cap_of_iface_invariants`,
   `admitted_outerChainInvAtIpCeiling_of_ready`,
   `admitted_outerChainInvAtIpCeiling_of_prefix_advance`) directly from
   `PollIfaceInvariants.lastNowLeMax` and `LowerStackReady.ipClock` via
   `poll_before_egress_keeps_ready` — zero caller clock assumption.
2. `AdmittedPollStepReceipts` and `.of_staged_recovering_egress`: staged per-poll
   receipts propagating `OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now`
   across prefix, egress, and closing sweep (via
   `finish_egress_poll_preserves_outerChainInvAtIpCeiling`), forgetting the
   temporary tick ceiling at the end of each poll so arbitrary multi-poll
   sequences advance monotonically across polls.
3. `AdmittedClockPublicPollAssembly` (plus `.of_configured` upgrading any
   `ConfiguredPublicPollAssembly` losslessly via `AdmittedClockJoinedBundle.of_parametric`),
   `admitted_public_poll_step_headline`, `admitted_public_poll_sequence_headline`,
   and `admitted_public_poll_first_headline` preserving exact
   `PublicPollStepObservation` / `PublicPollSequenceObservations`,
   `PollStepTrace` / `PollSequenceTraces`, `RelatedByRows`, native `PollReach`,
   `AdmittedLayerStatesLive`, `Machines.Calls.Joined`, and `JoinedPairRecorded`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Automatic tick-ceiling derivation and staged `AdmittedPollStepReceipts` -/

section AdmittedTickAndReceipts

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Bundle" =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial

/-- Derive the native strict clock cap `last_now.val < U64.max` and
`callTime last_now = last_now.val` unconditionally from `PollIfaceInvariants`. -/
theorem admitted_tick_cap_of_iface_invariants {s : iface.InterfaceOf R MB}
    (inv : PollIfaceInvariants s) :
    s.stack.last_now.val < U64.max ∧ callTime s.stack.last_now = s.stack.last_now.val := by
  have hLe : s.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := inv.lastNowLeMax
  have hCap : s.stack.last_now.val < U64.max := Nat.lt_of_le_of_lt hLe max_instant_lt_u64_max
  exact ⟨hCap, callTime_eq_val_of_lt_max hCap⟩

/-- Lift `AdmittedOuterChainInv` at any ready interface state directly into
`OuterChainInvAtIpCeiling bundle s.stack.last_now` with zero caller clock assumption. -/
theorem admitted_outerChainInvAtIpCeiling_of_ready
    {bundle : Bundle} {s : iface.InterfaceOf R MB} {j : Layers}
    (outer : AdmittedOuterChainInv bundle j)
    (ready : LowerStackReady s.stack)
    (ifaceInv : PollIfaceInvariants s)
    (ipEq : j.lower.upper = s.stack.ip) :
    s.stack.last_now.val < U64.max ∧
    OuterChainInvAtIpCeiling bundle s.stack.last_now j := by
  obtain ⟨hCap, _⟩ := admitted_tick_cap_of_iface_invariants ifaceInv
  exact ⟨hCap, OuterChainInvAtIpCeiling.of_outer_of_cap outer (by rw [ipEq]; exact ready.ipClock) hCap⟩

/-- Across any returned `pollBeforeEgress` at an arbitrary `timestamp : time.Instant`,
automatically derive `T.val < U64.max`, `LowerStackReady input.state.ifaceState.stack`,
and `OuterChainInvAtIpCeiling bundle T j` at `T = input.state.ifaceState.stack.last_now`
with zero caller clock assumption. -/
theorem admitted_outerChainInvAtIpCeiling_of_prefix_advance
    {bundle : Bundle} {start : State} {timestamp : time.Instant} {input : Input} {j : Layers}
    (outer : AdmittedOuterChainInv bundle j)
    (ready : LowerStackReady start.ifaceState.stack)
    (ipEq : j.lower.upper = start.ifaceState.stack.ip)
    (prepared : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (entryInv : PollIfaceInvariants input.state.ifaceState) :
    input.state.ifaceState.stack.last_now.val < U64.max ∧
    LowerStackReady input.state.ifaceState.stack ∧
    OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now j := by
  obtain ⟨hCap, _⟩ := admitted_tick_cap_of_iface_invariants entryInv
  obtain ⟨hReady', hMono⟩ := poll_before_egress_keeps_ready driver tcp udp prepared ready
  have hClk : j.lower.upper.host.now.val ≤ input.state.ifaceState.stack.last_now.val := by
    rw [ipEq]
    exact ready.ipClock.trans hMono
  exact ⟨hCap, hReady', OuterChainInvAtIpCeiling.of_outer_of_cap outer hClk hCap⟩

/-- Staged per-poll step receipts for `AdmittedClockJoinedBundle`: carries
`OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now` across
prefix, egress, and closing sweep (via `finish_egress_poll_preserves_outerChainInvAtIpCeiling`)
without requiring an unguarded global `PollReach → LayerStatesLive` extractor. -/
structure AdmittedPollStepReceipts
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    {deviceMtu : U32}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    (bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop) : Type 1 where
  egressLive : State → time.Instant → Input → Point → Prop
  egressPrefixLive : State → time.Instant → Input → Point → Prop
  prefixByRows : ∀ {start : State} {timestamp : time.Instant} {control : Control} {joined : Layers}
    {input : Input},
    PollLiveStateByRows tcp udp api live initial start.ifaceState start.sockets control joined →
    pollBeforeEgress driver tcp udp start timestamp = ok input →
    ∃ controlEntry joinedEntry,
      PollReach tcp udp api initial joinedEntry ∧
      RelatedByRows rowOps input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
      PollIfaceInvariants input.state.ifaceState ∧
      egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ ∧
      input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none
  egressHistory : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
    {control controlEntry : Control} {joined joinedEntry : Layers} {changed : Bool},
    PollLiveStateByRows tcp udp api live initial start.ifaceState start.sockets control joined →
    pollBeforeEgress driver tcp udp start timestamp = ok input →
    PollReach tcp udp api initial joinedEntry →
    RelatedByRows rowOps input.state.ifaceState input.state.sockets controlEntry joinedEntry →
    egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ →
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state out
      input.received changed →
    ∃ (mid : Point) (tx : List (FrameOp D)),
      mid.concrete = out ∧
      PollReach tcp udp api initial mid.joined ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      RelatedByRows rowOps mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined ∧
      egressLive start timestamp input mid ∧
      OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now mid.joined
  egressTooBigQuiet : ∀ {start : State} {timestamp : time.Instant} {input : Input}
    {mid : Point} {changed : Bool},
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid.concrete
      input.received changed →
    (input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none) →
    egressLive start timestamp input mid →
    mid.concrete.sockets.tcp.host.too_big = none ∧ mid.concrete.sockets.udp.udp.too_big = none
  liveAfterClosing : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
    {mid : Point} {swept : Bool} {control : Control} {joined final : Layers},
    live start.ifaceState start.sockets control joined →
    out.ifaceState.cx = start.ifaceState.cx →
    egressLive start timestamp input mid →
    RelatedByRows rowOps mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined →
    PollReach tcp udp api initial final →
    RelatedByRows rowOps out.ifaceState out.sockets mid.control final →
    ClosingSweepBookkeeping tcp mid.concrete.sockets swept out.sockets →
    mid.concrete.ifaceState = out.ifaceState →
    mid.concrete.dev = out.dev →
    OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now final →
    AdmittedLayerStatesLive bundle final →
    live out.ifaceState out.sockets mid.control final

/-- Single-poll step preservation over `AdmittedPollStepReceipts`: preserves
exact `PublicPollStepObservation`, `PollStepTrace`, `PollLiveStateByRows`,
native `PollReach`, `AdmittedOuterChainInv`, and `AdmittedLayerStatesLive` with
zero caller clock assumption. -/
theorem admitted_public_poll_step_of_receipts
    {Q A : Type} {api : Api Layers Q A} {deviceMtu : U32}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (embedClosing : ∀ {before after},
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu a₄) before after →
      PollReach tcp udp api before after)
    (receipts : AdmittedPollStepReceipts driver tcp udp api initial bundle live)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      OuterChainInvAtIpCeiling bundle out.ifaceState.stack.last_now final ∧
      AdmittedOuterChainInv bundle final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, hAns, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, hRx, hFlag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨controlEntry, joinedEntry, hEntryReach, hEntryRel, hEntryIface, hEntryLive, hEntryQuiet⟩ :=
    receipts.prefixByRows stateInv prepared
  obtain ⟨hMidIface, _, hMidClock⟩ := egress_loop_keeps_iface_invariants egressRun hEntryIface
  have hOutIface : PollIfaceInvariants out.ifaceState := by rw [← ifaceEq]; exact hMidIface
  have hOutClock : out.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now := by
    rw [← ifaceEq]; exact hMidClock
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidRel, hMidLive, hMidCeil⟩ :=
    receipts.egressHistory stateInv prepared hEntryReach hEntryRel hEntryLive egressRun
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by
    simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  obtain ⟨final, hFinalReach, hFinalRel, hBook, hFinalCeil, hFinalLayers⟩ :=
    bundle.finish_egress_poll_preserves_outerChainInvAtIpCeiling hTRows embedClosing
      hMidReach hMidRel hMidCeil hSweep' hIface'
  have hDev' : midPt.concrete.dev = out.dev := by rw [hMidConc, devEq]
  have hEgressRun' : EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state midPt.concrete input.received changed := by
    simpa only [hMidConc] using egressRun
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← devEq]; exact hTxMid
  obtain ⟨hTooBigTcp, hUdpEq⟩ := finish_egress_poll_keeps_too_big hTRows sweep
  obtain ⟨hMidQuietTcp, hMidQuietUdp⟩ :=
    receipts.egressTooBigQuiet hEgressRun' hEntryQuiet hMidLive
  have hOutQuiet : out.sockets.tcp.host.too_big = none ∧ out.sockets.udp.udp.too_big = none :=
    ⟨hTooBigTcp.trans (by simpa only [hMidConc] using hMidQuietTcp),
      by rw [hUdpEq]; simpa only [hMidConc] using hMidQuietUdp⟩
  have hOutLive : live out.ifaceState out.sockets midPt.control final :=
    receipts.liveAfterClosing stateInv.startLive (public_poll_keeps_context returned)
      hMidLive hMidRel hFinalReach hFinalRel hBook hIface' hDev' hFinalCeil hFinalLayers
  have hStateOut : PollLiveStateByRows tcp udp api live initial
      out.ifaceState out.sockets midPt.control final :=
    PollLiveStateByRows.of_parts hFinalRel hFinalReach hOutIface hOutQuiet hOutLive
  have hObs : PublicPollStepObservation driver tcp udp start out timestamp answer :=
    ⟨input, mid, changed, swept, rx, tx, prepared, hRx, hFlag, egressRun, hTx, sweep, hAns, ifaceEq, devEq⟩
  exact ⟨midPt.control, final, hObs, hObs.toPollStepTrace, hStateOut,
    hOutClock.symm ▸ hFinalCeil, hFinalCeil.to_outer, hFinalLayers⟩

/-- Multi-poll induction over `AdmittedPollStepReceipts`: accumulates exact
per-poll `PublicPollSequenceObservations` and `PollSequenceTraces` across
arbitrary monotonically-clamped timestamps with zero caller clock assumption. -/
theorem admitted_public_poll_sequence_of_receipts
    {Q A : Type} {api : Api Layers Q A} {deviceMtu : U32}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {initial joined : Layers} {start out : State} {control : Control}
    {calls : List (time.Instant × iface.PollResult)}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (hTRows : RowsLawful rowOps)
    (embedClosing : ∀ {before after},
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu a₄) before after →
      PollReach tcp udp api before after)
    (receipts : AdmittedPollStepReceipts driver tcp udp api initial bundle live)
    (liveToLayers : ∀ {s' ss' c' j'}, live s' ss' c' j' → AdmittedLayerStatesLive bundle j')
    (seq : PollSequence driver tcp udp start calls out)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined) :
    ∃ controlOut final,
      PublicPollSequenceObservations driver tcp udp start calls out ∧
      PollSequenceTraces driver tcp udp start calls out ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  induction seq generalizing control joined with
  | nil s =>
    exact ⟨control, joined, .nil s, .nil s, stateInv, liveToLayers stateInv.startLive⟩
  | cons step _ ih =>
    obtain ⟨controlMid, joinedMid, hObs, _, hMidInv, _, _, _⟩ :=
      admitted_public_poll_step_of_receipts hTRows embedClosing receipts stateInv step
    obtain ⟨controlOut, final, hTailObs, _, hOutInv, hLayers⟩ := ih hMidInv
    have hAllObs : PublicPollSequenceObservations driver tcp udp _ _ _ := .cons hObs hTailObs
    exact ⟨controlOut, final, hAllObs, hAllObs.toPollSequenceTraces, hOutInv, hLayers⟩

/-- Build `AdmittedPollStepReceipts` for `openPollAddressedConfigApi` from a
staged prefix predicate (`egressPrefixLive`) that recovers into `egressLive` on
the first native lower step via `egress_loop_history_of_recovering_lower`. -/
def AdmittedPollStepReceipts.of_staged_recovering_egress
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (egressLive egressPrefixLive : State → time.Instant → Input → Point → Prop)
    (egressLiveToCeiling : ∀ {start timestamp input mid},
      egressLive start timestamp input mid →
      OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now mid.joined)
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
      {control : Control} {joined : Layers} {tcpIdle : Bool},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressQueueChoice tcp input.state input.udpEmpty tcpIdle →
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
        (fun point => RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets
            point.control point.joined ∧
          egressLive start timestamp input point))
    (recoverFirstLower : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {control controlEntry : Control} {joined joinedEntry : Layers}
      (answer) (stack : Stack R MB) (dev : D),
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) live initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joinedEntry →
      RelatedByRows rowOps input.state.ifaceState input.state.sockets controlEntry joinedEntry →
      egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ →
      iface.egress.InterfaceOf.lower_step driver input.state.ifaceState.stack input.now
        input.state.dev = ok (answer, stack, dev) →
      ∃ controlPost joinedPost output,
        let post : Point := ⟨{ input.state with
          ifaceState := { input.state.ifaceState with stack }, dev }, controlPost, joinedPost⟩
        LowerCall driver input.now Tcp Udp ⟨input.state, controlEntry, joinedEntry⟩ answer output post ∧
        RelatedByRows rowOps post.concrete.ifaceState post.concrete.sockets post.control post.joined ∧
        egressLive start timestamp input post)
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
      OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now final →
      AdmittedLayerStatesLive bundle final →
      live out.ifaceState out.sockets mid.control final) :
    AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial bundle live where
  egressLive := egressLive
  egressPrefixLive := egressPrefixLive
  prefixByRows := prefixByRows
  egressHistory := by
    intro start out timestamp input control controlEntry joined joinedEntry changed
      state prepared reached related prefixReady run
    obtain ⟨mid, tx, hConc, hReach, hTx, hRel, hLive⟩ :=
      egress_loop_history_of_recovering_lower
        (base := pollUdpCallsApi udp (tcpHostApiWithSettleOn Tcp deviceMtu))
        (start := ⟨input.state, controlEntry, joinedEntry⟩)
        (fun ran => with_addressed_config_api ran allowTcp)
        (fun _ choice => stableEgress state prepared choice)
        (fun answer stack dev step =>
          recoverFirstLower answer stack dev state prepared reached related prefixReady step)
        reached run
    exact ⟨mid, tx, hConc, hReach, hTx, hRel, hLive, egressLiveToCeiling hLive⟩
  egressTooBigQuiet := egressTooBigQuiet
  liveAfterClosing := liveAfterClosing

end AdmittedTickAndReceipts

/-! ## Section 2: `AdmittedClockPublicPollAssembly` and public poll headlines -/

section AdmittedPublicHeadlines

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
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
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

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Admitted-clock public poll assembly for a constructed interface and socket
set at fixed `deviceMtu = s.cx.device_ip_mtu` (`allowTcp = false`), generalizing
`ConfiguredPublicPollAssembly` from unguarded `ParametricJoinedBundle` to
`AdmittedClockJoinedBundle` (`IpAdmittedClockSpec`). -/
structure AdmittedClockPublicPollAssembly
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss : Sockets)
    (bundleInitial : Layers)
    (bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial) : Type 1 where
  live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop
  seedOuter : AdmittedOuterChainInv bundle (joinedView s ss initControl)
  initLive : PrefixUdp.socketReady udp ss → live s ss initControl (joinedView s ss initControl)
  receipts : AdmittedPollStepReceipts driver tcp udp
    (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (joinedView s ss initControl) bundle live
  liveToLayers : ∀ {s' ss' c' j'}, live s' ss' c' j' → AdmittedLayerStatesLive bundle j'

/-- Compatibility coercion: any `ConfiguredPublicPollAssembly` upgrades
losslessly to `AdmittedClockPublicPollAssembly` when egress states carry
`LowerStackReady` and `PollIfaceInvariants`. -/
def AdmittedClockPublicPollAssembly.of_configured
    {s : iface.InterfaceOf R MB} {ss : Sockets} {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (cfg : ConfiguredPublicPollAssembly driver tcp udp s ss bundleInitial bundle)
    (egressToOuter : ∀ {start timestamp input mid},
      cfg.receipts.egressLive start timestamp input mid →
      OuterChainInvAtIpCeiling (AdmittedClockJoinedBundle.of_parametric bundle)
        input.state.ifaceState.stack.last_now mid.joined) :
    AdmittedClockPublicPollAssembly driver tcp udp s ss bundleInitial
      (AdmittedClockJoinedBundle.of_parametric bundle) where
  live := cfg.live
  seedOuter := cfg.seedOuter
  initLive := cfg.initLive
  receipts :=
    { egressLive := cfg.receipts.egressLive
      egressPrefixLive := cfg.receipts.egressPrefixLive
      prefixByRows := cfg.receipts.prefixByRows
      egressHistory := fun state prepared reached related ready run => by
        obtain ⟨mid, tx, hConc, hReach, hTx, hRel, hLive⟩ :=
          cfg.receipts.egressHistory state prepared reached related ready run
        exact ⟨mid, tx, hConc, hReach, hTx, hRel, hLive, egressToOuter hLive⟩
      egressTooBigQuiet := cfg.receipts.egressTooBigQuiet
      liveAfterClosing := fun startLive cx midLive midRel finalReach finalRel book ifaceEq devEq _ _ =>
        cfg.receipts.liveAfterClosing startLive cx midLive midRel finalReach finalRel book ifaceEq devEq }
  liveToLayers := fun h => admittedLayerStatesLive_of_outerChainInv (cfg.liveToLayers h).outerInv

/-- Single-call admitted-clock public poll headline from any reachable
`PollLiveStateByRows`: preserves exact `PublicPollStepObservation`,
`PollStepTrace`, `RelatedByRows`, native `PollReach`, `AdmittedLayerStatesLive`,
and the four-layer `Joined` + `JoinedPairRecorded` histories with zero caller
clock assumption. -/
theorem admitted_public_poll_step_headline
    {s : iface.InterfaceOf R MB} {ss : Sockets} {bundleInitial joined : Layers}
    {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful rowOps)
    (assembly : AdmittedClockPublicPollAssembly driver tcp udp s ss bundleInitial bundle)
    (stateInv : PollLiveStateByRows tcp udp
      (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
      assembly.live (joinedView s ss initControl)
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp
        (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl)
        out.ifaceState out.sockets controlOut final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨controlOut, final, hObs, hTrace, hStateOut, _, _, hLive⟩ :=
    admitted_public_poll_step_of_receipts
      (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun ran => with_addressed_config_api ran false) assembly.receipts stateInv returned
  exact ⟨controlOut, final, hObs, hTrace, hStateOut, hStateOut.related, hStateOut.prior, hLive,
    hLive.unpacked⟩

/-- Fixed-MTU admitted-clock multi-poll sequence public headline from actual
constructors (`InterfaceOf::new`, `Tcp::new` + `InstallsCookieKey` +
`Tcp::set_device_mtu`, `Udp::new`, `SocketSet::new`): zero caller clock
assumption, preserving every returned `iface.PollResult`, chronological RX/TX
traces, `RelatedByRows`, native `PollReach`, `AdmittedLayerStatesLive`, and the
four-layer `Joined` + `JoinedPairRecorded` histories. -/
theorem admitted_public_poll_sequence_headline
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets} {out : State}
    {calls : List (time.Instant × iface.PollResult)} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful udpRowOps)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (assembly : AdmittedClockPublicPollAssembly driver tcp udp s ss bundleInitial bundle)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDev, _, hInitState, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false) (live := assembly.live)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew (assembly.initLive hReady)
  obtain ⟨controlOut, final, hObs, hTraces, hStateOut, hLive⟩ :=
    admitted_public_poll_sequence_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun ran => with_addressed_config_api ran false) assembly.receipts assembly.liveToLayers seq hInitState
  exact ⟨controlOut, final, hDev, hObs, hTraces, hStateOut, hStateOut.related, hStateOut.prior,
    hLive, hLive.unpacked⟩

/-- Direct single-call admitted-clock public poll headline from actual
constructors and a single returned `InterfaceOf::poll` call with zero caller
clock assumption. -/
theorem admitted_public_poll_first_headline
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets} {out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful udpRowOps)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (assembly : AdmittedClockPublicPollAssembly driver tcp udp s ss bundleInitial bundle)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
      PollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        assembly.live (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDev, _, hInitState, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false) (live := assembly.live)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew (assembly.initLive hReady)
  obtain ⟨controlOut, final, hObs, hTrace, hStateOut, hRel, hReach, hLive, hRfc⟩ :=
    admitted_public_poll_step_headline (start := ⟨s, dev', ss⟩) tcpRows assembly hInitState returned
  exact ⟨controlOut, final, hDev, hObs, hTrace, hStateOut, hRel, hReach, hLive, hRfc⟩

end AdmittedPublicHeadlines

#print axioms admitted_tick_cap_of_iface_invariants
#print axioms admitted_outerChainInvAtIpCeiling_of_ready
#print axioms admitted_outerChainInvAtIpCeiling_of_prefix_advance
#print axioms admitted_public_poll_step_of_receipts
#print axioms admitted_public_poll_sequence_of_receipts
#print axioms AdmittedPollStepReceipts.of_staged_recovering_egress
#print axioms AdmittedClockPublicPollAssembly.of_configured
#print axioms admitted_public_poll_step_headline
#print axioms admitted_public_poll_sequence_headline
#print axioms admitted_public_poll_first_headline

end StackGlue.Poll
