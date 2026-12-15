import StackProofs.Top.Glue.PollEntryAdmittedClockHeadline
import StackProofs.Top.Glue.PollUdpSourceCacheEgress

/-! Native readiness and admitted history at public poll boundaries. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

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

/-- Native fields preserved through the closing sweep. -/
structure AdmittedNativePollReady
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss : Sockets) : Prop where
  socketsReady : PrefixUdp.socketReady udp ss
  lowerReady : LowerStackReady s.stack
  lastNowLeMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS
  udpSources : StackUdpSourcesValid s.stack

/-- The public poll carries native readiness and the exact joined history at
the constructor's fixed device MTU. -/
def AdmittedNativePollLive (bundle : Bundle) (deviceMtu : U32)
    (s : iface.InterfaceOf R MB) (ss : Sockets) (_ : Control) (j : Layers) : Prop :=
  AdmittedNativePollReady udp s ss ∧ s.cx.device_ip_mtu = deviceMtu ∧
    AdmittedOuterChainInv bundle j

/-- The successful interface constructor establishes the native readiness fields
once the matching socket constructor has supplied socket readiness. -/
theorem admittedNativePollReady_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB} {ss : Sockets}
    (created : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (socketsReady : PrefixUdp.socketReady udp ss) :
    AdmittedNativePollReady udp s ss :=
  ⟨socketsReady, iface_new_lowerStackReady driver address linkSources ports created,
    (iface_new_initial_facts driver address linkSources ports dev dev' now s created).ifaceInvariants.lastNowLeMax,
    iface_new_udpSourcesValid created⟩

/-- Closing updates TCP rows and their histories while preserving all native
readiness fields. -/
theorem AdmittedNativePollReady.of_closing
    {s s' : iface.InterfaceOf R MB} {before after : Sockets} {swept : Bool}
    (ready : AdmittedNativePollReady udp s before) (sameIface : s = s')
    (sweep : ClosingSweepBookkeeping tcp before swept after) :
    AdmittedNativePollReady udp s' after := by
  subst s'
  refine ⟨?_, ready.lowerReady, ready.lastNowLeMax, ready.udpSources⟩
  have readyUdp := ready.socketsReady
  unfold PrefixUdp.socketReady at readyUdp ⊢
  rw [sweep.udpKept]
  exact readyUdp

/-- Lower egress changes the stack and device while preserving the native
readiness needed by the next egress step. -/
theorem AdmittedNativePollReady.of_lower_step
    {s : iface.InterfaceOf R MB} {ss : Sockets} {stack : Stack R MB}
    {now : time.Instant} {dev dev' : D} {answer : iface.Went}
    (ready : AdmittedNativePollReady udp s ss)
    (step : iface.egress.InterfaceOf.lower_step driver s.stack now dev = ok (answer, stack, dev')) :
    AdmittedNativePollReady udp { s with stack } ss := by
  obtain ⟨lower, clock⟩ := lower_step_keeps_ready step ready.lowerReady
  obtain ⟨sources, addresses⟩ := lower_step_keeps_udp_source_fields step
  exact ⟨ready.socketsReady, lower, clock ▸ ready.lastNowLeMax,
    ready.udpSources.of_cache_eq sources addresses⟩

/-- The admitted outer chain replay preserves history through native lower idle,
a denied reservation, and an emitted frame. -/
theorem LowerCall.keeps_admitted_outer_at
    {bundle : Bundle} {before after : Point} {now : time.Instant} {answer : iface.Went}
    {frame : Option (Slice U8)}
    (cap : before.concrete.ifaceState.stack.last_now.val < U64.max)
    (outer : OuterChainInvAtIpCeiling bundle before.concrete.ifaceState.stack.last_now before.joined)
    (call : LowerCall driver now Tcp Udp before answer frame after) :
    OuterChainInvAtIpCeiling bundle before.concrete.ifaceState.stack.last_now after.joined := by
  let tick := before.concrete.ifaceState.stack.last_now
  have preserveIdle {lower} (idle : chainPrepare R MB before.joined.lower tick = ok (none, lower)) :
      OuterChainInvAtIpCeiling bundle tick { before.joined with lower } :=
    outerChainInvAtIpCeiling_of_lower_prepare_none cap outer idle
  obtain ⟨_, initial⟩ := outer
  have laws := bundle.outerLawfulAt tick cap
  obtain ⟨offer, staged, _, prepare, _, stageInv, emit⟩ := laws.prepare tick rfl initial
  change ifacePrepare Tcp Udp R MB before.joined tick = ok (offer, staged) at prepare
  cases call with
  | idle _ idle upper pending _ =>
    have same : after.joined = { before.joined with lower := after.joined.lower } := by
      cases hBefore : before.joined
      cases hAfter : after.joined
      rw [hAfter, hBefore] at upper pending
      simpa using And.intro upper pending
    rw [same]
    exact preserveIdle idle
  | denied _ _ prepared _ _ _ _ =>
    exact ⟨_, (Library.ok_pair_inj (prepare.symm.trans prepared)).2 ▸ stageInv⟩
  | @sent _ _ header len buf _ _ _ _ prepared length _ grant emitted _ =>
    obtain ⟨sameOffer, sameStage⟩ := Library.ok_pair_inj (prepare.symm.trans prepared)
    have bytesFit : buf.length = header.len.val := congrArg UScalar.val (grant.trans length.symm)
    obtain ⟨written, bytes, write, _, kept⟩ := (emit header sameOffer).2.2.1 buf bytesFit
    rw [sameStage] at write
    change ifaceEmit Tcp Udp R MB _ tick buf = ok (written, bytes) at write
    exact ⟨_, (Library.ok_pair_inj (write.symm.trans emitted)).1 ▸ kept⟩

/-- Replay one stable native lower step and return its exact writeback with the
native readiness and the original poll tick's admitted history. -/
theorem lower_step_replay_of_admitted_native_live
    {bundle : Bundle} {before : Point} {now : time.Instant} {answer : iface.Went}
    {stack : Stack R MB} {dev : D}
    (ready : AdmittedNativePollReady udp before.concrete.ifaceState before.concrete.sockets)
    (outer : OuterChainInvAtIpCeiling bundle before.concrete.ifaceState.stack.last_now before.joined)
    (rows : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver before.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let after : Point :=
        ⟨{ before.concrete with ifaceState := { before.concrete.ifaceState with stack }, dev },
          control, joined⟩
      LowerCall driver now Tcp Udp before answer output after ∧
      RelatedByRows rowOps after.concrete.ifaceState after.concrete.sockets after.control after.joined ∧
      AdmittedNativePollReady udp after.concrete.ifaceState after.concrete.sockets ∧
      OuterChainInvAtIpCeiling bundle before.concrete.ifaceState.stack.last_now after.joined := by
  have cap := Nat.lt_of_le_of_lt ready.lastNowLeMax max_instant_lt_u64_max
  have beforeHistory := outer
  obtain ⟨_, _, _, ⟨_, network, _⟩, _, _⟩ := beforeHistory
  obtain ⟨control, joined, output, call, related, _⟩ :=
    lower_step_replay_of_network_history_at (bundle := bundle) cap network rows
      ready.lowerReady sizeBound deviceExact step
  exact ⟨control, joined, output, call, related, ready.of_lower_step step,
    LowerCall.keeps_admitted_outer_at cap outer call⟩

/-- Build the native admitted receipts from the prefix and egress proofs.
The closing branch derives final readiness and history from the native sweep. -/
def AdmittedPollStepReceipts.of_native_staged_egress
    {deviceMtu : U32} {initial : Layers}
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
    (egressPrefixLive : State → time.Instant → Input → Point → Prop)
    (prefixByRows : ∀ {start : State} {timestamp : time.Instant} {control : Control} {joined : Layers}
      {input : Input},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedNativePollLive bundle deviceMtu) initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ controlEntry joinedEntry,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joinedEntry ∧
        RelatedByRows rowOps input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
        PollIfaceInvariants input.state.ifaceState ∧
        egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ ∧
        input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none)
    (stableEgress : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {control : Control} {joined : Layers} {tcpIdle : Bool},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedNativePollLive bundle deviceMtu) initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressQueueChoice tcp input.state input.udpEmpty tcpIdle →
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (fun point => RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets
            point.control point.joined ∧
          (AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
            OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now point.joined)))
    (recoverFirstLower : ∀ {start : State} {timestamp : time.Instant} {input : Input}
      {control controlEntry : Control} {joined joinedEntry : Layers}
      (answer) (stack : Stack R MB) (dev : D),
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedNativePollLive bundle deviceMtu) initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joinedEntry →
      RelatedByRows rowOps input.state.ifaceState input.state.sockets controlEntry joinedEntry →
      egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ →
      iface.egress.InterfaceOf.lower_step driver input.state.ifaceState.stack input.now
        input.state.dev = ok (answer, stack, dev) →
      ∃ controlPost joinedPost output,
        let post : Point := ⟨{ input.state with
          ifaceState := { input.state.ifaceState with stack }, dev }, controlPost, joinedPost⟩
        LowerCall driver input.now Tcp Udp ⟨input.state, controlEntry, joinedEntry⟩ answer output post ∧
        RelatedByRows rowOps post.concrete.ifaceState post.concrete.sockets post.control post.joined ∧
        (AdmittedNativePollReady udp post.concrete.ifaceState post.concrete.sockets ∧
          OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now post.joined))
    : AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      bundle (AdmittedNativePollLive bundle deviceMtu) :=
  AdmittedPollStepReceipts.of_staged_recovering_egress
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now point.joined)
    egressPrefixLive (fun live => live.2) prefixByRows stableEgress recoverFirstLower
    (fun startLive context midLive _ _ _ sweep sameIface _ _ finalLive =>
      ⟨midLive.1.of_closing sameIface sweep, by rw [context]; exact startLive.2.1, finalLive.outerInv⟩)

/-- Assemble the native public poll headline from the successful constructor
and native per-step receipts. Socket readiness is supplied by the public
headline's socket constructor proof. -/
def AdmittedClockPublicPollAssembly.of_native_live
    {s : iface.InterfaceOf R MB} {ss : Sockets}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant}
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
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (receipts : AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
      (joinedView s ss initControl) bundle (AdmittedNativePollLive bundle s.cx.device_ip_mtu)) :
    AdmittedClockPublicPollAssembly driver tcp udp s ss bundleInitial bundle where
  live := AdmittedNativePollLive bundle s.cx.device_ip_mtu
  seedOuter := seed.outerInv
  initLive := fun ready => ⟨admittedNativePollReady_of_new ifaceNew ready, rfl, seed.outerInv⟩
  receipts := receipts
  liveToLayers := fun live => admittedLayerStatesLive_of_outerChainInv live.2.2

#print axioms admittedNativePollReady_of_new
#print axioms AdmittedNativePollReady.of_closing
#print axioms AdmittedNativePollReady.of_lower_step
#print axioms LowerCall.keeps_admitted_outer_at
#print axioms lower_step_replay_of_admitted_native_live
#print axioms AdmittedPollStepReceipts.of_native_staged_egress
#print axioms AdmittedClockPublicPollAssembly.of_native_live

end StackGlue.Poll
