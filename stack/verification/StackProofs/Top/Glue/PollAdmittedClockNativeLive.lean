import StackProofs.Top.Glue.PollEntryAdmittedClockHeadline
import StackProofs.Top.Glue.PollUdpSourceCacheEgress

/-! Native readiness and admitted history at public poll boundaries. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit networkTakes networkTold transportsTakes transportsLearns)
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

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "BundleAt" => fun (guard : Option (StackDriven.IpState R MB → Prop)) =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial guard
local notation "Bundle" => BundleAt none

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
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {before after : Point} {now : time.Instant} {answer : iface.Went}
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
  have laws := (bundle.networkLawfulAtWithoutHeader tick cap).unlessoned
    (ci := ipLessonCall) (ai := ipLessonAnswer)
  have prepares {lower : Network R MB} {header : layer.Header fictionet_interface_frames.Device}
      (network : chainPrepare R MB before.joined.lower tick = ok (some header, lower)) :
      ifacePrepare Tcp Udp R MB before.joined tick =
        ok (some header, { before.joined with lower, pending := .Lower }) := by
    unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
      layer.prepare_through layer.prepare_lower
    unfold chainPrepare at network
    simp only [network, bind_ok, uncurry_apply_pair]
  have keepLower {lower : Network R MB} {header : layer.Header fictionet_interface_frames.Device}
      (prepared : chainPrepare R MB before.joined.lower tick = ok (some header, lower)) :=
    chain_prepare_lower_some (tells := networkTold R MB) (learns := transportsLearns Tcp Udp)
      (I₂ := PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (now := tick) laws bundle.retries.progress rfl initial prepared
  cases call with
  | idle _ idle upper pending _ =>
    have same : after.joined = { before.joined with lower := after.joined.lower } := by
      cases hBefore : before.joined
      cases hAfter : after.joined
      rw [hAfter, hBefore] at upper pending
      simpa using And.intro upper pending
    rw [same]
    exact preserveIdle idle
  | denied _ network prepared _ _ _ _ =>
    obtain ⟨_, kept, _⟩ := keepLower network
    exact ⟨_, (Library.ok_pair_inj ((prepares network).symm.trans prepared)).2 ▸ kept⟩
  | @sent _ _ header len buf _ _ _ network prepared length _ grant emitted _ =>
    obtain ⟨_, _, emit⟩ := keepLower network
    have sameStage := (Library.ok_pair_inj ((prepares network).symm.trans prepared)).2
    have bytesFit : buf.length = header.len.val := congrArg UScalar.val (grant.trans length.symm)
    obtain ⟨written, bytes, write, _, kept⟩ := emit buf bytesFit
    rw [sameStage] at write
    change ifaceEmit Tcp Udp R MB _ tick buf = ok (written, bytes) at write
    exact ⟨_, (Library.ok_pair_inj (write.symm.trans emitted)).1 ▸ kept⟩

/-- Replay one stable native lower step and return its exact writeback with the
native readiness and the original poll tick's admitted history. -/
theorem lower_step_replay_of_admitted_native_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {before : Point} {now : time.Instant} {answer : iface.Went}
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
#print axioms AdmittedClockPublicPollAssembly.of_native_live

end StackGlue.Poll
