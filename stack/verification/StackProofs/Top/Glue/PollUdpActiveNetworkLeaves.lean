import StackProofs.Top.Glue.PollUdpStepRowsCount

/-! Active UDP step network-history leaves for `UdpNetworkLiveEgressPoint`
and `UdpStepOutcomeAtCursor` across both bare-IP and Ethernet media.

Imports `PollUdpStepRowsCount` (so downstream Lane 20b only needs
`import StackProofs.Top.Glue.PollUdpActiveNetworkLeaves`) and provides:
- Non-colliding network-history predicates (`UdpNetworkChainHistory`,
  `UdpNetworkReadyHistory`, `UdpLowerStackReadyUnderMax`) cleanly compatible
  with `ChainInv` and `LowerStackReady`, plus the narrow native-step readiness
  input (`UdpStepKeepsStackReady`) independent of Lane 18.
- Ready-point extractors (`UdpPrepareStart`, `StackDriven.Own`, Link/IP live
  histories, and `.Second` transport selection).
- Per-step active `InterfaceOf.udp_step` replay and output preservation for
  `.Sent`/`.Full` (via `turn_transmit_reaches` + `LayerStatesLive` extractor)
  and `.Retry` (via `udp_step_retry_network_write` +
  `TransportRetryNetworkWrite.keeps_network_history`, keeping reach pinned on
  the prior settled point). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (linkTakes ipTakes networkTakes transportsTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveNetworkLeaves

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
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
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-! ## Section 1: Network-history predicates, narrow readiness input, and static hooks -/

/-- Existential joined Link/IP chain history on a `Network R MB` state. -/
abbrev UdpNetworkChainHistory
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (network : Network R MB) : Prop :=
  ∃ history, ChainInv linkTakes (ipTakes R MB)
    (fun s h => ∃ log, Rel₁ s log h) (fun s h => ∃ log, Rel₂ s log h) network history

/-- Combined native stack readiness and joined Link/IP chain history. -/
abbrev UdpNetworkReadyHistory
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (stackReady : Stack R MB → Prop)
    (stack : Stack R MB) (network : Network R MB) : Prop :=
  UdpNetworkChainHistory Rel₁ Rel₂ network ∧ stackReady stack

/-- `LowerStackReady` paired with the real bounded poll clock `last_now.val < U64.max`
(implied by `last_now ≤ facade.MAX_INSTANT_MS`), discharging `StackDriven.Own.link_clock`
on bare IP while keeping `LowerStackReady` as the narrow native-step input for Lane 18. -/
abbrev UdpLowerStackReadyUnderMax (stack : Stack R MB) : Prop :=
  LowerStackReady stack ∧ stack.last_now.val < U64.max

/-- Narrow native-step stack readiness preservation contract for active `udp_step`
(independent of Lane 18). -/
abbrev UdpStepKeepsStackReady
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (now : time.Instant) (stackReady : Stack R MB → Prop) : Prop :=
  ∀ {ready out : State} {went : iface.Went},
    went ≠ .Nothing →
    stackReady ready.ifaceState.stack →
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, out.toTuple) →
    stackReady out.ifaceState.stack

/-- `UdpStepKeepsStackReady` for `UdpLowerStackReadyUnderMax` reduces 1-to-1 to
pure `UdpStepKeepsStackReady` for `LowerStackReady` because `udp_step` leaves
`stack.last_now` unchanged (`udp_step_keeps_clock`). -/
theorem udpStepKeepsLowerReadyUnderMax_of_lowerReady {isIp : Bool}
    (keep : UdpStepKeepsStackReady isIp driver tcp udp now (LowerStackReady (R := R) (MB := MB))) :
    UdpStepKeepsStackReady isIp driver tcp udp now (UdpLowerStackReadyUnderMax (R := R) (MB := MB)) := by
  intro ready out went active hready step
  exact ⟨keep active hready.1 step, by rw [udp_step_keeps_clock step]; exact hready.2⟩

/-- Static caller hooks for active UDP network-history replay over a
`ParametricJoinedBundle` (with zero `activeReadable` or `udpRowsRel` premise). -/
structure UdpActiveNetworkHooks
    (driver : device.Device D) (now : time.Instant)
    (bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial)
    (isIp : Bool) (stackReady : Stack R MB → Prop) : Prop where
  tcpRows : RowsLawful TcpRows
  udpRows : RowsLawful UdpRows
  linkMedium : ∀ {link log h}, Rel₁ link log h → link.medium = if isIp then .Ip else .Ethernet
  ipInvariant : ∀ {ip log h}, Rel₂ ip log h →
    ∃ cfg v4 v6 g4 g6 q, IpLayerSend.IpInv (ipMem R MB) cfg v4 v6 g4 g6 ip q
  coherent : ∀ {link log h}, link.medium = .Ethernet → Rel₁ link log h →
    LinkLayerArp.LinkCoherent link
  bareIpFits : isIp = true → ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
    Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
    link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val
  bareLinkClock : isIp = true → ∀ {s}, stackReady s → s.link.now.val ≤ Machines.callTime s.last_now
  toLowerReady : ∀ {s}, stackReady s → LowerStackReady s
  frameBound : HEADER.val + b₂ + b₄ ≤ Usize.max
  ipHeaderBound : b₂ ≤ U32.max
  exactTx : ExactTxGrant driver now

/-! ## Section 2: Ready-point extractors and transport selection -/

/-- Extract existential Link/IP `ChainInv` directly from `LayerStatesLive`. -/
theorem udpNetworkChainHistory_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Layers} (live : LayerStatesLive bundle s) :
    UdpNetworkChainHistory Rel₁ Rel₂ s.lower := by
  obtain ⟨_, _, _, ⟨_, chain, _⟩, _, _⟩ := live.outerInv
  exact ⟨_, chain⟩

/-- Extract concrete Link and IP component histories from `RelatedByRows` and
`UdpNetworkChainHistory`. -/
theorem link_ip_live_of_udpNetworkChainHistory
    {pt : Point}
    (related : RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (net : UdpNetworkChainHistory Rel₁ Rel₂ pt.joined.lower) :
    (∃ l₁ h₁, Rel₁ pt.concrete.ifaceState.stack.link l₁ h₁) ∧
    (∃ l₂ h₂, Rel₂ pt.concrete.ifaceState.stack.ip l₂ h₂) := by
  obtain ⟨_, _, _, ⟨l₁, hlink⟩, ⟨l₂, hip⟩, _⟩ := net
  have hlower := congrArg (fun j : Layers => j.lower) related.2
  rw [hlower] at hlink hip
  exact ⟨⟨l₁, _, hlink⟩, ⟨l₂, _, hip⟩⟩

/-- Construct `StackDriven.Own` on a bare-IP ready point from `UdpActiveNetworkHooks`,
`stackReady`, and the Link/IP component histories at that ready point. -/
theorem own_of_udp_ready_point
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {ready : State}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (hReady : stackReady ready.ifaceState.stack)
    (hLink : ∃ l₁ h₁, Rel₁ ready.ifaceState.stack.link l₁ h₁)
    (hIp : ∃ l₂ h₂, Rel₂ ready.ifaceState.stack.ip l₂ h₂)
    (hBare : isIp = true) :
    StackDriven.Own (⟨ready.ifaceState.stack,
      ⟨ready.sockets.tcp.host, ready.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr) := by
  have hLow := hooks.toLowerReady hReady
  obtain ⟨l₁, h₁, hRel₁⟩ := hLink
  obtain ⟨l₂, h₂, hRel₂⟩ := hIp
  refine ⟨hLow.linkDue, hooks.bareLinkClock hBare hReady, ?_, hLow.ipClock⟩
  intro hMed
  exact hooks.bareIpFits hBare hMed hRel₁ hRel₂

/-- Selecting UDP (`.Second`) is reachable in `pollAddressedTransportApi`. -/
theorem choose_udp_reaches_of_addressed_transport_api
    {Q A : Type} {base : Api Layers Q A} (point : Layers) (tick : U64) :
    PollReach tcp udp (pollAddressedTransportApi tcp udp base) point (chooseTransport point .Second) :=
  (choose_transport_reaches (api := base) Reach.start tick .Second).withTransportIdleCalls

/-! ## Section 3: Per-step active `InterfaceOf.udp_step` matching and history preservation -/

/-- Match any active `InterfaceOf.udp_step` from a `UdpPrepareStart` and live
histories at `before` and `ready`, reusing `udp_active_step_replay_of_layerStatesLive`. -/
theorem udp_active_step_match_from_prepareStart
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {before : Point} {ready after : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {pending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (liveBefore : LayerStatesLive bundle before.joined)
    (start : UdpPrepareStart (tcp := tcp) before ready idleTcp pending)
    (hReadyStack : stackReady ready.ifaceState.stack)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined := by
  have sameBefore := congrArg (fun j : Layers => j.lower) related.2
  have prepared : (networkTakes R MB).LayerInst.prepare before.joined.lower
      ready.ifaceState.stack.last_now =
      ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩) := by
    rw [sameBefore]; exact start.lower
  have atReady := layerStatesLive_of_lower_idle_prepare liveBefore prepared
  obtain ⟨_, _, _, _, _, _, _, _, _, hLink, hIp, _, _, _, _⟩ := atReady.unpacked
  have hMed : ready.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet :=
    hooks.linkMedium hLink
  exact udp_active_step_replay_of_layerStatesLive hooks.tcpRows related liveBefore start hMed
    (fun hBare => own_of_udp_ready_point hooks hReadyStack ⟨_, _, hLink⟩ ⟨_, _, hIp⟩ hBare)
    hooks.ipInvariant hooks.coherent hooks.frameBound hooks.ipHeaderBound
    (deviceTransmitExact_of_exactTxGrant before.concrete.dev hooks.exactTx) active step

/-- Replay an active `InterfaceOf.udp_step` after skipping TCP using locally
selected `.Second` preference (`udp_step_with_preferred_turn`,
`UdpLowerStart.chooseTransport`, and `udp_active_step_replay_of_layerStatesLive`),
keeping `stackReady` evaluated directly on `ready.ifaceState.stack` (since
`StackDriven.Own` does not read `stack.turn`). -/
theorem udp_active_step_after_tcp_skip_of_ready
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {before : Point} {ready after : State} {went : iface.Went}
    {pending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (liveSelected : LayerStatesLive bundle (before.chooseTransport .Second).joined)
    (lower : UdpLowerStart before ready pending)
    (hReadyStack : stackReady ready.ifaceState.stack)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    let selected := before.chooseTransport .Second
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        after.ifaceState after.dev after.sockets control joined := by
  have hPrep : ∃ offer next, (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
      ready.sockets.udp.udp ready.ifaceState.stack.last_now = ok (offer, next) := by
    unfold iface.egress.InterfaceOf.udp_step at step
    cases isIp with
    | true =>
      simp only [↓reduceIte] at step
      obtain ⟨_, prepared, _⟩ := Library.bind_ok_inv step
      unfold tx.Stack.prepare_udp_ip at prepared
      obtain ⟨⟨offer, next⟩, read, _⟩ := Library.bind_ok_inv prepared
      exact ⟨offer, next, read⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at step
      obtain ⟨_, prepared, _⟩ := Library.bind_ok_inv step
      unfold tx.Stack.prepare_udp_eth at prepared
      obtain ⟨⟨offer, next⟩, read, _⟩ := Library.bind_ok_inv prepared
      exact ⟨offer, next, read⟩
  obtain ⟨offer, next, hUdpPrep⟩ := hPrep
  cases offer with
  | none =>
    have idle := udp_step_nothing_eq driver tcp udp isIp ready.ifaceState
      ready.sockets now ready.dev next hUdpPrep
    exact (active (congrArg Prod.fst (Library.ok_inj (step.symm.trans idle)))).elim
  | some packet =>
    have stepSel : iface.egress.InterfaceOf.udp_step isIp driver tcp udp
        (ready.chooseTransport .Second).ifaceState now ready.dev ready.sockets =
        ok (went, after.toTuple) :=
      (udp_step_with_preferred_turn isIp hUdpPrep).trans step
    have startSel : UdpPrepareStart (tcp := tcp) (before.chooseTransport .Second)
        (ready.chooseTransport .Second) (before.chooseTransport .Second).concrete.sockets.tcp.host pending :=
      (lower.chooseTransport .Second).preferred_udp rfl
    have relSel := related.chooseTransport .Second
    have sameBefore := congrArg (fun j : Layers => j.lower) relSel.2
    have prepared : (networkTakes R MB).LayerInst.prepare (before.chooseTransport .Second).joined.lower
        (ready.chooseTransport .Second).ifaceState.stack.last_now =
        ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩) := by
      rw [sameBefore]; exact startSel.lower
    have atReady := layerStatesLive_of_lower_idle_prepare liveSelected prepared
    obtain ⟨_, _, _, _, _, _, _, _, _, hLink, hIp, _, _, _, _⟩ := atReady.unpacked
    have hMed : (ready.chooseTransport .Second).ifaceState.stack.link.medium =
        if isIp then .Ip else .Ethernet :=
      hooks.linkMedium hLink
    exact udp_active_step_replay_of_layerStatesLive hooks.tcpRows relSel liveSelected startSel hMed
      (fun hBare =>
        let hOwn := own_of_udp_ready_point (ready := ready) hooks hReadyStack ⟨_, _, hLink⟩ ⟨_, _, hIp⟩ hBare
        ⟨hOwn.link_due, hOwn.link_clock, hOwn.ip_fits_link, hOwn.ip_clock⟩)
      hooks.ipInvariant hooks.coherent hooks.frameBound hooks.ipHeaderBound
      (deviceTransmitExact_of_exactTxGrant (before.chooseTransport .Second).concrete.dev hooks.exactTx)
      active stepSel

/-- For `.Sent` and `.Full`, advance both `PollReach` and existential Link/IP
`ChainInv` via `turn_transmit_reaches` and the `LayerStatesLive` extractor. -/
theorem udp_step_settled_networkChainHistory
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : Point} {went : iface.Went} {ops : List (FrameOp D)}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (reach : PollReach tcp udp api initial before.joined)
    (matched : TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went ops
      after.concrete.ifaceState after.concrete.dev after.concrete.sockets after.control after.joined)
    (settled : went = .Sent ∨ went = .Full) :
    PollReach tcp udp api initial after.joined ∧
    TxDeviceTrace driver now before.concrete.dev ops after.concrete.dev ∧
    UdpNetworkChainHistory Rel₁ Rel₂ after.joined.lower := by
  obtain ⟨hReach', hTx⟩ := turn_transmit_reaches reach matched settled
  exact ⟨hReach', hTx, udpNetworkChainHistory_of_layerStatesLive (extract hReach')⟩

/-- For `.Retry`, preserve existential Link/IP `ChainInv` on the native
intermediate point via `udp_step_retry_network_write` and
`TransportRetryNetworkWrite.keeps_network_history`, starting from the ready
point's Link/IP history without claiming `PollReach` on `after`. -/
theorem udp_step_retry_networkChainHistory
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {ready : State} {after : Point}
    {pendingReady : layer.Pending (fictionet_interface_packets.Frame U32)}
    (readyNet : UdpNetworkChainHistory Rel₁ Rel₂
      ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pendingReady⟩)
    (afterRel : RelatedByRows TcpRows after.concrete.ifaceState after.concrete.sockets
      after.control after.joined)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Retry, after.concrete.toTuple)) :
    UdpNetworkChainHistory Rel₁ Rel₂ after.joined.lower := by
  obtain ⟨hist, hChain⟩ := readyNet
  have hWrite := udp_step_retry_network_write step
  have hAfterLower : after.joined.lower =
      ⟨after.concrete.ifaceState.stack.link, after.concrete.ifaceState.stack.ip,
        after.control.networkPending⟩ :=
    congrArg (fun j : Layers => j.lower) afterRel.2
  rw [hAfterLower]
  exact ⟨hist, hWrite.keeps_network_history (pendingAfter := after.control.networkPending)
    bundle.m₁.lawful bundle.m₂.lawful hChain⟩

/-- Unified active `InterfaceOf.udp_step` output theorem from any `UdpPrepareStart`
(covering both `.Second` preference and TCP-idle fallback `afterIdle`):
returns `TurnHistoryOutcome` for `UdpNetworkLiveEgressPoint` on `.Sent`/`.Full`
and `.Retry`, preserving `PrefixUdp`, `RelatedByRows`, `stackReady`, and
`UdpNetworkChainHistory` (with `.Retry` anchored on `before.joined`). -/
theorem udp_step_fallback_active_keeps_udpNetworkLive
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {before : Point} {ready after : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {pending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (reachBefore : PollReach tcp udp api initial before.joined)
    (txReady : TxDeviceTrace driver now dev0 ops0 ready.dev)
    (start : UdpPrepareStart (tcp := tcp) before ready idleTcp pending)
    (readyPrefixUdp : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst
      ready.sockets.udp.count ready.sockets.udp.udp)
    (readyNet : UdpNetworkReadyHistory Rel₁ Rel₂ stackReady ready.ifaceState.stack
      ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp api initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  have liveBefore := extract reachBefore
  obtain ⟨control, joined, ops1, matched⟩ :=
    udp_active_step_match_from_prepareStart hooks related liveBefore start readyNet.2 active step
  have hAfterRel : RelatedByRows TcpRows after.ifaceState after.sockets control joined :=
    matched.post_related
  have hAfterUdp : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst
      after.sockets.udp.count after.sockets.udp.udp :=
    udp_step_keeps_prefixUdp hooks.udpRows readyPrefixUdp step
  have hAfterReady : stackReady after.ifaceState.stack :=
    keepStackReady active readyNet.2 step
  have hTxBefore : TxDeviceTrace driver now dev0 ops0 before.concrete.dev :=
    start.device ▸ txReady
  cases went with
  | Nothing => exact (active rfl).elim
  | Sent =>
    obtain ⟨hReach', hTx1, hNet'⟩ :=
      udp_step_settled_networkChainHistory (after := ⟨after, control, joined⟩)
        extract reachBefore matched (Or.inl rfl)
    exact .settled (fun h => by cases h) (pt := ⟨after, control, joined⟩)
      hReach' (hTxBefore.append hTx1) ⟨⟨hAfterRel, hAfterUdp⟩, ⟨hNet', hAfterReady⟩⟩
  | Full =>
    obtain ⟨hReach', hTx1, hNet'⟩ :=
      udp_step_settled_networkChainHistory (after := ⟨after, control, joined⟩)
        extract reachBefore matched (Or.inr rfl)
    exact .settled (fun h => by cases h) (pt := ⟨after, control, joined⟩)
      hReach' (hTxBefore.append hTx1) ⟨⟨hAfterRel, hAfterUdp⟩, ⟨hNet', hAfterReady⟩⟩
  | Retry =>
    have hNet' : UdpNetworkChainHistory Rel₁ Rel₂ joined.lower :=
      udp_step_retry_networkChainHistory (bundle := bundle) (after := ⟨after, control, joined⟩)
        readyNet.1 hAfterRel step
    have hSameClock : after.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now :=
      (udp_step_keeps_clock step).trans start.clock
    exact turnHistoryOutcome_of_turnStepJoined (after := ⟨after, control, joined⟩)
      reachBefore hTxBefore matched (fun _ => hSameClock) (fun h => by cases h)
      ⟨⟨hAfterRel, hAfterUdp⟩, ⟨hNet', hAfterReady⟩⟩

/-- Unified active `InterfaceOf.udp_step` output theorem from any `UdpLowerStart`
(covering both `EgressCursor.exact` and `EgressCursor.afterLowerIdle`) using
locally selected `.Second` preference (`chooseTransport · .Second`), anchoring
settled reach on `before.chooseTransport .Second` and reading Link/IP history
and `stackReady` from `ready`. -/
theorem udp_step_active_keeps_udpNetworkLive
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {before : Point} {ready after : State} {went : iface.Went}
    {pending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (selectUdp : ∀ (point : Layers) (_tick : U64),
      PollReach tcp udp api point (chooseTransport point .Second))
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (reachBefore : PollReach tcp udp api initial before.joined)
    (txReady : TxDeviceTrace driver now dev0 ops0 ready.dev)
    (lower : UdpLowerStart before ready pending)
    (readyPrefixUdp : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst
      ready.sockets.udp.count ready.sockets.udp.udp)
    (readyNet : UdpNetworkReadyHistory Rel₁ Rel₂ stackReady ready.ifaceState.stack
      ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp api initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  have reachSelected : PollReach tcp udp api initial (before.chooseTransport .Second).joined :=
    reachBefore.append (selectUdp before.joined ready.ifaceState.stack.last_now)
  have liveSelected := extract reachSelected
  obtain ⟨control, joined, ops1, matched⟩ :=
    udp_active_step_after_tcp_skip_of_ready hooks related liveSelected lower readyNet.2 active step
  have hAfterRel : RelatedByRows TcpRows after.ifaceState after.sockets control joined :=
    matched.post_related
  have hAfterUdp : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst
      after.sockets.udp.count after.sockets.udp.udp :=
    udp_step_keeps_prefixUdp hooks.udpRows readyPrefixUdp step
  have hAfterReady : stackReady after.ifaceState.stack :=
    keepStackReady active readyNet.2 step
  have hTxSel : TxDeviceTrace driver now dev0 ops0 (before.chooseTransport .Second).concrete.dev :=
    lower.device ▸ txReady
  cases went with
  | Nothing => exact (active rfl).elim
  | Sent =>
    obtain ⟨hReach', hTx1, hNet'⟩ :=
      udp_step_settled_networkChainHistory (after := ⟨after, control, joined⟩)
        extract reachSelected matched (Or.inl rfl)
    exact .settled (fun h => by cases h) (pt := ⟨after, control, joined⟩)
      hReach' (hTxSel.append hTx1) ⟨⟨hAfterRel, hAfterUdp⟩, ⟨hNet', hAfterReady⟩⟩
  | Full =>
    obtain ⟨hReach', hTx1, hNet'⟩ :=
      udp_step_settled_networkChainHistory (after := ⟨after, control, joined⟩)
        extract reachSelected matched (Or.inr rfl)
    exact .settled (fun h => by cases h) (pt := ⟨after, control, joined⟩)
      hReach' (hTxSel.append hTx1) ⟨⟨hAfterRel, hAfterUdp⟩, ⟨hNet', hAfterReady⟩⟩
  | Retry =>
    have hNet' : UdpNetworkChainHistory Rel₁ Rel₂ joined.lower :=
      udp_step_retry_networkChainHistory (bundle := bundle) (after := ⟨after, control, joined⟩)
        readyNet.1 hAfterRel step
    have hSameClock : after.ifaceState.stack.last_now =
        (before.chooseTransport .Second).concrete.ifaceState.stack.last_now :=
      (udp_step_keeps_clock step).trans lower.clock
    exact turnHistoryOutcome_of_turnStepJoined (after := ⟨after, control, joined⟩)
      reachSelected hTxSel matched (fun _ => hSameClock) (fun h => by cases h)
      ⟨⟨hAfterRel, hAfterUdp⟩, ⟨hNet', hAfterReady⟩⟩

end ActiveNetworkLeaves

#print axioms udpStepKeepsLowerReadyUnderMax_of_lowerReady
#print axioms udpNetworkChainHistory_of_layerStatesLive
#print axioms link_ip_live_of_udpNetworkChainHistory
#print axioms own_of_udp_ready_point
#print axioms choose_udp_reaches_of_addressed_transport_api
#print axioms udp_active_step_match_from_prepareStart
#print axioms udp_active_step_after_tcp_skip_of_ready
#print axioms udp_step_settled_networkChainHistory
#print axioms udp_step_retry_networkChainHistory
#print axioms udp_step_fallback_active_keeps_udpNetworkLive
#print axioms udp_step_active_keeps_udpNetworkLive

end StackGlue.Poll
