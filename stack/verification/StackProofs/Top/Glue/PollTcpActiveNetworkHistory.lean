import StackProofs.Top.Glue.PollNetworkExpires
import StackProofs.Top.Glue.PollTcpActiveNetworkLeaves
import StackProofs.Top.Glue.PollTcpEgressConcreteCache
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! Active TCP turn and fallback network-history replay for
`UdpNetworkLiveEgressPoint` and `TcpActiveReplayAtCursor` in
`egress_history_of_addressed_config_with_network`:

1. Socket-readiness and idle/wake/done framing on `UdpNetworkLiveEgressPoint`
   using `prefixUdp_of_prepare_none` and unchanged network states.
2. Unconditional active TCP replay on `EgressCursor.afterLowerIdle` (zero
   `ExactLowerQuiet` premise), making precise that the settled predecessor
   `pre` anchors `PollReach`, `tcpLive` (under `RowsAgree`), and the `.Retry`
   reach anchor `pre.chooseTransport .First`, while the post-idle native ready
   point `post` supplies the intermediate Link/IP `ChainInv` and `stackReady`.
3. Active TCP replay on `EgressCursor.exact` (multi-segment TCP bursts after
   `.Sent` and addressed UDP-idle fallback `idle.exactCursor`) with an explicit
   `ExactLowerQuiet` premise only where the lower-quiet receipt is missing.
4. Full `TcpActiveReplayAtCursor`, `InterfaceOf.tcp_turn`, addressed UDP-idle
   fallback, direct `TcpFallbackPrep` (all four cursor/UDP combinations), and
   `openPollAddressedConfigApi` consumer integration, keeping `LowerStackReady`
   preservation a narrow native-step argument. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets (Frame)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes transportsTakes)
open StackGlue (tcpLayer udpLayer)
open StackIpTold (ipLessonCall)

set_option autoImplicit false

namespace StackGlue.Poll

section FramingHelpers

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- An idle `Udp.prepare` preserves `UdpNetworkLiveEgressPoint` for any
network invariant: `PrefixUdp` transfers via `prefixUdp_of_prepare_none`, and
both `stack` and `joined.lower` are unchanged. -/
theorem udpIdleInv_udpNetworkLive {networkLive : Stack R MB → Network R MB → Prop}
    (udpRows : RowsLawful UdpRows) :
    UdpIdleInv tcp udp (UdpNetworkLiveEgressPoint (D := D) tcp udp networkLive)
      (UdpNetworkLiveEgressPoint (D := D) tcp udp networkLive) := by
  intro pt written joined' live prep lowerSame _ _ related
  exact ⟨⟨related, prefixUdp_of_prepare_none udpRows live.1.2 prep⟩, lowerSame.symm ▸ live.2⟩

/-- An idle `Tcp.prepare` preserves `UdpNetworkLiveEgressPoint` for any
network invariant. -/
theorem tcpIdleInv_udpNetworkLive {networkLive : Stack R MB → Network R MB → Prop} :
    TcpIdleInv tcp (UdpNetworkLiveEgressPoint (D := D) tcp udp networkLive)
      (UdpNetworkLiveEgressPoint (D := D) tcp udp networkLive) := by
  intro pt _ _ live _ lowerSame _ _ related
  exact ⟨⟨related, live.1.2⟩, lowerSame.symm ▸ live.2⟩

/-- Writing `tcp.due_at` from `single_row_idle_wake` preserves
`UdpNetworkLiveEgressPoint` unconditionally. -/
theorem liveTcpWakeInv_udpNetworkLive {networkLive : Stack R MB → Network R MB → Prop} :
    LiveTcpWakeInv tcp (UdpNetworkLiveEgressPoint (D := D) tcp udp networkLive) := by
  intro pt tick live _ _
  exact ⟨⟨tcp_due_at_keeps_relatedByRows tick live.1.1, live.1.2⟩, live.2⟩

/-- Finalizing `TcpSockets.egress_done` preserves `UdpNetworkLiveEgressPoint`
unconditionally. -/
theorem liveTcpDoneInv_udpNetworkLive {networkLive : Stack R MB → Network R MB → Prop} :
    LiveTcpDoneInv tcp (UdpNetworkLiveEgressPoint (D := D) tcp udp networkLive) := by
  intro pt _ _ live done
  exact ⟨⟨(egress_done_keeps_relatedByRows_point live.1.1 done).2, live.1.2⟩, live.2⟩

/-- Quiet lower-chain prepare receipt needed ONLY on `EgressCursor.exact`
points (continuing `.Sent` TCP burst steps and addressed UDP-idle fallback
`idle.exactCursor`), never on `EgressCursor.afterLowerIdle`. -/
abbrev ExactLowerQuiet
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop) : Prop :=
  ∀ pt : Point, PollReach tcp udp api initial pt.joined → inv pt →
    ∃ networkPending,
      (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip,
          networkPending⟩)

end FramingHelpers

section ActiveTcpNetworkHistory

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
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
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "NetworkOps" => StackDriven.Prepare.networkTakes R MB
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- Unconditional active `InterfaceOf.tcp_step` replay after an initial
lower-only idle prepare (`EgressCursor.afterLowerIdle`), requiring no
`ExactLowerQuiet` premise:
- `pre` (settled predecessor) anchors `PollReach`, `tcpLive` (under `RowsAgree`),
  and `selected := pre.chooseTransport .First` (which stays pinned at `.Retry`);
- `post` (post-idle ready point) supplies the intermediate Link/IP `ChainInv`
  and `stackReady`, including the `.Retry` input to
  `TransportRetryNetworkWrite.keeps_network_history`. -/
theorem tcp_active_after_lower_idle_with_network
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {pre post : Point} {priorOps : List (FrameOp D)}
    {out : State} {went : iface.Went}
    (selectTcp : ∀ (point : Layers) (_tick : U64),
      PollReach tcp udp api point (chooseTransport point .First))
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (beforeReach : PollReach tcp udp api initial pre.joined)
    (tx : TxDeviceTrace driver now dev0 priorOps post.concrete.dev)
    (lower : LowerCall driver now Tcp Udp pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (ifaceEq : post.concrete.ifaceState =
      { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack })
    (livePre : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) pre)
    (livePost : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) post)
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp post.concrete.ifaceState now
      post.concrete.dev post.concrete.sockets = ok (went, out.toTuple)) :
    ∃ (selected : Point), ∃ priorOps' control joined ops,
      PollReach tcp udp api initial selected.joined ∧
      TxDeviceTrace driver now dev0 priorOps' selected.concrete.dev ∧
      selected.concrete.ifaceState.stack.last_now = post.concrete.ifaceState.stack.last_now ∧
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        out.ifaceState out.dev out.sockets control joined ∧
      UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
        ⟨out, control, joined⟩ := by
  obtain ⟨_, clock, device, quiet⟩ := idle_lower_prepare_receipts livePre.1.1 livePost.1.1 lower
  have hTcpSame : post.concrete.sockets.tcp.host = pre.concrete.sockets.tcp.host :=
    congrArg (fun ss => ss.tcp.host) socketsEq
  have hUdpSame : post.concrete.sockets.udp.udp = pre.concrete.sockets.udp.udp :=
    congrArg (fun ss => ss.udp.udp) socketsEq
  have hReadyLive : TcpStepLiveAt driver now isIp Rel₃ Rel₂ Rel₁ post.concrete :=
    tcpStepLiveAt_of_ready_point extract hooks beforeReach livePre.1.1 livePost.1.1 livePost.2
      hTcpSame
  obtain ⟨control, joined, ops, replayed⟩ := tcp_active_step_after_udp_skip
    (before := pre) (nativeStart := post.concrete) (networkPending := post.control.networkPending)
    hooks.toTcpStepSpecs hReadyLive livePre.1.1 clock device ifaceEq hTcpSame hUdpSame quiet
    active returned
  let selected := pre.chooseTransport .First
  have hSelectedReach : PollReach tcp udp api initial selected.joined :=
    beforeReach.append (selectTcp pre.joined post.concrete.ifaceState.stack.last_now)
  have hSelectedTx : TxDeviceTrace driver now dev0 priorOps selected.concrete.dev := device ▸ tx
  have hOutLive :=
    (tcp_step_active_keeps_udpNetworkLive extract keepStackReady hSelectedReach livePost
      active replayed returned).1
  exact ⟨selected, priorOps, control, joined, ops, hSelectedReach, hSelectedTx, clock.symm,
    replayed, hOutLive⟩

/-- Active `InterfaceOf.tcp_step` replay from a settled `EgressCursor.exact`
point given a quiet lower-chain prepare at that point (covering continuing
`.Sent` burst steps and addressed UDP-idle fallback `idle.exactCursor`). -/
theorem tcp_active_exact_with_network
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {pt : Point} {priorOps : List (FrameOp D)}
    {out : State} {went : iface.Went} {networkPending : layer.Pending (Frame U32)}
    (selectTcp : ∀ (point : Layers) (_tick : U64),
      PollReach tcp udp api point (chooseTransport point .First))
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (reach : PollReach tcp udp api initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 priorOps pt.concrete.dev)
    (live : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) pt)
    (quiet : (networkTakes R MB).LayerInst.prepare
      (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
      pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip,
        networkPending⟩))
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp pt.concrete.ifaceState now
      pt.concrete.dev pt.concrete.sockets = ok (went, out.toTuple)) :
    ∃ (selected : Point), ∃ priorOps' control joined ops,
      PollReach tcp udp api initial selected.joined ∧
      TxDeviceTrace driver now dev0 priorOps' selected.concrete.dev ∧
      selected.concrete.ifaceState.stack.last_now = pt.concrete.ifaceState.stack.last_now ∧
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        out.ifaceState out.dev out.sockets control joined ∧
      UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
        ⟨out, control, joined⟩ := by
  have hReadyLive : TcpStepLiveAt driver now isIp Rel₃ Rel₂ Rel₁ pt.concrete :=
    tcpStepLiveAt_of_ready_point extract hooks reach live.1.1 live.1.1 live.2 rfl
  obtain ⟨control, joined, ops, replayed⟩ := tcp_active_step_after_udp_skip
    (before := pt) (nativeStart := pt.concrete) (networkPending := networkPending)
    hooks.toTcpStepSpecs hReadyLive live.1.1 rfl rfl (by cases pt.concrete.ifaceState; rfl)
    rfl rfl quiet active returned
  let selected := pt.chooseTransport .First
  have hSelectedReach : PollReach tcp udp api initial selected.joined :=
    reach.append (selectTcp pt.joined pt.concrete.ifaceState.stack.last_now)
  have hOutLive :=
    (tcp_step_active_keeps_udpNetworkLive extract keepStackReady hSelectedReach live
      active replayed returned).1
  exact ⟨selected, priorOps, control, joined, ops, hSelectedReach, tx, rfl, replayed, hOutLive⟩

/-- Settle a successful native TCP send from either cursor position.
The cursor records any completed lower write, then TCP uses its own
scheduled send and the granted device frame. -/
theorem tcp_sent_outcome_at_cursor_with_network
    {isIp : Bool} {Q A : Type} {base : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {dev0 : D} {start after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄))) before after →
      PollReach tcp udp base before after)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 start)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (.Sent, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 .Sent after := by
  obtain ⟨point, _, rfl, reached, tx, live⟩ :=
    egress_idle_cursor_exact_of_schedule (fun ran => with_addressed_transport_api (scheduleLift ran)) cursor
  let selected := point.chooseTransport .First
  have selectedReach : PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial selected.joined :=
    reached.append (choose_tcp_reaches_of_addressed_transport_api point.joined point.concrete.ifaceState.stack.last_now)
  have selectedRelated : RelatedByRows TcpRows selected.concrete.ifaceState selected.concrete.sockets
      selected.control selected.joined := live.1.1.chooseTransport .First
  have existsOffer : ∃ unit next, (tcpLayer Tcp).prepare point.concrete.sockets.tcp.host
      point.concrete.ifaceState.stack.last_now = ok (some unit, next) := by
    cases isIp with
    | true =>
      obtain ⟨unit, _, _, next, _, _, _, offered, _⟩ := tcp_ip_step_sent_operations driver tcp udp returned
      exact ⟨unit, next, offered⟩
    | false =>
      obtain ⟨unit, _, _, _, _, _, next, _, _, _, offered, _⟩ := tcp_eth_step_sent_operations driver tcp udp returned
      exact ⟨unit, next, offered⟩
  obtain ⟨_, _, offered⟩ := existsOffer
  have sent : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp selected.concrete.ifaceState now
      selected.concrete.dev selected.concrete.sockets = ok (.Sent, after.toTuple) :=
    (tcp_step_with_preferred_turn (udp := udp) isIp driver point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets offered).trans returned
  have facts := (tcpStepLiveAt_of_ready_point extract hooks reached live.1.1 live.1.1 live.2 rfl).chooseTransport .First
  have ran : ∃ joined op,
      PollReach tcp udp (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        selected.joined joined ∧ LayerStatesLive bundle joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { selected.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now selected.concrete.dev [op] after.dev := by
    cases isIp with
    | false =>
      exact ethernet_tcp_sent_replay_of_layerStatesLive (point := selected)
        (extract selectedReach) hooks.rowsLaw selectedRelated rfl facts.medium
        (facts.ethLive rfl) facts.deviceSize sent
    | true =>
      obtain ⟨own, payloadFits⟩ := facts.bareLive rfl
      exact bare_tcp_sent_replay_of_layerStatesLive (point := selected)
        (extract selectedReach) hooks.rowsLaw selectedRelated rfl facts.medium
        own payloadFits facts.deviceSize sent
  obtain ⟨joined, _, added, postLive, postRelated, device⟩ := ran
  obtain ⟨_, _, _, ⟨history, network, _⟩, _, _⟩ := postLive.outerInv
  have udpKept := tcp_step_keeps_prefixUdp live.1.2 returned
  have stackKept := keepStackReady (by intro impossible; cases impossible) live.2.2 returned
  exact .settled (pt := ⟨after, { selected.control with transportPending := .Nothing }, joined⟩)
    (by intro impossible; cases impossible) (selectedReach.append (with_addressed_transport_api (scheduleLift added)))
    (tx.append device) ⟨⟨postRelated, udpKept⟩, ⟨⟨history, network⟩, stackKept⟩⟩

/-- Settle a native successful send in the configured poll history. -/
theorem tcp_sent_outcome_at_cursor_of_addressed_config
    {deviceMtu : U32} {allowTcp : Bool} {isIp : Bool} {stackReady : Stack R MB → Prop}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {dev0 : D} {start after : State}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 start)
    (sent : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (.Sent, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 .Sent after :=
  tcp_sent_outcome_at_cursor_with_network
    (fun run => (run.withAcquireCalls.withSocketSyncCalls allowTcp).withRoutesCalls)
    extract hooks keepStackReady cursor sent

/-- Full `TcpActiveReplayAtCursor` over `pollAddressedTransportApi` for
`UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)`.
Splits directly on `EgressCursor` so `afterLowerIdle` needs no `ExactLowerQuiet`
premise and `tcpLive` is drawn from `extract cursor.reach` without enlarging
`UdpNetworkLiveEgressPoint`. -/
theorem tcpActiveReplayAtCursor_with_network
    {isIp : Bool} {Q A : Type} {base : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D}
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))) :
    TcpActiveReplayAtCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0 := by
  intro start out went cursor active returned
  cases cursor with
  | @exact pt priorOps reach tx live =>
    obtain ⟨pending, quiet⟩ := exactLowerQuiet pt reach live
    exact tcp_active_exact_with_network (fun p t => choose_tcp_reaches_of_addressed_transport_api p t)
      extract hooks keepStackReady reach tx live quiet active returned
  | @afterLowerIdle pre post priorOps reach tx lower socketsEq ifaceEq livePre livePost =>
    exact tcp_active_after_lower_idle_with_network
      (fun p t => choose_tcp_reaches_of_addressed_transport_api p t)
      extract hooks keepStackReady reach tx lower socketsEq ifaceEq livePre livePost active returned

/-- Specialization of `tcpActiveReplayAtCursor_with_network` to
`LowerStackReadyUnderMax`, reducing the narrow native-step stack readiness
input 1-to-1 to pure `LowerStackReady` (independent of Lane 18). -/
theorem tcpActiveReplayAtCursor_with_network_lowerReady
    {isIp : Bool} {Q A : Type} {base : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D}
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle LowerStackReadyUnderMax)
    (keepLowerReady : TcpStepKeepsStackReady isIp driver tcp udp now (LowerStackReady (R := R) (MB := MB)))
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ LowerStackReadyUnderMax))) :
    TcpActiveReplayAtCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ LowerStackReadyUnderMax))
      isIp dev0 :=
  tcpActiveReplayAtCursor_with_network extract hooks
    (tcpStepKeepsLowerReadyUnderMax_of_lowerReady keepLowerReady) exactLowerQuiet

/-- Specialization of `tcpActiveReplayAtCursor_with_network` to
`openPollAddressedConfigApi`, matching `egress_history_of_addressed_config_with_network`'s
`tcpActive` parameter directly. -/
theorem tcpActiveReplayAtCursor_of_addressed_config_with_network
    {deviceMtu : U32} {isIp : Bool}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))) :
    TcpActiveReplayAtCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0 :=
  tcpActiveReplayAtCursor_with_network extract hooks keepStackReady exactLowerQuiet

/-- Direct `openPollAddressedConfigApi` specialization instantiating `extract`
through `layerStatesLive_of_reach_configured_transport`. -/
theorem tcpActiveReplayAtCursor_of_configured_transport_with_network
    {deviceMtu : U32} {isIp : Bool}
    {stackReady : Stack R MB → Prop}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {event : Bool → E₂} {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
          (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : TcpSyncStep Tcp (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep Udp (fun state history => ∃ log, Rel₄ state log history))
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))) :
    TcpActiveReplayAtCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0 :=
  tcpActiveReplayAtCursor_of_addressed_config_with_network
    (fun ran => layerStatesLive_of_reach_configured_transport (bundle := bundle)
      acquire tcpSync udpSync linkStep ipStep internalCall ran)
    hooks keepStackReady exactLowerQuiet

/-- Full `InterfaceOf.tcp_turn` network-history lift from any `EgressCursor`
(`exact`, `afterLowerIdle`, or addressed UDP-idle fallback `idle.exactCursor`)
into `TurnHistoryOutcome` for `UdpNetworkLiveEgressPoint`. -/
theorem tcp_turn_with_network_history
    {isIp udpMay changed marked : Bool}
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {ready after : State} {went : iface.Went}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)))
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after :=
  tcp_turn_of_addressed_transports scheduleLift hooks.rowsLaw (fun _ live => live.1.1)
    tcpIdleInv_udpNetworkLive liveTcpWakeInv_udpNetworkLive liveTcpDoneInv_udpNetworkLive
    (TcpActiveReplayAtCursor.activeOutcome
      (tcpActiveReplayAtCursor_with_network extract hooks keepStackReady exactLowerQuiet))
    cursor returned

/-- Addressed UDP-idle fallback: when UDP runs first and returns `.Nothing`,
`udp_turn_with_addressed_replay` commits the idle UDP writeback into an
`EgressCursor.exact` carrying `UdpNetworkLiveEgressPoint`, and
`tcp_turn_with_network_history` replays the fallback TCP turn. -/
theorem tcp_turn_after_addressed_udp_idle_with_network
    {isIp changed changed1 marked : Bool}
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {ready mid after : State} {went : iface.Went}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)))
    (udpReplay : UdpStepOutcomeAtCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))
      isIp dev0)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 ready)
    (udpIdle : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets true changed =
      ok (.Nothing, mid.ifaceState, mid.dev, mid.sockets, changed1))
    (tcpFallback : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp mid.ifaceState now
      mid.dev mid.sockets false changed1 =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  have hUdp := udp_turn_with_addressed_replay udpReplay cursor udpIdle
  exact tcp_turn_with_network_history scheduleLift extract hooks keepStackReady exactLowerQuiet
    (hUdp.exactCursor (fun impossible => nomatch impossible)) tcpFallback

/-- Active `InterfaceOf.tcp_step` replay over direct `TcpFallbackPrep`
(covering all four combinations `ofExactSkipped`, `ofExactUdpIdle`,
`ofAfterLowerSkipped`, and `ofAfterLowerUdpIdle`):
- `before` anchors the settled `PollReach` (and remains pinned at `.Retry`);
- `readyPt` supplies the post-idle-lower intermediate Link/IP `ChainInv` and
  `stackReady`;
- `PrefixUdp` transfers across `idleUdp` via `prefixUdp_of_prepare_none`. -/
theorem tcp_fallback_step_with_network_history
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before readyPt : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (udpRows : RowsLawful UdpRows)
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (beforeReach : PollReach tcp udp api initial before.joined)
    (readyLive : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) readyPt)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (readyIface : readyPt.concrete.ifaceState = nativeStart.ifaceState)
    (readyDev : readyPt.concrete.dev = nativeStart.dev)
    (readyTcp : readyPt.concrete.sockets.tcp = nativeStart.sockets.tcp)
    (readyUdpCount : nativeStart.sockets.udp.count = readyPt.concrete.sockets.udp.count)
    (readyUdpSame : readyPt.concrete.sockets.udp.udp = before.concrete.sockets.udp.udp)
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        out.ifaceState out.dev out.sockets control joined ∧
      UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
        ⟨out, control, joined⟩ ∧
      (went ≠ .Retry → PollReach tcp udp api initial joined) := by
  have hTcpSame : readyPt.concrete.sockets.tcp.host = before.concrete.sockets.tcp.host :=
    (congrArg (fun ts => ts.host) readyTcp).trans prep.tcpSame
  have hNativeLive : TcpStepLiveAt driver now isIp Rel₃ Rel₂ Rel₁ nativeStart :=
    tcpStepLiveAt_of_fallback_native extract hooks beforeReach prep.beforeRelated
      readyLive.1.1 readyLive.2 hTcpSame readyIface readyDev readyTcp
  obtain ⟨control, joined, ops, replayed⟩ := tcp_active_step_by_rows
    (before := before) (nativeStart := nativeStart) (networkPending := networkPending)
    (idleUdp := idleUdp) hooks.toTcpStepSpecs hNativeLive prep.beforeRelated
    prep.turnEq prep.clockEq prep.deviceEq prep.facadeEq prep.tcpSame
    (fun _ => prep.udpIdle) (by rw [prep.udpFirst]; exact prep.udpWrite) prep.quiet active returned
  have hNativeUdp : PrefixUdp Udp nativeStart.sockets.udp.count nativeStart.sockets.udp.udp := by
    rw [readyUdpCount, prep.udpWrite]
    exact prefixUdp_of_prepare_none udpRows (readyUdpSame ▸ readyLive.1.2) prep.udpIdle
  have hStackEq : nativeStart.ifaceState.stack = readyPt.concrete.ifaceState.stack :=
    congrArg (fun ifaceState => ifaceState.stack) readyIface.symm
  obtain ⟨hOutLive, hOutReach⟩ := tcp_step_fallback_active_keeps_udpNetworkLive
    extract keepStackReady beforeReach readyLive.1.1 readyLive.2 hStackEq hNativeUdp
    active replayed returned
  exact ⟨control, joined, ops, replayed, hOutLive, hOutReach⟩

/-- Full `InterfaceOf.tcp_turn` replay over direct `TcpFallbackPrep` into
`TurnHistoryOutcome` for `UdpNetworkLiveEgressPoint`:
- active first step via `tcp_fallback_step_with_network_history`;
- idle first step closed as a quiet pair via `egress_complete_idle_pair` +
  `Reach.prepare` + `extract`;
- continuing burst steps carry the quiet native network prepare established
  by the first `.Sent` and preserved by each subsequent `.Sent`. -/
theorem tcp_fallback_turn_with_network_history
    {isIp changed marked : Bool}
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {ops0 : List (FrameOp D)}
    {before readyPt : Point} {nativeStart after : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (udpRows : RowsLawful UdpRows)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (firstSentQuiet : ∀ {s : iface.InterfaceOf R MB} {dev : D} {set : Sockets},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now nativeStart.dev
        nativeStart.sockets = ok (.Sent, s, dev, set) → NetworkPrepareQuiet s.stack)
    (keepSentQuiet : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (.Sent, s', dev', set') →
      NetworkPrepareQuiet s.stack → NetworkPrepareQuiet s'.stack)
    (beforeReach : PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial before.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 nativeStart.dev)
    (readyLive : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) readyPt)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (readyIface : readyPt.concrete.ifaceState = nativeStart.ifaceState)
    (readyDev : readyPt.concrete.dev = nativeStart.dev)
    (readyTcp : readyPt.concrete.sockets.tcp = nativeStart.sockets.tcp)
    (readyUdpCount : nativeStart.sockets.udp.count = readyPt.concrete.sockets.udp.count)
    (readyUdpSame : readyPt.concrete.sockets.udp.udp = before.concrete.sockets.udp.udp)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets false changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  let api := pollAddressedTransportApi (R := R) (MB := MB) tcp udp base
  let inv := UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
  have hBeforeTx : TxDeviceTrace driver now dev0 ops0 before.concrete.dev := prep.deviceEq ▸ tx
  refine tcp_turn_of_replay (api := api) (initial := initial) (inv := inv) (dev0 := dev0)
    liveTcpWakeInv_udpNetworkLive liveTcpDoneInv_udpNetworkLive ?_ ?_ ?_ returned
  · intro out w active step
    obtain ⟨control, joined, _, replayed, hOutLive, _⟩ :=
      tcp_fallback_step_with_network_history udpRows extract hooks keepStackReady beforeReach
        readyLive prep readyIface readyDev readyTcp readyUdpCount readyUdpSame active step
    exact turnHistoryOutcome_of_turnStepJoined (before := before) (after := ⟨out, control, joined⟩)
      beforeReach hBeforeTx replayed
      (fun _ => (tcp_step_keeps_udp isIp driver tcp udp step).2.trans prep.clockEq)
      (fun impossible => (active impossible).elim) hOutLive
  · intro idleTcp tcpDone _ hTcpIdle hDone
    let idleSockets := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := idleTcp } }
    let idleControl : Control :=
      { before.control with networkPending := networkPending, transportPending := .Nothing }
    let idlePt : Point := ⟨{ nativeStart with sockets := idleSockets }, idleControl, before.joined⟩
    have hBeforeLower : before.joined.lower =
        (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower := by
      simpa only [withTcpRows] using congrArg (fun j : Layers => j.lower) prep.beforeRelated.2
    have hLowerIdle : StackDriven.Prepare.chainPrepare R MB before.joined.lower
        before.concrete.ifaceState.stack.last_now =
        ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip,
          networkPending⟩) := by
      rw [hBeforeLower, ← prep.clockEq]
      exact prep.quiet
    have hTcpIdleBefore : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
        before.concrete.ifaceState.stack.last_now = ok (none, idleTcp) := by
      rw [← prep.tcpSame, ← prep.clockEq]
      exact hTcpIdle
    have hUdpIdleBefore : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
        before.concrete.ifaceState.stack.last_now = ok (none, idleSockets.udp.udp) := by
      rw [← prep.clockEq]
      simpa only [idleSockets, prep.udpWrite] using prep.udpIdle
    obtain ⟨joined', hPrep, hRel'⟩ := egress_complete_idle_pair (before := before) (after := idlePt)
      hooks.rowsLaw prep.beforeRelated hLowerIdle prep.turnEq hTcpIdleBefore hUdpIdleBefore
    have hReach' : PollReach tcp udp api initial joined' := Reach.prepare beforeReach hPrep
    have hNet' : NetworkChainHistory Rel₁ Rel₂ joined'.lower :=
      networkChainHistory_of_layerStatesLive (extract hReach')
    have hStack' : stackReady nativeStart.ifaceState.stack := by
      have hStackEq : readyPt.concrete.ifaceState.stack = nativeStart.ifaceState.stack :=
        congrArg (fun s => s.stack) readyIface
      exact hStackEq ▸ readyLive.2.2
    have hUdp' : PrefixUdp Udp idleSockets.udp.count idleSockets.udp.udp := by
      change PrefixUdp Udp nativeStart.sockets.udp.count nativeStart.sockets.udp.udp
      rw [readyUdpCount, prep.udpWrite]
      exact prefixUdp_of_prepare_none udpRows (readyUdpSame ▸ readyLive.1.2) prep.udpIdle
    let midPt : Point := ⟨{ nativeStart with sockets := idleSockets }, idleControl, joined'⟩
    have hMidLive : inv midPt := ⟨⟨hRel', hUdp'⟩, ⟨hNet', hStack'⟩⟩
    have hDoneLive : inv { midPt with concrete := { midPt.concrete with sockets :=
        { midPt.concrete.sockets with tcp := tcpDone } } } :=
      liveTcpDoneInv_udpNetworkLive midPt false tcpDone hMidLive hDone
    exact .settled (fun impossible => nomatch impossible)
      (pt := { midPt with concrete := { midPt.concrete with sockets :=
        { midPt.concrete.sockets with tcp := tcpDone } } })
      hReach' tx hDoneLive
  · intro _ _ _ _ _ _ _ _ _ _ first run pt _ _ same reach txPt livePt _ _ done output
    have replay {pt' : Point} {out' : State} {w' : iface.Went} {ops' : List (FrameOp D)}
        (reach' : PollReach tcp udp api initial pt'.joined)
        (tx' : TxDeviceTrace driver now dev0 ops' pt'.concrete.dev) (live' : inv pt')
        (quiet : NetworkPrepareQuiet pt'.concrete.ifaceState.stack) (active' : w' ≠ .Nothing)
        (step' : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp pt'.concrete.ifaceState now
          pt'.concrete.dev pt'.concrete.sockets = ok (w', out'.toTuple)) :=
      ((networkPrepareQuiet_iff pt'.concrete.ifaceState.stack pt'.control.networkPending).mp quiet).elim
        (fun _ quiet' => tcp_active_exact_with_network (fun p t => choose_tcp_reaches_of_addressed_transport_api p t)
          extract hooks keepStackReady reach' tx' live' quiet' active' step')
    refine tcp_turn_run_tail_of_guard liveTcpWakeInv_udpNetworkLive liveTcpDoneInv_udpNetworkLive
      (fun _ => NetworkPrepareQuiet) keepSentQuiet ?_ ?_ run (pt := pt)
      same reach txPt livePt (firstSentQuiet first) done output
    · intro pt' out' w' _ reach' tx' live' quiet active' step'
      obtain ⟨selected, _, control, joined, _, reached, trace, clock, witness, kept⟩ :=
        replay reach' tx' live' quiet active' step'
      exact turnHistoryOutcome_of_turnStepJoined (before := selected) (after := ⟨out', control, joined⟩)
        reached trace witness (fun _ => (tcp_step_keeps_udp isIp driver tcp udp step').2.trans clock.symm)
        (fun impossible => (active' impossible).elim) kept
    · intro pt' _ _ _ _ reach' tx' live' _ hIdle' hDone'
      exact terminal_tcp_idle_of_addressed_transport_api scheduleLift hooks.rowsLaw
        (fun _ h => h.1.1) tcpIdleInv_udpNetworkLive liveTcpDoneInv_udpNetworkLive
        (.exact reach' tx' live') hIdle' hDone'

/-- Direct consumer compatibility check: supplies `tcpActive` to
`PollEntryAddressedConfig.egress_history_of_addressed_config_with_network`
for `NetworkReadyHistory Rel₁ Rel₂ stackReady`. -/
theorem egress_history_of_addressed_config_with_tcp_network
    {deviceMtu : U32} {isIp udpEmpty tcpIdle : Bool}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (udpRows : RowsLawful UdpRows)
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (stackExpires : StackReadyExpires stackReady)
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)))
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let next : Point := ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev },
          control, joined⟩
        LowerCall driver now Tcp Udp point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
        NetworkReadyHistory Rel₁ Rel₂ stackReady stack joined.lower)
    (udpReplay : ∀ {dev0 : D}, UdpStepOutcomeAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle
      (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) :=
  egress_history_of_addressed_config_with_network hooks.rowsLaw udpRows
    (networkExpires_of_ready bundle.expires₂ stackExpires) lower
    (fun {_} => TcpActiveReplayAtCursor.activeOutcome
      (tcpActiveReplayAtCursor_of_addressed_config_with_network extract hooks keepStackReady exactLowerQuiet))
    udpReplay

end ActiveTcpNetworkHistory

#print axioms udpIdleInv_udpNetworkLive
#print axioms tcpIdleInv_udpNetworkLive
#print axioms liveTcpWakeInv_udpNetworkLive
#print axioms liveTcpDoneInv_udpNetworkLive
#print axioms tcp_active_after_lower_idle_with_network
#print axioms tcp_active_exact_with_network
#print axioms tcp_sent_outcome_at_cursor_with_network
#print axioms tcp_sent_outcome_at_cursor_of_addressed_config
#print axioms tcpActiveReplayAtCursor_with_network
#print axioms tcpActiveReplayAtCursor_with_network_lowerReady
#print axioms tcpActiveReplayAtCursor_of_addressed_config_with_network
#print axioms tcpActiveReplayAtCursor_of_configured_transport_with_network
#print axioms tcp_turn_with_network_history
#print axioms tcp_turn_after_addressed_udp_idle_with_network
#print axioms tcp_fallback_step_with_network_history
#print axioms tcp_fallback_turn_with_network_history
#print axioms egress_history_of_addressed_config_with_tcp_network

end StackGlue.Poll
