import StackProofs.Top.Glue.PollNetworkExpires
import StackProofs.Top.Glue.PollUdpActiveNetworkLeaves
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! Active UDP cursor replay and network-history output receipts for
`UdpNetworkLiveEgressPoint` and `UdpStepOutcomeAtCursor`.

Supplies the active UDP turn's exact output network history for
`PollEntryAddressedConfig.egress_history_of_addressed_config_with_network`
across `EgressCursor.exact`, `EgressCursor.afterLowerIdle`, and addressed
TCP-idle fallback (`TcpFirstNothingFallback`), plus direct `UdpPrepareStart`
active replay connecting to `UdpStepReplay.with_socket_live`.

Local cursor strengthening (zero edits to `PollUdpTransportChoice.lean`):
`UdpStepOutcomeAtCursor` itself retains both `cursor` and the exact native
`InterfaceOf.udp_step` call, whereas the wrapper helpers
`udp_step_outcome_at_cursor` and `udp_step_of_addressed_transports` drop
`PollReach`, the post-idle ready point `post`, the native `udp_step` equation,
and `went ≠ .Nothing`. `udp_step_outcome_at_cursor_of_ready_step` preserves
all four locally while keeping `afterLowerIdle` unconditional (requiring a
quiet lower prepare witness only on `EgressCursor.exact`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets (Frame)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (linkTakes ipTakes networkTakes transportsTakes)
open StackEffect.Tx (ipMem)
open StackIpTold (ipLessonCall)

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveNetworkHistory

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : Frame U32 → Nat → Prop}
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
local notation "TransportOps" => transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-! ## Section 1: Socket-readiness and idle framing on `UdpNetworkLiveEgressPoint` -/

/-- An idle UDP prepare leaves the native stack and joined lower chain unchanged
and preserves `PrefixUdp` under `RowsLawful UdpRows`. -/
theorem udpActive_udpIdleInv_udpNetworkLive
    {networkLive : Stack R MB → Network R MB → Prop}
    (udpRows : RowsLawful UdpRows) :
    UdpIdleInv (D := D) tcp udp (UdpNetworkLiveEgressPoint tcp udp networkLive)
      (UdpNetworkLiveEgressPoint tcp udp networkLive) := by
  intro p written joined' live prepared sameLower _ _ related
  exact ⟨⟨related, prefixUdp_of_prepare_none udpRows live.1.2 prepared⟩, sameLower.symm ▸ live.2⟩

/-- An idle TCP prepare leaves the native stack, UDP socket table, and joined
lower chain unchanged, preserving `UdpNetworkLiveEgressPoint`. -/
theorem udpActive_tcpIdleInv_udpNetworkLive
    {networkLive : Stack R MB → Network R MB → Prop} :
    TcpIdleInv (D := D) tcp (UdpNetworkLiveEgressPoint tcp udp networkLive)
      (UdpNetworkLiveEgressPoint tcp udp networkLive) := by
  intro p written joined' live _ sameLower _ _ related
  exact ⟨⟨related, live.1.2⟩, sameLower.symm ▸ live.2⟩

/-- TCP `egress_done` bookkeeping leaves the native stack, UDP socket table,
and joined lower chain unchanged, preserving `UdpNetworkLiveEgressPoint`. -/
theorem udpActive_liveTcpDoneInv_udpNetworkLive
    {networkLive : Stack R MB → Network R MB → Prop} :
    LiveTcpDoneInv (D := D) tcp (UdpNetworkLiveEgressPoint tcp udp networkLive) := by
  intro _ _ _ live done
  exact ⟨⟨(egress_done_keeps_relatedByRows_point live.1.1 done).2, live.1.2⟩, live.2⟩

/-! ## Section 2: Smallest local strengthened cursor builder -/

/-- Local strengthening of `PollUdpTransportChoice.udp_step_outcome_at_cursor`
(zero edits to existing files): retains `PollReach` on `before`, the actual
ready point `readyPt` (which is `post` on `afterLowerIdle` and `pt` on `exact`)
with `inv readyPt`, the `UdpLowerStart`, `went ≠ .Nothing`, and the native
`InterfaceOf.udp_step` equation for every active step, while collapsing idle
`.Nothing` via `egress_idle_cursor_exact_of_schedule` +
`terminal_udp_idle_tcp_skipped`. -/
theorem udp_step_outcome_at_cursor_of_ready_step
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {isIp : Bool} {dev0 : D}
    (embed : ∀ {before after},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst scheduler)
        before after →
      PollReach tcp udp (chainTransportIdleApi tcp udp base) before after)
    (related : ∀ pt : Point, inv pt →
      RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (quietAt : ∀ pt : Point,
      PollReach tcp udp (chainTransportIdleApi tcp udp base) initial pt.joined →
      inv pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩))
    (activeStep : ∀ {before readyPt : Point} {after : State} {went : iface.Went}
        {ops : List (FrameOp D)} {pending : layer.Pending (Frame U32)},
      PollReach tcp udp (chainTransportIdleApi tcp udp base) initial before.joined →
      TxDeviceTrace driver now dev0 ops readyPt.concrete.dev →
      inv before →
      inv readyPt →
      UdpLowerStart before readyPt.concrete pending →
      went ≠ .Nothing →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp readyPt.concrete.ifaceState now
        readyPt.concrete.dev readyPt.concrete.sockets = ok (went, after.toTuple) →
      TurnHistoryOutcome driver now tcp udp (chainTransportIdleApi tcp udp base) initial inv dev0
        went after)
    (invIdle : UdpIdleInv tcp udp inv inv) :
    UdpStepOutcomeAtCursor driver now tcp udp (chainTransportIdleApi tcp udp base)
      initial inv isIp dev0 := by
  intro ready after went cursor step
  by_cases empty : went = .Nothing
  · subst went
    obtain ⟨point, _, rfl, reached, tx, live⟩ := egress_idle_cursor_exact_of_schedule embed cursor
    exact terminal_udp_idle_tcp_skipped (related point live) invIdle reached tx live step
  · cases cursor with
    | @exact point ops reached tx live =>
      obtain ⟨pending, quiet⟩ := quietAt point reached live
      exact activeStep reached tx live live (UdpLowerStart.of_exact quiet) empty step
    | @afterLowerIdle before post ops reached tx idle socketsEq ifaceEq liveBefore livePost =>
      have lower := UdpLowerStart.of_idle (related before liveBefore) (related post livePost)
        idle socketsEq ifaceEq
      exact activeStep reached tx liveBefore livePost lower empty step

/-! ## Section 3: Active UDP cursor replay (`afterLowerIdle`, `exact`, and `UdpStepOutcomeAtCursor`) -/

/-- **Unconditional** (zero `exactLowerQuiet` premise) `InterfaceOf.udp_step`
replay from an `afterLowerIdle` cursor (`before` -> `post`):
- On `went = .Nothing`: collapses the idle lower step via
  `egress_idle_cursor_exact_of_schedule` and replays the idle UDP writeback.
- On active `.Sent`/`.Full`/`.Retry`: anchors settled reach and locally
  selected `.Second` preference on `before.chooseTransport .Second`, while
  reading the post-idle Link/IP `ChainInv`, `stackReady`, bare-IP `Own`, and
  `.Retry`'s `TransportRetryNetworkWrite` input directly from `post`. -/
theorem udp_step_after_lower_idle_with_network
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D} {ops : List (FrameOp D)}
    {before post : Point} {after : State} {went : iface.Went}
    (scheduleLift : ∀ {s₀ s₁},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst scheduler) s₀ s₁ →
      PollReach tcp udp base s₀ s₁)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (reachBefore : PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial before.joined)
    (txPost : TxDeviceTrace driver now dev0 ops post.concrete.dev)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before .Nothing none post)
    (socketsEq : post.concrete.sockets = before.concrete.sockets)
    (ifaceEq : post.concrete.ifaceState =
      { before.concrete.ifaceState with stack := post.concrete.ifaceState.stack })
    (liveBefore : UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) before)
    (livePost : UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) post)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp post.concrete.ifaceState now
      post.concrete.dev post.concrete.sockets = ok (went, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  by_cases empty : went = .Nothing
  · subst went
    have cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
        (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
        dev0 post.concrete :=
      .afterLowerIdle reachBefore txPost idle socketsEq ifaceEq liveBefore livePost
    obtain ⟨point, _, eqState, reached, tx, live⟩ :=
      egress_idle_cursor_exact_of_schedule (fun ran => with_addressed_transport_api (scheduleLift ran)) cursor
    exact terminal_udp_idle_tcp_skipped live.1.1 (udpActive_udpIdleInv_udpNetworkLive hooks.udpRows)
      reached (eqState ▸ tx) live (eqState ▸ step)
  · have lower := UdpLowerStart.of_idle liveBefore.1.1 livePost.1.1 idle socketsEq ifaceEq
    have hPostLower : post.joined.lower =
        ⟨post.concrete.ifaceState.stack.link, post.concrete.ifaceState.stack.ip,
          post.control.networkPending⟩ :=
      congrArg (fun j : Layers => j.lower) livePost.1.1.2
    have hReadyNet : UdpNetworkReadyHistory Rel₁ Rel₂ stackReady post.concrete.ifaceState.stack
        ⟨post.concrete.ifaceState.stack.link, post.concrete.ifaceState.stack.ip,
          post.control.networkPending⟩ :=
      ⟨hPostLower ▸ livePost.2.1, livePost.2.2⟩
    exact udp_step_active_keeps_udpNetworkLive hooks keepStackReady extract
      (choose_udp_reaches_of_addressed_transport_api (base := base))
      liveBefore.1.1 reachBefore txPost lower livePost.1.2 hReadyNet empty step

/-- `InterfaceOf.udp_step` replay from an `EgressCursor.exact pt` point given a
quiet lower prepare witness at `pt` (covering multi-datagram UDP bursts after
`.Sent` and addressed TCP-idle fallback `idle.exactCursor`). -/
theorem udp_step_exact_with_network
    {Q A : Type} {base : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D} {ops : List (FrameOp D)}
    {pt : Point} {after : State} {went : iface.Went}
    {pending : layer.Pending (Frame U32)}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (reach : PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 ops pt.concrete.dev)
    (live : UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) pt)
    (quiet : (networkTakes R MB).LayerInst.prepare
      (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
      pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩))
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp pt.concrete.ifaceState now
      pt.concrete.dev pt.concrete.sockets = ok (went, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  by_cases empty : went = .Nothing
  · subst went
    exact terminal_udp_idle_tcp_skipped live.1.1 (udpActive_udpIdleInv_udpNetworkLive hooks.udpRows)
      reach tx live step
  · have lower := UdpLowerStart.of_exact quiet
    have hPtLower : pt.joined.lower =
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower := by
      simpa only [withTcpRows] using congrArg (fun j : Layers => j.lower) live.1.1.2
    have hPrepared : (networkTakes R MB).LayerInst.prepare pt.joined.lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩) := by
      rw [hPtLower]; exact quiet
    have hAtReady := layerStatesLive_of_lower_idle_prepare (extract reach) hPrepared
    have hReadyNet : UdpNetworkReadyHistory Rel₁ Rel₂ stackReady pt.concrete.ifaceState.stack
        ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩ :=
      ⟨udpNetworkChainHistory_of_layerStatesLive hAtReady, live.2.2⟩
    exact udp_step_active_keeps_udpNetworkLive hooks keepStackReady extract
      (choose_udp_reaches_of_addressed_transport_api (base := base))
      live.1.1 reach tx lower live.1.2 hReadyNet empty step

/-- Construct `UdpStepOutcomeAtCursor` for `UdpNetworkLiveEgressPoint` under
`pollAddressedTransportApi`: `afterLowerIdle` is unconditional, while
`exactLowerQuiet` is requested only at `EgressCursor.exact` points. -/
theorem udpStepOutcomeAtCursor_with_network
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D}
    (scheduleLift : ∀ {s₀ s₁},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst scheduler) s₀ s₁ →
      PollReach tcp udp base s₀ s₁)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (exactLowerQuiet : ∀ pt : Point,
      PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial pt.joined →
      UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩)) :
    UdpStepOutcomeAtCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      isIp dev0 := by
  refine udp_step_outcome_at_cursor_of_ready_step
    (fun ran => with_addressed_transport_api (scheduleLift ran))
    (fun _ live => live.1.1) exactLowerQuiet ?_
    (udpActive_udpIdleInv_udpNetworkLive hooks.udpRows)
  intro before readyPt after went ops pending reachBefore txReady liveBefore liveReady lower active step
  have hBeforeLower : before.joined.lower =
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower := by
    simpa only [withTcpRows] using congrArg (fun j : Layers => j.lower) liveBefore.1.1.2
  have hPrepared : (networkTakes R MB).LayerInst.prepare before.joined.lower
      readyPt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨readyPt.concrete.ifaceState.stack.link, readyPt.concrete.ifaceState.stack.ip, pending⟩) := by
    rw [hBeforeLower]; exact lower.lower
  have hAtReady := layerStatesLive_of_lower_idle_prepare (extract reachBefore) hPrepared
  have hReadyNet : UdpNetworkReadyHistory Rel₁ Rel₂ stackReady readyPt.concrete.ifaceState.stack
      ⟨readyPt.concrete.ifaceState.stack.link, readyPt.concrete.ifaceState.stack.ip, pending⟩ :=
    ⟨udpNetworkChainHistory_of_layerStatesLive hAtReady, liveReady.2.2⟩
  exact udp_step_active_keeps_udpNetworkLive hooks keepStackReady extract
    (choose_udp_reaches_of_addressed_transport_api (base := base))
    liveBefore.1.1 reachBefore txReady lower liveReady.1.2 hReadyNet active step

/-- Settle a successful native UDP send through the scheduler after consuming
any lower writeback already recorded by the cursor. -/
theorem udp_sent_outcome_at_cursor_with_network
    {Q A : Type} {base : Api Layers Q A}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D} {start after : State}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst (chainApi (pairApi a₃ a₄))) before after →
      PollReach tcp udp base before after)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 start)
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (.Sent, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 .Sent after := by
  obtain ⟨point, _, rfl, reached, tx, live⟩ :=
    egress_idle_cursor_exact_of_schedule (fun ran => with_addressed_transport_api (scheduleLift ran)) cursor
  let selected := point.chooseTransport .Second
  have selectedReach : PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial selected.joined :=
    reached.append (choose_udp_reaches_of_addressed_transport_api point.joined point.concrete.ifaceState.stack.last_now)
  have selectedRelated : RelatedByRows TcpRows selected.concrete.ifaceState selected.concrete.sockets
      selected.control selected.joined := live.1.1.chooseTransport .Second
  have existsOffer : ∃ unit next,
      (StackGlue.udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare point.concrete.sockets.udp.udp
        point.concrete.ifaceState.stack.last_now = ok (some unit, next) := by
    cases isIp with
    | true =>
      obtain ⟨unit, _, _, next, _, _, _, offered, _⟩ := udp_ip_step_sent_operations driver tcp udp returned
      exact ⟨unit, next, offered⟩
    | false =>
      obtain ⟨unit, _, _, _, _, _, next, _, _, _, offered, _⟩ := udp_eth_step_sent_operations driver tcp udp returned
      exact ⟨unit, next, offered⟩
  obtain ⟨_, _, offered⟩ := existsOffer
  have sent : iface.egress.InterfaceOf.udp_step isIp driver tcp udp selected.concrete.ifaceState now
      selected.concrete.dev selected.concrete.sockets = ok (.Sent, after.toTuple) :=
    (udp_step_with_preferred_turn (ready := point.concrete) isIp offered).trans returned
  obtain ⟨⟨linkLog, linkHistory, linkLive⟩, ⟨ipLog, ipHistory, ipLive⟩⟩ :=
    link_ip_live_of_udpNetworkChainHistory live.1.1 live.2.1
  have medium := hooks.linkMedium linkLive
  have payloadFits (bare : isIp = true) := hooks.ipPayloadFits bare ipLive
  have ipOwn (bare : isIp = true) : StackDriven.Own
      (⟨selected.concrete.ifaceState.stack,
        ⟨selected.concrete.sockets.tcp.host, selected.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State R MB TM B G C O UM U P Rows Addr) := by
    have native := own_of_udp_ready_point (ready := point.concrete) hooks live.2.2
      ⟨linkLog, linkHistory, linkLive⟩ ⟨ipLog, ipHistory, ipLive⟩ bare
    exact ⟨native.link_due, native.link_clock, native.ip_fits_link, native.ip_clock⟩
  have coherent (ethernet : isIp = false) :=
    hooks.coherent (by simpa only [ethernet, Bool.false_eq_true, ↓reduceIte] using medium) linkLive
  obtain ⟨joined, _, added, postLive, postRelated, device⟩ :=
    udp_sent_replay_by_rows (point := selected) (extract selectedReach) selectedRelated rfl medium
      ipOwn payloadFits coherent (deviceTransmitExact_of_exactTxGrant _ hooks.exactTx) sent
  have udpKept := udp_step_keeps_prefixUdp hooks.udpRows live.1.2 returned
  have stackKept := keepStackReady (by intro impossible; cases impossible) live.2.2 returned
  exact .settled (pt := ⟨after, { selected.control with transportPending := .Nothing }, joined⟩)
    (by intro impossible; cases impossible) (selectedReach.append (with_addressed_transport_api (scheduleLift added)))
    (tx.append device) ⟨⟨postRelated, udpKept⟩, ⟨udpNetworkChainHistory_of_layerStatesLive postLive, stackKept⟩⟩

/-- Specialization of `udpStepOutcomeAtCursor_with_network` to
`UdpLowerStackReadyUnderMax`, taking only pure `LowerStackReady` preservation
on active `InterfaceOf.udp_step` (independent of Lane 18). -/
theorem udpStepOutcomeAtCursor_with_network_lowerReady
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {dev0 : D}
    (scheduleLift : ∀ {s₀ s₁},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst scheduler) s₀ s₁ →
      PollReach tcp udp base s₀ s₁)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp (UdpLowerStackReadyUnderMax (R := R) (MB := MB)))
    (keepLowerReady : UdpStepKeepsStackReady isIp driver tcp udp now (LowerStackReady (R := R) (MB := MB)))
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (exactLowerQuiet : ∀ pt : Point,
      PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial pt.joined →
      UdpNetworkLiveEgressPoint tcp udp
        (UdpNetworkReadyHistory Rel₁ Rel₂ (UdpLowerStackReadyUnderMax (R := R) (MB := MB))) pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩)) :
    UdpStepOutcomeAtCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp
        (UdpNetworkReadyHistory Rel₁ Rel₂ (UdpLowerStackReadyUnderMax (R := R) (MB := MB))))
      isIp dev0 :=
  udpStepOutcomeAtCursor_with_network scheduleLift hooks
    (udpStepKeepsLowerReadyUnderMax_of_lowerReady keepLowerReady) extract exactLowerQuiet

/-- Specialization of `udpStepOutcomeAtCursor_with_network` to
`openPollAddressedConfigApi`, matching the `udpReplay` parameter of
`PollEntryAddressedConfig.egress_history_of_addressed_config_with_network` 1-to-1. -/
theorem udpStepOutcomeAtCursor_of_addressed_config_with_network
    {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (exactLowerQuiet : ∀ pt : Point,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial pt.joined →
      UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩)) :
    UdpStepOutcomeAtCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      isIp dev0 :=
  udpStepOutcomeAtCursor_with_network
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
    (scheduler := pollUdpCallsApi udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu))
    (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
    hooks keepStackReady extract exactLowerQuiet

/-- Specialization of `udpStepOutcomeAtCursor_of_addressed_config_with_network`
that discharges `extract` directly from `layerStatesLive_of_reach_configured_transport`. -/
theorem udpStepOutcomeAtCursor_of_configured_transport_with_network
    {deviceMtu : U32} {event : Bool → E₂} {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    {rd₃' : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {Rel₃' : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {rd₄' : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {Rel₄' : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃' b₃ Rel₃' al₃ ev₃ r₄ rd₄' b₄ Rel₄' al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃' state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄' state log history))
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (exactLowerQuiet : ∀ pt : Point,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial pt.joined →
      UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩)) :
    UdpStepOutcomeAtCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      isIp dev0 := by
  have extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s := fun run => layerStatesLive_of_reach_configured_transport
        acquire tcpSync udpSync linkStep ipStep internalCall run
  intro ready after went cursor step
  cases went with
  | Sent =>
    exact udp_sent_outcome_at_cursor_with_network
      (fun run => run.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
      hooks keepStackReady extract cursor step
  | Nothing | Full | Retry =>
    exact udpStepOutcomeAtCursor_of_addressed_config_with_network hooks keepStackReady
      extract exactLowerQuiet cursor step

/-! ## Section 4: Full UDP turn, addressed TCP-idle fallback, and direct `UdpPrepareStart` replay -/

/-- Lift a full `InterfaceOf.udp_turn` burst from any `EgressCursor` (`exact`,
`afterLowerIdle`, or addressed TCP-idle fallback) into `TurnHistoryOutcome` for
`UdpNetworkLiveEgressPoint`. -/
theorem udp_turn_with_network_history
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp tcpDue changed marked : Bool} {stackReady : Stack R MB → Prop}
    {dev0 : D} {ready after : State} {went : iface.Went}
    (scheduleLift : ∀ {s₀ s₁},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst scheduler) s₀ s₁ →
      PollReach tcp udp base s₀ s₁)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (exactLowerQuiet : ∀ pt : Point,
      PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial pt.joined →
      UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩))
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 ready)
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets tcpDue changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after :=
  udp_turn_with_addressed_replay
    (udpStepOutcomeAtCursor_with_network scheduleLift hooks keepStackReady extract exactLowerQuiet)
    cursor returned

/-- Replay an addressed TCP-idle fallback (`TcpFirstNothingFallback.afterSent`
or `afterIdle`, covering both `exact` and `afterLowerIdle` cursors) through the
following `InterfaceOf.udp_turn` into `TurnHistoryOutcome` for
`UdpNetworkLiveEgressPoint`. -/
theorem udp_fallback_after_addressed_tcp_with_network
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp changed marked : Bool} {stackReady : Stack R MB → Prop}
    {dev0 : D} {ready mid after : State} {went : iface.Went}
    (scheduleLift : ∀ {s₀ s₁},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst scheduler) s₀ s₁ →
      PollReach tcp udp base s₀ s₁)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial s →
      LayerStatesLive bundle s)
    (exactLowerQuiet : ∀ pt : Point,
      PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial pt.joined →
      UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩))
    (handoff : TcpFirstNothingFallback driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 ready mid)
    (udpReturned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp mid.ifaceState now
      mid.dev mid.sockets false changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  have stepOutcome : UdpStepOutcomeAtCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0 :=
    udpStepOutcomeAtCursor_with_network scheduleLift hooks keepStackReady extract exactLowerQuiet
  apply udp_turn_with_addressed_replay stepOutcome ?_ udpReturned
  cases handoff with
  | afterSent same reach tx _ live =>
    cases same
    exact .exact reach tx live
  | afterIdle cursor idle done same =>
    subst mid
    exact (terminal_tcp_idle_of_addressed_transport_api scheduleLift hooks.tcpRows
      (fun _ live => live.1.1) udpActive_tcpIdleInv_udpNetworkLive
      udpActive_liveTcpDoneInv_udpNetworkLive cursor idle done).exactCursor
        (fun impossible => nomatch impossible)

/-- Direct active `InterfaceOf.udp_step` replay over `UdpPrepareStart` (covering
`UdpPrepareStart.of_exact_idle_tcp` and `UdpPrepareStart.of_lower_idle_tcp`,
where `ready` carries the native `egress_done` TCP writeback directly before
collapsing idle TCP into `PollReach`). -/
theorem udp_fallback_step_from_prepareStart_with_network
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop} {dev0 : D} {ops0 : List (FrameOp D)}
    {before : Point} {ready after : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {pending : layer.Pending (Frame U32)}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (liveBefore : UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) before)
    (reachBefore : PollReach tcp udp api initial before.joined)
    (txReady : TxDeviceTrace driver now dev0 ops0 ready.dev)
    (start : UdpPrepareStart (tcp := tcp) before ready idleTcp pending)
    (readyPrefixUdp : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst
      ready.sockets.udp.count ready.sockets.udp.udp)
    (hReadyStack : stackReady ready.ifaceState.stack)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp api initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady))
      dev0 went after := by
  have hBeforeLower : before.joined.lower =
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower := by
    simpa only [withTcpRows] using congrArg (fun j : Layers => j.lower) liveBefore.1.1.2
  have hPrepared : (networkTakes R MB).LayerInst.prepare before.joined.lower
      ready.ifaceState.stack.last_now =
      ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩) := by
    rw [hBeforeLower]; exact start.lower
  have hAtReady := layerStatesLive_of_lower_idle_prepare (extract reachBefore) hPrepared
  have hReadyNet : UdpNetworkReadyHistory Rel₁ Rel₂ stackReady ready.ifaceState.stack
      ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩ :=
    ⟨udpNetworkChainHistory_of_layerStatesLive hAtReady, hReadyStack⟩
  exact udp_step_fallback_active_keeps_udpNetworkLive hooks keepStackReady extract
    liveBefore.1.1 reachBefore txReady start readyPrefixUdp hReadyNet active step

/-- Active `UdpStepReplay` over any `UdpPrepareStart` combined directly with
`udpStepReplay_with_socket_live_of_rows` (reusing `UdpStepReplay.with_socket_live`),
carrying both `ConcreteSocketsReady` and `UdpNetworkReadyHistory` on output. -/
theorem udpStepReplay_active_of_prepareStart_with_network
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {before : Point} {ready : State}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {pending : layer.Pending (Frame U32)}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (reachBefore : PollReach tcp udp api initial before.joined)
    (start : UdpPrepareStart (tcp := tcp) before ready idleTcp pending)
    (readySockets : ConcreteSocketsReady tcp udp ready)
    (hReadyStack : stackReady ready.ifaceState.stack) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp) api
      (fun p => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) p ∧
        UdpNetworkReadyHistory Rel₁ Rel₂ stackReady p.concrete.ifaceState.stack p.joined.lower)
      isIp true before ready := by
  have hReplay : UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp) api
      (fun p => UdpNetworkReadyHistory Rel₁ Rel₂ stackReady p.concrete.ifaceState.stack p.joined.lower)
      isIp true before ready := by
    intro after went selected step
    have active : went ≠ .Nothing := selected.resolve_right (fun h => by cases h)
    have liveBefore := extract reachBefore
    have hBeforeLower : before.joined.lower =
        (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower := by
      simpa only [withTcpRows] using congrArg (fun j : Layers => j.lower) related.2
    have hPrepared : (networkTakes R MB).LayerInst.prepare before.joined.lower
        ready.ifaceState.stack.last_now =
        ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩) := by
      rw [hBeforeLower]; exact start.lower
    have hAtReady := layerStatesLive_of_lower_idle_prepare liveBefore hPrepared
    have hReadyChain : UdpNetworkChainHistory Rel₁ Rel₂
        ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩ :=
      udpNetworkChainHistory_of_layerStatesLive hAtReady
    obtain ⟨control, joined, ops, matched⟩ :=
      udp_active_step_match_from_prepareStart hooks related liveBefore start hReadyStack active step
    have hAfterReady : stackReady after.ifaceState.stack :=
      keepStackReady active hReadyStack step
    have hAfterChain : UdpNetworkChainHistory Rel₁ Rel₂ joined.lower := by
      cases went with
      | Nothing => exact (active rfl).elim
      | Sent =>
        exact (udp_step_settled_networkChainHistory (after := ⟨after, control, joined⟩)
          extract reachBefore matched (Or.inl rfl)).2.2
      | Full =>
        exact (udp_step_settled_networkChainHistory (after := ⟨after, control, joined⟩)
          extract reachBefore matched (Or.inr rfl)).2.2
      | Retry =>
        exact udp_step_retry_networkChainHistory (bundle := bundle) (after := ⟨after, control, joined⟩)
          hReadyChain matched.post_related step
    exact ⟨control, joined, ops, matched, fun h => (active h).elim, hAfterChain, hAfterReady⟩
  intro after went
  exact udpStepReplay_with_socket_live_of_rows (driver := driver) (now := now) (api := api)
    (extra := fun p => UdpNetworkReadyHistory Rel₁ Rel₂ stackReady p.concrete.ifaceState.stack p.joined.lower)
    (before := before) (ready := ready) (isIp := isIp) (due := true)
    hooks.udpRows readySockets hReplay

/-! ## Section 5: Consumer compatibility check with `PollEntryAddressedConfig` -/

/-- Direct consumer compatibility check: instantiates
`PollEntryAddressedConfig.egress_history_of_addressed_config_with_network`
with `networkLive := UdpNetworkReadyHistory Rel₁ Rel₂ stackReady` and
`udpStepOutcomeAtCursor_of_addressed_config_with_network` without touching
`PollEntryAddressedConfig.lean`. -/
theorem egress_history_of_addressed_config_with_udp_network
    {deviceMtu : U32} {isIp udpEmpty tcpIdle : Bool} {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepStackReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (stackExpires : StackReadyExpires stackReady)
    (exactLowerQuiet : ∀ pt : Point,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial pt.joined →
      UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) pt →
      ∃ pending, (networkTakes R MB).LayerInst.prepare
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
        ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, pending⟩))
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady) point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let next : Point := ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev },
          control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
        UdpNetworkReadyHistory Rel₁ Rel₂ stackReady stack joined.lower)
    (tcpActive : ∀ {dev0 : D}, TcpActiveReplayAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle
      (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint tcp udp (UdpNetworkReadyHistory Rel₁ Rel₂ stackReady)) :=
  egress_history_of_addressed_config_with_network hooks.tcpRows hooks.udpRows
    (networkExpires_of_ready bundle.expires₂ stackExpires) lower
    (fun {dev0} => TcpActiveReplayAtCursor.activeOutcome (tcpActive (dev0 := dev0)))
    (udpStepOutcomeAtCursor_of_addressed_config_with_network hooks keepStackReady extract exactLowerQuiet)

end ActiveNetworkHistory

#print axioms udpActive_udpIdleInv_udpNetworkLive
#print axioms udpActive_tcpIdleInv_udpNetworkLive
#print axioms udpActive_liveTcpDoneInv_udpNetworkLive
#print axioms udp_step_outcome_at_cursor_of_ready_step
#print axioms udp_step_after_lower_idle_with_network
#print axioms udp_step_exact_with_network
#print axioms udpStepOutcomeAtCursor_with_network
#print axioms udp_sent_outcome_at_cursor_with_network
#print axioms udpStepOutcomeAtCursor_with_network_lowerReady
#print axioms udpStepOutcomeAtCursor_of_addressed_config_with_network
#print axioms udpStepOutcomeAtCursor_of_configured_transport_with_network
#print axioms udp_turn_with_network_history
#print axioms udp_fallback_after_addressed_tcp_with_network
#print axioms udp_fallback_step_from_prepareStart_with_network
#print axioms udpStepReplay_active_of_prepareStart_with_network
#print axioms egress_history_of_addressed_config_with_udp_network

end StackGlue.Poll
