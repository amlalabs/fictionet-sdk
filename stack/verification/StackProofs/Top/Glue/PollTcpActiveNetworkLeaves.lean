import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollAddressedTransportReplay
import StackProofs.Top.Glue.PollTcpEgressConcreteSteps
import StackProofs.Top.Glue.PollTcpRetryLive
import StackProofs.Top.Glue.PollLayerLiveHistoryCore
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Effect.Time.MaxInstantMs

/-! Per-step active TCP network-history leaves for `UdpNetworkLiveEgressPoint`
and `TcpActiveReplayAtCursor`:

1. Connected Link/IP `ChainInv` predicates (`NetworkChainHistory`,
   `NetworkReadyHistory`, `LowerStackReadyUnderMax`) cleanly compatible with
   `LowerStackReady` + Link/IP `ChainInv` while keeping `LowerStackReady`
   preservation a narrow native-step argument independent of Lane 18.
2. Ready-point extraction of `TcpStepLiveAt` making precise that after an
   initial lower-only prepare, the settled predecessor (`before`) supplies
   `PollReach` and `tcpLive` (under `RowsAgree` without `RowsExtensional`),
   while the native ready point (`ready`) supplies the intermediate Link/IP
   histories and stack readiness.
3. Exact output preservation for active `InterfaceOf.tcp_step` on both media:
   - `.Sent` and `.Full`: advances `PollReach` via `turn_transmit_reaches` and
     extracts Link/IP `ChainInv` through `LayerStatesLive`.
   - `.Retry`: preserves Link/IP `ChainInv` at the native intermediate point
     via `tcp_step_retry_network_write` and
     `TransportRetryNetworkWrite.keeps_network_history`, keeping reach on the
     prior settled point until the shared lower prepare.
   - UDP socket readiness (`PrefixUdp`) transfers directly via
     `tcp_step_keeps_udp` on every active step and fallback start. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (ipTakes linkTakes networkTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NetworkHistoryPredicates

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Connected Link/IP `ChainInv` on a joined lower network state. -/
def NetworkChainHistory {E₁ E₂ : Type}
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (network : Network R MB) : Prop :=
  ∃ history, ChainInv linkTakes (ipTakes R MB)
    (fun s h => ∃ log, Rel₁ s log h) (fun s h => ∃ log, Rel₂ s log h) network history

/-- The end of the overdue reassemblies keeps the connected Link/IP history. -/
theorem NetworkChainHistory.expire {E₁ E₂ : Type}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {network : Network R MB} {ip : StackDriven.IpState R MB} {tick : U64}
    (history : NetworkChainHistory Rel₁ Rel₂ network) (step : IpExpireStep Rel₂)
    (clock : network.upper.host.now.val ≤ callTime tick)
    (ended : fictionet_layer_ip.Ip.expire (ipMem R MB) network.upper tick = ok ip) :
    NetworkChainHistory Rel₁ Rel₂ { network with upper := ip } := by
  obtain ⟨H, live⟩ := history
  exact ⟨H, chainInv_replace_upper live fun _ rel => step.ended clock ended rel⟩

/-- Connected Link/IP history paired with a native stack readiness predicate
(e.g. `LowerStackReady` or `LowerStackReadyUnderMax`). -/
def NetworkReadyHistory {E₁ E₂ : Type}
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (stackReady : Stack R MB → Prop)
    (stack : Stack R MB) (network : Network R MB) : Prop :=
  NetworkChainHistory Rel₁ Rel₂ network ∧ stackReady stack

/-- `LowerStackReady` paired with the call-time bound `last_now.val < U64.max`
(implied by `PollIfaceInvariants.lastNowLeMax` and preserved automatically by
`tcp_step_keeps_udp`), bridging `LowerStackReady.linkClock` to
`StackDriven.Own.link_clock` on bare IP. -/
def LowerStackReadyUnderMax (stack : Stack R MB) : Prop :=
  LowerStackReady stack ∧ stack.last_now.val < U64.max

/-- Any `last_now ≤ facade.MAX_INSTANT_MS` satisfies `last_now.val < U64.max`. -/
theorem lowerStackReadyUnderMax_of_maxInstant {stack : Stack R MB}
    (ready : LowerStackReady stack)
    (underMax : stack.last_now ≤ facade.MAX_INSTANT_MS) :
    LowerStackReadyUnderMax stack := by
  refine ⟨ready, ?_⟩
  have hLe : stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := underMax
  have hMax : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
    simp only [StackTime.max_instant_ms_eq]; rfl
  rw [U64.max_eq]
  omega

/-- `LowerStackReadyUnderMax` discharges `StackDriven.Own.link_clock`
(`link.now.val ≤ Machines.callTime last_now`). -/
theorem bareLinkClock_of_lowerStackReadyUnderMax {stack : Stack R MB}
    (ready : LowerStackReadyUnderMax stack) :
    stack.link.now.val ≤ Machines.callTime stack.last_now := by
  unfold Machines.callTime
  have hClock : stack.link.now.val ≤ stack.last_now.val := ready.1.linkClock
  have hLt : stack.last_now.val < U64.max := ready.2
  omega

/-- Narrow native-step stack readiness preservation hypothesis for active
`InterfaceOf.tcp_step`, keeping Lane 19 independent of Lane 18. -/
def TcpStepKeepsStackReady (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (now : time.Instant) (stackReady : Stack R MB → Prop) : Prop :=
  ∀ {ready out : State} {went : iface.Went},
    went ≠ .Nothing →
    stackReady ready.ifaceState.stack →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, out.toTuple) →
    stackReady out.ifaceState.stack

/-- `LowerStackReadyUnderMax` preservation across active `tcp_step` reduces
1-to-1 to pure `LowerStackReady` preservation via `tcp_step_keeps_udp`. -/
theorem tcpStepKeepsLowerReadyUnderMax_of_lowerReady {isIp : Bool}
    (keepReady : TcpStepKeepsStackReady isIp driver tcp udp now (LowerStackReady (R := R) (MB := MB))) :
    TcpStepKeepsStackReady isIp driver tcp udp now (LowerStackReadyUnderMax (R := R) (MB := MB)) := by
  intro ready out went active hReady step
  refine ⟨keepReady active hReady.1 step, ?_⟩
  have hNow := (tcp_step_keeps_udp isIp driver tcp udp step).2
  rw [hNow]
  exact hReady.2

/-- Every returned `InterfaceOf.tcp_step` preserves `PrefixUdp` unconditionally
because `tcp_step_keeps_udp` leaves `sockets.udp` untouched. -/
theorem tcp_step_keeps_prefixUdp {isIp : Bool} {ready out : State} {went : iface.Went}
    (udpReady : PrefixUdp Udp ready.sockets.udp.count ready.sockets.udp.udp)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, out.toTuple)) :
    PrefixUdp Udp out.sockets.udp.count out.sockets.udp.udp := by
  have hUdp : out.sockets.udp = ready.sockets.udp := (tcp_step_keeps_udp isIp driver tcp udp step).1
  rw [hUdp]
  exact udpReady

end NetworkHistoryPredicates

section BundleLeaves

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
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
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
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Static caller premises needed to extract `TcpStepLiveAt` and `TcpStepSpecs`
from a `ParametricJoinedBundle` plus `NetworkReadyHistory`, keeping every
component-side and row-agreement requirement explicit. -/
structure TcpActiveNetworkHooks
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool)
    (bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial)
    (stackReady : Stack R MB → Prop) : Prop where
  rowsLaw :
    RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  tcpRowsRel : ∀ {host : fictionet_layer_tcp.Tcp TM B G C O} {rows' : C} {log history},
    RowsAgree tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      rows' host.rows →
    Rel₃ host log history → Rel₃ { host with rows := rows' } log history
  linkMedium : ∀ {link : StackDriven.LinkState} {log history},
    Rel₁ link log history → link.medium = if isIp then .Ip else .Ethernet
  ipPayloadFits : isIp = true → ∀ {ip : StackDriven.IpState R MB} {log history},
    Rel₂ ip log history →
    IpPayloadFitsMtu ip
  coherent : ∀ {link : StackDriven.LinkState} {log history},
    link.medium = .Ethernet → Rel₁ link log history → LinkLayerArp.LinkCoherent link
  bareIpFits : isIp = true →
    ∀ {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {l₁ h₁ l₂ h₂},
      link.medium = .Ip → Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧
        link.nd.link_mtu.val = ip.host.config.mtu.val
  bareLinkClock : isIp = true → ∀ {s : Stack R MB}, stackReady s → s.link.now.val ≤ Machines.callTime s.last_now
  toLowerReady : ∀ {s : Stack R MB}, stackReady s → LowerStackReady s
  exactTx : ExactTxGrant driver now
  linkBound : fictionet_layer_link.HEADER.val ≤ b₁
  tcpMaxPayload : b₃ ≤ 65535
  ipHeaderBound : b₂ ≤ U32.max

/-- Build `TcpStepSpecs` directly from `TcpActiveNetworkHooks`. -/
theorem TcpActiveNetworkHooks.toTcpStepSpecs
    {isIp : Bool} {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady) :
    TcpStepSpecs tcp isIp a₃ r₃
      (tcpReading := rd₃) (tcpBound := b₃) (tcpBack := bk₂) (tcpBackUp := fun _ _ => True)
      (tcpRel := Rel₃) (tcpSized := fun _ _ => True)
      (tcpSizedDown := fun rq n => n = rq.payload.val) (tcpWait := al₃) (tcpArrival := ev₃)
      (StackIpLessons.ipApi (ipMem R MB)) r₂
      (ipReading := rd₂) (ipBound := b₂) (ipBack := bk₁) (ipBackUp := pairBack bk₂)
      (ipRel := Rel₂) (ipSizedDown := sz₁) (ipWait := al₂) (ipArrival := ev₂)
      StackHeadlineJoin.linkApi r₁
      (linkReading := rd₁) (linkBound := b₁) (linkBack := fun _ _ => True) (linkBackUp := bk₁)
      (linkRel := Rel₁) (linkSized := sz₁) (linkSizedDown := sz₁d) :=
  tcpStepSpecs_of_joined_bundle bundle hooks.rowsLaw hooks.linkBound hooks.tcpMaxPayload
    hooks.ipHeaderBound

/-- Any `LinkRelShape` relation fixes `link.medium` to the initial link medium. -/
theorem linkMedium_of_linkRelShape
    {Rel₁' : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → List PollLinkEv → Prop}
    {s₀ : LinkLayerState.ArrayLink} {isIp : Bool}
    (shape : LinkRelShape Rel₁')
    (start₁ : Rel₁' s₀ [] [])
    (initMedium : s₀.medium = if isIp then .Ip else .Ethernet) :
    ∀ {link : LinkLayerState.ArrayLink} {log history},
      Rel₁' link log history → link.medium = if isIp then .Ip else .Ethernet := by
  intro link log history live
  rcases shape with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨⟨_, body₀⟩, -⟩ := start₁
    obtain ⟨⟨_, body⟩, -⟩ := live
    exact body.inv.medium.trans (body₀.inv.medium.symm.trans initMedium)
  · obtain ⟨⟨_, -, -, inv₀⟩, -⟩ := start₁
    obtain ⟨⟨_, -, -, inv⟩, -⟩ := live
    exact inv.shadow.medium.trans (inv₀.shadow.medium.symm.trans initMedium)
  · obtain ⟨⟨_, -, -, inv₀⟩, -⟩ := start₁
    obtain ⟨⟨_, -, -, inv⟩, -⟩ := live
    exact inv.medium.trans (inv₀.medium.symm.trans initMedium)

/-- Extract `NetworkChainHistory` directly from `LayerStatesLive`'s outer chain
invariant. -/
theorem networkChainHistory_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Layers}
    (live : LayerStatesLive bundle s) :
    NetworkChainHistory Rel₁ Rel₂ s.lower := by
  obtain ⟨_, _, _, ⟨hNet, hChain, _⟩, _, _⟩ := live.outerInv
  exact ⟨hNet, hChain⟩

/-- Extract concrete native Link and IP live relations from `RelatedByRows` and
`NetworkChainHistory` on a point. -/
theorem link_ip_live_of_networkChainHistory
    {pt : Point}
    (related : RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets
      pt.control pt.joined)
    (net : NetworkChainHistory Rel₁ Rel₂ pt.joined.lower) :
    (∃ log history, Rel₁ pt.concrete.ifaceState.stack.link log history) ∧
    (∃ log history, Rel₂ pt.concrete.ifaceState.stack.ip log history) := by
  obtain ⟨_, h₁, h₂, ⟨g₁, linkLive⟩, ⟨g₂, ipLive⟩, _⟩ := net
  have hLinkEq : pt.joined.lower.lower = pt.concrete.ifaceState.stack.link :=
    congrArg (fun j : Layers => j.lower.lower) related.2
  have hIpEq : pt.joined.lower.upper = pt.concrete.ifaceState.stack.ip :=
    congrArg (fun j : Layers => j.lower.upper) related.2
  rw [hLinkEq] at linkLive
  rw [hIpEq] at ipLive
  exact ⟨⟨g₁, h₁, linkLive⟩, ⟨g₂, h₂, ipLive⟩⟩

/-- Extract the native TCP host relation from `LayerStatesLive` across
`RelatedByRows` using only `RowsAgree` invariance (no `RowsExtensional`). -/
theorem tcp_live_of_layerStatesLive_by_rows
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pt : Point}
    (related : RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets
      pt.control pt.joined)
    (live : LayerStatesLive bundle pt.joined)
    (tcpRowsRel : ∀ {host : fictionet_layer_tcp.Tcp TM B G C O} {rows' : C} {log history},
      RowsAgree TcpRows rows' host.rows → Rel₃ host log history → Rel₃ { host with rows := rows' } log history) :
    ∃ log history, Rel₃ pt.concrete.sockets.tcp.host log history := by
  obtain ⟨_, _, _, _, g₃, h₃, _, _, _, _, _, tcpLive, _, _, _⟩ := live.unpacked
  have hTcpEq : pt.joined.upper.first =
      { pt.concrete.sockets.tcp.host with rows := pt.joined.upper.first.rows } :=
    congrArg (fun j : Layers => j.upper.first) related.2
  have hRestore :
      { pt.joined.upper.first with rows := pt.concrete.sockets.tcp.host.rows } =
        pt.concrete.sockets.tcp.host := by
    rw [hTcpEq]
  refine ⟨g₃, h₃, ?_⟩
  rw [← hRestore]
  exact tcpRowsRel related.1 tcpLive

/-- Build `TcpStepLiveAt` at the native ready point `ready`:
- the settled predecessor `before` (carrying `PollReach`) supplies `tcpLive`
  via `extract`, `beforeRelated`, `tcpRowsRel`, and `tcpSame`;
- the intermediate ready point `ready` (not `before` after a lower-only
  prepare!) supplies `NetworkReadyHistory` (`linkLive`, `ipLive`, `medium`,
  `ethLive`, and `bareLive`). -/
theorem tcpStepLiveAt_of_ready_point
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {before ready : Point}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (beforeReach : PollReach tcp udp api initial before.joined)
    (beforeRelated : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows TcpRows ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (readyNet : NetworkReadyHistory Rel₁ Rel₂ stackReady
      ready.concrete.ifaceState.stack ready.joined.lower)
    (tcpSame : ready.concrete.sockets.tcp.host = before.concrete.sockets.tcp.host) :
    TcpStepLiveAt driver now isIp Rel₃ Rel₂ Rel₁ ready.concrete := by
  obtain ⟨⟨g₁, h₁, linkLive⟩, ⟨g₂, h₂, ipLive⟩⟩ :=
    link_ip_live_of_networkChainHistory readyRelated readyNet.1
  have hTcpBefore := tcp_live_of_layerStatesLive_by_rows beforeRelated (extract beforeReach) hooks.tcpRowsRel
  have hMedium : ready.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet :=
    hooks.linkMedium linkLive
  refine
    { medium := hMedium
      tcpLive := tcpSame.symm ▸ hTcpBefore
      ipLive := ⟨g₂, h₂, ipLive⟩
      linkLive := ⟨g₁, h₁, linkLive⟩
      bareLive := ?_
      ethLive := ?_
      deviceSize := deviceTransmitExact_of_exactTxGrant ready.concrete.dev hooks.exactTx }
  · intro hIp
    have hLower := hooks.toLowerReady readyNet.2
    have hOwn : StackDriven.Own
        (⟨ready.concrete.ifaceState.stack,
          ⟨ready.concrete.sockets.tcp.host, ready.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State R MB TM B G C O UM U P Rows Addr) :=
      ⟨hLower.linkDue, hooks.bareLinkClock hIp readyNet.2,
        fun hBare => hooks.bareIpFits hIp hBare linkLive ipLive, hLower.ipClock⟩
    exact ⟨hOwn, hooks.ipPayloadFits hIp ipLive⟩
  · intro hEth
    have hEthMed : ready.concrete.ifaceState.stack.link.medium = .Ethernet := by
      simpa only [hEth, Bool.false_eq_true, ↓reduceIte] using hMedium
    exact hooks.coherent hEthMed linkLive

/-- Lift `tcpStepLiveAt_of_ready_point` to a UDP-idle fallback native start
sharing `ifaceState`, `dev`, and `sockets.tcp` with the ready point `ready`. -/
theorem tcpStepLiveAt_of_fallback_native
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before ready : Point} {nativeStart : State}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (beforeReach : PollReach tcp udp api initial before.joined)
    (beforeRelated : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows TcpRows ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (readyNet : NetworkReadyHistory Rel₁ Rel₂ stackReady
      ready.concrete.ifaceState.stack ready.joined.lower)
    (tcpSame : ready.concrete.sockets.tcp.host = before.concrete.sockets.tcp.host)
    (ifaceEq : ready.concrete.ifaceState = nativeStart.ifaceState)
    (devEq : ready.concrete.dev = nativeStart.dev)
    (tcpEq : ready.concrete.sockets.tcp = nativeStart.sockets.tcp) :
    TcpStepLiveAt driver now isIp Rel₃ Rel₂ Rel₁ nativeStart :=
  (tcpStepLiveAt_of_ready_point extract hooks beforeReach beforeRelated readyRelated
    readyNet tcpSame).ofSameStackTcpDev ifaceEq devEq tcpEq

/-- Settled active TCP steps (`.Sent` and `.Full`) advance `PollReach` through
`turn_transmit_reaches` and recover the output Link/IP `ChainInv` through
`extract`. -/
theorem tcp_step_settled_networkChainHistory
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {selected : Point} {after : State} {went : iface.Went}
    {control : Control} {joined : Layers} {ops : List (FrameOp D)}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (selectedReach : PollReach tcp udp api initial selected.joined)
    (step : TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState
      selected.concrete.dev selected.concrete.sockets selected.control selected.joined
      went ops after.ifaceState after.dev after.sockets control joined)
    (settled : went = .Sent ∨ went = .Full) :
    PollReach tcp udp api initial joined ∧ NetworkChainHistory Rel₁ Rel₂ joined.lower := by
  have hReach : PollReach tcp udp api initial joined :=
    (turn_transmit_reaches (before := selected) (after := ⟨after, control, joined⟩)
      selectedReach step settled).1
  exact ⟨hReach, networkChainHistory_of_layerStatesLive (extract hReach)⟩

/-- At `.Retry`, preserve the Link/IP `ChainInv` on the native intermediate
point via `tcp_step_retry_network_write` and
`TransportRetryNetworkWrite.keeps_network_history`, keeping `PollReach` on the
prior settled point until the shared lower prepare. -/
theorem tcp_step_retry_networkChainHistory
    {isIp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready : Point} {nativeStart after : State} {control : Control} {joined : Layers}
    (readyRelated : RelatedByRows TcpRows ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (readyNet : NetworkChainHistory Rel₁ Rel₂ ready.joined.lower)
    (afterRelated : RelatedByRows TcpRows after.ifaceState after.sockets control joined)
    (stackEq : nativeStart.ifaceState.stack = ready.concrete.ifaceState.stack)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (.Retry, after.toTuple)) :
    NetworkChainHistory Rel₁ Rel₂ joined.lower := by
  obtain ⟨hNet, hChain⟩ := readyNet
  have hReadyLower : ready.joined.lower =
      ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip,
        ready.control.networkPending⟩ :=
    congrArg (fun j : Layers => j.lower) readyRelated.2
  have hAfterLower : joined.lower =
      ⟨after.ifaceState.stack.link, after.ifaceState.stack.ip, control.networkPending⟩ :=
    congrArg (fun j : Layers => j.lower) afterRelated.2
  rw [hReadyLower, ← stackEq] at hChain
  have hWrite := tcp_step_retry_network_write returned
  have hKept := hWrite.keeps_network_history (pendingAfter := control.networkPending)
    bundle.m₁.lawful bundle.m₂.lawful hChain
  rw [← hAfterLower] at hKept
  exact ⟨hNet, hKept⟩

/-- Unified active-TCP output preservation for `UdpNetworkLiveEgressPoint` on
both media (`went ≠ .Nothing`), covering `.Sent`, `.Full`, and `.Retry`:
- `.Sent` / `.Full`: advances `PollReach` and extracts `NetworkChainHistory`
  via `extract`.
- `.Retry`: preserves `NetworkChainHistory` on the native intermediate point
  from `readyNet` via `tcp_step_retry_network_write`, leaving reach on
  `selected.joined`.
- `PrefixUdp` transfers via `tcp_step_keeps_udp`, and `stackReady` transfers
  via the narrow native-step argument `keepStackReady`. -/
theorem tcp_step_active_keeps_udpNetworkLive
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {selected ready : Point} {after : State} {went : iface.Went}
    {control : Control} {joined : Layers} {ops : List (FrameOp D)}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (selectedReach : PollReach tcp udp api initial selected.joined)
    (readyLive : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) ready)
    (active : went ≠ .Nothing)
    (step : TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState
      selected.concrete.dev selected.concrete.sockets selected.control selected.joined
      went ops after.ifaceState after.dev after.sockets control joined)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, after.toTuple)) :
    UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
      ⟨after, control, joined⟩ ∧
    (went ≠ .Retry → PollReach tcp udp api initial joined) := by
  have hPostRel : RelatedByRows TcpRows after.ifaceState after.sockets control joined :=
    step.post_related
  have hUdp : PrefixUdp Udp after.sockets.udp.count after.sockets.udp.udp :=
    tcp_step_keeps_prefixUdp readyLive.1.2 returned
  have hStack : stackReady after.ifaceState.stack :=
    keepStackReady active readyLive.2.2 returned
  cases went with
  | Nothing => exact (active rfl).elim
  | Sent =>
    obtain ⟨hReach, hNet⟩ := tcp_step_settled_networkChainHistory extract selectedReach step (.inl rfl)
    exact ⟨⟨⟨hPostRel, hUdp⟩, ⟨hNet, hStack⟩⟩, fun _ => hReach⟩
  | Full =>
    obtain ⟨hReach, hNet⟩ := tcp_step_settled_networkChainHistory extract selectedReach step (.inr rfl)
    exact ⟨⟨⟨hPostRel, hUdp⟩, ⟨hNet, hStack⟩⟩, fun _ => hReach⟩
  | Retry =>
    have hNet := tcp_step_retry_networkChainHistory (bundle := bundle)
      readyLive.1.1 readyLive.2.1 hPostRel rfl returned
    exact ⟨⟨⟨hPostRel, hUdp⟩, ⟨hNet, hStack⟩⟩, fun h => (h rfl).elim⟩

/-- Unified active-TCP output preservation for UDP-idle fallback starting from
`nativeStart` (sharing `ifaceState.stack` with the ready point `ready`, with
`PrefixUdp` already preserved across the idle UDP writeback). -/
theorem tcp_step_fallback_active_keeps_udpNetworkLive
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {selected ready : Point} {nativeStart after : State} {went : iface.Went}
    {control : Control} {joined : Layers} {ops : List (FrameOp D)}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (selectedReach : PollReach tcp udp api initial selected.joined)
    (readyRelated : RelatedByRows TcpRows ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (readyNet : NetworkReadyHistory Rel₁ Rel₂ stackReady
      ready.concrete.ifaceState.stack ready.joined.lower)
    (stackEq : nativeStart.ifaceState.stack = ready.concrete.ifaceState.stack)
    (nativeUdp : PrefixUdp Udp nativeStart.sockets.udp.count nativeStart.sockets.udp.udp)
    (active : went ≠ .Nothing)
    (step : TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState
      selected.concrete.dev selected.concrete.sockets selected.control selected.joined
      went ops after.ifaceState after.dev after.sockets control joined)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, after.toTuple)) :
    UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
      ⟨after, control, joined⟩ ∧
    (went ≠ .Retry → PollReach tcp udp api initial joined) := by
  have hPostRel : RelatedByRows TcpRows after.ifaceState after.sockets control joined :=
    step.post_related
  have hUdp : PrefixUdp Udp after.sockets.udp.count after.sockets.udp.udp :=
    tcp_step_keeps_prefixUdp nativeUdp returned
  have hStack : stackReady after.ifaceState.stack :=
    keepStackReady active (stackEq.symm ▸ readyNet.2) returned
  cases went with
  | Nothing => exact (active rfl).elim
  | Sent =>
    obtain ⟨hReach, hNet⟩ := tcp_step_settled_networkChainHistory extract selectedReach step (.inl rfl)
    exact ⟨⟨⟨hPostRel, hUdp⟩, ⟨hNet, hStack⟩⟩, fun _ => hReach⟩
  | Full =>
    obtain ⟨hReach, hNet⟩ := tcp_step_settled_networkChainHistory extract selectedReach step (.inr rfl)
    exact ⟨⟨⟨hPostRel, hUdp⟩, ⟨hNet, hStack⟩⟩, fun _ => hReach⟩
  | Retry =>
    have hNet := tcp_step_retry_networkChainHistory (bundle := bundle)
      readyRelated readyNet.1 hPostRel stackEq returned
    exact ⟨⟨⟨hPostRel, hUdp⟩, ⟨hNet, hStack⟩⟩, fun h => (h rfl).elim⟩

end BundleLeaves

#print axioms lowerStackReadyUnderMax_of_maxInstant
#print axioms bareLinkClock_of_lowerStackReadyUnderMax
#print axioms tcpStepKeepsLowerReadyUnderMax_of_lowerReady
#print axioms tcp_step_keeps_prefixUdp
#print axioms TcpActiveNetworkHooks.toTcpStepSpecs
#print axioms linkMedium_of_linkRelShape
#print axioms networkChainHistory_of_layerStatesLive
#print axioms link_ip_live_of_networkChainHistory
#print axioms tcp_live_of_layerStatesLive_by_rows
#print axioms tcpStepLiveAt_of_ready_point
#print axioms tcpStepLiveAt_of_fallback_native
#print axioms tcp_step_settled_networkChainHistory
#print axioms tcp_step_retry_networkChainHistory
#print axioms tcp_step_active_keeps_udpNetworkLive
#print axioms tcp_step_fallback_active_keeps_udpNetworkLive

end StackGlue.Poll
