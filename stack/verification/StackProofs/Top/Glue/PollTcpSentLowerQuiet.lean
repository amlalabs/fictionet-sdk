import StackProofs.Top.Glue.PollTcpSentLinkQuietLeaves
import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves
import StackProofs.Top.Glue.PollTcpActiveNetworkHistory

/-! Exact-cursor lower-quiet transfer across native TCP `.Sent` steps on both
bare-IP and Ethernet media.

Combines the independent Link leaves (`PollTcpSentLinkQuietLeaves`) and
unconditional IP leaves (`PollTcpSentIpQuietLeaves`) with `prepare_lower_both_idle`
(`PollLowerPrepare`) and `exactLowerQuiet_of_component_prepares`
(`PollEgressNetworkQuiet`) to transfer same-tick Link and IP fixed-point
prepares and the joined `networkTakes` quiet prepare across native TCP `.Sent`
emissions, from either a prior exact cursor or a post-idle ready point.

Summary of exact scope and sharp boundary:
- Bare IP (`isIp = true`): 100% unconditional on raw fixed-point prepares
  (`LowerStackReady` + `linkTakes.prepare = ok (none, link)` +
  `ipLayer.prepare = ok (none, ip)`), with zero clock-ceiling restriction.
- Both media (`isIp = true` and `isIp = false`): transfers both
  `TcpSentLowerQuietAt` (`LowerStackReady ∧ LinkSettledQuietAt ∧ IpPrepareQuietAt`)
  and raw component fixed-point prepares (under `link.now < link.due`,
  `link.owed_len = 0#usize`, `link.now ≤ last_now`) whenever
  `last_now.val < U64.max - 1` (discharged on every public poll clock by
  `last_now ≤ facade.MAX_INSTANT_MS`).
- Sharp boundary: Ethernet IPv6 `Stale → Delay` at `U64.max - 1` lowers `due`
  to `now`, proved by `link_wrap_resolved_v6_stale_at_clock_end_breaks_nd_future`.
- Connects the settled `.Sent` replay receipt (`TurnStepJoinedByRows`) directly
  into `PollTcpActiveNetworkHistory.tcp_active_exact_with_network` without an
  external `ExactLowerQuiet` oracle, and folds across `.Sent` steps of
  `TcpTurnRun`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets (Frame)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ipLayer linkTakes networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpSentLowerQuiet

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-! ## Section 1: Component-level quietness predicates and `chainPrepare` bridges -/

/-- Settled Link and IP component quietness paired with `LowerStackReady` at
the stack's current poll clock `s.last_now`. -/
structure TcpSentLowerQuietAt (s : Stack R MB) : Prop where
  ready : LowerStackReady s
  linkQuiet : LinkSettledQuietAt s.link s.last_now
  ipQuiet : IpPrepareQuietAt s.ip s.last_now

/-- Direct component fixed-point prepares paired with `LowerStackReady` at
`s.last_now`. -/
structure TcpSentLowerPrepareFixedAt (s : Stack R MB) : Prop where
  ready : LowerStackReady s
  linkFixed : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, s.link)
  ipFixed : (ipLayer R MB).prepare s.ip s.last_now = ok (none, s.ip)

/-- Settled Link and IP component quietness immediately implies both direct
same-tick fixed-point prepares. -/
theorem TcpSentLowerQuietAt.toPrepareFixedAt {s : Stack R MB}
    (hq : TcpSentLowerQuietAt s) : TcpSentLowerPrepareFixedAt s :=
  ⟨hq.ready, hq.linkQuiet.prepare_none, hq.ipQuiet.prepare_none⟩

/-- Direct component fixed points give the exact quiet joined network prepare
at any cursor point via `prepare_lower_both_idle` (with `pending = .Nothing`). -/
theorem tcpSentLowerPrepareFixedAt_to_chainPrepare {pt : Point}
    (hf : TcpSentLowerPrepareFixedAt pt.concrete.ifaceState.stack) :
    (networkTakes R MB).LayerInst.prepare
      (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
      pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, .Nothing⟩) :=
  (prepare_lower_both_idle pt.concrete.ifaceState.stack pt.concrete.ifaceState.stack.link
    pt.concrete.ifaceState.stack.ip pt.control.networkPending
    hf.ready.linkDue hf.ready.linkClock hf.ready.ipClock hf.linkFixed hf.ipFixed).2

/-- Settled Link and IP component quietness gives the exact quiet joined
network prepare at any cursor point (with `pending = .Nothing`). -/
theorem tcpSentLowerQuietAt_to_chainPrepare {pt : Point}
    (hq : TcpSentLowerQuietAt pt.concrete.ifaceState.stack) :
    (networkTakes R MB).LayerInst.prepare
      (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
      pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, .Nothing⟩) :=
  tcpSentLowerPrepareFixedAt_to_chainPrepare hq.toPrepareFixedAt

/-! ## Section 2: IP clock readiness and unconditional Bare IP `.Sent` transfer -/

/-- Native TCP `.Sent` unconditionally preserves `ip.host.now.val ≤ last_now.val`
(and `last_now`) on both media for every `U64` clock value. -/
theorem tcp_step_sent_keeps_ipClock {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hip : s.stack.ip.host.now.val ≤ s.stack.last_now.val) :
    s'.stack.ip.host.now.val ≤ s'.stack.last_now.val ∧
      s'.stack.last_now = s.stack.last_now := by
  obtain ⟨hln, hsame | hf⟩ := tcp_step_sent_ip_fields_preserved step
  · refine ⟨?_, hln⟩
    rw [hln, hsame]
    exact hip
  · refine ⟨?_, hln⟩
    rw [hln]
    by_cases hmax : s.stack.last_now.val = U64.max
    · rw [hmax]
      exact s'.stack.ip.host.now.hBounds.2
    · have hlt : s.stack.last_now.val < U64.max :=
        Nat.lt_of_le_of_ne s.stack.last_now.hBounds.2 hmax
      have hcall : Machines.callNow s.stack.last_now = s.stack.last_now :=
        Machines.callNow_of_lt hlt
      have hnow := hf.now_eq (fun _ => by rw [hcall]; exact hip)
      rw [hnow, hcall]
      have hle : (core.cmp.impls.OrdU64.max s.stack.last_now s.stack.ip.host.now).val =
          max s.stack.last_now.val s.stack.ip.host.now.val := by
        unfold core.cmp.impls.OrdU64.max
        split <;> rename_i hlt'
        · have : s.stack.last_now.val < s.stack.ip.host.now.val := hlt'
          omega
        · have : ¬ (s.stack.last_now.val < s.stack.ip.host.now.val) := hlt'
          omega
      omega

/-- On Bare IP (`isIp = true`), native TCP `.Sent` preserves `LowerStackReady`
unconditionally (independent of Lane 18, zero clock-ceiling bound). -/
theorem tcp_step_sent_bareIp_keeps_lowerStackReady
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hready : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.stack.last_now = s.stack.last_now := by
  obtain ⟨hlink, hdue, hln⟩ := tcp_step_sent_bareIp_link_eq driver tcp udp step
  obtain ⟨hip, _⟩ := tcp_step_sent_keeps_ipClock step hready.ipClock
  refine ⟨⟨?_, ?_, hip⟩, hln⟩
  · rw [hlink, hdue]; exact hready.linkDue
  · rw [hlink, hln]; exact hready.linkClock

/-- On Bare IP (`isIp = true`), native TCP `.Sent` transfers raw component
fixed-point prepares (`TcpSentLowerPrepareFixedAt`) and the exact quiet
`chainPrepare` unconditionally with zero clock-ceiling or ND-queue premise. -/
theorem tcp_step_sent_bareIp_keeps_lowerPrepareFixedAt
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hf : TcpSentLowerPrepareFixedAt s.stack) :
    TcpSentLowerPrepareFixedAt s'.stack ∧
      s'.stack.last_now = s.stack.last_now ∧
      ∀ (control : Control),
        (networkTakes R MB).LayerInst.prepare (joinedView s' set' control).lower s'.stack.last_now =
          ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨hready', hln⟩ := tcp_step_sent_bareIp_keeps_lowerStackReady step hf.ready
  have hlink' : linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) := by
    rw [hln]
    exact tcp_step_sent_bareIp_keeps_link_prepare_none driver tcp udp step hf.linkFixed
  have hip' : (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) :=
    tcp_step_sent_keeps_ip_prepare_none step hf.ipFixed
  have hf' : TcpSentLowerPrepareFixedAt s'.stack := ⟨hready', hlink', hip'⟩
  refine ⟨hf', hln, fun control => ?_⟩
  exact (prepare_lower_both_idle s'.stack s'.stack.link s'.stack.ip control.networkPending
    hf'.ready.linkDue hf'.ready.linkClock hf'.ready.ipClock hf'.linkFixed hf'.ipFixed).2

/-! ## Section 3: Both-media native TCP `.Sent` lower-quiet transfer -/

/-- On both Bare IP and Ethernet, native TCP `.Sent` transfers
`TcpSentLowerQuietAt` (including automatic `LowerStackReady` preservation,
independent of Lane 18) and the exact quiet `chainPrepare` whenever
`s.stack.last_now.val < U64.max - 1`. -/
theorem tcp_step_sent_keeps_lowerQuietAt {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hq : TcpSentLowerQuietAt s.stack)
    (hlt : s.stack.last_now.val < U64.max - 1) :
    TcpSentLowerQuietAt s'.stack ∧
      s'.stack.last_now = s.stack.last_now ∧
      ∀ (control : Control),
        (networkTakes R MB).LayerInst.prepare (joinedView s' set' control).lower s'.stack.last_now =
          ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨hlinkQ', hln, hdue'⟩ :=
    tcp_step_sent_keeps_linkSettledQuietAt isIp driver tcp udp step hq.linkQuiet hq.ready.linkDue hlt
  have hipQ' : IpPrepareQuietAt s'.stack.ip s'.stack.last_now :=
    tcp_step_sent_keeps_ipPrepareQuietAt step hq.ipQuiet
  obtain ⟨hipClk', _⟩ := tcp_step_sent_keeps_ipClock step hq.ready.ipClock
  have hlinkClk' : s'.stack.link.now.val ≤ s'.stack.last_now.val := by
    rw [hlinkQ'.clock, Machines.callNow_val]
    exact Nat.min_le_left _ _
  have hq' : TcpSentLowerQuietAt s'.stack := ⟨⟨hdue', hlinkClk', hipClk'⟩, hlinkQ', hipQ'⟩
  refine ⟨hq', hln, fun control => ?_⟩
  have hf' := hq'.toPrepareFixedAt
  exact (prepare_lower_both_idle s'.stack s'.stack.link s'.stack.ip control.networkPending
    hf'.ready.linkDue hf'.ready.linkClock hf'.ready.ipClock hf'.linkFixed hf'.ipFixed).2

/-- Public-clock specialization of `tcp_step_sent_keeps_lowerQuietAt`: discharges
`last_now.val < U64.max - 1` directly from `last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem tcp_step_sent_keeps_lowerQuietAt_of_max_instant_ms {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hq : TcpSentLowerQuietAt s.stack)
    (hmax : s.stack.last_now ≤ facade.MAX_INSTANT_MS) :
    TcpSentLowerQuietAt s'.stack ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      ∀ (control : Control),
        (networkTakes R MB).LayerInst.prepare (joinedView s' set' control).lower s'.stack.last_now =
          ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨hq', hln, hchain⟩ :=
    tcp_step_sent_keeps_lowerQuietAt step hq (tick_lt_sub_one_of_le_max_instant_ms hmax).1
  exact ⟨hq', hln, hln ▸ hmax, hchain⟩

/-- Direct component fixed-point transfer across native TCP `.Sent` on both
media (including `Link.request_header = ok (none, ·)`), keeping `LowerStackReady`
on `s'.stack` explicit for Lane 18 composition. -/
theorem tcp_step_sent_keeps_component_prepares {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hf : TcpSentLowerPrepareFixedAt s.stack)
    (hnd : s.stack.link.now < s.stack.link.due)
    (hempty : s.stack.link.owed_len = 0#usize)
    (hlt : s.stack.last_now.val < U64.max - 1)
    (hready' : LowerStackReady s'.stack) :
    TcpSentLowerPrepareFixedAt s'.stack ∧
      s'.stack.last_now = s.stack.last_now ∧
      ∀ (control : Control),
        (networkTakes R MB).LayerInst.prepare (joinedView s' set' control).lower s'.stack.last_now =
          ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨hlink', hln⟩ :=
    tcp_step_sent_keeps_link_prepare_none isIp driver tcp udp step hnd hempty hf.ready.linkClock hlt hf.linkFixed
  have hip' : (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) :=
    tcp_step_sent_keeps_ip_prepare_none step hf.ipFixed
  have hf' : TcpSentLowerPrepareFixedAt s'.stack := ⟨hready', hlink', hip'⟩
  refine ⟨hf', hln, fun control => ?_⟩
  exact (prepare_lower_both_idle s'.stack s'.stack.link s'.stack.ip control.networkPending
    hf'.ready.linkDue hf'.ready.linkClock hf'.ready.ipClock hf'.linkFixed hf'.ipFixed).2

/-- Public-clock specialization of `tcp_step_sent_keeps_component_prepares`
under `last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem tcp_step_sent_keeps_component_prepares_of_max_instant_ms {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hf : TcpSentLowerPrepareFixedAt s.stack)
    (hnd : s.stack.link.now < s.stack.link.due)
    (hempty : s.stack.link.owed_len = 0#usize)
    (hmax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hready' : LowerStackReady s'.stack) :
    TcpSentLowerPrepareFixedAt s'.stack ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      ∀ (control : Control),
        (networkTakes R MB).LayerInst.prepare (joinedView s' set' control).lower s'.stack.last_now =
          ok (none, ⟨s'.stack.link, s'.stack.ip, .Nothing⟩) := by
  obtain ⟨hf', hln, hchain⟩ :=
    tcp_step_sent_keeps_component_prepares step hf hnd hempty
      (tick_lt_sub_one_of_le_max_instant_ms hmax).1 hready'
  exact ⟨hf', hln, hln ▸ hmax, hchain⟩

/-- Transfer the `needs_link_drain = ok false` + settled Link clock +
`IpPrepareQuietAt` form used by `exactLowerQuiet_of_ip_prepare_quiet` across
native TCP `.Sent` on both media under `last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem tcp_step_sent_keeps_needs_link_drain_and_ip_quiet {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hready : LowerStackReady s.stack)
    (hidle : tx.Stack.needs_link_drain s.stack = ok false)
    (hclk : s.stack.link.now = Machines.callNow s.stack.last_now)
    (hipQ : IpPrepareQuietAt s.stack.ip s.stack.last_now)
    (hmax : s.stack.last_now ≤ facade.MAX_INSTANT_MS) :
    TcpSentLowerQuietAt s'.stack ∧
      tx.Stack.needs_link_drain s'.stack = ok false ∧
      s'.stack.link.now = Machines.callNow s'.stack.last_now ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  have hltSub : s.stack.last_now.val < U64.max - 1 :=
    (tick_lt_sub_one_of_le_max_instant_ms hmax).1
  have hltMax : s.stack.last_now.val < U64.max := by omega
  obtain ⟨hlinkQ0, _, _, _⟩ := linkSettledQuietAt_of_needs_link_drain_false hready hidle hclk hltMax
  obtain ⟨hq', hln, _⟩ := tcp_step_sent_keeps_lowerQuietAt step ⟨hready, hlinkQ0, hipQ⟩ hltSub
  obtain ⟨hidle', hclk', _⟩ :=
    tcp_step_sent_keeps_needs_link_drain_false isIp driver tcp udp step hready hidle hclk hltSub
  exact ⟨hq', hidle', hclk', hln, hln ▸ hmax⟩

/-! ## Section 4: First continuing `.Sent` exact-cursor receipt and active-network continuation -/

/-- Settled replay receipt transfer across a native TCP `.Sent` step from either
a prior exact cursor or a native post-idle starting point (`ready`):
advances `PollReach` and `TxDeviceTrace` to `ptOut := ⟨out, control, joined⟩`,
transfers `TcpSentLowerQuietAt` and `last_now ≤ facade.MAX_INSTANT_MS`, and
delivers the exact quiet `networkTakes` prepare needed for the next exact cursor. -/
theorem tcp_sent_settled_exact_cursor_quiet
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {isIp : Bool} {dev0 : D} {priorOps ops : List (FrameOp D)}
    {selected : Point} {ready out : State} {control : Control} {joined : Layers}
    (reachSelected : PollReach tcp udp api initial selected.joined)
    (txSelected : TxDeviceTrace driver now dev0 priorOps selected.concrete.dev)
    (matched : TurnStepJoinedByRows driver tcp udp now
      selected.concrete.ifaceState selected.concrete.dev selected.concrete.sockets
      selected.control selected.joined .Sent ops out.ifaceState out.dev out.sockets control joined)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Sent, out.toTuple))
    (hq : TcpSentLowerQuietAt ready.ifaceState.stack)
    (hmax : ready.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS) :
    let ptOut : Point := ⟨out, control, joined⟩
    PollReach tcp udp api initial ptOut.joined ∧
      TxDeviceTrace driver now dev0 (priorOps ++ ops) ptOut.concrete.dev ∧
      RelatedByRows TcpRows ptOut.concrete.ifaceState ptOut.concrete.sockets ptOut.control ptOut.joined ∧
      TcpSentLowerQuietAt ptOut.concrete.ifaceState.stack ∧
      ptOut.concrete.ifaceState.stack.last_now = ready.ifaceState.stack.last_now ∧
      ptOut.concrete.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      (networkTakes R MB).LayerInst.prepare
        (joinedView ptOut.concrete.ifaceState ptOut.concrete.sockets ptOut.control).lower
        ptOut.concrete.ifaceState.stack.last_now =
        ok (none, ⟨ptOut.concrete.ifaceState.stack.link, ptOut.concrete.ifaceState.stack.ip, .Nothing⟩) := by
  intro ptOut
  obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (after := ptOut) reachSelected matched (Or.inl rfl)
  obtain ⟨hq', hln, hmax', hchain⟩ :=
    tcp_step_sent_keeps_lowerQuietAt_of_max_instant_ms step hq hmax
  exact ⟨hReach', txSelected.append hTx1, matched.post_related, hq', hln, hmax', hchain control⟩

/-- Direct component fixed-point version of `tcp_sent_settled_exact_cursor_quiet`,
keeping `LowerStackReady out.ifaceState.stack` explicit for Lane 18 composition. -/
theorem tcp_sent_settled_exact_cursor_prepare_fixed
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {isIp : Bool} {dev0 : D} {priorOps ops : List (FrameOp D)}
    {selected : Point} {ready out : State} {control : Control} {joined : Layers}
    (reachSelected : PollReach tcp udp api initial selected.joined)
    (txSelected : TxDeviceTrace driver now dev0 priorOps selected.concrete.dev)
    (matched : TurnStepJoinedByRows driver tcp udp now
      selected.concrete.ifaceState selected.concrete.dev selected.concrete.sockets
      selected.control selected.joined .Sent ops out.ifaceState out.dev out.sockets control joined)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Sent, out.toTuple))
    (hf : TcpSentLowerPrepareFixedAt ready.ifaceState.stack)
    (hnd : ready.ifaceState.stack.link.now < ready.ifaceState.stack.link.due)
    (hempty : ready.ifaceState.stack.link.owed_len = 0#usize)
    (hmax : ready.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hready' : LowerStackReady out.ifaceState.stack) :
    let ptOut : Point := ⟨out, control, joined⟩
    PollReach tcp udp api initial ptOut.joined ∧
      TxDeviceTrace driver now dev0 (priorOps ++ ops) ptOut.concrete.dev ∧
      RelatedByRows TcpRows ptOut.concrete.ifaceState ptOut.concrete.sockets ptOut.control ptOut.joined ∧
      TcpSentLowerPrepareFixedAt ptOut.concrete.ifaceState.stack ∧
      ptOut.concrete.ifaceState.stack.last_now = ready.ifaceState.stack.last_now ∧
      ptOut.concrete.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      (networkTakes R MB).LayerInst.prepare
        (joinedView ptOut.concrete.ifaceState ptOut.concrete.sockets ptOut.control).lower
        ptOut.concrete.ifaceState.stack.last_now =
        ok (none, ⟨ptOut.concrete.ifaceState.stack.link, ptOut.concrete.ifaceState.stack.ip, .Nothing⟩) := by
  intro ptOut
  obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (after := ptOut) reachSelected matched (Or.inl rfl)
  obtain ⟨hf', hln, hmax', hchain⟩ :=
    tcp_step_sent_keeps_component_prepares_of_max_instant_ms step hf hnd hempty hmax hready'
  exact ⟨hReach', txSelected.append hTx1, matched.post_related, hf', hln, hmax', hchain control⟩

section ActiveContinuation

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
variable {initial : Layers}

/-- First continuing active TCP step after a settled `.Sent` emission:
transfers the exact-cursor quiet receipt from `ready` to `ptOut := ⟨out, control, joined⟩`
and feeds it directly into `PollTcpActiveNetworkHistory.tcp_active_exact_with_network`
with zero external `ExactLowerQuiet` oracle (handling any optional `tcp.due_at`
wake update between the two native TCP steps). -/
theorem tcp_sent_continues_with_active_exact_network
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A}
    {stackReady : Stack R MB → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {dev0 : D} {priorOps ops1 : List (FrameOp D)}
    {selected : Point} {ready out next : State} {control : Control} {joined : Layers}
    {went2 : iface.Went}
    (selectTcp : ∀ (point : Layers) (_tick : U64),
      PollReach tcp udp api point (chooseTransport point .First))
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (hooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (keepStackReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (reachSelected : PollReach tcp udp api initial selected.joined)
    (txSelected : TxDeviceTrace driver now dev0 priorOps selected.concrete.dev)
    (matched1 : TurnStepJoinedByRows driver tcp udp now
      selected.concrete.ifaceState selected.concrete.dev selected.concrete.sockets
      selected.control selected.joined .Sent ops1 out.ifaceState out.dev out.sockets control joined)
    (step1 : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (.Sent, out.toTuple))
    (hq : TcpSentLowerQuietAt ready.ifaceState.stack)
    (hmax : ready.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (outLive : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
      ⟨out, control, joined⟩)
    (active2 : went2 ≠ .Nothing)
    (step2 : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp out.ifaceState now
      out.dev out.sockets = ok (went2, next.toTuple)) :
    let ptOut : Point := ⟨out, control, joined⟩
    TcpSentLowerQuietAt ptOut.concrete.ifaceState.stack ∧
      ∃ (selected2 : Point), ∃ priorOps2 control2 joined2 ops2,
        PollReach tcp udp api initial selected2.joined ∧
        TxDeviceTrace driver now dev0 priorOps2 selected2.concrete.dev ∧
        selected2.concrete.ifaceState.stack.last_now = ptOut.concrete.ifaceState.stack.last_now ∧
        TurnStepJoinedByRows driver tcp udp now selected2.concrete.ifaceState selected2.concrete.dev
          selected2.concrete.sockets selected2.control selected2.joined went2 ops2
          next.ifaceState next.dev next.sockets control2 joined2 ∧
        UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)
          ⟨next, control2, joined2⟩ := by
  intro ptOut
  obtain ⟨hReach1, hTx1, _, hq1, _, _, hQuiet1⟩ :=
    tcp_sent_settled_exact_cursor_quiet reachSelected txSelected matched1 step1 hq hmax
  exact ⟨hq1, tcp_active_exact_with_network (pt := ptOut) selectTcp extract hooks keepStackReady
    hReach1 hTx1 outLive hQuiet1 active2 step2⟩

end ActiveContinuation

/-! ## Section 5: Multi-segment `.Sent` burst transfer across `TcpTurnRun` -/

/-- Any `.Sent`-ending native TCP turn burst (`TcpTurnRun` with `went = .Sent`)
preserves `TcpSentLowerQuietAt` and `last_now ≤ facade.MAX_INSTANT_MS` across
every intermediate and final `.Sent` emission on both media. -/
theorem tcp_turn_run_sent_keeps_lowerQuietAt {isIp udpMay sent finalSent : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent .Sent)
    (hq : TcpSentLowerQuietAt s.stack)
    (hmax : s.stack.last_now ≤ facade.MAX_INSTANT_MS) :
    TcpSentLowerQuietAt s'.stack ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  generalize hwent : (iface.Went.Sent : iface.Went) = went at run
  induction run with
  | stop notSent _ => exact (notSent hwent.symm).elim
  | sentIdle _ _ _ _ => cases hwent
  | sentYieldWake step _ _ _ _ =>
    obtain ⟨hq', hln, hmax', _⟩ := tcp_step_sent_keeps_lowerQuietAt_of_max_instant_ms step hq hmax
    exact ⟨hq', hln, hmax'⟩
  | sentYield step _ _ =>
    obtain ⟨hq', hln, hmax', _⟩ := tcp_step_sent_keeps_lowerQuietAt_of_max_instant_ms step hq hmax
    exact ⟨hq', hln, hmax'⟩
  | sentMoreWake step _ _ _ _ _ ih =>
    obtain ⟨hq1, hln1, hmax1, _⟩ := tcp_step_sent_keeps_lowerQuietAt_of_max_instant_ms step hq hmax
    obtain ⟨hq2, hln2, hmax2⟩ := ih hq1 hmax1 hwent
    exact ⟨hq2, hln2.trans hln1, hmax2⟩
  | sentMore step _ _ _ ih =>
    obtain ⟨hq1, hln1, hmax1, _⟩ := tcp_step_sent_keeps_lowerQuietAt_of_max_instant_ms step hq hmax
    obtain ⟨hq2, hln2, hmax2⟩ := ih hq1 hmax1 hwent
    exact ⟨hq2, hln2.trans hln1, hmax2⟩

end TcpSentLowerQuiet

#print axioms TcpSentLowerQuietAt.toPrepareFixedAt
#print axioms tcpSentLowerPrepareFixedAt_to_chainPrepare
#print axioms tcpSentLowerQuietAt_to_chainPrepare
#print axioms tcp_step_sent_keeps_ipClock
#print axioms tcp_step_sent_bareIp_keeps_lowerStackReady
#print axioms tcp_step_sent_bareIp_keeps_lowerPrepareFixedAt
#print axioms tcp_step_sent_keeps_lowerQuietAt
#print axioms tcp_step_sent_keeps_lowerQuietAt_of_max_instant_ms
#print axioms tcp_step_sent_keeps_component_prepares
#print axioms tcp_step_sent_keeps_component_prepares_of_max_instant_ms
#print axioms tcp_step_sent_keeps_needs_link_drain_and_ip_quiet
#print axioms tcp_sent_settled_exact_cursor_quiet
#print axioms tcp_sent_settled_exact_cursor_prepare_fixed
#print axioms tcp_sent_continues_with_active_exact_network
#print axioms tcp_turn_run_sent_keeps_lowerQuietAt

end StackGlue.Poll
