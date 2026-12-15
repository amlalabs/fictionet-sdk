import StackProofs.Top.Glue.PollTcpAfterLower
import StackProofs.Top.Glue.PollTcpAfterIdleRetry
import StackProofs.Top.Glue.PollTcpFallback
import StackProofs.Top.Glue.PollTcpTurnLiveOutcome
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollLiveEgress

/-! Core sub-bundle definitions (`TcpEgressTurnSpec`, `UdpActiveTurnHooks`,
`TcpFirstNothingFallback`), idle `tcp_step` inversion (`tcp_step_nothing_inv`),
and unified `TcpTurnRun` first-step plus burst-tail lifting helpers, strictly
polymorphic over the joined call API `api`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare ifacePrepare)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-! ## Section 1: Idle `tcp_step` inversion -/

private theorem prepare_tcp_ip_none_inv
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (h : tx.Stack.prepare_tcp_ip Tcp st t = ok (.None, st', t')) :
    st' = st ∧ (tcpLayer Tcp).prepare t st.last_now = ok (none, t') := by
  unfold tx.Stack.prepare_tcp_ip at h
  obtain ⟨⟨o, _⟩, hPrep, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h); exact ⟨rfl, hPrep⟩
  | some _ =>
    obtain ⟨sending, -, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ | Never _ => obtain ⟨_, -, h⟩ := Library.bind_ok_inv h; cases (Prod.mk.inj (Library.ok_inj h)).1
    | Later =>
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h; obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      cases (Prod.mk.inj (Library.ok_inj h)).1

private theorem prepare_tcp_eth_none_inv
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (h : tx.Stack.prepare_tcp_eth Tcp st t = ok (.None, st', t')) :
    st' = st ∧ (tcpLayer Tcp).prepare t st.last_now = ok (none, t') := by
  unfold tx.Stack.prepare_tcp_eth at h
  obtain ⟨⟨o, _⟩, hPrep, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h); exact ⟨rfl, hPrep⟩
  | some _ =>
    obtain ⟨sending, -, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ =>
      obtain ⟨⟨stTo, _⟩, -, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      cases stTo with
      | Now _ =>
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h; obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h <;> cases (Prod.mk.inj (Library.ok_inj h)).1
      | Later =>
        obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
        cases (Prod.mk.inj (Library.ok_inj h)).1
      | Never _ =>
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h; obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        cases (Prod.mk.inj (Library.ok_inj h)).1
    | Later =>
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h; obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      cases (Prod.mk.inj (Library.ok_inj h)).1
    | Never _ => obtain ⟨_, -, h⟩ := Library.bind_ok_inv h; cases (Prod.mk.inj (Library.ok_inj h)).1

/-- Whenever `InterfaceOf.tcp_step` returns `Went.Nothing` (bare IP or
Ethernet), the interface state and device are unchanged and the socket set
records the exact idle `Tcp.prepare` writeback. -/
theorem tcp_step_nothing_inv {isIp : Bool}
    {s s1 : iface.InterfaceOf R MB} {dev dev1 : D} {set set1 : Sockets}
    (ran : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Nothing, s1, dev1, set1)) :
    s1 = s ∧ dev1 = dev ∧
    ∃ idleTcp,
      (tcpLayer Tcp).prepare set.tcp.host s.stack.last_now = ok (none, idleTcp) ∧
      set1 = { set with tcp := { set.tcp with host := idleTcp } } := by
  unfold iface.egress.InterfaceOf.tcp_step at ran
  cases isIp with
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨tis, st1, t1⟩, hPrep, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases tis with
    | None =>
      simp only [ok.injEq, Prod.mk.injEq] at ran; obtain ⟨-, rfl, rfl, rfl⟩ := ran
      obtain ⟨rfl, hIdle⟩ := prepare_tcp_ip_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, t1, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj ran)).1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran <;> cases (Prod.mk.inj (Library.ok_inj ran)).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨⟨tes, st1, t1⟩, hPrep, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases tes with
    | None =>
      simp only [ok.injEq, Prod.mk.injEq] at ran; obtain ⟨-, rfl, rfl, rfl⟩ := ran
      obtain ⟨rfl, hIdle⟩ := prepare_tcp_eth_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, t1, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj ran)).1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran <;> cases (Prod.mk.inj (Library.ok_inj ran)).1

/-! ## Section 2: Clean TCP-only sub-bundle and UDP-active complement -/

/-- Exact handoff produced when TCP runs first (`turn = .First`, `due = true`,
`waits = true`) and `tcp_turn` returns `Went.Nothing`:
- `afterSent`: TCP already sent one frame (`sentIdle`), so `mid` is already at
  an exact `PollReach` cursor.
- `afterIdle`: TCP sent zero frames and performed an idle `Tcp.prepare` plus
  `egress_done`, keeping the original `EgressCursor` intact for UDP fallback. -/
inductive TcpFirstNothingFallback
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) (dev0 : D) (ready mid : State) : Prop
  | afterSent {pt : Point} {ops : List (FrameOp D)}
      (concreteEq : pt.concrete = mid)
      (reach : PollReach tcp udp api initial pt.joined)
      (tx : TxDeviceTrace driver now dev0 ops mid.dev)
      (future : mid.ifaceState.stack.last_now < mid.sockets.tcp.due_at)
      (live : inv pt) :
      TcpFirstNothingFallback driver now tcp udp api initial inv dev0 ready mid
  | afterIdle {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
      {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
      (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
      (tcpIdle : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        ready.sockets.tcp.host ready.ifaceState.stack.last_now = ok (none, idleTcp))
      (done : sockets.tcp.TcpSockets.egress_done tcp
        { ready.sockets.tcp with host := idleTcp } false = ok tcpDone)
      (midEq : mid = { ready with sockets := { ready.sockets with tcp := tcpDone } }) :
      TcpFirstNothingFallback driver now tcp udp api initial inv dev0 ready mid

/-- TCP-only sub-bundle directly usable by `EgressHistorySpec.turn`. Strictly
polymorphic over the joined call API `api`, preserving exact socket writebacks,
`RelatedByRows`, and all reachable reservations without assuming stale UDP
selection or extra row extensionality. Every step field only requires active
outcomes (`went ≠ .Nothing`); all `Went.Nothing` outcomes are closed via
`tcp_step_nothing_inv`, `egress_complete_idle_pair`, `egress_idle_pair_after_lower`,
and `PollTcpFallback.tcp_nothing_fallback`. -/
structure TcpEgressTurnSpec
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) : Prop where
  rowsLaw :
    RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  invRelated : ∀ pt : Point, inv pt →
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined
  stepTcpExact : ∀ (before : Point) (after : State) (went : iface.Went),
    inv before → went ≠ .Nothing →
    (before.concrete.ifaceState.stack.turn = .First ∨
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        before.concrete.sockets.udp.udp before.concrete.ifaceState.stack.last_now =
          ok (none, before.concrete.sockets.udp.udp)) →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets = ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩
  stepTcpFirstAfterIdle : ∀ (pre post : Point) (after : State) (went : iface.Went),
    LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post →
    post.concrete.sockets = pre.concrete.sockets →
    post.concrete.ifaceState =
      { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack } →
    post.concrete.ifaceState.stack.turn = .First →
    went ≠ .Nothing → inv pre → inv post →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp post.concrete.ifaceState now
      post.concrete.dev post.concrete.sockets = ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
        pre.concrete.sockets pre.control pre.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩
  stepTcpFallback : ∀ {before : Point} {nativeStart after : State} {went : iface.Went}
    {networkPending : layer.Pending (fictionet_interface_packets.Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr},
    TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp →
    went ≠ .Nothing → inv before →
    (∃ readyPt : Point,
      readyPt.concrete.ifaceState = nativeStart.ifaceState ∧
      readyPt.concrete.dev = nativeStart.dev ∧
      readyPt.concrete.sockets.tcp = nativeStart.sockets.tcp ∧
      inv readyPt) →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩
  wakeInv : LiveTcpWakeInv tcp inv
  doneInv : LiveTcpDoneInv tcp inv
  exactLowerQuiet : ∀ pt : Point, inv pt →
    ∃ networkPending,
      chainPrepare R MB
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip,
        networkPending⟩)
  invQuietPair : ∀ (pre readyPt : Point) (idleTcp : fictionet_layer_tcp.Tcp TM B G C O)
    (idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr)
    (networkPending' : layer.Pending (fictionet_interface_packets.Frame U32)) (joined : Layers),
    inv pre → inv readyPt →
    (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
      readyPt.concrete.sockets.tcp.host readyPt.concrete.ifaceState.stack.last_now =
        ok (none, idleTcp) →
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
      pre.concrete.sockets.udp.udp readyPt.concrete.ifaceState.stack.last_now =
        ok (none, idleUdp) →
    let nextSockets : Sockets :=
      { readyPt.concrete.sockets with
        tcp := { readyPt.concrete.sockets.tcp with host := idleTcp },
        udp := { readyPt.concrete.sockets.udp with udp := idleUdp } }
    let nextControl : Control :=
      { pre.control with networkPending := networkPending', transportPending := .Nothing }
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      readyPt.concrete.ifaceState nextSockets nextControl joined →
    inv ⟨{ readyPt.concrete with sockets := nextSockets }, nextControl, joined⟩

/-- Minimal UDP-active complement for `EgressHistorySpec.turn`, leaving only
the three UDP-active branches to the UDP integration lane. -/
structure UdpActiveTurnHooks
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) : Prop where
  udpOnlyOnTcpTurn : ∀ {dev0 : D} {ready after : State} {changed marked : Bool} {went : iface.Went},
    EgressCursor driver now tcp udp api initial inv dev0 ready →
    EgressEligibility tcp udp ready udpEmpty tcpIdle false true →
    ready.ifaceState.stack.turn = .First →
    iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now ready.dev
      ready.sockets false changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after
  udpFallbackAfterTcpNothing : ∀ {dev0 : D} {ready mid after : State}
    {changed1 marked : Bool} {went : iface.Went},
    EgressEligibility tcp udp ready udpEmpty tcpIdle true true →
    ready.ifaceState.stack.turn = .First →
    TcpFirstNothingFallback driver now tcp udp api initial inv dev0 ready mid →
    iface.egress.InterfaceOf.udp_turn isIp driver tcp udp mid.ifaceState now mid.dev mid.sockets
      false changed1 =
      ok (went, after.ifaceState, after.dev, after.sockets, marked) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after
  udpFirstActiveOrOnly : ∀ {dev0 : D} {ready after : State}
    {due changed marked : Bool} {went : iface.Went},
    EgressCursor driver now tcp udp api initial inv dev0 ready →
    EgressEligibility tcp udp ready udpEmpty tcpIdle due true →
    ready.ifaceState.stack.turn = .Second →
    (went ≠ .Nothing ∨ due = false) →
    iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now ready.dev
      ready.sockets due changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after

/-! ## Section 3: Unified quiet-pair closure and `TcpTurnRun` lifting helpers -/

section Helpers

theorem close_exact_zero_send_quiet
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ops0 : List (FrameOp D)} {pt : Point}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O} {active : Bool}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (reach : PollReach tcp udp api initial pt.joined)
    (tx : TxDeviceTrace driver now dev0 ops0 pt.concrete.dev) (livePt : inv pt)
    (tcpIdle : (tcpLayer Tcp).prepare pt.concrete.sockets.tcp.host
      pt.concrete.ifaceState.stack.last_now = ok (none, idleTcp))
    (udpQuiet : (udpLayer Udp).prepare pt.concrete.sockets.udp.udp
      pt.concrete.ifaceState.stack.last_now = ok (none, pt.concrete.sockets.udp.udp))
    (done : sockets.tcp.TcpSockets.egress_done tcp
      { pt.concrete.sockets.tcp with host := idleTcp } active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
      { pt.concrete with sockets := { pt.concrete.sockets with tcp := tcpDone } } := by
  obtain ⟨netPend, hQuiet⟩ := spec.exactLowerQuiet pt livePt
  have hRel := spec.invRelated pt livePt
  have hLower : chainPrepare R MB pt.joined.lower pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip, netPend⟩) := by
    have hL : pt.joined.lower =
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower := by
      rw [hRel.2]; rfl
    rw [hL]; exact hQuiet
  let nextSockets : Sockets :=
    { pt.concrete.sockets with tcp := { pt.concrete.sockets.tcp with host := idleTcp } }
  have hSocksEq :
      { pt.concrete.sockets with
        tcp := { pt.concrete.sockets.tcp with host := idleTcp },
        udp := { pt.concrete.sockets.udp with udp := pt.concrete.sockets.udp.udp } } =
      nextSockets := by rcases pt with ⟨⟨_, _, ⟨_, ⟨_, _, _⟩, _⟩⟩, _, _⟩; rfl
  let afterIdle : Point :=
    ⟨{ pt.concrete with sockets := nextSockets },
     { pt.control with networkPending := netPend, transportPending := .Nothing }, pt.joined⟩
  obtain ⟨joined', hPrep, hRel'⟩ :=
    egress_complete_idle_pair (before := pt) (after := afterIdle)
      spec.rowsLaw hRel hLower rfl tcpIdle udpQuiet
  let rawPt : Point :=
    ⟨afterIdle.concrete, { pt.control with networkPending := netPend, transportPending := .Nothing },
     joined'⟩
  have hLiveRaw : inv rawPt := by
    have h := spec.invQuietPair pt pt idleTcp pt.concrete.sockets.udp.udp netPend joined'
      livePt livePt tcpIdle udpQuiet (by simpa only [hSocksEq] using hRel')
    simpa only [hSocksEq] using h
  exact .settled (pt := { rawPt with concrete := { rawPt.concrete with
      sockets := { rawPt.concrete.sockets with tcp := tcpDone } } })
    (fun h => by cases h) (Reach.prepare reach hPrep) tx (spec.doneInv rawPt active tcpDone hLiveRaw done)

theorem close_tcp_first_zero_send_quiet
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready : State}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (tcpIdle : (tcpLayer Tcp).prepare ready.sockets.tcp.host ready.ifaceState.stack.last_now =
      ok (none, idleTcp))
    (udpQuiet : (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
      ok (none, ready.sockets.udp.udp))
    (done : sockets.tcp.TcpSockets.egress_done tcp
      { ready.sockets.tcp with host := idleTcp } false = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
      { ready with sockets := { ready.sockets with tcp := tcpDone } } := by
  cases cursor with
  | @exact pt ops reach tx livePt =>
    exact close_exact_zero_send_quiet spec reach tx livePt tcpIdle udpQuiet done
  | @afterLowerIdle pre post ops reach tx lower socketsEq ifaceEq livePre livePost =>
    have hClock := lower.idle_keeps_last_now
    have hTcpPre : (tcpLayer Tcp).prepare pre.concrete.sockets.tcp.host
        pre.concrete.ifaceState.stack.last_now = ok (none, idleTcp) := by
      simpa only [socketsEq, hClock] using tcpIdle
    have hUdpPre : (udpLayer Udp).prepare pre.concrete.sockets.udp.udp
        pre.concrete.ifaceState.stack.last_now = ok (none, post.concrete.sockets.udp.udp) := by
      simpa only [socketsEq, hClock] using udpQuiet
    let nextSockets : Sockets :=
      { post.concrete.sockets with tcp := { post.concrete.sockets.tcp with host := idleTcp } }
    have hSocksEq :
        { post.concrete.sockets with
          tcp := { post.concrete.sockets.tcp with host := idleTcp },
          udp := { post.concrete.sockets.udp with udp := post.concrete.sockets.udp.udp } } =
        nextSockets := by rcases post with ⟨⟨_, _, ⟨_, ⟨_, _, _⟩, _⟩⟩, _, _⟩; rfl
    let afterIdle : Point := ⟨{ post.concrete with sockets := nextSockets }, post.control, post.joined⟩
    obtain ⟨joined', hReach', hRel'⟩ :=
      egress_idle_pair_after_lower (before := pre) (lowerOut := post) (after := afterIdle)
        spec.rowsLaw reach lower (spec.invRelated pre livePre) (spec.invRelated post livePost)
        rfl rfl hTcpPre hUdpPre
    let rawPt : Point :=
      ⟨afterIdle.concrete,
       { pre.control with networkPending := post.control.networkPending, transportPending := .Nothing },
       joined'⟩
    have hLiveRaw : inv rawPt := by
      have hUdpAtPost : (udpLayer Udp).prepare pre.concrete.sockets.udp.udp
          post.concrete.ifaceState.stack.last_now = ok (none, post.concrete.sockets.udp.udp) := by
        simpa only [socketsEq] using udpQuiet
      have h := spec.invQuietPair pre post idleTcp post.concrete.sockets.udp.udp
        post.control.networkPending joined' livePre livePost tcpIdle hUdpAtPost
        (by simpa only [hSocksEq] using hRel')
      simpa only [hSocksEq] using h
    exact .settled (pt := { rawPt with concrete := { rawPt.concrete with
        sockets := { rawPt.concrete.sockets with tcp := tcpDone } } })
      (fun h => by cases h) hReach' tx (spec.doneInv rawPt false tcpDone hLiveRaw done)

theorem lift_tcp_first_active_step
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {went : iface.Went}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (tcpFirst : ready.ifaceState.stack.turn = .First) (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    ∃ (pre : Point), ∃ ops0 control joined ops1,
      PollReach tcp udp api initial pre.joined ∧
      TxDeviceTrace driver now dev0 ops0 pre.concrete.dev ∧
      pre.concrete.ifaceState.stack.last_now = ready.ifaceState.stack.last_now ∧
      TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
        pre.concrete.sockets pre.control pre.joined went ops1
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩ := by
  cases cursor with
  | @exact pt ops0 reach tx livePt =>
    obtain ⟨c, j, ops1, witness, liveAfter⟩ :=
      spec.stepTcpExact pt after went livePt active (Or.inl tcpFirst) step
    exact ⟨pt, ops0, c, j, ops1, reach, tx, rfl, witness, liveAfter⟩
  | @afterLowerIdle pre post ops0 reach tx lower socketsEq ifaceEq livePre livePost =>
    have hRec := idle_lower_prepare_receipts (spec.invRelated pre livePre)
      (spec.invRelated post livePost) lower
    obtain ⟨c, j, ops1, witness, liveAfter⟩ :=
      spec.stepTcpFirstAfterIdle pre post after went lower socketsEq ifaceEq tcpFirst active
        livePre livePost step
    exact ⟨pre, ops0, c, j, ops1, reach, hRec.2.2.1 ▸ tx, hRec.2.1.symm, witness, liveAfter⟩

/-- Apply the native TCP completion sweep to a settled or retry outcome. -/
theorem TurnHistoryOutcome.finishTcp
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {mid : State} {went : iface.Went} {active : Bool}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (outcome : TurnHistoryOutcome driver now tcp udp api initial inv dev0 went mid)
    (done : LiveTcpDoneInv tcp inv)
    (swept : sockets.tcp.TcpSockets.egress_done tcp mid.sockets.tcp active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went
      { mid with sockets := { mid.sockets with tcp := tcpDone } } := by
  cases outcome with
  | @settled _ point _ notRetry reach tx live =>
    exact .settled (pt := { point with concrete := { point.concrete with
      sockets := { point.concrete.sockets with tcp := tcpDone } } })
      notRetry reach tx (done point active tcpDone live swept)
  | @retry pre point _ reach tx handoff live =>
    exact .retry (preRetry := pre)
      (mid := { point with concrete := { point.concrete with
        sockets := { point.concrete.sockets with tcp := tcpDone } } })
      reach tx (retryHandoff_with_sockets _ handoff) (done point active tcpDone live swept)

theorem outcome_of_active_stop
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ops0 ops1 : List (FrameOp D)}
    {pre : Point} {mid after : State} {c : Control} {j : Layers}
    {went : iface.Went} {activeFlag : Bool}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (done : LiveTcpDoneInv tcp inv)
    (reach : PollReach tcp udp api initial pre.joined)
    (tx0 : TxDeviceTrace driver now dev0 ops0 pre.concrete.dev)
    (notSent : went ≠ .Sent) (notNothing : went ≠ .Nothing)
    (witness : TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
      pre.concrete.sockets pre.control pre.joined went ops1
      mid.ifaceState mid.dev mid.sockets c j)
    (clock : mid.ifaceState.stack.last_now = pre.concrete.ifaceState.stack.last_now)
    (liveMid : inv ⟨mid, c, j⟩)
    (swept : sockets.tcp.TcpSockets.egress_done tcp mid.sockets.tcp activeFlag = ok tcpDone)
    (afterEq : after = { mid with sockets := { mid.sockets with tcp := tcpDone } }) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  let midPt : Point := ⟨mid, c, j⟩
  let donePt : Point :=
    { midPt with concrete := { midPt.concrete with sockets := { midPt.concrete.sockets with tcp := tcpDone } } }
  have hLiveDone : inv donePt := done midPt activeFlag tcpDone liveMid swept
  rw [afterEq]
  cases went with
  | Sent => exact (notSent rfl).elim
  | Nothing => exact (notNothing rfl).elim
  | Full =>
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches (before := pre) (after := midPt)
      reach witness (Or.inr rfl)
    exact .settled (pt := donePt) (fun h => by cases h) hReach' (tx0.append hTx1) hLiveDone
  | Retry =>
    have hOps : ops1 = [] := by
      rcases pre with ⟨⟨_, _, _⟩, _, _⟩; rcases mid with ⟨_, _, _⟩; cases witness; rfl
    subst hOps
    have hTx1 := turn_step_tx_trace witness
    have hHandoff : RetryHandoff driver now tcp udp api initial pre donePt :=
      retryHandoff_with_sockets { mid.sockets with tcp := tcpDone }
        (retryHandoff_of_turnStepJoined (preRetry := pre) (mid := midPt) witness clock)
    exact .retry (preRetry := pre) (mid := donePt) reach (tx0.append hTx1) hHandoff hLiveDone

/-- Fold a native TCP burst with a guard on the current UDP and stack
state, carried by the actual successful TCP step. -/
theorem tcp_turn_run_tail_of_guard
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {sent finalSent : Bool} {went : iface.Went}
    (wakeInv : LiveTcpWakeInv tcp inv) (doneInv : LiveTcpDoneInv tcp inv)
    (Guard : fictionet_layer_udp.Udp UM U P Rows Addr → Stack R MB → Prop)
    (keepGuard : ∀ {s₁ s₂ : iface.InterfaceOf R MB} {dev₁ dev₂ : D} {set₁ set₂ : Sockets},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s₁ now dev₁ set₁ = ok (.Sent, s₂, dev₂, set₂) →
      Guard set₁.udp.udp s₁.stack → Guard set₂.udp.udp s₂.stack)
    (replayActive : ∀ {pt : Point} {out : State} {w : iface.Went} {priorOps : List (FrameOp D)},
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 priorOps pt.concrete.dev → inv pt →
      Guard pt.concrete.sockets.udp.udp pt.concrete.ifaceState.stack →
      w ≠ .Nothing →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp pt.concrete.ifaceState now
        pt.concrete.dev pt.concrete.sockets = ok (w, out.toTuple) →
      ∃ (selected : Point), ∃ priorOps' control joined ops,
        PollReach tcp udp api initial selected.joined ∧
        TxDeviceTrace driver now dev0 priorOps' selected.concrete.dev ∧
        selected.concrete.ifaceState.stack.last_now = pt.concrete.ifaceState.stack.last_now ∧
        TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
          selected.concrete.sockets selected.control selected.joined w ops
          out.ifaceState out.dev out.sockets control joined ∧ inv ⟨out, control, joined⟩)
    (replayIdle : ∀ {pt : Point} {ops : List (FrameOp D)} {active : Bool}
      {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
      {tcpDone : sockets.tcp.TcpSockets TM TE B G C O},
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 ops pt.concrete.dev → inv pt →
      Guard pt.concrete.sockets.udp.udp pt.concrete.ifaceState.stack →
      (tcpLayer Tcp).prepare pt.concrete.sockets.tcp.host
        pt.concrete.ifaceState.stack.last_now = ok (none, idleTcp) →
      sockets.tcp.TcpSockets.egress_done tcp
        { pt.concrete.sockets.tcp with host := idleTcp } active = ok tcpDone →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
        { pt.concrete with sockets := { pt.concrete.sockets with tcp := tcpDone } })
    (run : TcpTurnRun isIp driver tcp udp now false s dev set sent s' dev' set' finalSent went)
    (replayOutcome : ∀ {pt : Point} {out : State} {w : iface.Went} {priorOps : List (FrameOp D)},
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 priorOps pt.concrete.dev → inv pt →
      Guard pt.concrete.sockets.udp.udp pt.concrete.ifaceState.stack →
      w ≠ .Nothing →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp pt.concrete.ifaceState now
        pt.concrete.dev pt.concrete.sockets = ok (w, out.toTuple) →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 w out :=
      fun {_ out _ _} reach tx live guarded active step => by
        obtain ⟨selected, _, control, joined, _, reached, trace, clock, witness, kept⟩ :=
          replayActive reach tx live guarded active step
        exact turnHistoryOutcome_of_turnStepJoined (before := selected) (after := ⟨out, control, joined⟩)
          reached trace witness (fun _ => (tcp_step_keeps_udp isIp driver tcp udp step).2.trans clock.symm)
          (fun impossible => (active impossible).elim) kept) :
    ∀ {pt : Point} {ops0 : List (FrameOp D)} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
      {after : State},
      pt.concrete = ⟨s, dev, set⟩ →
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 ops0 pt.concrete.dev → inv pt →
      Guard set.udp.udp s.stack →
      sockets.tcp.TcpSockets.egress_done tcp set'.tcp (finalSent || wentActive went) = ok tcpDone →
      after = ⟨s', dev', { set' with tcp := tcpDone }⟩ →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  induction run with
  | @stop s1 s2 dev1 dev2 set1 set2 sent1 w1 notSent step =>
    intro pt ops0 tcpDone after hPt reach tx0 livePt hUdp swept hAfter
    rcases pt with ⟨⟨sP, devP, setP⟩, cP, jP⟩; cases hPt
    cases w1 with
    | Sent => exact (notSent rfl).elim
    | Nothing =>
      obtain ⟨rfl, rfl, idleTcp, hTcpIdle, rfl⟩ := tcp_step_nothing_inv step
      rw [hAfter]; exact replayIdle reach tx0 livePt hUdp hTcpIdle swept
    | Full | Retry =>
      let mid : State := ⟨s2, dev2, set2⟩
      have settled := replayOutcome (pt := ⟨⟨s1, dev1, set1⟩, cP, jP⟩) (out := mid)
        reach tx0 livePt hUdp (by simp) step
      rw [hAfter]
      exact settled.finishTcp doneInv swept
  | @sentIdle s1 s2 dev1 dev2 set1 set2 sent1 wake step idle nz _ =>
    intro pt ops0 tcpDone after hPt reach tx0 livePt hUdp swept hAfter
    rcases pt with ⟨⟨sP, devP, setP⟩, cP, jP⟩; cases hPt
    let mid : State := ⟨s2, dev2, set2⟩
    obtain ⟨c, j, _, hReach', hTx, liveMid⟩ :=
      (replayOutcome (pt := ⟨⟨s1, dev1, set1⟩, cP, jP⟩) (out := mid) reach tx0 livePt hUdp (by intro impossible; cases impossible) step).sent_parts
    let wakedPt : Point := ⟨⟨s2, dev2, { set2 with tcp := { set2.tcp with due_at := wake } }⟩, c, j⟩
    rw [hAfter]
    exact .settled (pt := { wakedPt with concrete := { wakedPt.concrete with
        sockets := { wakedPt.concrete.sockets with tcp := tcpDone } } })
      (fun h => by cases h) hReach' hTx
      (doneInv wakedPt _ tcpDone (wakeInv ⟨mid, c, j⟩ wake liveMid idle nz) swept)
  | sentYieldWake _ _ _ _ yield | sentYield _ _ yield => cases yield
  | @sentMoreWake s1 sMid s2 dev1 devMid dev2 set1 setMid set2 sent1 finalSent1 wake w1
      step idle nz _ _ _ ih =>
    intro pt ops0 tcpDone after hPt reach tx0 livePt hUdp swept hAfter
    rcases pt with ⟨⟨sP, devP, setP⟩, cP, jP⟩; cases hPt
    let mid : State := ⟨sMid, devMid, setMid⟩
    obtain ⟨c, j, _, hReach', hTx, liveMid⟩ :=
      (replayOutcome (pt := ⟨⟨s1, dev1, set1⟩, cP, jP⟩) (out := mid) reach tx0 livePt hUdp (by intro impossible; cases impossible) step).sent_parts
    have hUdpMid := keepGuard step hUdp
    let wakedPt : Point :=
      ⟨⟨sMid, devMid, { setMid with tcp := { setMid.tcp with due_at := wake } }⟩, c, j⟩
    exact ih (pt := wakedPt) rfl hReach' hTx
      (wakeInv ⟨mid, c, j⟩ wake liveMid idle nz) hUdpMid swept hAfter
  | @sentMore s1 sMid s2 dev1 devMid dev2 set1 setMid set2 sent1 finalSent1 w1 step _ _ _ ih =>
    intro pt ops0 tcpDone after hPt reach tx0 livePt hUdp swept hAfter
    rcases pt with ⟨⟨sP, devP, setP⟩, cP, jP⟩; cases hPt
    let mid : State := ⟨sMid, devMid, setMid⟩
    obtain ⟨c, j, _, hReach', hTx, liveMid⟩ :=
      (replayOutcome (pt := ⟨⟨s1, dev1, set1⟩, cP, jP⟩) (out := mid) reach tx0 livePt hUdp (by intro impossible; cases impossible) step).sent_parts
    have hUdpMid := keepGuard step hUdp
    exact ih (pt := ⟨mid, c, j⟩) rfl hReach' hTx liveMid hUdpMid swept hAfter

/-- Fold a native TCP burst using receipts for the active and idle exact steps. -/
theorem tcp_turn_run_tail
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {sent finalSent : Bool} {went : iface.Went}
    (wakeInv : LiveTcpWakeInv tcp inv) (doneInv : LiveTcpDoneInv tcp inv)
    (Guard : fictionet_layer_udp.Udp UM U P Rows Addr → U64 → Prop)
    (replayActive : ∀ {pt : Point} {out : State} {w : iface.Went} {priorOps : List (FrameOp D)},
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 priorOps pt.concrete.dev → inv pt →
      Guard pt.concrete.sockets.udp.udp pt.concrete.ifaceState.stack.last_now →
      w ≠ .Nothing →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp pt.concrete.ifaceState now
        pt.concrete.dev pt.concrete.sockets = ok (w, out.toTuple) →
      ∃ (selected : Point), ∃ priorOps' control joined ops,
        PollReach tcp udp api initial selected.joined ∧
        TxDeviceTrace driver now dev0 priorOps' selected.concrete.dev ∧
        selected.concrete.ifaceState.stack.last_now = pt.concrete.ifaceState.stack.last_now ∧
        TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
          selected.concrete.sockets selected.control selected.joined w ops
          out.ifaceState out.dev out.sockets control joined ∧ inv ⟨out, control, joined⟩)
    (replayIdle : ∀ {pt : Point} {ops : List (FrameOp D)} {active : Bool}
      {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
      {tcpDone : sockets.tcp.TcpSockets TM TE B G C O},
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 ops pt.concrete.dev → inv pt →
      Guard pt.concrete.sockets.udp.udp pt.concrete.ifaceState.stack.last_now →
      (tcpLayer Tcp).prepare pt.concrete.sockets.tcp.host
        pt.concrete.ifaceState.stack.last_now = ok (none, idleTcp) →
      sockets.tcp.TcpSockets.egress_done tcp
        { pt.concrete.sockets.tcp with host := idleTcp } active = ok tcpDone →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Nothing
        { pt.concrete with sockets := { pt.concrete.sockets with tcp := tcpDone } })
    (run : TcpTurnRun isIp driver tcp udp now false s dev set sent s' dev' set' finalSent went) :
    ∀ {pt : Point} {ops0 : List (FrameOp D)} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
      {after : State},
      pt.concrete = ⟨s, dev, set⟩ →
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 ops0 pt.concrete.dev → inv pt →
      Guard set.udp.udp s.stack.last_now →
      sockets.tcp.TcpSockets.egress_done tcp set'.tcp (finalSent || wentActive went) = ok tcpDone →
      after = ⟨s', dev', { set' with tcp := tcpDone }⟩ →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after :=
  tcp_turn_run_tail_of_guard wakeInv doneInv (fun udp stack => Guard udp stack.last_now)
    (fun step guarded => by
      have kept := tcp_step_keeps_udp isIp driver tcp udp step
      rw [kept.2, congrArg (fun u => u.udp) kept.1]
      exact guarded)
    replayActive replayIdle run

theorem tcp_turn_run_tail_udp_idle
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {sent finalSent : Bool} {went : iface.Went}
    (spec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (run : TcpTurnRun isIp driver tcp udp now false s dev set sent s' dev' set' finalSent went) :
    ∀ {pt : Point} {ops0 : List (FrameOp D)} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
      {after : State},
      pt.concrete = ⟨s, dev, set⟩ →
      PollReach tcp udp api initial pt.joined →
      TxDeviceTrace driver now dev0 ops0 pt.concrete.dev → inv pt →
      (udpLayer Udp).prepare set.udp.udp s.stack.last_now = ok (none, set.udp.udp) →
      sockets.tcp.TcpSockets.egress_done tcp set'.tcp (finalSent || wentActive went) = ok tcpDone →
      after = ⟨s', dev', { set' with tcp := tcpDone }⟩ →
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  refine tcp_turn_run_tail spec.wakeInv spec.doneInv
    (fun udp tick => (udpLayer Udp).prepare udp tick = ok (none, udp)) ?_ ?_ run
  · intro pt out went _ reach tx live quiet active returned
    obtain ⟨control, joined, ops, witness, liveOut⟩ :=
      spec.stepTcpExact pt out went live active (Or.inr quiet) returned
    exact ⟨pt, _, control, joined, ops, reach, tx, rfl, witness, liveOut⟩
  · intro pt _ _ _ _ reach tx live udpQuiet tcpIdle done
    exact close_exact_zero_send_quiet spec reach tx live tcpIdle udpQuiet done

end Helpers

#print axioms tcp_step_nothing_inv
#print axioms close_exact_zero_send_quiet
#print axioms close_tcp_first_zero_send_quiet
#print axioms lift_tcp_first_active_step
#print axioms outcome_of_active_stop
#print axioms tcp_turn_run_tail_of_guard
#print axioms tcp_turn_run_tail
#print axioms tcp_turn_run_tail_udp_idle

end StackGlue.Poll
