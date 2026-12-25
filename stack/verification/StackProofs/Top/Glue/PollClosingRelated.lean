import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollLiveEgress
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs

/-! Closing-sweep `RelatedByRows` discharge and egress-to-closing bridge for
`public_poll_history_joined_open_api` (`PollHeadline.lean:48`), plus `too_big`
preservation across `finish_egress_poll` for multi-poll step invariants. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage StackHeadlineJoin StackIpTold StackIpLessons

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "ipMem" => StackEffect.Tx.ipMem R MB

/-! ## Section 1: `RelatedByRows` extraction across egress primitives -/

/-- Any `LiveEgressPoint` directly discharges the `closingRelated` premise of
`public_poll_history_joined_open_api` (`PollHeadline.lean:130`). -/
theorem liveEgressPoint_closingRelated
    (live : Input → State → Prop) (input : Input) (point : Point)
    (h : LiveEgressPoint tcp (live input) point) :
    RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined :=
  h.1

/-- Any invariant that implies exact `Related` discharges `closingRelated` via
`Related.byRows`. -/
theorem related_closingRelated
    (inv : Input → Point → Prop)
    (hRel : ∀ input point, inv input point →
      Related point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (input : Input) (point : Point) (h : inv input point) :
    RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined :=
  (hRel input point h).byRows

/-- Lift an egress-entry invariant into `LiveEgressPoint` using its built-in
`RelatedByRows` witness. -/
theorem liveEgressPoint_of_entry
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {egressLive : State → Prop}
    {controlStart control' : Control} {input : Input} {joined' : Layers}
    (entry : EgressEntryInv tcp udp live controlStart input control' joined')
    (liveState : egressLive input.state) :
    LiveEgressPoint tcp egressLive ⟨input.state, control', joined'⟩ :=
  ⟨entry.relatedByRows, liveState⟩

/-- Every `TurnStepJoinedByRows` carries `RelatedByRows` at both its pre-state
and post-state. -/
theorem turnStepJoinedByRows_relatedByRows
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Sockets} {control control' : Control} {joined joined' : Layers}
    {went : iface.Went} {ops : List (FrameOp D)}
    (step : TurnStepJoinedByRows driver tcp udp now s dev set control joined went ops
      s' dev' set' control' joined') :
    RelatedByRows rowOps s set control joined ∧
    RelatedByRows rowOps s' set' control' joined' := by
  cases step with
  | sent pre _ _ _ _ _ _ _ post _ => exact ⟨pre, post⟩
  | fullNone pre _ _ _ post _ => exact ⟨pre, post⟩
  | fullShort pre _ _ _ _ post _ => exact ⟨pre, post⟩
  | retry pre _ post _ _ _ _ => exact ⟨pre, post⟩
  | nothingJoined pre _ post _ => exact ⟨pre, post⟩
  | nothingHalf pre _ post => exact ⟨pre, post⟩

/-- `TcpSockets.egress_done` preserves `host` and hence preserves `RelatedByRows`. -/
theorem egress_done_keeps_relatedByRows
    {s : iface.InterfaceOf R MB} {set : Sockets} {control : Control} {joined : Layers}
    {sent : Bool} {ts : sockets.tcp.TcpSockets TM TE B G C O}
    (related : RelatedByRows rowOps s set control joined)
    (done : sockets.tcp.TcpSockets.egress_done tcp set.tcp sent = ok ts) :
    ts.host = set.tcp.host ∧
    ts.input = false ∧
    ts.touched = true ∧
    RelatedByRows rowOps s { set with tcp := ts } control joined := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · obtain rfl := Library.ok_inj done
    exact ⟨rfl, rfl, rfl, related⟩
  · obtain ⟨_, _, eq⟩ := Library.bind_ok_inv done
    obtain rfl := Library.ok_inj eq
    exact ⟨rfl, rfl, rfl, related⟩

/-- Every `TcpTurnTraceByRows` ends in a `RelatedByRows` state. -/
theorem tcpTurnTraceByRows_relatedByRows
    {isIp udpMay sent sentOut : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Sockets} {control control' : Control} {joined joined' : Layers}
    {went : iface.Went} {ops : List (FrameOp D)}
    (trace : TcpTurnTraceByRows isIp driver tcp udp now udpMay s dev set control joined sent
      s' dev' set' control' joined' sentOut went ops) :
    RelatedByRows rowOps s' set' control' joined' := by
  induction trace with
  | stop _ _ step => exact (turnStepJoinedByRows_relatedByRows step).2
  | sentIdle _ step _ _ _ => exact (turnStepJoinedByRows_relatedByRows step).2
  | sentYieldWake _ step _ _ _ _ => exact (turnStepJoinedByRows_relatedByRows step).2
  | sentMoreWake _ _ _ _ _ _ _ ih => exact ih
  | sentYield _ step _ _ => exact (turnStepJoinedByRows_relatedByRows step).2
  | sentMore _ _ _ _ _ ih => exact ih

/-- Every `UdpTurnTraceByRows` ends in a `RelatedByRows` state. -/
theorem udpTurnTraceByRows_relatedByRows
    {isIp tcpDue sent sentOut : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Sockets} {control control' : Control} {joined joined' : Layers}
    {went : iface.Went} {ops : List (FrameOp D)}
    (trace : UdpTurnTraceByRows isIp driver tcp udp now tcpDue s dev set control joined sent
      s' dev' set' control' joined' sentOut went ops) :
    RelatedByRows rowOps s' set' control' joined' := by
  induction trace with
  | stop _ _ step => exact (turnStepJoinedByRows_relatedByRows step).2
  | sentYield _ step _ => exact (turnStepJoinedByRows_relatedByRows step).2
  | sentMore _ _ _ _ ih => exact ih

/-- Extract `RelatedByRows` and `live` at the concrete state of an `EgressCursor`
carried over `LiveEgressPoint`. -/
theorem egressCursor_relatedByRows
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {live : State → Prop} {dev0 : D} {state : State}
    (cur : EgressCursor driver now tcp udp api initial (LiveEgressPoint tcp live) dev0 state) :
    ∃ pt : Point,
      pt.concrete = state ∧
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
      live state := by
  cases cur with
  | exact _ _ hLive => exact ⟨_, rfl, hLive.1, hLive.2⟩
  | afterLowerIdle _ _ _ _ _ _ hPost => exact ⟨_, rfl, hPost.1, hPost.2⟩

/-- Extract `RelatedByRows` and `live` at the concrete state of a `LowerDrainHistory`
carried over `LiveEgressPoint`. -/
theorem lowerDrainHistory_relatedByRows
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {live : State → Prop} {dev0 : D} {continues : Bool} {state : State}
    (hist : LowerDrainHistory driver now tcp udp api initial (LiveEgressPoint tcp live) dev0 continues state) :
    ∃ pt : Point,
      pt.concrete = state ∧
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
      live state := by
  cases hist with
  | blocked _ _ hLive => exact ⟨_, rfl, hLive.1, hLive.2⟩
  | idle _ _ _ _ _ _ hPost => exact ⟨_, rfl, hPost.1, hPost.2⟩

/-- Extract `RelatedByRows` and `live` at the concrete state of a `TurnHistoryOutcome`
carried over `LiveEgressPoint`. -/
theorem turnHistoryOutcome_relatedByRows
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {live : State → Prop} {dev0 : D} {went : iface.Went} {state : State}
    (out : TurnHistoryOutcome driver now tcp udp api initial (LiveEgressPoint tcp live) dev0 went state) :
    ∃ pt : Point,
      pt.concrete = state ∧
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
      live state := by
  cases out with
  | settled _ _ _ hLive => exact ⟨_, rfl, hLive.1, hLive.2⟩
  | retry _ _ _ hMid => exact ⟨_, rfl, hMid.1, hMid.2⟩

/-! ## Section 2: `too_big` preservation across `finish_egress_poll` -/

private theorem flush_row_reset_keeps_too_big
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize}
    (run : fictionet_layer_tcp.Tcp.flush_row_reset Tcp host at_ = ok next) :
    next.too_big = host.too_big := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect Tcp host at_ next).mp run with
  | vacant _ => rfl
  | quiet _ _ => rfl
  | owed _ _ howe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame Tcp howe
    rfl

private theorem tcp_settle_keeps_too_big
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {settled : Bool}
    (run : fictionet_layer_tcp.Tcp.settle Tcp host at_ = ok (settled, next)) :
    next.too_big = host.too_big := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, -, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    dsimp only at run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
  | some row =>
    dsimp only at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, _⟩, -, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases o1 with
        | none =>
          dsimp only at run
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
        | some _ =>
          dsimp only at run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        split at run
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); rfl
        · obtain ⟨s1, hfl, run⟩ := Library.bind_ok_inv run
          have htb1 := flush_row_reset_keeps_too_big hfl
          obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, _⟩, -, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          cases o1 with
          | none =>
            dsimp only at run
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact htb1
          | some _ =>
            dsimp only at run
            obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact htb1

private theorem tcp_pull_steps_keeps_too_big
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {t : U64} {reps}
    (steps : TcpPullSteps Tcp t host reps next) :
    next.too_big = host.too_big := by
  induction steps with
  | nil _ => rfl
  | cons step _ ih =>
    exact ih.trans (tcp_pull_keeps_too_big Tcp step)

private theorem tcp_settle_steps_keeps_too_big
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {settled}
    (steps : TcpSettleSteps Tcp host settled next) :
    next.too_big = host.too_big := by
  induction steps with
  | nil _ => rfl
  | cons step _ ih =>
    exact ih.trans (tcp_settle_keeps_too_big step)

/-- `finish_egress_poll` preserves `tcp.host.too_big` and leaves `udp` untouched. -/
theorem finish_egress_poll_keeps_too_big
    (rowsLaw : RowsLawful rowOps)
    {before after : Sockets} {swept : Bool}
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    after.tcp.host.too_big = before.tcp.host.too_big ∧ after.udp = before.udp := by
  unfold sockets.upper.SocketSet.finish_egress_poll at sweep
  cases ht : before.tcp.touched with
  | false =>
    rw [ht, ite_eq_right Bool.false_ne_true] at sweep
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj sweep)
    exact ⟨rfl, rfl⟩
  | true =>
    rw [ht, ite_eq_left rfl] at sweep
    obtain ⟨⟨entries, ep, rg⟩, -, sweep⟩ := Library.bind_ok_inv sweep
    simp only [Std.uncurry_apply_pair] at sweep
    cases hp : before.tcp.pending with
    | false =>
      rw [hp, ite_eq_right Bool.false_ne_true] at sweep
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj sweep)
      exact ⟨rfl, rfl⟩
    | true =>
      rw [hp, ite_eq_left rfl] at sweep
      obtain ⟨⟨_, ts⟩, hsettle, sweep⟩ := Library.bind_ok_inv sweep
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj sweep)
      obtain ⟨midHost, _, _, _, _, hpull, hsettleSteps, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        tcp_settle_pending_rows rowsLaw (Machines.Storage.RowsAgree.refl rowOps _) hsettle
      have h1 := tcp_pull_steps_keeps_too_big hpull
      have h2 := tcp_settle_steps_keeps_too_big hsettleSteps
      exact ⟨h2.trans h1, rfl⟩

/-! ## Section 3: Egress-to-closing bridge & zero-`closingRelated` headline wrappers -/

/-- Compose `egress_loop_history` with `finish_egress_poll_reaches_with_idle_lower`
for any `LiveEgressPoint` egress invariant, discharging `closingRelated`
internally and returning both `RelatedByRows` and `ClosingSweepBookkeeping`. -/
theorem egress_loop_closing_related_and_sweep
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined' : Layers}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {egressLive : State → Prop}
    {controlStart control' : Control} {input : Input} {mid out : State}
    {changed swept : Bool}
    (rowsLaw : RowsLawful rowOps)
    (entry : EgressEntryInv tcp udp live controlStart input control' joined')
    (prior : PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial joined')
    (egressLiveStart : egressLive input.state)
    (egressSpec : ∀ udpEmpty tcpIdle, EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
      (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial (LiveEgressPoint tcp egressLive))
    (pull : PullEnters tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial input.state.ifaceState.cx
      (LiveEgressPoint tcp egressLive) (LiveEgressPoint tcp egressLive))
    (run : EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state mid input.received changed)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState) :
    ∃ tx controlOut final,
      TxDeviceTrace driver input.now input.state.dev tx mid.dev ∧
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets ∧
      egressLive mid := by
  let startPt : Point := ⟨input.state, control', joined'⟩
  have hStart : LiveEgressPoint tcp egressLive startPt :=
    liveEgressPoint_of_entry entry egressLiveStart
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTx, hMidLive⟩ :=
    egress_loop_history (startPt := startPt) egressSpec pull prior hStart run
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by
    simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  obtain ⟨final, hFinalReach, _, hFinalRel, hBook⟩ :=
    finish_egress_poll_reaches_with_idle_lower rowsLaw hMidReach hMidLive.1 hSweep' hIface'
  have hBook' : ClosingSweepBookkeeping tcp mid.sockets swept out.sockets := by
    simpa only [hMidConc] using hBook
  have hLiveMid : egressLive mid := by
    simpa only [hMidConc] using hMidLive.2
  exact ⟨tx, midPt.control, final, hTx, hFinalReach, hFinalRel, hBook', hLiveMid⟩

/-- End-to-end zero-`closingRelated` poll step receipt returning `PollReach`,
ordered RX/TX device traces, `RelatedByRows`, the pre-sweep state `mid`,
`egressLive input mid`, `ClosingSweepBookkeeping`, and `too_big` / `udp`
preservation across the closing sweep. -/
theorem public_poll_reach_live_egress_with_bookkeeping
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (rowsLaw : RowsLawful rowOps)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial live)
    (egressLive : Input → State → Prop)
    (enteredLive : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      egressLive input input.state)
    (egress : ∀ input udpEmpty tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial (LiveEgressPoint tcp (egressLive input)))
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial input.state.ifaceState.cx
        (LiveEgressPoint tcp (egressLive input)) (LiveEgressPoint tcp (egressLive input)))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ input mid swept rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      egressLive input mid ∧
      mid.ifaceState = out.ifaceState ∧
      mid.dev = out.dev ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets ∧
      out.sockets.tcp.host.too_big = mid.sockets.tcp.host.too_big ∧
      out.sockets.udp = mid.sockets.udp := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, _, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, controlEntry, joinedEntry, hRx, hFlag, hEntryReach, hEntryInv⟩ :=
    poll_before_egress_prefix driver tcp udp live entry prior related lastNowLeMax
      clockMicros linkDue quiet startLive prepared
  obtain ⟨tx, controlOut, final, hTxMid, hFinalReach, hFinalRel, hBook, hMidLive⟩ :=
    egress_loop_closing_related_and_sweep rowsLaw hEntryInv hEntryReach (enteredLive hEntryInv)
      (fun _ _ => egress input _ _ prepared) (pull input prepared)
      egressRun sweep ifaceEq
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← devEq]; exact hTxMid
  obtain ⟨hTooBig, hUdpEq⟩ := finish_egress_poll_keeps_too_big rowsLaw sweep
  exact ⟨input, mid, swept, rx, tx, controlOut, final, prepared, hRx, hFlag, hTx,
    hFinalReach, hFinalRel, hMidLive, ifaceEq, devEq, hBook, hTooBig, hUdpEq⟩

/-- Wrapper around `public_poll_history_joined_open_api` (`PollHeadline.lean:48`)
over `LiveEgressPoint tcp (egressLive input)` that completely discharges the
`closingRelated` premise with zero narrowing. -/
theorem public_poll_history_joined_live_egress
    {initial joined : Layers} {start out : State} {control : Control}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (hA4 : SliceLawful (ipMem).coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      (ipMem).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : SliceLawful (ipMem).coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      (ipMem).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : SliceLawful (ipMem).coreconvertAsRefSelf_Routes4SliceRoute4Inst
      (ipMem).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : SliceLawful (ipMem).coreconvertAsRefSelf_Routes6SliceRoute6Inst
      (ipMem).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : SliceLawful (ipMem).coreconvertAsRefSelf_SlotsSliceSlotInst
      (ipMem).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : SliceLawful (ipMem).coreconvertAsRefSelf_ReassemblySliceU8Inst
      (ipMem).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : SliceLawful (ipMem).coreconvertAsRefSelf_MessagesSliceMessageInst
      (ipMem).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : SliceLawful (ipMem).coreconvertAsRefSelf_MessageBytesSliceU8Inst
      (ipMem).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      (ipMem).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : SliceLawful (ipMem).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      (ipMem).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    (hTBuf : SliceLawful (Tcp).coreconvertAsRefSelf_BufferSliceU8Inst
      (Tcp).coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : SliceLawful (Tcp).coreconvertAsRefSelf_RunsSliceRunInst
      (Tcp).coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : RowsLawful (Tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : SliceLawful (Tcp).coreconvertAsRefSelf_OwedSliceOwedInst
      (Tcp).coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (hUM : SliceLawful (Udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (Udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : SliceLawful (Udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (Udp).coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : RowsLawful (Udp).fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some initial.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some initial.lower.upper))
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok initial.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas =
      ok (some initial.upper.second))
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp (openPollApi tcp udp deviceMtu) initial live)
    (egressLive : Input → State → Prop)
    (enteredLive : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      egressLive input input.state)
    (egress : ∀ input udpEmpty tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollApi tcp udp deviceMtu) initial (LiveEgressPoint tcp (egressLive input)))
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp (openPollApi tcp udp deviceMtu) initial input.state.ifaceState.cx
        (LiveEgressPoint tcp (egressLive input)) (LiveEgressPoint tcp (egressLive input)))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          arrayLinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (Udp).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (Udp).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := UdpLayerTop.udpPullForm
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount (Udp).fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpLayerTopJoin.tcpReadingWithSettle
          r₄ UdpLayerTop.udpPullReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  public_poll_history_joined_open_api linkCfg linkArenas medium linkAddr linkSources deviceMtu
    hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6
    groups4 groups6 hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey cookieKey
    hUM hUP hURows udpCfg udpHost udpArenas startLink startIp startTcp installed onDevice startUdp
    live entry (fun input => LiveEgressPoint tcp (egressLive input))
    (fun hEntry => liveEgressPoint_of_entry hEntry (enteredLive hEntry))
    egress pull related prior lastNowLeMax clockMicros linkDue quiet startLive
    (liveEgressPoint_closingRelated egressLive) returned

#print axioms liveEgressPoint_closingRelated
#print axioms related_closingRelated
#print axioms liveEgressPoint_of_entry
#print axioms turnStepJoinedByRows_relatedByRows
#print axioms egress_done_keeps_relatedByRows
#print axioms tcpTurnTraceByRows_relatedByRows
#print axioms udpTurnTraceByRows_relatedByRows
#print axioms egressCursor_relatedByRows
#print axioms lowerDrainHistory_relatedByRows
#print axioms turnHistoryOutcome_relatedByRows
#print axioms finish_egress_poll_keeps_too_big
#print axioms egress_loop_closing_related_and_sweep
#print axioms public_poll_reach_live_egress_with_bookkeeping
#print axioms public_poll_history_joined_live_egress

end StackGlue.Poll
