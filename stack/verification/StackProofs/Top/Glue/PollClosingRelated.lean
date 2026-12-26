import StackProofs.Top.Glue.PollLiveEgress
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs
import StackProofs.Top.Glue.PollOpenReach

/-! `RelatedByRows` from the egress to the closing sweep, plus `too_big`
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

/-- Any invariant that implies exact `Related` discharges `closingRelated` via
`Related.byRows`. -/
theorem related_closingRelated
    (inv : Input → Point → Prop)
    (hRel : ∀ input point, inv input point →
      Related point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (input : Input) (point : Point) (h : inv input point) :
    RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined :=
  (hRel input point h).byRows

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

#print axioms related_closingRelated

#print axioms turnStepJoinedByRows_relatedByRows
#print axioms egress_done_keeps_relatedByRows
#print axioms tcpTurnTraceByRows_relatedByRows
#print axioms udpTurnTraceByRows_relatedByRows
#print axioms egressCursor_relatedByRows
#print axioms lowerDrainHistory_relatedByRows
#print axioms turnHistoryOutcome_relatedByRows
#print axioms finish_egress_poll_keeps_too_big

end StackGlue.Poll
