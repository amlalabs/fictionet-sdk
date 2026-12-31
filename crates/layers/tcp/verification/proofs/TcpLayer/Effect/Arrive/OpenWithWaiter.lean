import TcpLayer.Effect.Arrive.OpenGeneralWaiter
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Effect.Arrive.CrossingSynAck
import TcpLayer.Effect.Arrive.FastPathStep
import TcpLayer.Effect.Ring.StartKept

/-! Both open-row receive paths preserve the row's resolution waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem update_window_waiter {row next : conn.Conn B E} {pos ack : U64} {field : U16}
    (run : arrive.Conn.update_window iR iM eR eM row pos ack field = ok next) :
    Keeps next row := by
  unfold arrive.Conn.update_window at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  exact update_window_scaled_waiter run

private theorem arrive_open_general_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general iR iM eR eM row seg bytes = ok (reply, next)) :
    Keeps next row := by
  rw [arrive_open_general_eq] at run
  exact arrive_open_general_with_waiter run

open Lean Elab Tactic Meta in
/-- Read the head operation of the translated fast path. Each row operation
has a separate waiter lemma. The other binds just read fields or values. -/
local elab "read_open_step " h:ident " from " source:ident : tactic => withMainContext do
  let arg : Term := ⟨h.raw⟩
  let sourceTerm : Term := ⟨source.raw⟩
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := decl.type.eq? | throwError "expected a successful receive equation"
  let .const head _ := lhs.consumeMData.getAppFn | throwError "expected a receive operation"
  let text ← `(tactic| (apply Keeps.of_text $(mkIdent `live) (front := ?_) (ends := ?_) (reset := ?_) (dial := ?_); assumption
                        rfl; rfl; rfl; rfl; receive_moved; exact (write_start (by assumption)).le; rfl
                        exact fun _ => id; keeps_dial))
  discard <| do
    if head == ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| (
        have same := (Library.ok_pair_inj $arg).2
        rw [← same]
        first | assumption | ($text:tactic) | keeps_row)))
    else if head == ``Bind.bind || head == ``Aeneas.Std.bind then
      let operation := lhs.getArg! (lhs.getAppNumArgs - 2)
      let frameName := match operation.consumeMData.getAppFn with
        | .const ``fictionet_layer_tcp.arrive.Conn.update_window _ => some ``update_window_waiter
        | .const ``fictionet_layer_tcp.output.Conn.start_wait _ => some ``start_wait_run_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.text_taken _ => some ``text_taken_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.reset _ => some ``reset_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.advance_una _ => some ``advance_una_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.take_window _ => some ``take_window_waiter
        | _ => none
      if let some frame := frameName then
        evalTactic (← `(tactic| (
          obtain ⟨next, operated, $h:ident⟩ := Library.bind_ok_inv $arg
          have kept := $(mkIdent frame) operated
          have waiterKept : Keeps next $sourceTerm := kept.trans (by first | assumption | ($text:tactic) | keeps_row))))
      else if operation.isAppOf ``ite &&
          ((← inferType operation).find? (·.isConstOf ``fictionet_layer_tcp.conn.Receiving)).isSome then
        evalTactic (← `(tactic| stamps_step $h:ident at $(← rowRead operation)))
      else if ((← inferType operation).find? (·.isConstOf ``fictionet_layer_tcp.conn.Stamps)).isSome then
        evalTactic (← `(tactic| stamps_read $h:ident at $(← rowRead operation)))
      else
        evalTactic (← `(tactic| (
          obtain ⟨_, _, $h:ident⟩ := Library.bind_ok_inv $arg
          split_pairs)))
    else if head == ``ite then
      evalTactic (← `(tactic| (
        have branches := TcpLayerWalk.ite_cases $arg
        rcases branches with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩)))
    else if head == ``fictionet_layer_tcp.arrive.Conn.arrive_open_general then
      evalTactic (← `(tactic| (
        have kept := arrive_open_general_waiter $arg
        exact kept.trans (by first | assumption | ($text:tactic) | keeps_row))))
    else if ← isMatcher head then
      evalTactic (← `(tactic| split at $h:ident))
    else
      throwError "unrecognized open receive step {head}"
  setGoals (← (← getGoals).mapM fun goal => goal.withContext do
    if (← getLCtx).contains decl.fvarId then goal.tryClear decl.fvarId else pure goal)

private theorem arrive_open_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open iR iM eR eM row seg bytes = ok (reply, next)) :
    Keeps next row := by
  rw [arrive_open_eq] at run
  obtain ⟨⟨state, takes⟩, chosen, run⟩ := Library.bind_ok_inv run
  have sameState : row.incarnation.state = state := by
    cases found : row.incarnation.state <;> rw [found] at chosen <;>
      exact (Library.ok_pair_inj chosen).1
  subst state
  have live (fast : takes = true) : row.incarnation.state ≠ .Closed := by
    intro closed
    rw [closed, fast] at chosen
    cases (Library.ok_pair_inj chosen).2
  simp only [uncurry_apply_pair] at run
  iterate 8 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)
  obtain ⟨⟨fin, _⟩, finChosen, run⟩ := Library.bind_ok_inv run
  have sameFin : row.incarnation.send.fin = fin := by
    cases found : row.incarnation.send.fin <;> simp only [found] at finChosen <;>
      exact (Library.ok_pair_inj finChosen).1
  subst fin
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  stamps_read run at row
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases TcpLayerWalk.ite_cases run with ⟨fast, run⟩ | ⟨_, run⟩
  -- Only an ESTABLISHED row takes the fast path.
  · replace live := live (by simp only [Bool.and_eq_true] at fast; exact fast.1.1.1.1.1.1.1.1.1.1)
    clear chosen fast
    repeat' first
    | read_open_step run from row
    | simp only [uncurry_apply_pair] at run
  · read_open_step run from row

theorem arrive_open_with_waiter {row next : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {bytes : Slice U8} {ce twOffers : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers =
      ok (reply, next)) : Keeps next row := by
  have pathKeeps {mid : conn.Conn B E}
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply mid) :
      Keeps mid row := by
    cases path with
    | options _ general => exact arrive_open_general_with_waiter general
    | plain _ arrive => exact arrive_open_waiter arrive
  cases (arrive_open_with_effect iR iM eR eM row decoded seg bytes ce twOffers reply next).mp run with
  | discarded => keeps_row
  | opened _ _ _ path => exact pathKeeps path
  | crossed _ _ _ path cross =>
    have kept := pathKeeps path
    cases (crossing_syn_ack_effect iR iM eR eM _ _ _).mp cross with
    | kept => exact kept
    | settled _ _ _ _ refresh =>
      have crossed := refresh_cold_mask_waiter refresh
      refine crossed.trans (HolderKept.trans ?_ kept)
      exact Keeps.of_same rfl rfl rfl id (fun _ => id)
        (received_of_recv rfl (by dsimp only [crossingSettled]; split <;> rfl))

/-- An arrival on a SYN-RECEIVED row clears its lookup only when the handshake ends. -/
theorem arrive_open_with_syn_received_marker {row next : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {bytes : Slice U8} {ce twOffers : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers = ok (reply, next))
    (opening : row.incarnation.state = .SynReceived) : next.incarnation.wait_v6 = row.incarnation.wait_v6 ∨
      next.incarnation.state = .Listen ∨ next.incarnation.state = .Closed := by
  have pathMarker {mid : conn.Conn B E}
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply mid) :
      mid.incarnation.wait_v6 = row.incarnation.wait_v6 ∨ mid.incarnation.state = .Listen ∨ mid.incarnation.state = .Closed := by
    cases path with
    | options _ general => exact arrive_open_general_with_syn_received_marker general opening
    | plain _ arrive =>
      have notEstablished : row.incarnation.state ≠ .Established := by rw [opening]; nofun
      rw [arrive_open_eq_general_of_not_established iR iM eR eM row seg bytes notEstablished,
        arrive_open_general_eq] at arrive
      exact arrive_open_general_with_syn_received_marker arrive opening
  cases (arrive_open_with_effect iR iM eR eM row decoded seg bytes ce twOffers reply next).mp run with
  | discarded => exact .inl rfl
  | opened _ _ _ path => exact pathMarker path
  | crossed _ _ _ path cross =>
    have marker := pathMarker path
    cases (crossing_syn_ack_effect iR iM eR eM _ _ _).mp cross with
    | kept => exact marker
    | settled _ _ _ _ refresh =>
      have same := congrArg (·.1.2.1) (refresh_cold_mask_named refresh)
      have state := (TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ refresh).2.1
      exact marker.imp (same.trans ·) (fun ended => ended.imp (state.trans ·) (state.trans ·))

#print axioms arrive_open_with_waiter

end TcpEffect
