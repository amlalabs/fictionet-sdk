import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Lemmas.Walk

/-! Planning a segment can seat ISS, resume a wait, restart after idle or hold for a timer.
Those writes keep the record's lower-layer waiter; a row with no segment to send waits for nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem seat_syn_iss_waiter {row out : conn.Conn B E}
    {key : Array U8 32#usize} {now : U64}
    (run : seat_syn_iss iR iM eR eM row key now = ok out) : Keeps out row := by
  rw [seat_syn_iss_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨iss, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  cases (seat_iss_effect iR iM eR eM row iss seated).mp seat <;> keeps_row

theorem seat_syn_iss_state {row out : conn.Conn B E}
    {key : Array U8 32#usize} {now : U64}
    (run : seat_syn_iss iR iM eR eM row key now = ok out) :
    out.incarnation.state = row.incarnation.state := by
  rw [seat_syn_iss_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨iss, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  cases (seat_iss_effect iR iM eR eM row iss seated).mp seat <;> rfl

private theorem restart_after_idle_waiter {row out : conn.Conn B E} {now : U64} {reduced : Bool}
    (run : output.Conn.restart_after_idle iR iM eR eM row now = ok (reduced, out)) :
    Keeps out row := by
  obtain ⟨_, _, _, rfl⟩ := restart_after_idle_shape iR iM eR eM run
  keeps_row

private theorem hold_waiter {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.hold iR iM eR eM row now = ok out) :
    Keeps out row := by
  cases (hold_effect iR iM eR eM row now out).mp run with
  | mk arm _ _ => cases (arm_persist_effect iR iM eR eM row now _).mp arm <;> keeps_row

open Lean Elab Tactic Meta in
elab "plan_waiter_step " h:ident : tactic => withMainContext do
  let arg : Term := ⟨h.raw⟩
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := decl.type.eq? | throwError "missing planner equation"
  let head := lhs.consumeMData.getAppFn
  let .const headName _ := head | throwError "planner equation has no constant head"
  discard <| do
    if headName == ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| (
        have result := Library.ok_inj $arg
        simp only [Prod.mk.injEq] at result
        obtain ⟨_, same, _⟩ := result
        rw [← same]
        first | assumption | exact { (by assumption : Keeps _ _) with waits := .inl rfl })))
    else if headName == ``Bind.bind || headName == ``Aeneas.Std.bind then
      let step := lhs.getArg! (lhs.getAppNumArgs - 2)
      match step.consumeMData.getAppFn with
      | Expr.const ``fictionet_layer_tcp.output.Conn.restart_after_idle _ =>
        evalTactic (← `(tactic| (
          obtain ⟨⟨_, _⟩, idle, $h:ident⟩ := Library.bind_ok_inv $arg
          simp only [uncurry_apply_pair] at $h:ident
          have idleMark := restart_after_idle_waiter idle
          have kept := idleMark.trans (by assumption))))
      | _ => evalTactic (← `(tactic| obtain ⟨_, _, $h:ident⟩ := Library.bind_ok_inv $arg))
    else if headName == ``ite then
      evalTactic (← `(tactic| (
        have branches := TcpLayerWalk.ite_cases $arg
        rcases branches with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩)))
    else if ← isMatcher headName then
      evalTactic (← `(tactic| split at $h:ident))
    else
      throwError "unexpected planner equation head {headName}"


  setGoals (← (← getGoals).mapM fun goal => goal.withContext do
    if (← getLCtx).contains decl.fvarId then goal.tryClear decl.fvarId else pure goal)

theorem plan_row_waiter {row out : conn.Conn B E} {key : Array U8 32#usize}
    {built next : output.Built} {now : U64} {result : U8}
    (run : plan_row iR iM eR eM row key built now = ok (result, out, next)) :
    Keeps out row := by
  rw [plan_row_eq] at run
  obtain ⟨clock, readClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨want, _, seatRun⟩ := Library.bind_ok_inv run
  clear run readClock
  obtain ⟨seated, seat, planRun⟩ := Library.bind_ok_inv seatRun
  clear seatRun
  have seatedWaiter : Keeps seated row := by
    cases want
    · simp only [Bool.false_eq_true, ↓reduceIte] at seat
      obtain rfl := Library.ok_inj seat
      keeps_row
    · simp only [↓reduceIte] at seat
      have kept := seat_syn_iss_waiter seat
      exact kept.trans (by keeps_row)
  obtain ⟨resumed, resume, choiceRun⟩ := Library.bind_ok_inv planRun
  clear planRun
  have resumedWaiter : Keeps resumed row := by
    obtain ⟨_, _, rfl⟩ := resume_wait_shape resume
    exact seatedWaiter
  clear seatedWaiter
  obtain ⟨choice, _, run⟩ := Library.bind_ok_inv choiceRun
  clear choiceRun
  cases choice with
  | Nothing =>
    have result := Library.ok_inj run
    simp only [Prod.mk.injEq] at result
    obtain ⟨_, rfl, _⟩ := result
    exact resumedWaiter.owes_nothing
  | Held =>
    obtain ⟨_, held, done⟩ := Library.bind_ok_inv run
    have result := Library.ok_inj done
    simp only [Prod.mk.injEq] at result
    obtain ⟨_, rfl, _⟩ := result
    have heldWaiter := hold_waiter held
    exact heldWaiter.trans resumedWaiter.owes_nothing
  | Segment _ =>
    repeat' plan_waiter_step run
    all_goals contradiction

#print axioms plan_row_waiter

end TcpEffect
