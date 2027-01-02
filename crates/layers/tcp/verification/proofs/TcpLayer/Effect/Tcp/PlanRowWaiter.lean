import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Lemmas.Walk

/-! Planning a segment can seat ISS, resume a wait, restart after idle or hold for a timer.
All of those writes keep the record's lower-layer waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem seat_syn_iss_waiter {row out : conn.Conn B E}
    {key : Array U8 32#usize} {micros : Std.U64} {now : U64}
    (run : seat_syn_iss iR iM eR eM row key micros now = ok out) (due : row.incarnation.isn = .Due)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) : Keeps out row := by
  rw [seat_syn_iss_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨iss, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  cases (seat_iss_effect iR iM eR eM row iss seated).mp seat <;>
    exact .of_opening rfl rfl rfl opening (dial := .of_due rfl rfl due)

theorem seat_syn_iss_state {row out : conn.Conn B E}
    {key : Array U8 32#usize} {micros : Std.U64} {now : U64}
    (run : seat_syn_iss iR iM eR eM row key micros now = ok out) :
    out.incarnation.state = row.incarnation.state := by
  rw [seat_syn_iss_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨iss, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  cases (seat_iss_effect iR iM eR eM row iss seated).mp seat <;> rfl

/-- A step that may choose the number leaves the state. -/
theorem state_of_seated {row out : conn.Conn B E} {asked : Prop} [Decidable asked]
    {key : Array U8 32#usize} {micros : Std.U64} {now : U64}
    (run : (if asked then seat_syn_iss iR iM eR eM row key micros now else ok row) = ok out) :
    out.incarnation.state = row.incarnation.state := by
  split at run
  · exact seat_syn_iss_state run
  · rw [Library.ok_inj run]

theorem seat_syn_iss_marker {row out : conn.Conn B E}
    {key : Array U8 32#usize} {micros : Std.U64} {now : U64}
    (run : seat_syn_iss iR iM eR eM row key micros now = ok out) :
    out.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  rw [seat_syn_iss_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨iss, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  cases (seat_iss_effect iR iM eR eM row iss seated).mp seat <;> rfl

private def PlanKeeps (out row : conn.Conn B E) : Prop :=
  Keeps out row ∧ out.incarnation.state = row.incarnation.state ∧ out.incarnation.wait_v6 = row.incarnation.wait_v6

private theorem PlanKeeps.trans {first mid last : conn.Conn B E}
    (late : PlanKeeps last mid) (early : PlanKeeps mid first) : PlanKeeps last first :=
  ⟨late.1.trans early.1, late.2.1.trans early.2.1, late.2.2.trans early.2.2⟩

private theorem restart_after_idle_waiter {row out : conn.Conn B E} {now : U64} {reduced : Bool}
    (run : output.Conn.restart_after_idle iR iM eR eM row now = ok (reduced, out)) :
    PlanKeeps out row := by
  obtain ⟨_, _, _, rfl⟩ := restart_after_idle_shape iR iM eR eM run
  exact ⟨by keeps_row, rfl, rfl⟩

private theorem hold_waiter {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.hold iR iM eR eM row now = ok out) :
    PlanKeeps out row := by
  cases (hold_effect iR iM eR eM row now out).mp run with
  | mk arm _ _ =>
    cases (arm_persist_effect iR iM eR eM row now _).mp arm <;> exact ⟨by keeps_row, rfl, rfl⟩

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
        assumption)))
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

private theorem plan_row_keeps {row out : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64}
    {built next : output.Built} {now : U64} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) :
    PlanKeeps out row := by
  rw [plan_row_eq] at run
  obtain ⟨clock, readClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨want, asked, seatRun⟩ := Library.bind_ok_inv run
  clear run readClock
  obtain ⟨seated, seat, planRun⟩ := Library.bind_ok_inv seatRun
  clear seatRun
  have seatedWaiter : PlanKeeps seated row := by
    cases want
    · simp only [Bool.false_eq_true, ↓reduceIte] at seat
      obtain rfl := Library.ok_inj seat
      exact ⟨by keeps_row, rfl, rfl⟩
    · simp only [↓reduceIte] at seat
      obtain ⟨due, opening, -⟩ := (synUnsent_true _).mp (Library.ok_inj ((syn_unsent_eq ..).symm.trans asked))
      have kept := seat_syn_iss_waiter seat due opening
      have marker := seat_syn_iss_marker (row := { row with now := clock }) seat
      exact ⟨kept.trans (by keeps_row), seat_syn_iss_state (row := { row with now := clock }) seat, marker⟩
  obtain ⟨resumed, resume, choiceRun⟩ := Library.bind_ok_inv planRun
  clear planRun
  have resumedWaiter : PlanKeeps resumed row := by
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
    exact resumedWaiter
  | Held =>
    obtain ⟨_, held, done⟩ := Library.bind_ok_inv run
    have result := Library.ok_inj done
    simp only [Prod.mk.injEq] at result
    obtain ⟨_, rfl, _⟩ := result
    have heldWaiter := hold_waiter held
    exact heldWaiter.trans resumedWaiter
  | Segment _ =>
    repeat' plan_waiter_step run
    all_goals contradiction

theorem plan_row_waiter {row out : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64}
    {built next : output.Built} {now : U64} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) :
    Keeps out row :=
  (plan_row_keeps run).1

theorem plan_row_marker {row out : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64}
    {built next : output.Built} {now : U64} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) :
    out.incarnation.wait_v6 = row.incarnation.wait_v6 :=
  (plan_row_keeps run).2.2

theorem plan_row_state {row out : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64}
    {built next : output.Built} {now : U64} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) :
    out.incarnation.state = row.incarnation.state :=
  (plan_row_keeps run).2.1

#print axioms plan_row_waiter
#print axioms plan_row_marker

end TcpEffect
