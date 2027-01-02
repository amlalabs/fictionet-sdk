import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.Walk

/-! # What a run of `plan_row` does

The row's clock moves up, a SYN that did not go gets its sequence number, the wait for the window goes on
(`plan_row_run`), and then the planner chooses (`PlannedRun`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What `plan_row` answers at `now`, once `row` waits for the window: a code, the row it leaves and the segment
built. The code 1 says that there is one. -/
inductive PlannedRun (row : conn.Conn B E) (now : U64) (built : output.Built) :
    U8 → conn.Conn B E → output.Built → Prop
  | nothing (chosen : output.Conn.plan iR iM eR eM row = ok .Nothing) :
    PlannedRun row now built 0#u8 { row with owes := false } built
  | held {out : conn.Conn B E} (chosen : output.Conn.plan iR iM eR eM row = ok .Held)
      (hold : output.Conn.hold iR iM eR eM { row with owes := false } now = ok out) :
    PlannedRun row now built 0#u8 out built
  /-- The window of an idle connection got smaller, and the row is planned again. -/
  | again {plan : output.Plan} {out : conn.Conn B E} (chosen : output.Conn.plan iR iM eR eM row = ok (.Segment plan))
      (text : plan.text > 0#u64) (restart : output.Conn.restart_after_idle iR iM eR eM row now = ok (true, out)) :
    PlannedRun row now built PLAN_AGAIN out built
  | segment {plan : output.Plan} {cc : conn.Cc} {code : U8} {next : output.Built}
      (chosen : output.Conn.plan iR iM eR eM row = ok (.Segment plan)) (goes : code = 1#u8 → next.plan = plan) :
    PlannedRun row now built code { row with incarnation.cc := cc } next
  /-- The segment may not go again, or the probe may not. The acknowledgment that is owed goes instead. -/
  | denied {plan : output.Plan} {cc : conn.Cc} {timers : conn.Timers} {owes : Bool} {code : U8} {next : output.Built}
      (chosen : output.Conn.plan iR iM eR eM row = ok (.Segment plan)) (before : plan.seq < row.incarnation.send.max)
      (occupies : (((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) || probing row) = true)
      (stopped : timers = row.incarnation.timers ∨
        conn.Timers.settle { row.incarnation.timers with persist := seq.FAR } = ok timers)
      (goes : code = 1#u8 → output.Conn.plan_ack iR iM eR eM row = ok (some next.plan))
      (refused : arrive.Conn.retransmission_allowed iR iM eR eM row plan.flags now = ok false) :
    PlannedRun row now built code { row with owes, incarnation.cc := cc, incarnation.timers := timers } next

variable {iR iM eR eM}

/-- `plan_row` moves the clock, seats a SYN that did not go, lets the wait go on, and plans. -/
theorem plan_row_run {row out : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64} {built next : output.Built}
    {now : U64} {code : U8} (run : plan_row iR iM eR eM row key micros built now = ok (code, out, next)) :
    ∃ seated resumed,
      (if synUnsent row then seat_syn_iss iR iM eR eM (tickClocked row now) key micros now
        else ok (tickClocked row now)) = ok seated ∧
      output.Conn.resume_wait iR iM eR eM seated = ok resumed ∧ PlannedRun iR iM eR eM resumed now built code out next := by
  rw [plan_row_eq] at run
  have clocked : (if now > row.now then ok now else ok row.now) = ok (tickClock row now) := (apply_ite ok ..).symm
  rw [clocked, bind_ok, syn_unsent_eq, bind_ok] at run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  obtain ⟨resumed, resume, run⟩ := Library.bind_ok_inv run
  refine ⟨seated, resumed, seat, resume, ?_⟩
  have ends {α β γ : Type} {a a' : α} {b b' : β} {c c' : γ} (run : ok (a, b, c) = ok (a', b', c')) :
      a = a' ∧ b = b' ∧ c = c' := ⟨(Library.ok_pair_inj run).1, Prod.mk.inj (Library.ok_pair_inj run).2⟩
  obtain ⟨planned, plan, run⟩ := Library.bind_ok_inv run
  cases planned with
  | Nothing => obtain ⟨rfl, rfl, rfl⟩ := ends run; exact .nothing plan
  | Held =>
    obtain ⟨_, held, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl, rfl⟩ := ends run
    exact .held plan held
  | Segment p =>
    rcases TcpLayerWalk.ite_cases run with ⟨text, run⟩ | ⟨-, run⟩
    case' inl =>
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨-, run⟩
      case' inl =>
        obtain ⟨⟨reduced, _⟩, restart, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        rcases TcpLayerWalk.ite_cases run with ⟨smaller, run⟩ | ⟨same, run⟩
        case' inl =>
          obtain ⟨rfl, rfl, rfl⟩ := ends run
          exact .again plan text (smaller ▸ restart)
        case' inr =>
          rw [Bool.eq_false_iff.mpr same] at restart
          obtain ⟨cc, rfl⟩ := restart_after_idle_kept iR iM eR eM restart
    all_goals
      rcases TcpLayerWalk.ite_cases run with ⟨before, run⟩ | ⟨-, run⟩
      · simp only [lift, bind_ok, probing_eq] at run
        rcases TcpLayerWalk.ite_cases run with ⟨occupies, run⟩ | ⟨-, run⟩
        · obtain ⟨_, refused, run⟩ := Library.bind_ok_inv run
          rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨denied, run⟩
          · obtain ⟨sent, build, run⟩ := Library.bind_ok_inv run
            cases sent <;> obtain ⟨rfl, rfl, rfl⟩ := ends run
            · exact .segment plan nofun
            · exact .segment plan fun _ => build_plan _ _ _ _ build
          · rw [Bool.eq_false_iff.mpr denied] at refused
            obtain ⟨reached, -, run⟩ := Library.bind_ok_inv run
            obtain ⟨timers, settle, run⟩ := Library.bind_ok_inv run
            obtain ⟨ack, owed, run⟩ := Library.bind_ok_inv run
            have stopped := (TcpLayerWalk.ite_cases settle).symm.imp (fun same => (Library.ok_inj same.2).symm) And.right
            cases ack with
            | none =>
              obtain ⟨rfl, rfl, rfl⟩ := ends run
              exact .denied plan before occupies stopped nofun refused
            | some =>
              obtain ⟨sent, build, run⟩ := Library.bind_ok_inv run
              cases sent with
              | none => obtain ⟨rfl, rfl, rfl⟩ := ends run; exact .denied plan before occupies stopped nofun refused
              | some =>
                have same := build_plan _ _ _ _ build
                obtain ⟨rfl, rfl, rfl⟩ := ends run
                exact .denied plan before occupies stopped (fun _ => same ▸ owed) refused
        · obtain ⟨sent, build, run⟩ := Library.bind_ok_inv run
          cases sent <;> obtain ⟨rfl, rfl, rfl⟩ := ends run
          · exact .segment plan nofun
          · exact .segment plan fun _ => build_plan _ _ _ _ build
      · obtain ⟨sent, build, run⟩ := Library.bind_ok_inv run
        cases sent <;> obtain ⟨rfl, rfl, rfl⟩ := ends run
        · exact .segment plan nofun
        · exact .segment plan fun _ => build_plan _ _ _ _ build

end TcpEffect
