import SshEngine.Effect.Window.Flush
import SshEngine.Effect.Window.Process

/-! # The public calls keep the account -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok delivered received)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {ins outs : List (types.Msg B N)} {now : fictionet_core.Time}

theorem moves_take_below {T : Type} {convert : core.convert.Into T (step.Below B N)} {arg item answer}
    (input : convert.into arg = ok item)
    (run : step.Server.take_below buf w a convert s now arg = ok (answer, next)) :
    Moves [] (received item answer) s next := by
  rw [step.Server.take_below, input, bind_ok] at run
  cases item with
  | Packet m payload =>
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    case isFalse => cases Result.ok.injEq.mp run; exact Quiet.refl
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    case isFalse => cases Result.ok.injEq.mp run; exact Quiet.refl
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, take, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp run
    have := moves_receive take
    exact { this with }
  | _ =>
    change Quiet s next
    local_frame run
    all_goals first | grind | (constructor <;> grind)

theorem Steady.give_below {output} (h : Steady read [] ins outs s)
    (run : step.Server.give_below buf w a s = ok (output, next)) :
    Steady read [] ins (outs ++ delivered output) next := by
  obtain ⟨done, acc, sound, h⟩ := h
  rw [step.Server.give_below] at run
  obtain ⟨_, rest, pop, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  obtain ⟨kept, all, -⟩ := Queue.pop h.output pop
  have same : given (outs ++ delivered output) { s with output := rest } = given outs s := by
    have one : (delivered output).filterMap mark = output.toList.filterMap outMark := by
      rcases output with _ | _ | _ <;> rfl
    simp [given, all, one]
  exact ⟨done, acc, sound, { h with output := kept, said := same ▸ h.said, opened := same ▸ h.opened }⟩

theorem steady_command {command answer} (h : Steady read [] ins outs s)
    (room : step.Server.command_room buf w a s command = ok true)
    (run : step.Server.command buf w a s command = ok (answer, next)) :
    Steady read [] ins outs next := by
  cases command
  case OpenLocal =>
    refine steady_on_open_local h ?_ run
    obtain ⟨_, -, room⟩ := bind_ok_inv room
    split at room
    case isFalse => cases Result.ok.injEq.mp room
    obtain ⟨_, -, room⟩ := bind_ok_inv room
    split at room
    · exact room
    · cases Result.ok.injEq.mp room
  case AnswerOpen => exact steady_on_answer_open h run
  case CloseChannel => exact steady_on_close_channel h run
  case CloseAfterExit => exact steady_on_close_after_exit h run
  case Retire => exact steady_on_retire h run
  all_goals
    rw [step.Server.command.eq_def] at run
    exact Quiet.steady (by local_frame run; all_goals grind) h

theorem steady_take_above {command answer} (h : Steady read [] ins outs s)
    (run : step.Server.take_above buf w a s now command = ok (answer, next)) :
    Steady read [] ins outs next := by
  rw [step.Server.take_above] at run
  obtain ⟨_, room, run⟩ := bind_ok_inv run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact h
  subst_vars
  obtain ⟨decision, s', act, run⟩ := pair_ok run
  have h := steady_command h room act
  cases decision
  case Accepted =>
    obtain ⟨time, -, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp run
    have still : Quiet s' { s' with now := time } := { Quiet.refl with }
    exact still.steady h
  all_goals cases Result.ok.injEq.mp run; exact h

theorem steady_step {more : Bool} (h : Steady read [] ins outs s)
    (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (run : step.Server.step buf w a s now = ok (more, next)) : Steady read [] ins outs next := by
  rw [step.Server.step] at run
  split at run
  · cases Result.ok.injEq.mp run; exact h
  obtain ⟨time, -, run⟩ := bind_ok_inv run
  obtain ⟨_, _, tick, run⟩ := pair_ok run
  obtain ⟨_, _, process, run⟩ := pair_ok run
  obtain ⟨_, _, adjust, run⟩ := pair_ok run
  obtain ⟨_, _, flush, run⟩ := pair_ok run
  have later : Quiet s { s with now := time } := { Quiet.refl with }
  have h := (later.trans (quiet_tick tick)).steady h
  have h := steady_process_all h view process
  have h := steady_flush_one (steady_adjust_window h adjust) flush
  dsimp only [Aeneas.Std.uncurry] at run
  repeat' split at run
  all_goals cases Result.ok.injEq.mp run; exact h

end SshEngine.Window
