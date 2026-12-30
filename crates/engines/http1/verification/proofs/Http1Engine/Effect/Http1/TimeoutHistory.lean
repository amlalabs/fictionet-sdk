import Http1Engine.Effect.Http1.WakeReturns
import Http1Engine.Effect.Http1.TimeoutReceive
import Http1Engine.Effect.Http1.TimeoutCommand
import Http1Engine.Top.RetryReached
import Http1Engine.Effect.Http1.PortIntake
import Http1Engine.Effect.Http1.RetryRest

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open Http1EngineLengthBody (bind_eq_ok)
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {cfg : Config} {old : Times}

private theorem unpark (run : rules.Http1.unpark aR aM cB hH kK cC s = ok next) :
    Unchanged s next ∧ next.now = s.now := by
  cases (unpark_iff aR aM cB hH kK cC _ _).mp run <;> subst next <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

private theorem drain {ev} (run : Http1.give_above aR aM cB hH kK cC s = ok (ev, next)) :
    Unchanged s next ∧ next.now = s.now := by
  unfold Http1.give_above at run
  obtain ⟨⟨item, q⟩, _, run⟩ := bind_eq_ok.mp run
  cases item with
  | none => ok_simp run; grind only [Unchanged]
  | some event =>
    cases event <;> ok_simp run
    case' EndMessage => split at run <;> ok_simp run
    all_goals grind only [Unchanged, → unpark]

private theorem drained {out} (run : Http1.give_below aR aM cB hH kK cC s = ok (out, next)) :
    next.now = s.now ∧ next.config = s.config ∧ next.write = s.write ∧
      next.last_activity = (match out with
        | some (.Write _) => if s.server then s.now else s.last_activity
        | _ => s.last_activity) := by
  cases (give_down_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> subst out <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

open Http1EnginePortIntake

private theorem update {a : Call B H} (record : Recorded cfg old s) (safe : WriterSafe s)
    (ran : Returned driver s a next) :
    ∃ m, Update aR cfg s next old a m ∧ Recorded cfg m next := by
  cases a with
  | above => exact command_update aR aM cB hH kK cC record safe ran
  | below => exact receive_update aR aM cB hH kK cC record safe ran
  | step => exact step_update aR aM cB hH kK cC record safe ran
  | giveAbove =>
    obtain ⟨frame, clock⟩ := drain aR aM cB hH kK cC ran
    refine ⟨old, rfl, ?_⟩
    exact {
      settings := frame.1.trans record.settings
      clock := clock.trans record.clock
      stamp := frame.2.2.trans record.stamp
      alarm := frame.2.1.symm ▸ record.alarm }
  | giveBelow item =>
    obtain ⟨clock, config, write, stamp⟩ := drained aR aM cB hH kK cC ran
    rw [record.clock, record.stamp] at stamp
    rcases item with _ | (_ | _ | _) <;>
      exact ⟨_, rfl, {
        settings := config.trans record.settings
        clock := clock.trans record.clock
        stamp
        alarm := write.symm ▸ record.alarm }⟩
  | rest =>
    rw [rest_frame aR aM cB hH kK cC ran]
    refine ⟨old, rfl, ?_⟩
    split <;> exact ⟨record.settings, record.clock, record.stamp, record.alarm⟩
  | refusedAbove =>
    rw [(take_above_refused aR aM cB hH kK cC ran).1]
    exact ⟨old, rfl, record⟩
  | refusedBelow =>
    rw [(take_below_refused aR aM cB hH kK cC ran).2]
    exact ⟨old, rfl, record⟩

private theorem safe_next {a : Call B H} (held : RetryQueues s ∧ WriterSafe s)
    (ran : Returned driver s a next) : RetryQueues next ∧ WriterSafe next := by
  cases a with
  | above | refusedAbove =>
    exact ⟨take_above_retryQueues aR aM cB hH kK cC held.1 ran,
      WriterSafe.input aR aM cB hH kK cC (.above ran) held.2⟩
  | below | refusedBelow =>
    exact ⟨take_below_retryQueues aR aM cB hH kK cC held.1 ran,
      WriterSafe.input aR aM cB hH kK cC (.below ran) held.2⟩
  | step =>
    exact ⟨step_retryQueues aR aM cB hH kK cC held.1 ran,
      WriterSafe.input aR aM cB hH kK cC (.step ran) held.2⟩
  | giveAbove =>
    exact ⟨give_above_retryQueues aR aM cB hH kK cC held.1 ran,
      WriterSafe.giveAbove aR aM cB hH kK cC ran held.2⟩
  | giveBelow =>
    exact ⟨give_below_retryQueues aR aM cB hH kK cC held.1 ran,
      WriterSafe.giveBelow aR aM cB hH kK cC ran held.2⟩
  | rest => exact rest_keeps aR aM cB hH kK cC ran held

structure Covered (cfg : Config) (opened : Time) (turns : List (Engine × Call B H)) (s : Engine) : Prop where
  safe : RetryQueues s ∧ WriterSafe s
  capacity : PENDING.val + 5 ≤ USER.val
  trace : ∃ m, History aR cfg opened turns s m ∧ Recorded cfg m s

theorem history_of_run {opened turns} (run : Run driver cfg opened turns s) :
    Covered aR cfg opened turns s := by
  induction run with
  | start made =>
    refine {
      safe := ⟨new_retryQueues aR aM cB hH kK cC made, WriterSafe.initial aR aM cB hH kK cC made⟩
      capacity := wake_capacity aR aM cB hH kK cC made
      trace := ⟨initial opened, ?_⟩ }
    suffices record : Recorded cfg (initial opened) _ by exact ⟨.start record, record⟩
    cases (http1_new_iff aR aM cB hH kK cC _ _ _ _ _ _).mp made with
    | unfit _ eq | noDecoder _ _ eq => cases eq
    | created =>
      rename_i eq fields
      cases Option.some.inj eq
      exact ⟨fields.config_eq, fields.now_eq, fields.last_activity_eq, by
        simp [initial, fields.write_eq, Alarm]⟩
  | more _ ran ih =>
    obtain ⟨_, history, record⟩ := ih.trace
    obtain ⟨m, turn, saved⟩ := update aR aM cB hH kK cC record ih.safe.2 ran
    exact {
      safe := safe_next aR aM cB hH kK cC ih.safe ran
      capacity := ih.capacity
      trace := ⟨m, .more history turn saved, saved⟩ }

end Http1Timeout
