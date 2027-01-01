import Http1Engine.Effect.Timeout.Scheduled

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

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

variable {cfg : Config} {m : Times}

private theorem without_input (timers : TimersOnly s)
    (ran : rules.Http1.readable aR aM cB hH kK cC s = ok true) : False := by
  unfold rules.Http1.readable at ran
  obtain ⟨room, _, rest⟩ := bind_eq_ok.mp ran
  obtain ⟨below, segment, carry, _⟩ := timers
  cases room
  · simp at rest
  cases read : s.read <;>
    simp [read, segment, carry, below, rules.Http1.message_ready, rules.Http1.end_ready,
      rules.Http1.releasable] at rest

private theorem due_now (record : Recorded cfg m s) (live : s.connection.live = true)
    (timers : TimersOnly s) (ready : rules.Http1.enabled aR aM cB hH kK cC s = ok true) :
    ∃ due, Scheduled cfg m due ∧ due ≤ m.now := by
  by_contra missing
  have early (due : U64) (source : Scheduled cfg m due) : s.now < due :=
    lt_of_not_ge fun late => missing ⟨due, source, record.clock ▸ late⟩
  have noTick : writeTickDue s.now s.write = false := by
    cases body : s.write with
    | Body w =>
      cases wait : w.waiting with
      | none => simp [writeTickDue, wait]
      | some due => simp [writeTickDue, wait, not_le.mpr (early due (wait_scheduled record body wait))]
    | _ => rfl
  have off : rules.Http1.timed_out aR aM cB hH kK cC s = ok false := by
    obtain ⟨idle, check⟩ := wake_idle aR aM cB hH kK cC s
    rw [rules.Http1.timed_out, check, bind_ok]
    cases idle
    · rfl
    · exact ite_eq_right (not_le.mpr (early _ (idle_scheduled aR aM cB hH kK cC record check)))
  have noWork : rules.Http1.own_work aR aM cB hH kK cC s = ok none := by
    apply (own_work_iff ..).mpr
    obtain ⟨room, check⟩ := wake_room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES
    cases room
    · exact .noRoom check false off rfl
    · have space := (regular_room aR aM cB hH kK cC).mp check
      exact .timeoutChecked check noTick (no_duty timers.2.2.2 space) false off rfl
  simp only [rules.Http1.enabled, live, timers.1, ↓reduceIte, bind_ok, uncurry_apply_pair,
    Bool.false_eq_true] at ready
  rw [← timers.1, noWork, bind_ok] at ready
  obtain ⟨read, ran, answer⟩ := bind_eq_ok.mp ready
  have yes : read = true := Result.ok_injective answer
  exact without_input aR aM cB hH kK cC timers (yes ▸ ran)

theorem http1_clock_limit : ClockLimit driver := by
  intro cfg opened turns s run
  have safe := history_of_run aR aM cB hH kK cC run
  obtain ⟨m, history, record⟩ := safe.trace
  have capacity := safe.capacity
  have pending : s.rules.pending.val ≤ PENDING.val := safe.safe.2.pending
  obtain ⟨wake, ran⟩ := wake_returns aR aM cB hH kK cC s (by scalar_tac)
  have positive (t) (eq : wake = some t) (nz : t.micros ≠ 0#u64) : Scheduled cfg m t.micros :=
    (wake_source aR aM cB hH kK cC record (eq ▸ ran)).resolve_right (fun e => nz e.1)
  apply Exists.intro m
  apply Exists.intro wake
  refine ⟨history, ran, positive, fun live timers => ?_⟩
  have zero (eq : wake = some (Machines.moment 0#u64)) : ∃ due, Scheduled cfg m due ∧ due ≤ m.now := by
    rcases wake_source aR aM cB hH kK cC record (eq ▸ ran) with source | ⟨_, work⟩
    · exact ⟨_, source, by scalar_tac⟩
    · exact due_now aR aM cB hH kK cC record live timers work
  refine ⟨zero, fun missing => ?_⟩
  have none : wake = Option.none := by
    cases wake with
    | none => rfl
    | some t =>
      by_cases nz : t.micros = 0#u64
      · obtain ⟨_⟩ := t
        subst nz
        obtain ⟨_, source, _⟩ := zero rfl
        exact (missing _ source).elim
      · exact (missing _ (positive t rfl nz)).elim
  refine ⟨none, fun now => ?_⟩
  have step := (step_before_wake aR aM cB hH kK cC (now := now) ran (by simp [none])).1
  rw [← record.clock]
  split at step
  · rename_i later
    rw [max_eq_right (le_of_lt later)]
    exact step
  · rename_i older
    rw [max_eq_left (le_of_not_gt older)]
    exact step

end Http1Timeout
