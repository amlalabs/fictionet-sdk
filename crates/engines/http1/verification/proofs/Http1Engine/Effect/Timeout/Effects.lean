import Http1Engine.Effect.Timeout.Outcome
import Http1Engine.Top.Timeouts
import Http1Engine.Effect.Returns.Step

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout
open Http1EngineReturns Http1EnginePorts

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

private theorem continue_result {w : Sending} {due : U64} {now : Time} {did}
    (turn : Turn driver Checked {s with now := max s.now now.micros} did next)
    (live : s.connection.live = true) (below : s.below ≠ .Failed)
    (held : RetryQueues s) (room : Space s 4)
    (body : s.write = .Body w) (wait : w.waiting = some due) (late : due ≤ now.micros) :
    did = true ∧ FinalRelease s next w.number := by
  have tick : writeTickDue (max s.now now.micros) s.write = true := by
    simp [body, writeTickDue, wait, le_trans late (le_max_right s.now now.micros)]
  obtain ⟨_, move, post⟩ := tick_action aR aM cB hH kK cC (s := {s with now := max s.now now.micros})
    live below held room body tick
  have result := final_release turn move post
  exact result

/-- Both configured timeouts take effect in the returned state, including
when a single public step has to handle both. -/
theorem http1_step_effects (ops : Supplied aR aM cB hH kK cC) : StepEffects driver := by
  intro cfg opened turns s run
  obtain ⟨m, history, deadlines⟩ := http1_timeouts aR aM cB hH kK cC _ _ _ _ run
  have saved : Recorded cfg m s := by cases history <;> assumption
  have queues := (history_of_run aR aM cB hH kK cC run).safe.1
  refine ⟨m, history, deadlines, fun live below => ?_⟩
  constructor
  · rintro due now ⟨_, setting, sum⟩ late enabled duty
    obtain ⟨duration, set, rfl⟩ := Option.map_eq_some_iff.mp setting
    rw [← saved.settings] at set
    rw [← saved.stamp] at sum
    obtain ⟨⟨did, final⟩, call⟩ := step_returns aR aM cB hH kK cC s ops run now
    have turn := checked_step aR aM cB hH kK cC run call
    obtain ⟨yes, stop⟩ := idle_outcome aR aM cB hH kK cC turn live below queues (can_stop enabled) duty set sum late
    subst did
    refine ⟨final, call, ?_⟩
    cases stop with
    | stopped direct => exact .inl direct
    | blocked mid w move _ tick blocked =>
      have post : Released s w.number mid ∧ FinalRelease s final w.number ∧ ¬ IdleEnabled mid :=
        ⟨tick.released, (final_release turn move tick).2, fun room => blocked (can_stop room)⟩
      apply Or.inr
      exact ⟨mid, w.number, move, post⟩
  · intro n sent due now head sum late room
    have alarm := saved.alarm
    rw [head, Alarm] at alarm
    obtain ⟨w, body, number, wait⟩ := alarm
    have stored : w.waiting = some due := wait.trans (sum_eq sum)
    obtain ⟨⟨did, final⟩, call⟩ := step_returns aR aM cB hH kK cC s ops run now
    have turn := checked_step aR aM cB hH kK cC run call
    obtain ⟨yes, release⟩ := continue_result aR aM cB hH kK cC turn live below queues room body stored late
    subst did n
    exact ⟨final, call, release⟩

end Http1Timeout
