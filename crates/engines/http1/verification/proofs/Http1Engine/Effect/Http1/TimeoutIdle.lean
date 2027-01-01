import Http1Engine.Effect.Http1.TimeoutTick

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem stop_action {due : U64} (live : s.connection.live = true)
    (below : s.below ≠ .Failed) (held : RetryQueues s) (enabled : CanStop s)
    (turn : IdleTurn s) (noTick : Space s 4 → writeTickDue s.now s.write = false)
    (deadline : rules.Http1.idle_deadline aR aM cB hH kK cC s = ok (some due)) (late : due ≤ s.now) :
    ∃ after, rules.Http1.advance aR aM cB hH kK cC s = ok (true, after) ∧
      Stopped s after ∧ rules.Http1.stop aR aM cB hH kK cC s = ok after := by
  have expired : rules.Http1.timed_out aR aM cB hH kK cC s = ok true := by
    simp [rules.Http1.timed_out, deadline]
    exact late
  have own : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .Timeout) := by
    apply (own_work_iff ..).mpr
    obtain ⟨regular, room⟩ := wake_room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES
    cases regular
    · exact .noRoom room true expired rfl
    · have space := (regular_room aR aM cB hH kK cC).mp room
      exact .timeoutChecked room (noTick space) (no_duty turn space) true expired rfl
  obtain ⟨after, stop, post⟩ := stop_returns aR aM cB hH kK cC held enabled
  have drive := (drive_iff aR aM cB hH kK cC s after true).mpr (.timeout rfl own stop)
  exact ⟨after, (advance_iff ..).mpr (.drove live below drive rfl), post, stop⟩

private theorem after_tick {w : Sending} {due duration : U64} (live : s.connection.live = true)
    (below : s.below ≠ .Failed) (set : s.config.idle_timeout = some duration)
    (sum : due.val = s.last_activity.val + duration.val) (late : due ≤ s.now)
    (tick : TickEffect s next w) (enabled : CanStop next) :
    ∃ after, rules.Http1.advance aR aM cB hH kK cC next = ok (true, after) ∧
      Stopped next after ∧ rules.Http1.stop aR aM cB hH kK cC next = ok after := by
  have turn : IdleTurn next := by
    intro _ _ ready
    rw [tick.body] at ready
    cases ready
  have deadline := can_deadline aR aM cB hH kK cC (s := next) (due := due) (duration := duration)
    (by rw [tick.config, set]) (by rw [tick.last, sum]) enabled
  exact stop_action aR aM cB hH kK cC (s := next)
    (by rw [tick.live, live]) (by rw [tick.below]; exact below) tick.queues enabled turn
    (by intro _; rw [tick.body]; rfl) deadline (by rw [tick.now]; exact late)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- Keep the actual calls for reasoning about the rest of the same step. -/
def Stops (s : Engine) : Prop :=
  ∃ after, rules.Http1.advance aR aM cB hH kK cC s = ok (true, after) ∧
    Stopped s after ∧ rules.Http1.stop aR aM cB hH kK cC s = ok after

inductive IdleChoice (s : Engine) : Prop where
  | stop (run : Stops aR aM cB hH kK cC s)
  | release (mid : Engine) (w : Sending)
      (move : rules.Http1.advance aR aM cB hH kK cC s = ok (true, mid))
      (space : Space s 4) (tick : TickEffect s mid w)
      (after : CanStop mid → Stops aR aM cB hH kK cC mid)

theorem idle_choice {due duration : U64} {now : Time} (live : s.connection.live = true)
    (below : s.below ≠ .Failed) (held : RetryQueues s) (enabled : CanStop s)
    (turn : IdleTurn s) (set : s.config.idle_timeout = some duration)
    (sum : due.val = s.last_activity.val + duration.val) (late : due ≤ now.micros) :
    let timed := { s with now := max s.now now.micros }
    IdleChoice aR aM cB hH kK cC timed := by
  let timed := { s with now := max s.now now.micros }
  have passed : due ≤ timed.now := le_trans late (le_max_right _ _)
  by_cases release : Space timed 4 ∧ writeTickDue timed.now timed.write = true
  · obtain ⟨space, tick⟩ := release
    have body : ∃ w, timed.write = .Body w := by
      cases hw : timed.write <;> simp [hw, writeTickDue] at tick ⊢
    obtain ⟨w, hw⟩ := body
    obtain ⟨mid, ran, post⟩ := tick_action aR aM cB hH kK cC (s := timed) live below held space hw tick
    exact .release mid w ran space post
      (after_tick aR aM cB hH kK cC (s := timed) live below set sum passed post)
  have noTick : Space timed 4 → writeTickDue timed.now timed.write = false :=
    fun space => Bool.eq_false_iff.mpr (fun tick => release ⟨space, tick⟩)
  have deadline := can_deadline aR aM cB hH kK cC (s := timed) set sum enabled
  exact .stop (stop_action aR aM cB hH kK cC (s := timed) live below held enabled turn
    noTick deadline passed)

theorem idle_action {due duration : U64} {now : Time} (live : s.connection.live = true)
    (below : s.below ≠ .Failed) (held : RetryQueues s) (enabled : IdleEnabled s)
    (turn : IdleTurn s) (set : s.config.idle_timeout = some duration)
    (sum : due.val = s.last_activity.val + duration.val) (late : due ≤ now.micros) :
    Expire driver s now := by
  cases idle_choice aR aM cB hH kK cC live below held (can_stop enabled) turn set sum late
  case stop direct =>
    exact direct.elim fun _ result => .inl (first_rule aR aM cB hH kK cC result.1 result.2.1)
  case release mid w ran _ tick following =>
    refine .inr (first_rule aR aM cB hH kK cC ran ?_)
    refine ⟨⟨w.number, tick.released⟩, fun room => ?_⟩
    obtain ⟨after, step, post, _⟩ := following (can_stop room)
    have zero : max mid.now 0#u64 = mid.now := max_eq_left (by scalar_tac)
    exact first_rule aR aM cB hH kK cC (next := after) (by rw [zero]; exact step) post

end Http1Timeout
