import Http1Engine.Effect.Http1.TimeoutHistory
import Http1Engine.Effect.Http1.TimeoutIdle
import Http1Engine.Top.Wake

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EnginePorts Http1Timeout

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

/-- Public calls preserve the structural conditions of the interval law. -/
theorem http1_timeout_bounds {s : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (reached : RetryReached aR aM cB hH kK cC s) :
    s.rules.pending.val + 2 ≤ Usize.max ∧ RetryQueues s :=
  ⟨wake_budget aR aM cB hH kK cC reached, retry_queues_of_reached aR aM cB hH kK cC reached⟩

/-- Every sequence of returned public calls has clock origins at every prefix. -/
theorem http1_timeout_history {cfg opened turns s} (run : Run driver cfg opened turns s) :
    ∃ m, History aR cfg opened turns s m := by
  obtain ⟨m, history, _⟩ := (history_of_run aR aM cB hH kK cC run).trace
  exact ⟨m, history⟩

/-- Wake covers each configured interval. A step at or past its end
runs the corresponding timeout rule, releasing a waiting body first
if both times have passed. -/
theorem http1_timeouts : Timeouts driver := by
  intro cfg opened turns s run
  have covered := history_of_run aR aM cB hH kK cC run
  obtain ⟨m, history, record⟩ := covered.trace
  refine ⟨m, history, ?_⟩
  intro live
  have held := covered.safe.1
  have capacity := covered.capacity
  have pending : s.rules.pending.val ≤ PENDING.val := covered.safe.2.pending
  have budget : s.rules.pending.val + 2 ≤ Usize.max := by scalar_tac
  have waiting := record.alarm
  obtain ⟨wake, ran⟩ := wake_returns aR aM cB hH kK cC s budget
  have covers {due} (deadline : Deadline aR aM cB hH kK cC s due) : WakesBy driver s due := by
    obtain ⟨t, eq, early⟩ := wake_covers aR aM cB hH kK cC ran deadline
    exact ⟨t, eq ▸ ran, early⟩
  constructor
  · rintro due ⟨_, configured, sum⟩ enabled
    obtain ⟨duration, set, rfl⟩ := Option.map_eq_some_iff.mp configured
    rw [← record.settings] at set
    rw [← record.stamp] at sum
    have deadline := idle_deadline aR aM cB hH kK cC set sum enabled
    refine ⟨covers ⟨live, .inl deadline⟩, ?_⟩
    intro now late below turn
    exact idle_action aR aM cB hH kK cC live below held enabled turn set sum late
  · intro number sent due headSent sum space
    rw [headSent, Alarm] at waiting
    obtain ⟨w, body, numberEq, wait⟩ := waiting
    have stored : w.waiting = some due := wait.trans (sum_eq sum)
    have room := (regular_room aR aM cB hH kK cC).mpr space
    have ticking : ∃ bodyState, s.write = .Body bodyState ∧ bodyState.waiting = some due ∧
        rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true :=
      ⟨w, body, stored, room⟩
    refine ⟨covers ⟨live, .inr ticking⟩, ?_⟩
    intro now late below
    rw [← numberEq]
    exact continue_action aR aM cB hH kK cC live below held space body stored late

end Http1EngineRuns
