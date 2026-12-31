import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TimeoutHistory
import Http1Engine.Effect.Http1.WakeReturns

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {did : Bool}

local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

/-- Entry to the loop from a public call, or any later iteration of that call. -/
inductive Underway : Engine → Bool → Prop where
  | step {cfg opened turns s t timed}
      (run : Http1Timeout.Run driver cfg opened turns s)
      (tick : rules.Http1.time aR aM cB hH kK cC s t = ok timed) :
      Underway timed false
  | take {cfg opened turns s t timed ev start}
      (run : Http1Timeout.Run driver cfg opened turns s)
      (room : rules.Http1.room_below aR aM cB hH kK cC s = ok true)
      (tick : rules.Http1.time aR aM cB hH kK cC s t = ok timed)
      (input : rules.Http1.receive_stream aR aM cB hH kK cC timed ev = ok start) :
      Underway start false
  | more {s did next} (before : Underway s did)
      (ran : rules.Http1.advance aR aM cB hH kK cC s = ok (true, next)) :
      Underway next true

theorem Underway.safe (path : Underway aR aM cB hH kK cC s did) :
    RetryQueues s ∧ WriterSafe s ∧ PENDING.val + 5 ≤ USER.val := by
  induction path with
  | step run tick =>
    have covered := Http1Timeout.history_of_run aR aM cB hH kK cC run
    exact ⟨time_retryQueues aR aM cB hH kK cC covered.safe.1 tick,
      WriterSafe.time aR aM cB hH kK cC tick covered.safe.2, covered.capacity⟩
  | take run _ tick input =>
    have covered := Http1Timeout.history_of_run aR aM cB hH kK cC run
    exact ⟨receive_stream_retryQueues aR aM cB hH kK cC
        (time_retryQueues aR aM cB hH kK cC covered.safe.1 tick) input,
      WriterSafe.stream aR aM cB hH kK cC input
        (WriterSafe.time aR aM cB hH kK cC tick covered.safe.2), covered.capacity⟩
  | more _ ran ih =>
    exact ⟨advance_retryQueues aR aM cB hH kK cC ih.1 ran,
      (WriterSafe.advance (origin := WriterSafe.originOf _) aR aM cB hH kK cC ran
        (WriterSafe.watch (request := false) ih.2.1)).1, ih.2.2⟩

theorem Underway.enabled (path : Underway aR aM cB hH kK cC s did) :
    Returns (rules.Http1.enabled aR aM cB hH kK cC s) := by
  have size := path.safe.right.right
  have safe := path.safe.right.left
  have pending : s.rules.pending.val ≤ PENDING.val := safe.pending
  exact wake_enabled aR aM cB hH kK cC s (by scalar_tac)

end Http1EngineReturns
