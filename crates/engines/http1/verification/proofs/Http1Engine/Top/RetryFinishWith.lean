import Http1Engine.Effect.Http1.RetrySendEnd
import Http1Engine.Top.RetryReached

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable (trailers : H) (room : B)
  (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
  (roomView : ∃ view, aM.as_mut room = ok view)
  (heads : HeadCalls hH) (calls : TrailerCalls kK)

include refs roomView heads calls

/-- Finishing with trailers returns a decision in every public history. -/
theorem finish_with_returns (reached : RetryReached aR aM cB hH kK cC s) :
    ∃ done after, rules.Http1.send_end aR aM cB hH kK cC s (some (trailers, room)) =
      ok (done, after) := by
  obtain ⟨⟨done, after⟩, sent⟩ := send_end_with_returns aR aM cB hH kK cC trailers room
    refs roomView heads calls (retry_queues_of_reached aR aM cB hH kK cC reached)
    (WriterSafe.of_reached aR aM cB hH kK cC reached)
  exact ⟨done, after, sent⟩

/-- The dispatch premise of the retry proof after advancing the clock. -/
theorem finish_with_dispatch (reached : RetryReached aR aM cB hH kK cC s)
    {now} {timed : Engine} (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed) :
    ∃ after done, CommandStepRun aR aM cB hH kK cC timed after (.FinishWith trailers room) done := by
  have held := retry_queues_of_reached aR aM cB hH kK cC reached
  have safe := WriterSafe.of_reached aR aM cB hH kK cC reached
  have queued : RetryQueues timed := by
    rw [http1_time_eq, ok.injEq] at time
    subst timed
    split <;> exact held
  obtain ⟨⟨done, after⟩, sent⟩ := send_end_with_returns aR aM cB hH kK cC trailers room
    refs roomView heads calls queued (WriterSafe.time aR aM cB hH kK cC time safe)
  exact ⟨after, done, .finishWith trailers room rfl sent⟩

end Http1EnginePorts
