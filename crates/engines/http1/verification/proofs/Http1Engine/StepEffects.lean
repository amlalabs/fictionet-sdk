import Http1Engine.TimeoutSpec
import Http1Engine.Effect.Core.Result

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Pushed)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

open fictionet_core (Time)

/-- The writer is still stopped at return. A live connection retains
the queued finish. A second stop or a peer end closes the connection. -/
def FinalStop (s final : Engine) : Prop :=
  final.write = .Ended ∧
    (s.write = .Ended ∨ s.connection.peer_ended = true → final.connection.live = false) ∧
    (final.connection.live = true → final.front = some .Finish ∨
      ∃ ws, QueueProofs.Holds s.wire ws ∧ QueueProofs.Holds final.wire (ws ++ [.Finish]))

/-- Older events are intact. Release comes before any other new events
even when an idle timeout stops the writer in this very step. -/
def FinalRelease (s final : Engine) (n : U64) : Prop :=
  (∃ w, s.write = .Body w ∧ w.number = n ∧
    (final.write = .Body { w with waiting := none } ∨ final.write = .Ended)) ∧
  ∃ tail, Pushed s.user final.user (.BodyMayProceed n :: tail)

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- As in Expire, a simultaneous release has priority. Only when it
uses up the room needed to stop may the stop be deferred. -/
def IdleResult (s : Engine) (now : Time) (final : Engine) : Prop :=
  FinalStop s final ∨
    ∃ mid n, calls.advance { s with now := max s.now now.micros } = ok (true, mid) ∧
      Released s n mid ∧ FinalRelease s final n ∧ ¬ IdleEnabled mid

def StepEffects : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∃ m, History calls.storage cfg opened turns s m ∧ Deadlines calls cfg m.last m.head s ∧
      (s.connection.live = true → s.below ≠ .Failed →
        (∀ (due : U64) (now : Time), Http1Spec.IdleAt (cfg.idle_timeout.map (·.val)) m.last.val due.val →
          due ≤ now.micros → IdleEnabled s → IdleTurn s →
          ∃ final, calls.step s now = ok (true, final) ∧ IdleResult calls s now final) ∧
        (∀ n sent (due : U64) (now : Time), m.head = some (n, sent) →
          Http1Spec.ContinueAt cfg.continue_wait.val sent.val due.val →
          due ≤ now.micros → Space s 4 →
          ∃ final, calls.step s now = ok (true, final) ∧ FinalRelease s final n))

end Http1Timeout
