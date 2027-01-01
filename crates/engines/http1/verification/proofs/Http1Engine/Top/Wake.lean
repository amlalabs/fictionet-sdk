import Http1Engine.Effect.Http1.WakeReturns
import Http1Engine.Effect.Http1.WakeStep
import Http1Engine.Top.RetryReached

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EnginePorts

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem wake_budget (reached : RetryReached aR aM cB hH kK cC s) :
    s.rules.pending.val + 2 ≤ Usize.max := by
  have pending : s.rules.pending.val ≤ PENDING.val :=
    (WriterSafe.of_reached aR aM cB hH kK cC reached).pending
  unfold RetryReached RetryReachedWith at reached
  revert reached
  simp only [forall_exists_index, and_imp]
  intro states turns opened config server knowledge clock initial made _ _ _
  have bound := wake_capacity aR aM cB hH kK cC made
  scalar_tac

/-- On a public run, wake returns a time no later than any active deadline.
Before that time, or at any time if there is no wake, step can only advance
the clock. In particular, the RFC reading sees no idle timeout. -/
theorem http1_wake (reached : RetryReached aR aM cB hH kK cC s) :
    ∃ wake, rules.Http1.wake aR aM cB hH kK cC s = ok wake ∧
      (∀ due, Deadline aR aM cB hH kK cC s due →
        ∃ atTime, wake = some atTime ∧ atTime.micros ≤ due) ∧
      ∀ now, (∀ atTime, wake = some atTime → now.micros < atTime.micros) →
        let timed := if now.micros > s.now then { s with now := now.micros } else s
        Http1.step aR aM cB hH kK cC s now = ok (false, timed) ∧
          ¬ Http1EngineLengthBody.Tmo aR aM cB hH kK cC timed := by
  obtain ⟨wake, ran⟩ := wake_returns aR aM cB hH kK cC s (wake_budget aR aM cB hH kK cC reached)
  exact ⟨wake, ran, fun _ set => wake_covers aR aM cB hH kK cC ran set,
    fun _ early => step_before_wake aR aM cB hH kK cC ran early⟩

end Http1EngineRuns
