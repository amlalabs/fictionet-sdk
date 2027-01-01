import Http1Engine.Effect.Http1.RetryRest
import Http1Engine.Effect.Http1.RetryWriterPublic
import Http1Engine.Effect.Http1.RetryCommandReturn
import Http1Engine.Effect.Http1.Time
import Http1Engine.Top.PortIntake
import Http1Engine.Lemmas.LengthBody.Run

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok match_ok_iff)

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- The public retry history specialized to the engine's own intake. -/
abbrev RetryReached (s : Engine) : Prop :=
  RetryReachedWith aR aM cB hH kK cC (Http1.take_above aR aM cB hH kK cC) s

private theorem stateOf_ok {A : Type} {call : Result (A × Engine)} {after : Engine}
    (read : (do let (_, state) ← call; ok state) = ok after) :
    ∃ answer, call = ok (answer, after) := by
  obtain ⟨⟨answer, state⟩, result, same⟩ := bind_eq_ok.mp read
  cases Library.ok_inj same
  exact ⟨answer, result⟩

private theorem RetryPublicTurn.keeps {states : Nat → Option Engine} {i : Nat}
    {after : Engine}
    (turn : RetryPublicTurn aR aM cB hH kK cC (Http1.take_above aR aM cB hH kK cC) states i)
    (holds : ∀ before, states i = some before → RetryQueues before ∧ WriterSafe before)
    (last : states (i + 1) = some after) : RetryQueues after ∧ WriterSafe after := by
  unfold RetryPublicTurn at turn
  cases preceding : states i with
  | none =>
    rw [preceding] at turn
    rw [turn] at last
    cases last
  | some before =>
    have held := holds before preceding
    rw [preceding] at turn
    obtain ⟨read, call, state⟩ := turn
    rw [state] at last
    have returned : read = ok after := by
      cases result : read.match with
      | ok value =>
        rw [result] at last
        obtain rfl := Option.some.inj last
        exact match_ok_iff.mp result
      | vis _ _ | div => simp [result] at last
    refine call.elim ?_ (fun rest => rest.elim ?_ (fun rest => rest.elim ?_ ?_))
    · rintro ⟨_, _, rfl⟩
      obtain ⟨_, ran⟩ := stateOf_ok returned
      exact ⟨take_below_retryQueues aR aM cB hH kK cC held.1 ran,
        WriterSafe.input aR aM cB hH kK cC (.below ran) held.2⟩
    · rintro ⟨_, _, rfl⟩
      obtain ⟨_, ran⟩ := stateOf_ok returned
      exact ⟨take_above_retryQueues aR aM cB hH kK cC held.1 ran,
        WriterSafe.input aR aM cB hH kK cC (.above ran) held.2⟩
    · rintro ⟨_, rfl⟩
      obtain ⟨_, ran⟩ := stateOf_ok returned
      exact ⟨step_retryQueues aR aM cB hH kK cC held.1 ran,
        WriterSafe.input aR aM cB hH kK cC (.step ran) held.2⟩
    · rintro (rfl | rfl | rfl) <;> obtain ⟨_, ran⟩ := stateOf_ok returned
      · exact ⟨give_above_retryQueues aR aM cB hH kK cC held.1 ran,
          WriterSafe.giveAbove aR aM cB hH kK cC ran held.2⟩
      · exact ⟨give_below_retryQueues aR aM cB hH kK cC held.1 ran,
          WriterSafe.giveBelow aR aM cB hH kK cC ran held.2⟩
      · exact rest_keeps aR aM cB hH kK cC ran held

/-- All six public calls preserve the queues and the writer bounds. -/
theorem retry_safe_of_reached {s : Engine} (reached : RetryReached aR aM cB hH kK cC s) :
    RetryQueues s ∧ WriterSafe s := by
  unfold RetryReached RetryReachedWith at reached
  revert reached
  simp only [forall_exists_index, and_imp]
  intro states turns opened config server knowledge clock initial made first calls last
  have valid : ∀ i, i ≤ turns → ∀ after, states i = some after →
      RetryQueues after ∧ WriterSafe after := by
    intro i
    induction i with
    | zero =>
      intro _ after read
      rw [first] at read
      obtain rfl := Option.some.inj read
      exact ⟨new_retryQueues aR aM cB hH kK cC made, WriterSafe.initial aR aM cB hH kK cC made⟩
    | succ i ih =>
      intro bound after read
      exact RetryPublicTurn.keeps aR aM cB hH kK cC (calls i (by omega))
        (ih (by omega)) read
  exact valid turns (Nat.le_refl _) s last

theorem retry_queues_of_reached {s : Engine} (reached : RetryReached aR aM cB hH kK cC s) :
    RetryQueues s :=
  (retry_safe_of_reached aR aM cB hH kK cC reached).1

theorem WriterSafe.of_reached {s : Engine} (reached : RetryReached aR aM cB hH kK cC s) :
    WriterSafe s :=
  (retry_safe_of_reached aR aM cB hH kK cC reached).2

/-- The retry preflight, timing and application-refusal bookkeeping return
once dispatch of the replacement command returns. -/
theorem retry_return_of_dispatch {s next : Engine} {now cmd returned needed}
    (held : RetryQueues s)
    (refused : Http1.take_above aR aM cB hH kK cC s now cmd =
      ok (.Err (.Room returned needed), next)) :
    ∃ old replace, commandBuffer cmd = some (old, replace) ∧
      ∀ buffer bytes, aR.as_ref buffer = ok bytes → needed.val ≤ bytes.length →
        (∀ timed, rules.Http1.time aR aM cB hH kK cC s now = ok timed →
          timed.connection.live = true →
          ∃ after done, Http1EngineRuns.CommandStepRun aR aM cB hH kK cC timed after (replace buffer) done) →
        ∃ after, Http1.take_above aR aM cB hH kK cC s now (replace buffer) = ok (.Ok (), after) := by
  obtain ⟨count, _, _, retry⟩ :=
    Http1EnginePortIntake.intake_room_retry_branch aR aM cB hH kK cC refused
  refine ⟨count.old, count.replace, count.buffer, fun buffer bytes readable enough dispatch => ?_⟩
  let timed := if now.micros > s.now then { s with now := now.micros } else s
  have time : rules.Http1.time aR aM cB hH kK cC s now = ok timed :=
    Http1EngineRuns.http1_time_eq aR aM cB hH kK cC s now
  have queued : RetryQueues timed := by
    dsimp only [timed]
    split <;> exact held
  obtain ⟨after, took⟩ := command_returns_of_dispatch aR aM cB hH kK cC queued (dispatch timed time)
  exact ⟨after, by rw [retry buffer bytes readable enough, time, bind_ok, took, bind_ok]⟩

end Http1EnginePorts
