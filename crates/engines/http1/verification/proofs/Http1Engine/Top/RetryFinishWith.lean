import Http1Engine.Effect.Http1.RetryWriterPublic
import Http1Engine.Effect.Http1.RetrySendEnd
import Http1Engine.Top.RetryReached

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok match_ok_iff)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- The public histories in the retry statement, including refusals. -/
def RetryReached (s : Engine) : Prop :=
  ∃ (states : Nat → Option Engine) (turns : Nat)
      (config : Config) (server : Bool) (knowledge : K) (clock : C) (initial : Engine),
    Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config server knowledge clock =
      ok (some initial) ∧ states 0 = some initial ∧
    (∀ i, i < turns → RetryPublicTurn aR aM cB hH kK cC states i) ∧ states turns = some s

namespace WriterSafe

private theorem turn {states : Nat → Option Engine} {i : Nat}
    (step : RetryPublicTurn aR aM cB hH kK cC states i)
    (prior : ∀ before, states i = some before → WriterSafe before)
    (last : states (i + 1) = some next) : WriterSafe next := by
  unfold RetryPublicTurn at step
  cases previous : states i with
  | none =>
    rw [previous] at step
    rw [step] at last
    cases last
  | some before =>
    have safe := prior before previous
    rw [previous] at step
    obtain ⟨read, call, state⟩ := step
    rw [state] at last
    have returned : read = ok next := by
      cases result : read.match with
      | ok value =>
        rw [result] at last
        obtain rfl := Option.some.inj last
        exact match_ok_iff.mp result
      | vis _ _ | div => simp [result] at last
    have result {A : Type} {call : Result (A × Engine)}
        (eq : read = (do let (_, after) ← call; ok after)) :
        ∃ value, call = ok (value, next) := by
      rw [eq] at returned
      obtain ⟨pair, ran, same⟩ := bind_eq_ok.mp returned
      obtain ⟨answer, after⟩ := pair
      cases Result.ok_injective same
      exact ⟨answer, ran⟩
    refine call.elim ?_ (fun rest => rest.elim ?_ (fun rest => rest.elim ?_ (fun give => give.elim ?_ ?_)))
    · rintro ⟨_, _, eq⟩
      obtain ⟨_, ran⟩ := result eq
      exact input aR aM cB hH kK cC (.below ran) safe
    · rintro ⟨_, _, eq⟩
      obtain ⟨_, ran⟩ := result eq
      exact input aR aM cB hH kK cC (.above ran) safe
    · rintro ⟨_, eq⟩
      obtain ⟨_, ran⟩ := result eq
      exact input aR aM cB hH kK cC (.step ran) safe
    · intro eq
      obtain ⟨_, ran⟩ := result eq
      exact giveAbove aR aM cB hH kK cC ran safe
    · intro eq
      obtain ⟨_, ran⟩ := result eq
      exact giveBelow aR aM cB hH kK cC ran safe

theorem of_reached (reached : RetryReached aR aM cB hH kK cC s) : WriterSafe s := by
  unfold RetryReached at reached
  revert reached
  simp only [forall_exists_index, and_imp]
  intro states turns config server knowledge clock first made start calls last
  have valid : ∀ i, i ≤ turns → ∀ after, states i = some after → WriterSafe after := by
    intro i
    induction i with
    | zero =>
      intro _ after read
      rw [start] at read
      obtain rfl := Option.some.inj read
      exact initial aR aM cB hH kK cC made
    | succ i ih =>
      intro bound after read
      exact turn aR aM cB hH kK cC (calls i (by omega)) (ih (by omega)) read
  exact valid turns (Nat.le_refl _) s last

end WriterSafe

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
