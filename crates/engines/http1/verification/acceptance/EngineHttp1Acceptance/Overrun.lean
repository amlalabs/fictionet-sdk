import EngineHttp1Acceptance.IntakeRetry
import Http1Engine.Overrun
import Http1Engine.Effect.Http1.RetryCommandReturn
import Http1Engine.Effect.Timeout.Invariant

/-! # An engine that looks for room too late -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineAcceptance Http1EngineRunsAcceptance Http1Timeout Http1EnginePorts Http1EngineRuns

namespace Http1OverrunExample

private abbrev E := Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize
private abbrev Driver := Calls E Unit Unit Unit NoClock
private def real : Driver := native aRU aMU cBU hHU kKU fixtureClock

/-- Takes the command whether or not its answer has a place. -/
private def late : Driver := { real with
  above := fun s _ cmd => do
    let next ← rules.Http1.command aRU aMU cBU hHU kKU fixtureClock s cmd
    ok (.Ok (), next) }

/-- A live server with `n` refusals the application has not taken. -/
private structure Waiting (s : E) (n : Nat) : Prop where
  live : s.connection.live = true
  write : s.write = .Ready
  queues : RetryQueues s
  length : s.user.len.val = n

/-- There is no body to finish, so the answer is one more refusal. -/
private theorem one_more {s : E} {n} (h : Waiting s n) :
    ∃ next, late.above s ⟨0#u64⟩ .Finish = ok (.Ok (), next) ∧
      (next.overrun = false → Waiting next (n + 1)) := by
  have declined : CommandStepRun aRU aMU cBU hHU kKU fixtureClock s s .Finish false :=
    .finishBody rfl (by simp [h.write]) ((send_end_iff ..).mpr (.notBody (.inl h.write) rfl))
  obtain ⟨e, cancel⟩ : ∃ e, fictionet_proto_http1.http1.encoder.Encoder.cancel_pending kKU
      s.encoder = ok e := ⟨_, Http1Bridge.Encoder.cancel_pending_spec kKU s.encoder⟩
  let cancelled : E := { s with encoder := e }
  obtain ⟨next, sent⟩ := emit_returns aRU aMU cBU hHU kKU fixtureClock
    (s := cancelled) h.queues (.Refused .Invalid) rfl rfl
  have ran := (command_iff aRU aMU cBU hHU kKU fixtureClock s next .Finish).mpr
    (.refused h.live s e declined cancel sent)
  refine ⟨next, by simp [late, ran], fun fits => ?_⟩
  have queues := emit_retryQueues aRU aMU cBU hHU kKU fixtureClock (s := cancelled) h.queues sent
  cases (emit_iff ..).mp sent with
  | parked _ _ _ _ _ _ parks => cases parks
  | overrun _ _ _ _ _ eq => subst next; cases fits
  | unparked _ _ _ push _ _ _ eq =>
    subst next
    obtain ⟨_, failed, _⟩ | ⟨_, _, one⟩ := Http1EngineLengthBody.push_ok _ _ _ push
    · cases failed
    · exact ⟨h.live, h.write, queues, h.length ▸ one.len⟩

theorem late_refuted : ¬ NeverOverruns late := by
  intro claim
  have filled : ∀ n, ∃ turns s, Run late cfg ⟨0#u64⟩ turns s ∧
      (∀ before t ev, (before, .below t ev) ∉ turns) ∧ Waiting s n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨s, made, _, empty⟩ := server_new_cmd_ok
      obtain ⟨_, _, _, h⟩ := http1_new_effect aRU aMU cBU hHU kKU fixtureClock _ _ _ _ _ made
      exact ⟨[], s, .start made, by simp, h.live_eq, h.write_eq,
        new_retryQueues aRU aMU cBU hHU kKU fixtureClock made, empty⟩
    | succ n ih =>
      obtain ⟨turns, s, run, none, h⟩ := ih
      obtain ⟨next, call, more⟩ := one_more h
      have ran : Run late cfg ⟨0#u64⟩ ((s, .above ⟨0#u64⟩ .Finish) :: turns) next := .more run call
      have quiet : ∀ before t ev, (before, .below t ev) ∉ (s, .above ⟨0#u64⟩ .Finish) :: turns := by
        simpa using none
      exact ⟨_, next, ran, quiet,
        more (claim _ _ _ _ ran fun b t ev at_ => absurd at_ (quiet b t ev))⟩
  obtain ⟨_, s, _, _, h⟩ := filled 7
  obtain ⟨⟨_, len, fits, _⟩, _⟩ := h.queues
  have := h.length
  scalar_tac

end Http1OverrunExample
