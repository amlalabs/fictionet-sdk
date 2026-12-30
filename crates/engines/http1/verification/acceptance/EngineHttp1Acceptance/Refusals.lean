import EngineHttp1Acceptance.IntakeRetry
import Http1Engine.Refusals

/-! # An application port that silently swallows the refusal -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineAcceptance Http1EngineRunsAcceptance Http1Timeout Http1Reports

namespace Http1ReportExample

private abbrev E := Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize
private abbrev Driver := Calls E Unit Unit Unit NoClock
private def real : Driver := native aRU aMU cBU hHU kKU fixtureClock

private def silent : Driver := { real with
  giveAbove := fun s => do
    let (out, next) ← real.giveAbove s
    match out with
    | some (.RequestRejected ..) => ok (none, next)
    | _ => ok (out, next) }

/-- Start from a real server and isolate the pull with a single report
at the front. The mutant takes it out without telling the program. -/
theorem silent_refuted : ¬ RejectedHeads aRU aMU cBU hHU kKU fixtureClock silent
    rules.error_for rules.error_status := by
  intro h
  obtain ⟨s, -, -, -⟩ := server_new_cmd_ok
  let event : Event Unit := .RequestRejected 0#u64 400#u16 .Incomplete
  obtain ⟨q, -, held⟩ := QueueProofs.new_spec (Event Unit) 6#usize
  obtain ⟨_, full, -, push⟩ := QueueProofs.push_spec q [] held event
  rcases push with ⟨-, -, one⟩ | ⟨small, -⟩
  · obtain ⟨after, pop, -⟩ := QueueProofs.pop_spec full [event] one
    let start := {s with user := full}
    obtain ⟨last, answer, -⟩ := h.2.2.2 start after 0#u64 400#u16 .Incomplete pop
    have actual : real.giveAbove start = ok (some event, {start with user := after}) := by
      apply (Http1EngineRuns.pull_iff ..).mpr
      exact .other event after pop rfl (by simp [event]) rfl rfl
    simp [silent, actual, event] at answer
  · exact absurd small (by decide)

private def wrongStatus : fictionet_engine_http1.Error → Result U16
  | .FieldsTooLarge => ok 400#u16
  | reason => rules.error_status reason

private def wrong : Driver := { real with
  giveAbove := fun s => do
    let (out, next) ← real.giveAbove s
    match out with
    | some (.RequestRejected n _ reason) =>
      let code ← wrongStatus reason
      ok (some (.RequestRejected n code reason), next)
    | _ => ok (out, next) }

/-- Even a server that consistently reports its own choice of 400 for
large fields fails the independent 431 rule. -/
theorem wrong_status_refuted :
    ¬ RejectedHeads aRU aMU cBU hHU kKU fixtureClock wrong rules.error_for wrongStatus := by
  intro h
  have status := (h.1 .HeaderTooLarge).2
  simp [reply, wrongStatus] at status

end Http1ReportExample
