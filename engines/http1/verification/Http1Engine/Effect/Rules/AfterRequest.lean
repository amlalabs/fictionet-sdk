module
public import FictionetEngineHttp1
public import Http1Engine.Effect.Core.Result
import all FictionetEngineHttp1.Groups.rules_after_request
@[expose] public section

/-! # Effect lemma for `rules.after_request` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

/-- Next read state chosen by `rules.after_request`. -/
inductive AfterRequestOutcome (close connect : Bool) (r : Read) : Prop where
  | discard (hcl : close = true) (hr : r = .Discard)
  | paused (hncl : close = false) (hconn : connect = true) (hr : r = .Paused)
  | head (hncl : close = false) (hnconn : connect = false) (hr : r = .Head)

/-- Exact equation for `rules.after_request`. -/
theorem after_request_eq (close connect : Bool) :
    rules.after_request close connect = ok (if close then .Discard else if connect then .Paused else .Head) := by
  unfold rules.after_request
  cases close <;> cases connect <;> rfl

/-- Two-way effect lemma for `rules.after_request`. -/
theorem after_request_iff (close connect : Bool) (r : Read) :
    rules.after_request close connect = ok r ↔ AfterRequestOutcome close connect r := by
  rw [after_request_eq, ok_eq_ok]
  constructor
  · intro h
    cases close
    · cases connect
      · exact .head rfl rfl h.symm
      · exact .paused rfl rfl h.symm
    · exact .discard rfl h.symm
  · intro h
    cases h with
    | discard hcl hr => simp [hcl, hr]
    | paused hncl hconn hr => simp [hncl, hconn, hr]
    | head hncl hnconn hr => simp [hncl, hnconn, hr]

theorem after_request_effect (close connect : Bool) (r : Read)
    (h : rules.after_request close connect = ok r) :
    AfterRequestOutcome close connect r :=
  (after_request_iff close connect r).mp h

end Http1EngineRules

namespace Http1EngineRuns

set_option autoImplicit false

theorem after_request_effect (close connect : Bool) (r : Read)
    (h : rules.after_request close connect = ok r) :
    Http1EngineRules.AfterRequestOutcome close connect r :=
  Http1EngineRules.after_request_effect close connect r h

end Http1EngineRuns
