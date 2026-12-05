import Http1Properties.ServerStep
import Http1Engine.Effect.Core.Result

/-! # Effect lemma for `rules.error_status` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

/-- Pure status code result of `rules.error_status`. -/
def errorStatusVal : fictionet_engine_http1.Error → U16
  | .Malformed => 400#u16
  | .BadHost => 400#u16
  | .BadTargetPort => 400#u16
  | .InvalidLength => 400#u16
  | .NonfinalChunked => 400#u16
  | .BothFraming => 400#u16
  | .RepeatedLength => 400#u16
  | .CodingParameters => 400#u16
  | .UnknownCoding => 501#u16
  | .MethodTooLong => 501#u16
  | .TargetTooLong => 414#u16
  | .FieldsTooLarge => 431#u16
  | .ContentTooLarge => 413#u16
  | .BrokenChunked => 400#u16
  | .UnsupportedVersion => 505#u16
  | .Incomplete => 400#u16
  | .InvalidSwitch => 400#u16

/-- Exact equation for `rules.error_status`. -/
theorem error_status_eq (r : fictionet_engine_http1.Error) :
    rules.error_status r = ok (errorStatusVal r) := by
  cases r <;> rfl

theorem error_status_not_info (r : fictionet_engine_http1.Error) (st : U16)
    (h : rules.error_status r = ok st) : isInformational st.val = false := by
  rw [error_status_eq, ok_eq_ok] at h
  subst h
  cases r <;> decide

end Http1EngineRuns
