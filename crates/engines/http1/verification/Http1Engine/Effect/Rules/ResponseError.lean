module
public import FictionetEngineHttp1
public import Http1Engine.Effect.Core.Result
import all FictionetEngineHttp1.Groups.rules_response_error
@[expose] public section

/-! # Effect lemma for `rules.response_error` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

/-- Pure error result of `rules.response_error`. -/
def responseErrorVal :
    Option fictionet_proto_http1.http1.head.FramingError → fictionet_engine_http1.Error
  | none => .Malformed
  | some .TeNotChunkedFinal => .NonfinalChunked
  | some .InvalidContentLength => .InvalidLength
  | some .BothClTe => .BothFraming
  | some .RepeatedCl => .RepeatedLength
  | some .InvalidTransferEncoding => .Malformed

/-- Exact equation for `rules.response_error`. -/
theorem response_error_eq (framing : Option fictionet_proto_http1.http1.head.FramingError) :
    rules.response_error framing = ok (responseErrorVal framing) := by
  cases framing with
  | none => rfl
  | some fe => cases fe <;> rfl

/-- Effect lemma for `rules.response_error`: never returns `Error.Incomplete`. -/
theorem response_error_ne_incomplete
    (framing : Option fictionet_proto_http1.http1.head.FramingError)
    (e : fictionet_engine_http1.Error) (h : rules.response_error framing = ok e) :
    e ≠ fictionet_engine_http1.Error.Incomplete := by
  rw [response_error_eq, ok_eq_ok] at h
  subst h
  cases framing with
  | none => intro hc; cases hc
  | some fe => cases fe <;> (intro hc; cases hc)

end Http1EngineRules
