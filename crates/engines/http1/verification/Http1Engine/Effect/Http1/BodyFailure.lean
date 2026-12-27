module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_body_failure
@[expose] public section

/-! # Effect lemma for `rules.Http1.body_failure` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section BodyFailureEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure operational postcondition of `rules.Http1.body_failure`. -/
structure BodyFailurePost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (err : fictionet_proto_http1.http1.head.RequestError) where
  reason : fictionet_engine_http1.Error
  status : U16
  reason_eq : (if s.server then rules.error_for err else ok Error.BrokenChunked) = ok reason
  status_eq : rules.error_status reason = ok status
  fail_body : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s'

/-- Exact two-way effect lemma for `rules.Http1.body_failure`. -/
theorem body_failure_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (err : fictionet_proto_http1.http1.head.RequestError) :
    rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok s' ↔
    Nonempty (BodyFailurePost aR aM cB hH kK cC s s' rd err) := by
  constructor
  · intro h
    unfold rules.Http1.body_failure at h
    ok_simp h
    obtain ⟨reason, hreason, h⟩ := h
    obtain ⟨status, hst, hfb⟩ := h
    exact ⟨{ reason := reason, status := status, reason_eq := hreason, status_eq := hst, fail_body := hfb }⟩
  · intro ⟨p⟩
    unfold rules.Http1.body_failure
    rw [p.reason_eq]; simp only [bind_ok]; rw [p.status_eq]; simp only [bind_ok]; exact p.fail_body

/-- Pure effect of `rules.Http1.body_failure`. -/
theorem body_failure_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (err : fictionet_proto_http1.http1.head.RequestError)
    (h : rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok s') :
    Nonempty (BodyFailurePost aR aM cB hH kK cC s s' rd err) :=
  (body_failure_iff aR aM cB hH kK cC s s' rd err).mp h

end BodyFailureEffect

end Http1EngineRuns
