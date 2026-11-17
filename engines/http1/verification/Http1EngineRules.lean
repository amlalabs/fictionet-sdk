import Http1EngineMeaning
import FictionetEngineHttp1.Groups.rules_error_for
import FictionetEngineHttp1.Groups.rules_error_status
import FictionetEngineHttp1.Groups.rules_response_error

open Aeneas Aeneas.Std Result
open fictionet_engine_http1

namespace Http1EngineProofs

/-- Every request diagnosis returned by the translated engine is a case of
the spec's codec-to-engine seam. -/
theorem error_for_spec (e : fictionet_proto_http1.http1.head.RequestError) :
    ∃ x, rules.error_for e = ok x ∧ HttpSpec.Interface.ErrorFor (requestError e) (error x) := by
  cases e with
  | Framing f => cases f <;> exact ⟨_, rfl, by constructor⟩
  | _ => exact ⟨_, rfl, by constructor⟩

/-- The translated client's framing-error mapping is the protocol seam's
response diagnosis, including an undiagnosed rejected response. -/
theorem response_error_spec (e : Option fictionet_proto_http1.http1.head.FramingError) :
    ∃ x, rules.response_error e = ok x ∧
      error x = HttpSpec.Interface.responseError (e.map framingError) := by
  cases e with
  | none => exact ⟨_, rfl, rfl⟩
  | some f => cases f <;> exact ⟨_, rfl, rfl⟩

/-- Every status the translated engine selects is permitted for its
diagnosis; no application-supplied status premise is needed. -/
theorem error_status_spec (e : fictionet_engine_http1.Error) :
    ∃ status, rules.error_status e = ok status ∧ HttpSpec.ErrorStatus (error e) status.val := by
  cases e <;> refine ⟨_, rfl, ?_⟩ <;> norm_num [error, HttpSpec.ErrorStatus]

#print axioms error_for_spec
#print axioms response_error_spec
#print axioms error_status_spec

end Http1EngineProofs
