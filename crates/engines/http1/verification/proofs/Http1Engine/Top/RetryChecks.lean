import Http1Engine.Top.RetryCallbacks
import Http1Engine.Effect.Http1.RetryRequestReturns
import Http1Engine.Effect.Http1.RetryResponseReturns
import Http1Engine.Effect.Http1.RetryResponseCases

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {room : B} (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
  (writable : ∃ view, aM.as_mut room = ok view) (calls : RetryCalls hH kK)

include cB cC refs writable calls in
theorem request_validation {h line kind wait ctx} :
    RequestValidation aM hH kK s h line room kind wait ctx :=
  (encode_request_iff_validation aR aM cB hH kK cC refs writable calls.heads).mp
    (encode_request_returns aR aM cB hH kK cC refs writable calls.heads calls.fields calls.options)

variable (clock : ∀ c t, ∃ date, cC.date c t = ok date)
  {h : H} {info : connection.Info} {facts : fields.Facts}
  (oldest : connection.Rules.oldest s.rules = ok (some info))
  (found : fields.facts_of hH h = ok facts)

include refs writable calls clock oldest found

theorem response_validation (msg : rules.ResponseMessage) (closes : Bool) :
    ResponseValidation aR aM cB hH kK cC s h msg room closes :=
  (encode_response_iff_validation aR aM cB hH kK cC refs writable calls.heads clock oldest found).mp
    (encode_response_returns aR aM cB hH kK cC refs writable calls.heads calls.fields
      calls.options calls.upgrade clock oldest found)

/-- All four branches use the response encoder. Only a switch also
reads the protocols offered in the saved request. -/
theorem Response.checks {msg : rules.ResponseMessage} {drain : Bool}
    (selection : ∃ b, rules.Http1.response_selects_offered aR aM cB hH kK cC s h = ok b) :
    Response.Checks aR aM cB hH kK cC s info facts h msg room drain := by
  have valid := response_validation aR aM cB hH kK cC refs writable calls clock oldest found
  unfold Response.Checks
  split
  · exact fun _ _ _ => ⟨fun _ => selection, fun _ _ => valid _ _⟩
  split
  · exact fun _ _ => valid _ _
  split
  · exact fun _ _ => valid _ _
  · exact fun _ _ _ => valid _ _

end Http1EnginePorts
