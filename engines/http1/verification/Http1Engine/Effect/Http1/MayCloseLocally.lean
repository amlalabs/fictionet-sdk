module
public import Http1Engine.Effect.Http1.Shared
public import Http1Engine.Effect.Rules.MayClose
import all FictionetEngineHttp1.Groups.rules_Http1_may_close_locally
@[expose] public section

/-! # Effect lemma for `rules.Http1.may_close_locally` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.may_close_locally`. -/
theorem may_close_locally_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.may_close_locally aR aM cB hH kK cC s =
      if s.server then connection.Rules.may_close s.rules else ok true := by rfl

end Http1EngineRuns
