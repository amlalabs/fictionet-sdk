module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_extra
@[expose] public section

/-! # Effect lemma for `rules.Http1.extra` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

section ExtraEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.extra`. -/
theorem extra_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.extra aR aM cB hH kK cC s =
    rules.Http1.close aR aM cB hH kK cC s := by rfl

/-- Effect lemma for `rules.Http1.extra`. -/
theorem extra_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.extra aR aM cB hH kK cC s = ok s') :
    rules.Http1.close aR aM cB hH kK cC s = ok s' := by
  rw [extra_eq] at h; exact h

end ExtraEffect

end Http1EngineRuns
