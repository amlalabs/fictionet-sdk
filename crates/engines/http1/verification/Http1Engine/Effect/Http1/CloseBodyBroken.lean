module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_close_body_broken
@[expose] public section

/-! # Effect lemma for `rules.Http1.close_body_broken` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

section CloseBodyBrokenEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.close_body_broken`. -/
theorem close_body_broken_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    rules.Http1.close_body_broken aR aM cB hH kK cC s rd =
    rules.Http1.fail_body aR aM cB hH kK cC
      { s with connection := { s.connection with peer_ended := true } }
      rd Error.Incomplete 400#u16 := by rfl

/-- Pure operational effect of `rules.Http1.close_body_broken`. -/
theorem close_body_broken_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (h : rules.Http1.close_body_broken aR aM cB hH kK cC s rd = ok s') :
    rules.Http1.fail_body aR aM cB hH kK cC
      { s with connection := { s.connection with peer_ended := true } }
      rd Error.Incomplete 400#u16 = ok s' := by
  rw [close_body_broken_eq] at h; exact h

end CloseBodyBrokenEffect

end Http1EngineRuns
