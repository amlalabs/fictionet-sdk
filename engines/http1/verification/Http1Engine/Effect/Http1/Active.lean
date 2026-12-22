module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_active
@[expose] public section

/-! # Effect lemma for `rules.Http1.active` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.active`. -/
theorem active_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.active aR aM cB hH kK cC s = ok { s with last_activity := s.now } := by rfl

theorem active_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.active aR aM cB hH kK cC s) fun s' => SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  rw [active_eq, ok_eq_ok] at h; subst h
  exact ⟨SameCore.of_rfl, rfl⟩

end Http1EngineRuns
