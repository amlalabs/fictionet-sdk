module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_close_body_eof
@[expose] public section

/-! # Effect lemma for `rules.Http1.close_body_eof` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section CloseBodyEofEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact two-way effect lemma for `rules.Http1.close_body_eof`. -/
theorem close_body_eof_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    rules.Http1.close_body_eof aR aM cB hH kK cC s rd = ok s' ↔
    ∃ s_e,
      rules.Http1.emit aR aM cB hH kK cC
        { s with read := .Ended, connection := { s.connection with peer_ended := true } }
        (Event.EndMessage rd.number 0#usize) = ok s_e ∧
      rules.Http1.close aR aM cB hH kK cC s_e = ok s' := by
  constructor
  · intro h
    unfold rules.Http1.close_body_eof at h
    ok_simp h; exact h
  · intro ⟨s_e, hem, hcl⟩
    unfold rules.Http1.close_body_eof
    rw [hem]; simp only [bind_ok]; exact hcl

/-- Pure operational effect of `rules.Http1.close_body_eof`. -/
theorem close_body_eof_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (h : rules.Http1.close_body_eof aR aM cB hH kK cC s rd = ok s') :
    ∃ s_e,
      rules.Http1.emit aR aM cB hH kK cC
        { s with read := .Ended, connection := { s.connection with peer_ended := true } }
        (Event.EndMessage rd.number 0#usize) = ok s_e ∧
      rules.Http1.close aR aM cB hH kK cC s_e = ok s' :=
  (close_body_eof_iff aR aM cB hH kK cC s s' rd).mp h

end CloseBodyEofEffect

end Http1EngineRuns
