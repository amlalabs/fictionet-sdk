module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_body_eof
@[expose] public section

/-! # Effect lemma for `rules.Http1.body_eof` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section BodyEofEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact two-way effect lemma for `rules.Http1.body_eof`. -/
theorem body_eof_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    rules.Http1.body_eof aR aM cB hH kK cC s rd = ok s' ↔
    ∃ s_f, rules.Http1.fail_body aR aM cB hH kK cC s rd Error.Incomplete 400#u16 = ok s_f ∧
      s' = { s_f with read := .Ended, connection := { s_f.connection with peer_ended := true } } := by
  constructor
  · intro h
    unfold rules.Http1.body_eof at h
    ok_simp h; obtain ⟨s_f, hfb, hs'⟩ := h
    exact ⟨s_f, hfb, hs'.symm⟩
  · intro ⟨s_f, hfb, hs'⟩
    unfold rules.Http1.body_eof
    rw [hfb]; simp [hs']

/-- Pure operational effect of `rules.Http1.body_eof`. -/
theorem body_eof_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (h : rules.Http1.body_eof aR aM cB hH kK cC s rd = ok s') :
    ∃ s_f, rules.Http1.fail_body aR aM cB hH kK cC s rd Error.Incomplete 400#u16 = ok s_f ∧
      s' = { s_f with read := .Ended, connection := { s_f.connection with peer_ended := true } } :=
  (body_eof_iff aR aM cB hH kK cC s s' rd).mp h

end BodyEofEffect

end Http1EngineRuns
