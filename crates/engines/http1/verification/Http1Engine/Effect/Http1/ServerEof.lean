module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_server_eof
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_eof` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerEofEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact two-way effect lemma for `rules.Http1.server_eof`. -/
theorem server_eof_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.server_eof aR aM cB hH kK cC s = ok s' ↔
    ∃ r2, connection.Rules.end_requests s.rules = ok r2 ∧
      s' = { s with read := .Ended, rules := r2,
                    connection := { s.connection with peer_ended := true } } := by
  constructor
  · intro h
    unfold rules.Http1.server_eof at h
    ok_simp h
    obtain ⟨r2, her, hs'⟩ := h
    exact ⟨r2, her, hs'.symm⟩
  · intro ⟨r2, her, hs'⟩
    unfold rules.Http1.server_eof
    rw [her]; simp [hs']

/-- Pure operational effect of `rules.Http1.server_eof`. -/
theorem server_eof_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.server_eof aR aM cB hH kK cC s = ok s') :
    ∃ r2, connection.Rules.end_requests s.rules = ok r2 ∧
      s' = { s with read := .Ended, rules := r2,
                    connection := { s.connection with peer_ended := true } } :=
  (server_eof_iff aR aM cB hH kK cC s s').mp h

end ServerEofEffect

end Http1EngineRuns
