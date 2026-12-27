module
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_client_invalid_upgrade
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_invalid_upgrade` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientInvalidUpgradeEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact witness structure for `rules.Http1.client_invalid_upgrade`. -/
structure ClientInvalidUpgradeRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  num : U64
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hnum : connection.Rules.impl.first s.rules = ok num
  he1 : rules.Http1.emit aR aM cB hH kK cC s (Event.Error num Error.InvalidSwitch) = ok s1
  hcl : rules.Http1.close aR aM cB hH kK cC s1 = ok s'

/-- Exact two-way effect lemma for `rules.Http1.client_invalid_upgrade`. -/
theorem client_invalid_upgrade_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s = ok s' ↔
    Nonempty (ClientInvalidUpgradeRun aR aM cB hH kK cC s s') := by
  constructor
  · intro h
    unfold rules.Http1.client_invalid_upgrade at h
    ok_simp h
    obtain ⟨num, hnum, h⟩ := h
    obtain ⟨s1, he1, hcl⟩ := h
    exact ⟨{ num := num, s1 := s1, hnum := hnum, he1 := he1, hcl := hcl }⟩
  · intro ⟨r⟩
    unfold rules.Http1.client_invalid_upgrade
    rw [r.hnum]; simp only [bind_ok]; rw [r.he1]; simp only [bind_ok]; exact r.hcl

theorem client_invalid_upgrade_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s = ok s') :
    ∃ s1, SameCore s s1 ∧ rules.Http1.close aR aM cB hH kK cC s1 = ok s' ∧
      ∃ es, Pushed s.user s1.user es ∧ ∀ e ∈ es, NoRespEvt e ∧ Benign e := by
  obtain ⟨r⟩ := (client_invalid_upgrade_iff aR aM cB hH kK cC s s').mp h
  obtain ⟨sc1, hp1⟩ := emit_core aR aM cB hH kK cC s _ r.s1 r.he1
  refine ⟨r.s1, sc1, r.hcl, ?_⟩
  rcases hp1 with ⟨-, hp1⟩ | ⟨-, hp1⟩
  · exact ⟨_, hp1, by simp [NoRespEvt, Benign]⟩
  · exact ⟨[], hp1, by simp⟩

end ClientInvalidUpgradeEffect

end Http1EngineRuns
