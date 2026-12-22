module
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Rules.ResponseError
import all FictionetEngineHttp1.Groups.rules_Http1_client_rejected
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_rejected` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientRejectedEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.client_rejected`. -/
inductive ClientRejectedRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (framing : Option fictionet_proto_http1.http1.head.FramingError) : Prop where
  | pendingEmpty
      (hpend : connection.Rules.impl.pending s.rules = ok 0#usize)
      (hcl : rules.Http1.close aR aM cB hH kK cC s = ok s')
  | pendingSome
      (pend : Usize) (num : U64) (err : fictionet_engine_http1.Error)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hpend : connection.Rules.impl.pending s.rules = ok pend)
      (hne : pend ≠ 0#usize)
      (hfirst : connection.Rules.impl.first s.rules = ok num)
      (herr : rules.response_error framing = ok err)
      (hemit : rules.Http1.emit aR aM cB hH kK cC s (Event.Error num err) = ok s1)
      (hcl : rules.Http1.close aR aM cB hH kK cC s1 = ok s')

/-- Exact two-way effect lemma for `rules.Http1.client_rejected`. -/
theorem client_rejected_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (framing : Option fictionet_proto_http1.http1.head.FramingError) :
    rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok s' ↔
    ClientRejectedRun aR aM cB hH kK cC s s' framing := by
  constructor
  · intro h
    unfold rules.Http1.client_rejected at h
    ok_simp h
    obtain ⟨pend, hpend, h⟩ := h
    obtain ⟨s1, hs1, hcl⟩ := h
    by_cases h0 : pend = 0#usize
    · subst h0; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hs1
      subst hs1; exact .pendingEmpty hpend hcl
    · have hbne : (pend != 0#usize) = true := bne_iff_ne.mpr h0
      simp only [hbne, ↓reduceIte] at hs1; ok_simp hs1
      obtain ⟨num, hfirst, hs1⟩ := hs1
      obtain ⟨err, herr, hemit⟩ := hs1
      exact .pendingSome pend num err s1 hpend h0 hfirst herr hemit hcl
  · intro h
    unfold rules.Http1.client_rejected
    cases h with
    | pendingEmpty hpend hcl => rw [hpend]; simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact hcl
    | pendingSome pend num err s1 hpend hne hfirst herr hemit hcl =>
      have hbne : (pend != 0#usize) = true := bne_iff_ne.mpr hne
      rw [hpend]; simp only [bind_ok, hbne, ↓reduceIte]; rw [hfirst]; simp only [bind_ok]
      rw [herr]; simp only [bind_ok]; rw [hemit]; simp only [bind_ok]; exact hcl

/-- Postcondition for `rules.Http1.client_rejected` (emits at most a benign error, then closes). -/
structure ClientRejectedPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  pre : ClientPreClosePost aR aM cB hH kK cC s s'
  user_benign : ∃ es, Pushed s.user pre.mid.user es ∧ ∀ e ∈ es, Benign e

/-- Effect lemma for `rules.Http1.client_rejected`. -/
theorem client_rejected_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (framing : Option fictionet_proto_http1.http1.head.FramingError)
    (h : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok s') :
    Nonempty (ClientRejectedPost aR aM cB hH kK cC s s') := by
  cases (client_rejected_iff aR aM cB hH kK cC s s' framing).mp h with
  | pendingEmpty _ hcl =>
    exact ⟨{
      pre := { mid := s, core := SameCore.refl _, close := hcl,
               user_push := ⟨[], Pushed.refl _, by simp⟩,
               user_non_head := ⟨[], Pushed.refl _, by simp⟩ }
      user_benign := ⟨[], Pushed.refl _, by simp⟩
    }⟩
  | pendingSome _ _ e s1 _ _ _ he_err he hcl =>
    have hne := Http1EngineRules.response_error_ne_incomplete _ e he_err
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s _ s1 he
    have hs1 : ∃ es1, Pushed s.user s1.user es1 ∧ ∀ ev ∈ es1, NoRespEvt ev ∧ Benign ev := by
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · refine ⟨_, hp, fun ev hev => ?_⟩
        simp at hev; subst hev; refine ⟨trivial, ?_⟩
        cases e <;> first | exact trivial | exact absurd rfl hne
      · exact ⟨[], hp, by simp⟩
    obtain ⟨es1, hp1, hnb1⟩ := hs1
    exact ⟨{
      pre := { mid := s1, core := sc, close := hcl,
               user_push := ⟨es1, hp1, fun ev hev => (hnb1 ev hev).1⟩,
               user_non_head := ⟨es1, hp1, fun ev hev => Or.inl (hnb1 ev hev).2⟩ }
      user_benign := ⟨es1, hp1, fun ev hev => (hnb1 ev hev).2⟩
    }⟩

end ClientRejectedEffect

end Http1EngineRuns
