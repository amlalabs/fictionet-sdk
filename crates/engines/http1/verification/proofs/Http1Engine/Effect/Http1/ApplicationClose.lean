module
public import Http1Engine.Effect.Http1.MayCloseLocally
public import Http1Engine.Effect.Http1.Stop
import all FictionetEngineHttp1.Groups.rules_Http1_application_close
@[expose] public section

/-! # Effect lemma for `rules.Http1.application_close` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ApplicationCloseEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.application_close`. -/
inductive ApplicationCloseRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | refused
      (hmay : rules.Http1.may_close_locally aR aM cB hH kK cC s = ok false)
      (hres : res = (false, s))
  | closed
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hmay : rules.Http1.may_close_locally aR aM cB hH kK cC s = ok true)
      (hstop : rules.Http1.stop aR aM cB hH kK cC s = ok s1)
      (hres : res = (true, s1))

/-- Exact two-way effect lemma for `rules.Http1.application_close`. -/
theorem application_close_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.application_close aR aM cB hH kK cC s = ok res ↔
    ApplicationCloseRun aR aM cB hH kK cC s res := by
  constructor
  · intro h
    unfold rules.Http1.application_close at h
    ok_simp h
    obtain ⟨b, hmay, h⟩ := h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .refused hmay h.symm
    | true =>
      simp only [↓reduceIte] at h; ok_simp h
      obtain ⟨s1, hstop, h⟩ := h
      exact .closed s1 hmay hstop h.symm
  · intro h
    unfold rules.Http1.application_close
    cases h with
    | refused hmay hres => rw [hmay]; simp [hres]
    | closed s1 hmay hstop hres =>
      rw [hmay]; simp only [bind_ok, ↓reduceIte]; rw [hstop]; simp [hres]

/-- Effect lemma for `rules.Http1.application_close`. -/
theorem application_close_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (d : Bool)
    (h : rules.Http1.application_close aR aM cB hH kK cC s = ok (d, s')) :
    (d = false ∧ s' = s) ∨
    (d = true ∧ rules.Http1.stop aR aM cB hH kK cC s = ok s') := by
  cases (application_close_iff aR aM cB hH kK cC s (d, s')).mp h with
  | refused _ hres =>
    simp only [Prod.mk.injEq] at hres; exact Or.inl hres
  | closed s1 _ hstop hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact Or.inr ⟨rfl, hstop⟩

/-- Client `application_close` always closes locally (`done = true`). -/
theorem application_close_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (d : Bool)
    (h : rules.Http1.application_close aR aM cB hH kK cC s = ok (d, s')) :
    d = true ∧ rules.Http1.stop aR aM cB hH kK cC s = ok s' := by
  cases (application_close_iff aR aM cB hH kK cC s (d, s')).mp h with
  | refused hmay _ =>
    rw [may_close_locally_eq, hcl] at hmay; simp at hmay
  | closed s1 _ hstop hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact ⟨rfl, hstop⟩

end ApplicationCloseEffect

end Http1EngineRuns
