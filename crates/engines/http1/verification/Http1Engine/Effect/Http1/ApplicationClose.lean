module
public import Http1Engine.Effect.Http1.MayCloseLocally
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
      (s_ab s_hc s_fc : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hmay : rules.Http1.may_close_locally aR aM cB hH kK cC s = ok true)
      (hab : rules.Http1.abandon_response aR aM cB hH kK cC s = ok s_ab)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s_ab = ok s_hc)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s_hc = ok s_fc)
      (hres : res = (true, s_fc))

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
      obtain ⟨s_ab, hab, h⟩ := h
      obtain ⟨s_hc, hhc, h⟩ := h
      obtain ⟨s_fc, hfc, h⟩ := h
      exact .closed s_ab s_hc s_fc hmay hab hhc hfc h.symm
  · intro h
    unfold rules.Http1.application_close
    cases h with
    | refused hmay hres => rw [hmay]; simp [hres]
    | closed s_ab s_hc s_fc hmay hab hhc hfc hres =>
      rw [hmay]; simp only [bind_ok, ↓reduceIte]; rw [hab]; simp only [bind_ok]
      rw [hhc]; simp only [bind_ok]; rw [hfc]; simp [hres]

/-- Postcondition of `rules.Http1.application_close` when closing is permitted. -/
structure AppClosePost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  s_ab : Http1 B H K C HEAD LINES PENDING USER WIRE
  s_hc : Http1 B H K C HEAD LINES PENDING USER WIRE
  abandon : rules.Http1.abandon_response aR aM cB hH kK cC s = ok s_ab
  half_close : rules.Http1.half_close aR aM cB hH kK cC s_ab = ok s_hc
  finish_closure : rules.Http1.finish_closure aR aM cB hH kK cC s_hc = ok s'

/-- Effect lemma for `rules.Http1.application_close`. -/
theorem application_close_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (d : Bool)
    (h : rules.Http1.application_close aR aM cB hH kK cC s = ok (d, s')) :
    (d = false ∧ s' = s) ∨
    (d = true ∧ Nonempty (AppClosePost aR aM cB hH kK cC s s')) := by
  cases (application_close_iff aR aM cB hH kK cC s (d, s')).mp h with
  | refused _ hres =>
    simp only [Prod.mk.injEq] at hres; exact Or.inl hres
  | closed s_ab s_hc s_fc _ hab hhc hfc hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact Or.inr ⟨rfl, ⟨{ s_ab := s_ab, s_hc := s_hc, abandon := hab, half_close := hhc, finish_closure := hfc }⟩⟩

/-- Client `application_close` always closes locally (`done = true`). -/
theorem application_close_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (d : Bool)
    (h : rules.Http1.application_close aR aM cB hH kK cC s = ok (d, s')) :
    d = true ∧ Nonempty (AppClosePost aR aM cB hH kK cC s s') := by
  cases (application_close_iff aR aM cB hH kK cC s (d, s')).mp h with
  | refused hmay _ =>
    rw [may_close_locally_eq, hcl] at hmay; simp at hmay
  | closed s_ab s_hc s_fc _ hab hhc hfc hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact ⟨rfl, ⟨{ s_ab := s_ab, s_hc := s_hc, abandon := hab, half_close := hhc, finish_closure := hfc }⟩⟩

end ApplicationCloseEffect

end Http1EngineRuns
