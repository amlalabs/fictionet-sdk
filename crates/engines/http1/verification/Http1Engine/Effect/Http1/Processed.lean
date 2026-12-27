module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_processed
@[expose] public section

/-! # Effect lemma for `rules.Http1.processed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ProcessedEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.processed`. -/
inductive ProcessedRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | client
      (hcl : s.server = false)
      (hres : res = (false, s))
  | server
      (hsrv : s.server = true) (b : Bool) (r : connection.Rules PENDING)
      (hpr : connection.Rules.processed s.rules number = ok (b, r))
      (hres : res = (b, { s with rules := r }))

/-- Exact two-way effect lemma for `rules.Http1.processed`. -/
theorem processed_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.processed aR aM cB hH kK cC s number = ok res ↔
    ProcessedRun s number res := by
  constructor
  · intro h
    unfold rules.Http1.processed at h
    cases hsrv : s.server with
    | false =>
      rw [hsrv] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .client hsrv h.symm
    | true =>
      rw [hsrv] at h; simp only [↓reduceIte] at h; ok_simp h
      obtain ⟨b, h⟩ := h
      obtain ⟨r, hpr, h⟩ := h
      have hsr : ({ s with server := true, rules := r } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s with rules := r } := by rw [← hsrv]
      rw [hsr] at h
      exact .server hsrv b r hpr h.symm
  · intro h
    unfold rules.Http1.processed
    cases h with
    | client hcl hres => simp [hcl, hres]
    | server hsrv b r hpr hres =>
      have hsr : ({ s with server := true, rules := r } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s with rules := r } := by rw [← hsrv]
      rw [hsrv]; simp only [↓reduceIte]; rw [hpr]; simp [hsr, hres]

/-- Effect lemma for `rules.Http1.processed` on a server. -/
theorem processed_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (number : U64) (d : Bool)
    (h : rules.Http1.processed aR aM cB hH kK cC s number = ok (d, s')) :
    ∃ r', connection.Rules.processed s.rules number = ok (d, r') ∧
      s' = { s with server := true, rules := r' } := by
  cases (processed_iff aR aM cB hH kK cC s number (d, s')).mp h with
  | client hcl _ => rw [hsrv] at hcl; cases hcl
  | server _ b r hpr hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact ⟨r, hpr, by cases s; simp_all⟩

/-- Client `processed` is a no-op returning `false`. -/
theorem processed_client_noop (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (number : U64) (d : Bool)
    (h : rules.Http1.processed aR aM cB hH kK cC s number = ok (d, s')) :
    d = false ∧ s' = s := by
  cases (processed_iff aR aM cB hH kK cC s number (d, s')).mp h with
  | client _ hres => simp only [Prod.mk.injEq] at hres; exact hres
  | server hsrv _ _ _ _ => rw [hcl] at hsrv; cases hsrv

end ProcessedEffect

end Http1EngineRuns
