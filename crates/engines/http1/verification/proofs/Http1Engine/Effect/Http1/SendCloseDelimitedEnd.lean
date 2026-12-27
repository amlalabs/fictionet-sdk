module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_send_close_delimited_end
@[expose] public section

/-! # Effect lemma for `rules.Http1.send_close_delimited_end` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section SendCloseDelimitedEndEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.send_close_delimited_end`. -/
inductive SendCloseDelimitedEndRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | client
      (hcl : s.server = false)
      (hres : res = (false, s))
  | server
      (hsrv : s.server = true)
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s = ok s1)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s1 false = ok s2)
      (hres : res = (true, s2))

/-- Exact two-way effect lemma for `rules.Http1.send_close_delimited_end`. -/
theorem send_close_delimited_end_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok res ↔
    SendCloseDelimitedEndRun aR aM cB hH kK cC s res := by
  constructor
  · intro h
    unfold rules.Http1.send_close_delimited_end at h
    cases hsrv : s.server with
    | false =>
      rw [hsrv] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .client hsrv h.symm
    | true =>
      rw [hsrv] at h; simp only [↓reduceIte] at h; ok_simp h
      obtain ⟨s1, hhc, h⟩ := h
      obtain ⟨s2, hfc, h⟩ := h
      exact .server hsrv s1 s2 hhc hfc h.symm
  · intro h
    unfold rules.Http1.send_close_delimited_end
    cases h with
    | client hcl hres => simp [hcl, hres]
    | server hsrv s1 s2 hhc hfc hres =>
      simp only [hsrv, ↓reduceIte]; rw [hhc]; simp only [bind_ok]; rw [hfc]; simp [hres]

/-- `rules.Http1.send_close_delimited_end` on a server runs `half_close` then `finish_closure`. -/
theorem send_close_delimited_end_server (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (d : Bool)
    (h : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (d, s')) :
    d = true ∧ ∃ s_hc, rules.Http1.half_close aR aM cB hH kK cC s = ok s_hc ∧
      rules.Http1.finish_closure aR aM cB hH kK cC s_hc false = ok s' := by
  cases (send_close_delimited_end_iff aR aM cB hH kK cC s (d, s')).mp h with
  | client hcl _ => rw [hsrv] at hcl; cases hcl
  | server _ s1 s2 hhc hfc hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact ⟨rfl, s1, hhc, hfc⟩

/-- Client `send_close_delimited_end` is a no-op returning `false`. -/
theorem send_close_delimited_end_client_noop (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (d : Bool)
    (h : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (d, s')) :
    d = false ∧ s' = s := by
  cases (send_close_delimited_end_iff aR aM cB hH kK cC s (d, s')).mp h with
  | client _ hres => simp only [Prod.mk.injEq] at hres; exact hres
  | server hsrv _ _ _ _ _ => rw [hcl] at hsrv; cases hsrv

end SendCloseDelimitedEndEffect

end Http1EngineRuns
