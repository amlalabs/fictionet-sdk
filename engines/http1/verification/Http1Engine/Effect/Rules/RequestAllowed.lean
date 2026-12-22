module
public import FictionetEngineHttp1
import all FictionetEngineHttp1.Groups.connection_Rules_request_allowed
@[expose] public section

/-! # Effect lemma for `connection.Rules.request_allowed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

/-- Pure boolean result of `connection.Rules.request_allowed`. -/
def requestAllowedVal {P : Usize} (r : connection.Rules P) : Bool :=
  !r.stop_requests && !(r.recovery_gate && (r.pending != 0#usize)) &&
    !(r.unrepeatable != 0#usize) && decide (r.pending < P)

/-- Exact equation for `connection.Rules.request_allowed`. -/
theorem request_allowed_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.request_allowed r = ok (requestAllowedVal r) := by
  unfold connection.Rules.request_allowed requestAllowedVal
  cases hsr : r.stop_requests <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    Bool.not_false, Bool.false_and, Bool.true_and]
  cases hg : (r.recovery_gate && (r.pending != 0#usize)) <;> simp only [Bool.false_eq_true,
    ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and]
  cases hu : (r.unrepeatable != 0#usize) <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and]

/-- `request_allowed` said yes. -/
theorem request_allowed_true {P : Usize} {r : connection.Rules P}
    (h : connection.Rules.request_allowed r = ok true) :
    r.stop_requests = false ∧ (r.recovery_gate = false ∨ r.pending.val = 0) ∧
      r.unrepeatable.val = 0 ∧ r.pending.val < P.val := by
  rw [request_allowed_eq, Result.ok.injEq] at h
  unfold requestAllowedVal at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_true_eq] at h
  refine ⟨h.1.1.1, ?_, by simp [h.1.2], (UScalar.lt_equiv _ _).mp h.2⟩
  rcases h.1.1.2 with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (by simp [h2])

end Http1EngineRules
