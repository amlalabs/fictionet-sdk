module
public import FictionetEngineHttp1
public import Http1Engine.Effect.Core.Result
import all FictionetEngineHttp1.Groups.rules_empty_body
@[expose] public section

/-! # Effect lemma for `rules.empty_body` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

/-- Pure boolean result of `rules.empty_body`. -/
def emptyBodyVal : fictionet_proto_http1.http1.head.BodyKind → Bool
  | .None => true
  | .Length n => decide (n = 0#u64)
  | _ => false

/-- Exact equation for `rules.empty_body`. -/
theorem empty_body_eq (k : fictionet_proto_http1.http1.head.BodyKind) :
    rules.empty_body k = ok (emptyBodyVal k) := by
  cases k <;> rfl

theorem empty_body_exists (k : fictionet_proto_http1.http1.head.BodyKind) :
    ∃ e, rules.empty_body k = ok e :=
  ⟨emptyBodyVal k, empty_body_eq k⟩

theorem empty_body_iff (k : fictionet_proto_http1.http1.head.BodyKind) (e : Bool)
    (h : rules.empty_body k = ok e) : e = true ↔ (k = .None ∨ k = .Length 0#u64) := by
  rw [empty_body_eq, ok_eq_ok] at h
  subst h
  cases k <;> simp [emptyBodyVal]

end Http1EngineRules
