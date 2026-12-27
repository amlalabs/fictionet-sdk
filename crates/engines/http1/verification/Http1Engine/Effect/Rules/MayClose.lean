module
public import FictionetEngineHttp1
public import Http1Engine.Effect.Core.Result
import all FictionetEngineHttp1.Groups.connection_Rules_may_close
@[expose] public section

/-! # Effect lemma for `connection.Rules.may_close` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_may_close_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.may_close r = ok (decide (r.errors = 0#usize)) := by rfl

theorem may_close_ok {P : Usize} (r : connection.Rules P) (b : Bool)
    (h : connection.Rules.may_close r = ok b) :
    b = true ↔ r.errors.val = 0 := by
  rw [rules_may_close_eq] at h
  rw [← ok_eq_ok.mp h]
  constructor
  · intro e; have := of_decide_eq_true e; simp [this]
  · intro e; exact decide_eq_true (UScalar.eq_of_val_eq (by simpa using e))

end Http1EngineRules
