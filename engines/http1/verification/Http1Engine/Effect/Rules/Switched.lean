module
public import Http1Engine.Effect.Rules.RemoveOldest
import all FictionetEngineHttp1.Groups.connection_Rules_switched
@[expose] public section

/-! # Effect lemma for `connection.Rules.switched` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Two-way effect lemma for `connection.Rules.switched`. -/
theorem rules_switched_iff {r r' : connection.Rules P} :
    connection.Rules.switched r = ok r' ↔
      ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
        r' = { r1 with stop_requests := true, stop_processing := true } := by
  unfold connection.Rules.switched
  constructor
  · intro h
    ok_simp h
    obtain ⟨r1, hr1, h⟩ := h
    exact ⟨r1, hr1, h.symm⟩
  · rintro ⟨r1, hr1, rfl⟩
    rw [hr1, Std.bind_ok]

theorem rules_switched_ok {r r' : connection.Rules P}
    (h : connection.Rules.switched r = ok r') :
    ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
      r' = { r1 with stop_requests := true, stop_processing := true } :=
  rules_switched_iff.mp h

theorem switched_ok (r : connection.Rules P) (r' : connection.Rules P)
    (h : connection.Rules.switched r = ok r') :
    ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
      r' = { r1 with stop_requests := true, stop_processing := true } :=
  rules_switched_iff.mp h

end Http1EngineRules
