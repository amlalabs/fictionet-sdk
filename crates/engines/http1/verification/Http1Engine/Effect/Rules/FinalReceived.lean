module
public import Http1Engine.Effect.Rules.RemoveOldest
import all FictionetEngineHttp1.Groups.connection_Rules_final_received
@[expose] public section

/-! # Effect lemma for `connection.Rules.final_received` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Two-way effect lemma for `connection.Rules.final_received`. -/
theorem rules_final_received_iff {r r' : connection.Rules P} {closes : Bool} :
    connection.Rules.final_received r closes = ok r' ↔
      ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
        r' = { r1 with stop_requests := (r1.stop_requests || closes), recovery_gate := false } := by
  unfold connection.Rules.final_received
  constructor
  · intro h
    ok_simp h
    obtain ⟨r1, hr1, h⟩ := h
    exact ⟨r1, hr1, h.symm⟩
  · rintro ⟨r1, hr1, rfl⟩
    rw [hr1, Std.bind_ok]

theorem rules_final_received_ok {r r' : connection.Rules P} {closes : Bool}
    (h : connection.Rules.final_received r closes = ok r') :
    ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
      r' = { r1 with stop_requests := (r1.stop_requests || closes), recovery_gate := false } :=
  rules_final_received_iff.mp h

end Http1EngineRules
