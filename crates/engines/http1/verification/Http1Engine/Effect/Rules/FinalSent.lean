module
public import Http1Engine.Effect.Rules.RemoveOldest
import all FictionetEngineHttp1.Groups.connection_Rules_final_sent
@[expose] public section

/-! # Effect lemma for `connection.Rules.final_sent` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Two-way effect lemma for `connection.Rules.final_sent`. -/
theorem final_sent_iff (r : connection.Rules P) (closes : Bool) (r' : connection.Rules P) :
    connection.Rules.final_sent r closes = ok r' ↔
      ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
        r' = { r1 with
          stop_requests := r1.stop_requests || closes
          stop_processing := r1.stop_processing || closes } := by
  unfold connection.Rules.final_sent
  constructor
  · intro h
    ok_simp h
    obtain ⟨r1, h1, h⟩ := h
    exact ⟨r1, h1, h.symm⟩
  · rintro ⟨r1, h1, rfl⟩
    rw [h1, Std.bind_ok]

theorem final_sent_ok (r : connection.Rules P) (closes : Bool) (r' : connection.Rules P)
    (h : connection.Rules.final_sent r closes = ok r') :
    ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
      r' = { r1 with
        stop_requests := r1.stop_requests || closes
        stop_processing := r1.stop_processing || closes } :=
  (final_sent_iff r closes r').mp h

end Http1EngineRules
