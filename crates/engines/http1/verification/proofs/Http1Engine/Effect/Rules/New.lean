module
public import Http1Engine.Effect.Rules.Slot
import all FictionetEngineHttp1.Groups.connection_Rules_new
@[expose] public section

/-! # Effect lemma for `connection.Rules.new` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Field-wise postcondition of `connection.Rules.new`. -/
structure RulesNewPost (P : Usize) (failed_pipeline : Bool) (r : connection.Rules P) : Prop where
  rows : r.rows = Array.repeat P connection.Info.IDLE
  start : r.start = 0#usize
  pending : r.pending = 0#usize
  first : r.first = 0#u64
  next_number : r.next_number = 0#u64
  errors : r.errors = 0#usize
  last : r.last = 0#usize
  process_limit : r.process_limit = none
  stop_requests : r.stop_requests = false
  stop_processing : r.stop_processing = false
  recovery_gate : r.recovery_gate = failed_pipeline

/-- Exact two-way effect lemma for `connection.Rules.new`. -/
theorem rules_new_iff (P : Usize) (failed_pipeline : Bool) (r : connection.Rules P) :
    connection.Rules.new P failed_pipeline = ok r ↔ RulesNewPost P failed_pipeline r := by
  constructor
  · intro h
    unfold connection.Rules.new at h
    rw [Result.ok.injEq] at h
    subst h
    exact {
      rows := rfl, start := rfl, pending := rfl, first := rfl, next_number := rfl
      errors := rfl, last := rfl, process_limit := rfl
      stop_requests := rfl, stop_processing := rfl, recovery_gate := rfl
    }
  · intro hp
    unfold connection.Rules.new
    cases r
    have h1 := hp.rows; have h2 := hp.start; have h3 := hp.pending; have h4 := hp.first
    have h5 := hp.next_number; have h6 := hp.errors; have h7 := hp.last
    have h8 := hp.process_limit; have h9 := hp.stop_requests; have h10 := hp.stop_processing
    have h11 := hp.recovery_gate
    simp_all

theorem rules_new_post {failed_pipeline : Bool} {r : connection.Rules P}
    (h : connection.Rules.new P failed_pipeline = ok r) :
    RulesNewPost P failed_pipeline r :=
  (rules_new_iff P failed_pipeline r).mp h

/-- The next insertion in a fresh, nonempty ring uses row zero. -/
theorem first_slot {r : connection.Rules P} {failed : Bool}
    (created : connection.Rules.new P failed = ok r) (pos : 0 < P.val) :
    connection.Rules.slot r r.pending = ok 0#usize := by
  have initial := rules_new_post created
  obtain ⟨a, run⟩ := slot_returns r r.pending (by rw [initial.start]; exact pos)
    (by rw [initial.pending]; exact Nat.zero_le _)
  have eq : a = 0#usize := UScalar.eq_of_val_eq (by
    rw [slot_math run, initial.start, initial.pending]
    simp [pos])
  exact eq ▸ run

end Http1EngineRules
