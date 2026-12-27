module
public import Http1Engine.Effect.Rules.Oldest
import all FictionetEngineHttp1.Groups.connection_Rules_owed
@[expose] public section

/-! # Effect lemma for `connection.Rules.owed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.owed`. -/
inductive OwedRun (r : connection.Rules P) (o : connection.Owed) : Prop where
  | idleEmpty (hp : r.pending = 0#usize) (ho : o = .Idle)
  | idleBadStart (hp : r.pending ≠ 0#usize) (hst : r.start ≥ P) (ho : o = .Idle)
  | error (hp : r.pending ≠ 0#usize) (hst : ¬ r.start ≥ P)
      (row : connection.Info) (hrow : r.rows.val[r.start.val]? = some row)
      (herr : row.error.isSome = true) (ho : o = .Error)
  | continueDue (hp : r.pending ≠ 0#usize) (hst : ¬ r.start ≥ P)
      (row : connection.Info) (hrow : r.rows.val[r.start.val]? = some row)
      (herr : row.error = none) (hcd : row.expect.continue_due = true) (ho : o = .Continue)
  | nothing (hp : r.pending ≠ 0#usize) (hst : ¬ r.start ≥ P)
      (row : connection.Info) (hrow : r.rows.val[r.start.val]? = some row)
      (herr : row.error = none) (hcd : row.expect.continue_due = false) (ho : o = .Nothing)

/-- Two-way effect lemma for `connection.Rules.owed`. -/
theorem owed_iff (r : connection.Rules P) (o : connection.Owed) :
    connection.Rules.owed r = ok o ↔ OwedRun r o := by
  unfold connection.Rules.owed
  constructor
  · intro h
    split at h
    · exact .idleEmpty ‹_› (ok_eq_ok.mp h).symm
    · split at h
      · exact .idleBadStart ‹_› ‹_› (ok_eq_ok.mp h).symm
      · ok_simp h
        obtain ⟨row, hrow, h⟩ := h
        have hrv := index_ok _ _ _ hrow
        split at h
        · rename_i he
          exact .error ‹_› ‹_› row hrv (by simpa using he) (ok_eq_ok.mp h).symm
        · rename_i he
          have herr : row.error = none := by
            cases e : row.error <;> simp [e, core.option.Option.is_some] at he ⊢
          split at h
          · rename_i hcd; exact .continueDue ‹_› ‹_› row hrv herr hcd (ok_eq_ok.mp h).symm
          · rename_i hcd; exact .nothing ‹_› ‹_› row hrv herr (by simpa using hcd) (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | idleEmpty hp ho => simp [hp, ho]
    | idleBadStart hp hst ho => simp [hp, hst, ho]
    | error hp hst row hrow herr ho =>
      simp only [hp, ↓reduceIte, hst]
      rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hrow]
      simp only [bind_ok]
      cases he : row.error <;> simp [he] at herr
      simp [core.option.Option.is_some, ho]
    | continueDue hp hst row hrow herr hcd ho =>
      simp only [hp, ↓reduceIte, hst]
      rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hrow]
      simp [herr, core.option.Option.is_some, hcd, ho]
    | nothing hp hst row hrow herr hcd ho =>
      simp only [hp, ↓reduceIte, hst]
      rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hrow]
      simp [herr, core.option.Option.is_some, hcd, ho]

end Http1EngineRules

namespace Http1EngineRuns

set_option autoImplicit false

/-- Facts extracted when `connection.Rules.owed r = ok .Continue` and `oldest r = ok (some ex)`. -/
structure OwedContinuePost {P : Usize} (r : connection.Rules P) (exchange : connection.Info) : Prop where
  pend_pos : 0 < r.pending.val
  row0 : Http1EngineRules.rowAt r 0 = some exchange
  no_err : exchange.error = none
  continue_due : exchange.expect.continue_due = true

theorem rules_owed_continue_facts {P : Usize} (r : connection.Rules P) (exchange : connection.Info)
    (ho1 : connection.Rules.oldest r = ok (some exchange))
    (howc : connection.Rules.owed r = ok connection.Owed.Continue) :
    OwedContinuePost r exchange := by
  rcases Http1EngineRules.oldest_ok r (some exchange) ho1 with ⟨hc, -⟩ | ⟨info, hold⟩
  · cases hc
  · have heq := Option.some.inj hold.eq_some; subst heq
    cases (Http1EngineRules.owed_iff r .Continue).mp howc with
    | idleEmpty _ ho | idleBadStart _ _ ho | error _ _ _ _ _ ho | nothing _ _ _ _ _ _ ho => cases ho
    | continueDue _ _ row hrow herr hcd _ =>
      have hrow0 := hold.row
      unfold Http1EngineRules.rowAt at hrow0
      rw [Nat.add_zero, Nat.mod_eq_of_lt hold.start_lt, hrow] at hrow0
      have hreq := Option.some.inj hrow0; subst hreq
      exact { pend_pos := by have := hold.pend_ne; omega, row0 := hold.row,
              no_err := herr, continue_due := hcd }

end Http1EngineRuns
