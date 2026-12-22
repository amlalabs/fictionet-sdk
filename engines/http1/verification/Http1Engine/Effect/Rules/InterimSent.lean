module
public import Http1Engine.Effect.Rules.InterimAllowed
import all FictionetEngineHttp1.Groups.connection_Rules_interim_sent
@[expose] public section

/-! # Effect lemma for `connection.Rules.interim_sent` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.interim_sent`. -/
inductive InterimSentRun (r : connection.Rules P) (status : U16) (closes : Bool)
    (r' : connection.Rules P) : Prop where
  | keep (hskip : (((status != 100#u16) || decide (r.pending = 0#usize)) || decide (r.start ≥ P)) = true)
      (hr : r' = { r with
        stop_requests := r.stop_requests || closes
        stop_processing := r.stop_processing || closes })
  | sent100 (hst : status = 100#u16) (hp : r.pending ≠ 0#usize) (hs : ¬ r.start ≥ P)
      (x : connection.Info) (hx : r.rows.val[r.start.val]? = some x)
      (hr : r' = { r with
        rows := r.rows.set r.start { x with expect := { x.expect with sent100 := true, continue_due := false } }
        stop_requests := r.stop_requests || closes
        stop_processing := r.stop_processing || closes })

/-- Two-way effect lemma for `connection.Rules.interim_sent`. -/
theorem interim_sent_iff (r : connection.Rules P) (status : U16) (closes : Bool)
    (r' : connection.Rules P) :
    connection.Rules.interim_sent r status closes = ok r' ↔
      InterimSentRun r status closes r' := by
  have hset2 : ∀ (y z : connection.Info), (r.rows.set r.start y).set r.start z = r.rows.set r.start z := by
    intro y z; rw [Array.eq_iff]; simp
  unfold connection.Rules.interim_sent
  constructor
  · intro h
    split at h
    · exact .keep ‹_› (ok_eq_ok.mp h).symm
    · rename_i hc
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
        Decidable.not_not] at hc
      have hst : status = 100#u16 := hc.1.1
      have hp : r.pending ≠ 0#usize := hc.1.2
      have hs : ¬ r.start ≥ P := hc.2
      have hlen : r.start.val < r.rows.val.length := by
        rw [rows_length]; have := (UScalar.le_equiv _ _).not.mp hs; omega
      ok_simp h
      obtain ⟨x, h⟩ := h
      obtain ⟨back, hx, h⟩ := h
      obtain ⟨x1, h⟩ := h
      obtain ⟨back1, hx1, h⟩ := h
      obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
      obtain ⟨hxv1, rfl⟩ := index_mut_ok _ _ _ _ hx1
      simp only [Array.set_val_eq, List.getElem?_set_self hlen, Option.some.injEq] at hxv1
      subst hxv1
      rw [hset2] at h
      exact .sent100 hst hp hs x hxv h.symm
  · intro h
    cases h with
    | keep hskip hr => simp only [hskip, ↓reduceIte, hr]
    | sent100 hst hp hs x hx hr =>
      have hlen : r.start.val < r.rows.val.length := by
        rw [rows_length]; have := (UScalar.le_equiv _ _).not.mp hs; omega
      have hcond : (((status != 100#u16) || decide (r.pending = 0#usize)) || decide (r.start ≥ P)) = false := by
        simp [hst, hp, hs]
      have hx1 : (r.rows.set r.start { x with expect := { x.expect with sent100 := true } }).val[r.start.val]? =
          some { x with expect := { x.expect with sent100 := true } } := by
        simp [Array.set_val_eq, List.getElem?_set_self hlen]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx]
      simp [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx1, hset2, hr]

/-- Postcondition when `connection.Rules.interim_sent` sends 100 Continue. -/
structure Interim100Post (r r' : connection.Rules P) (closes : Bool)
    (info : connection.Info) (rows' : Array connection.Info P) : Prop where
  row : rowAt r 0 = some info
  state : r' = { r with
    rows := rows'
    stop_requests := r.stop_requests || closes
    stop_processing := r.stop_processing || closes }
  rows_eq : ∀ k < P.val, rowAt r' k = if k = 0 then
    some { info with expect := { info.expect with sent100 := true, continue_due := false } }
    else rowAt r k

theorem interim_sent_ok (r : connection.Rules P) (status : U16) (closes : Bool)
    (r' : connection.Rules P) (hs : r.start.val < P.val) (hpn : r.pending.val ≠ 0)
    (h : connection.Rules.interim_sent r status closes = ok r') :
    (status.val ≠ 100 ∧ r' = { r with
      stop_requests := r.stop_requests || closes
      stop_processing := r.stop_processing || closes }) ∨
    (status.val = 100 ∧ ∃ info rows', Interim100Post r r' closes info rows') := by
  cases (interim_sent_iff r status closes r').mp h with
  | keep hskip hr =>
    left
    refine ⟨fun e => ?_, hr⟩
    have e1 : status = 100#u16 := UScalar.eq_of_val_eq (by simpa using e)
    have e2 : ¬ r.pending = 0#usize := fun e => hpn (by simp [e])
    have e3 : ¬ r.start ≥ P := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
    simp [e1, e2, e3] at hskip
  | sent100 hst _ _ x hxv hr =>
    right
    refine ⟨by simp [hst], x, _, {
      row := by unfold rowAt; rw [Nat.add_zero, Nat.mod_eq_of_lt hs]; exact hxv
      state := hr
      rows_eq := fun k hk =>
        rowAt_set r r' r.start _ 0 (by rw [hr]) (by rw [hr]) hs (by rw [Nat.add_zero, Nat.mod_eq_of_lt hs])
          (by omega) k hk
    }⟩

end Http1EngineRules

namespace Http1EngineRuns

set_option autoImplicit false

/-- Field-level postcondition after `interim_sent r 100 false = ok r'`. -/
structure Interim100NextPost {P : Usize} (r r' : connection.Rules P) (closes : Bool) : Prop where
  allowed : connection.Rules.interim_allowed r' closes = ok true
  due_cleared : ∀ info, Http1EngineRules.rowAt r' 0 = some info → info.expect.continue_due = false
  first : r'.first = r.first
  pending : r'.pending = r.pending
  start : r'.start = r.start
  stop_processing : r'.stop_processing = r.stop_processing
  stop_requests : r'.stop_requests = r.stop_requests
  errors_from : ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
    info.error = some (reason, st) →
    ∃ info0, Http1EngineRules.rowAt r k = some info0 ∧ info0.error = some (reason, st)

theorem interim_sent_100_next {P : Usize} (r r' : connection.Rules P) (closes : Bool)
    (hpP : r.pending.val ≤ P.val)
    (hallow : connection.Rules.interim_allowed r closes = ok true)
    (h100 : connection.Rules.interim_sent r 100#u16 false = ok r') :
    Interim100NextPost r r' closes := by
  obtain ⟨info0, hold0, hmod0, hmc0⟩ := Http1EngineRules.interim_allowed_ok r closes hallow
  rcases Http1EngineRules.interim_sent_ok r 100#u16 false r' hold0.start hold0.pend h100 with
    ⟨hne, -⟩ | ⟨-, info1, rows', h100p⟩
  · exact absurd rfl hne
  · have hrow1 := h100p.row
    rw [hold0.row] at hrow1; cases hrow1
    have hr' := h100p.state
    subst hr'
    have hrows' := h100p.rows_eq
    let sr1 := r.stop_requests || false
    let sp1 := r.stop_processing || false
    let r1 : connection.Rules P := { r with rows := rows', stop_requests := sr1, stop_processing := sp1 }
    have hrow0' : Http1EngineRules.rowAt r1 0 =
        some { info0 with expect := { info0.expect with sent100 := true, continue_due := false } } := by
      have hpn := hold0.pend
      simpa [r1, sr1, sp1] using hrows' 0 (by omega)
    refine {
      allowed := ?_
      due_cleared := fun info hi => by rw [hrow0'] at hi; cases hi; rfl
      first := rfl, pending := rfl, start := rfl
      stop_processing := by simp, stop_requests := by simp
      errors_from := ?_
    }
    · exact Http1EngineRules.interim_allowed_of_oldest r1 closes
        { info0 with expect := { info0.expect with sent100 := true, continue_due := false } }
        { open_ := by simp [r1, sp1, hold0.open_]
          row := hrow0'
          pend := hold0.pend
          start := hold0.start
          error := hold0.error }
        hmod0
        hmc0
    · intro k hk info reason st hrow he
      dsimp only at hk
      have := hrows' k (by omega)
      rw [hrow] at this
      split at this
      · cases this; rw [hold0.error] at he; cases he
      · exact ⟨info, this.symm, he⟩

end Http1EngineRuns
