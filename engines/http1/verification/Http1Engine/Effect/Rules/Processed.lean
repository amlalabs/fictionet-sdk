module
public import Http1Engine.Effect.Rules.Row
import all FictionetEngineHttp1.Groups.connection_Rules_processed
@[expose] public section

/-! # Effect lemma for `connection.Rules.processed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.processed`. -/
inductive ProcessedRun (r : connection.Rules P) (n : U64) (okB : Bool) (r' : connection.Rules P) : Prop where
  | stopped (hsp : r.stop_processing = true) (hb : okB = false) (hr : r' = r)
  | missed (hsp : r.stop_processing = false) (a : Usize) (ha : connection.Rules.row r n = ok a)
      (hge : a ≥ P) (hb : okB = false) (hr : r' = r)
  | notRunning (hsp : r.stop_processing = false) (a : Usize) (ha : connection.Rules.row r n = ok a)
      (hlt : ¬ a ≥ P) (w : connection.Info) (hw : r.rows.val[a.val]? = some w)
      (hnrun : w.work ≠ .Running) (hb : okB = false) (hr : r' = r)
  | finished (hsp : r.stop_processing = false) (a : Usize) (ha : connection.Rules.row r n = ok a)
      (hlt : ¬ a ≥ P) (w : connection.Info) (hw : r.rows.val[a.val]? = some w)
      (hrun : w.work = .Running) (hb : okB = true)
      (hr : r' = { r with rows := r.rows.set a { w with work := .Finished } })

/-- Two-way effect lemma for `connection.Rules.processed`. -/
theorem processed_iff (r : connection.Rules P) (n : U64) (okB : Bool) (r' : connection.Rules P) :
    connection.Rules.processed r n = ok (okB, r') ↔ ProcessedRun r n okB r' := by
  unfold connection.Rules.processed
  constructor
  · intro h
    split at h
    · simp only [ok_eq_ok, Prod.mk.injEq] at h
      exact .stopped ‹_› h.1.symm h.2.symm
    · rename_i hsp
      have hsp' : r.stop_processing = false := by simpa using hsp
      ok_simp h
      obtain ⟨a, ha, h⟩ := h
      split at h
      · simp only [ok_eq_ok, Prod.mk.injEq] at h
        exact .missed hsp' a ha ‹_› h.1.symm h.2.symm
      · rename_i hlt
        ok_simp h
        obtain ⟨w, hw, h⟩ := h
        obtain ⟨b, hb, h⟩ := h
        have hwv := index_ok _ _ _ hw
        split at h
        · rename_i hbt; subst hbt
          have hrun : w.work = .Running := by
            cases e : w.work <;> rw [e] at hb <;> simp only [ok_eq_ok] at hb <;> simp_all
          ok_simp h
          obtain ⟨x, h⟩ := h
          obtain ⟨back, hx, h⟩ := h
          obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
          rw [hwv, Option.some.injEq] at hxv; subst hxv
          simp only [Prod.mk.injEq] at h
          exact .finished hsp' a ha hlt w hwv hrun h.1.symm h.2.symm
        · rename_i hbf
          have hnrun : w.work ≠ .Running := by
            intro hr; rw [hr] at hb; simp only [ok_eq_ok] at hb; subst hb; exact hbf rfl
          simp only [ok_eq_ok, Prod.mk.injEq] at h
          exact .notRunning hsp' a ha hlt w hwv hnrun h.1.symm h.2.symm
  · intro h
    cases h with
    | stopped hsp hb hr => simp [hsp, hb, hr]
    | missed hsp a ha hge hb hr =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ha]
      simp only [bind_ok, hge, ↓reduceIte, hb, hr]
    | notRunning hsp a ha hlt w hw hnrun hb hr =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ha]
      simp only [bind_ok, hlt, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]
      cases e : w.work with
      | Waiting => simp [e, hb, hr]
      | Running => exact absurd e hnrun
      | Finished => simp [e, hb, hr]
    | finished hsp a ha hlt w hw hrun hb hr =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ha]
      simp only [bind_ok, hlt, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]
      simp only [bind_ok, hrun, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hw]
      simp [hsp, hb, hr]

/-- Postcondition when `connection.Rules.processed` marks a request finished. -/
structure ProcessedPost (r r' : connection.Rules P) (n : U64)
    (info : connection.Info) (rows' : Array connection.Info P) : Prop where
  was_open : r.stop_processing = false
  in_range : offOf r n < r.pending.val
  row : rowAt r (offOf r n) = some info
  running : info.work = connection.Work.Running
  state : r' = { r with rows := rows' }
  rows_eq : ∀ k < P.val, rowAt r' k = if k = offOf r n then
    some { info with work := connection.Work.Finished } else rowAt r k

theorem processed_ok (r : connection.Rules P) (n : U64) (p : Bool × connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.processed r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
      (p.1 = true ∧ ∃ info rows', ProcessedPost r p.2 n info rows') := by
  cases (processed_iff r n p.1 p.2).mp h with
  | stopped _ hb hr | missed _ _ _ _ hb hr | notRunning _ _ _ _ _ _ _ hb hr =>
    exact Or.inl ⟨hb, hr⟩
  | finished hsp a ha hlt w hw hrun hb hr =>
    have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
    obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
    refine Or.inr ⟨hb, w, _, {
      was_open := hsp, in_range := hoff
      row := by rw [rowAt_off r a _ hav]; exact hw
      running := hrun, state := hr
      rows_eq := fun k hk => rowAt_set r p.2 a _ _ (by rw [hr]) (by rw [hr]) hs hav (by omega) k hk
    }⟩

end Http1EngineRules
