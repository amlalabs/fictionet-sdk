module
public import Http1Engine.Effect.Rules.Row
import all FictionetEngineHttp1.Groups.connection_Rules_content_failed
@[expose] public section

/-! # Effect lemma for `connection.Rules.content_failed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- The row after a body that cannot be read to its end. -/
def failedInfo (info : connection.Info) (reason : fictionet_engine_http1.Error) (status : U16) :
    connection.Info :=
  { info with close := true,
               error := if info.error = none then some (reason, status) else info.error,
               expect := { info.expect with continue_due := false } }

/-- Exact run relation of `connection.Rules.content_failed`. -/
inductive ContentFailedRun (r : connection.Rules P) (n : U64)
    (reason : fictionet_engine_http1.Error) (status : U16) (r' : connection.Rules P) : Prop where
  | missed (a : Usize) (ha : connection.Rules.row { r with stop_requests := true } n = ok a)
      (hge : a ≥ P) (hr : r' = { r with stop_requests := true })
  | setError (a : Usize) (ha : connection.Rules.row { r with stop_requests := true } n = ok a)
      (hlt : ¬ a ≥ P) (x : connection.Info) (hx : r.rows.val[a.val]? = some x)
      (hnone : x.error = none) (e' : Usize) (he : r.errors + 1#usize = ok e')
      (hr : r' = { r with
        rows := r.rows.set a (failedInfo x reason status)
        errors := e'
        stop_requests := true })
  | hadError (a : Usize) (ha : connection.Rules.row { r with stop_requests := true } n = ok a)
      (hlt : ¬ a ≥ P) (x : connection.Info) (hx : r.rows.val[a.val]? = some x)
      (hsome : x.error ≠ none)
      (hr : r' = { r with
        rows := r.rows.set a (failedInfo x reason status)
        stop_requests := true })

/-- Two-way effect lemma for `connection.Rules.content_failed`. -/
theorem content_failed_iff (r : connection.Rules P) (n : U64)
    (reason : fictionet_engine_http1.Error) (status : U16) (r' : connection.Rules P) :
    connection.Rules.content_failed r n reason status = ok r' ↔
      ContentFailedRun r n reason status r' := by
  have hset2 : ∀ (a : Usize) (y z : connection.Info), (r.rows.set a y).set a z = r.rows.set a z := by
    intro a y z; rw [Array.eq_iff]; simp
  unfold connection.Rules.content_failed
  constructor
  · intro h
    ok_simp h
    obtain ⟨a, ha, h⟩ := h
    split at h
    · exact .missed a ha ‹_› (ok_eq_ok.mp h).symm
    · rename_i hlt
      have hlen : a.val < r.rows.val.length := by
        rw [rows_length]; have := (UScalar.le_equiv _ _).not.mp hlt; omega
      ok_simp h
      obtain ⟨x, h⟩ := h
      obtain ⟨back, hx, h⟩ := h
      obtain ⟨x1, h⟩ := h
      obtain ⟨back1, hx1, h⟩ := h
      obtain ⟨x2, hx2, h⟩ := h
      obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
      obtain ⟨hxv1, rfl⟩ := index_mut_ok _ _ _ _ hx1
      have hxv2 := index_ok _ _ _ hx2
      simp only [Array.set_val_eq, List.getElem?_set_self hlen, Option.some.injEq] at hxv1
      subst hxv1
      simp only [Array.set_val_eq, List.set_set] at hxv2
      rw [List.getElem?_set_self hlen, Option.some.injEq] at hxv2
      subst hxv2
      split at h
      · rename_i hnone
        have hn : x.error = none := by simpa using hnone
        ok_simp h
        obtain ⟨x3, h⟩ := h
        obtain ⟨back3, hx3, h⟩ := h
        obtain ⟨i4, hi4, h⟩ := h
        obtain ⟨hxv3, rfl⟩ := index_mut_ok _ _ _ _ hx3
        simp only [Array.set_val_eq, List.set_set] at hxv3
        rw [List.getElem?_set_self hlen, Option.some.injEq] at hxv3
        subst hxv3
        simp only [hset2] at h
        have hf : ({ x with close := true, expect := { x.expect with continue_due := false }, error := some (reason, status) }) =
            failedInfo x reason status := by simp [failedInfo, hn]
        rw [hf] at h
        exact .setError a ha hlt x hxv hn i4 hi4 h.symm
      · rename_i hnone
        have hn : x.error ≠ none := by simpa using hnone
        simp only [hset2] at h
        have hf : ({ x with close := true, expect := { x.expect with continue_due := false } }) =
            failedInfo x reason status := by simp [failedInfo, hn]
        rw [hf] at h
        exact .hadError a ha hlt x hxv hn (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | missed a ha hge hr => rw [ha, Std.bind_ok]; simp only [hge, ↓reduceIte, hr]
    | setError a ha hlt x hx hnone e' he hr =>
      have hlen : a.val < r.rows.val.length := by
        rw [rows_length]; have := (UScalar.le_equiv _ _).not.mp hlt; omega
      have hx1 : (r.rows.set a { x with close := true }).val[a.val]? =
          some { x with close := true } := by simp [Array.set_val_eq, List.getElem?_set_self hlen]
      have hx2 : ((r.rows.set a { x with close := true }).set a
          { x with close := true, expect := { x.expect with continue_due := false } }).val[a.val]? =
          some { x with close := true, expect := { x.expect with continue_due := false } } := by
        simp [Array.set_val_eq, List.getElem?_set_self hlen]
      have hf : ({ x with close := true, expect := { x.expect with continue_due := false }, error := some (reason, status) }) =
          failedInfo x reason status := by simp [failedInfo, hnone]
      rw [ha, Std.bind_ok]
      simp only [hlt, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx]
      simp [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx1,
        Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hx2,
        Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx2]
      simp [hnone, he, hset2, hf, hr]
    | hadError a ha hlt x hx hsome hr =>
      have hlen : a.val < r.rows.val.length := by
        rw [rows_length]; have := (UScalar.le_equiv _ _).not.mp hlt; omega
      have hx1 : (r.rows.set a { x with close := true }).val[a.val]? =
          some { x with close := true } := by simp [Array.set_val_eq, List.getElem?_set_self hlen]
      have hx2 : ((r.rows.set a { x with close := true }).set a
          { x with close := true, expect := { x.expect with continue_due := false } }).val[a.val]? =
          some { x with close := true, expect := { x.expect with continue_due := false } } := by
        simp [Array.set_val_eq, List.getElem?_set_self hlen]
      have hf : ({ x with close := true, expect := { x.expect with continue_due := false } }) =
          failedInfo x reason status := by simp [failedInfo, hsome]
      rw [ha, Std.bind_ok]
      simp only [hlt, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx]
      simp [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx1,
        Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hx2]
      cases he : x.error with
      | none => exact absurd he hsome
      | some _ => simp [hset2, hr]; rw [← he, hf]

/-- Postcondition when `connection.Rules.content_failed` updates a pending row. -/
structure ContentFailedPost (r r' : connection.Rules P) (n : U64)
    (reason : fictionet_engine_http1.Error) (status : U16)
    (info : connection.Info) (rows' : Array connection.Info P) (e' : Usize) : Prop where
  in_range : offOf r n < r.pending.val
  row : rowAt r (offOf r n) = some info
  state : r' = { r with rows := rows', errors := e', stop_requests := true }
  errors_eq : e'.val = r.errors.val + (if info.error = none then 1 else 0)
  rows_eq : ∀ k < P.val, rowAt r' k = if k = offOf r n then some (failedInfo info reason status)
    else rowAt r k

theorem content_failed_ok (r : connection.Rules P) (n : U64) (reason : fictionet_engine_http1.Error)
    (status : U16) (r' : connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.content_failed r n reason status = ok r') :
    (r' = { r with stop_requests := true } ∧ r.pending.val ≤ offOf r n) ∨
      ∃ info rows' e', ContentFailedPost r r' n reason status info rows' e' := by
  cases (content_failed_iff r n reason status r').mp h with
  | missed a ha hge hr =>
    have hlt' : ¬ a.val < P.val := by have := (UScalar.le_equiv _ _).mp hge; omega
    exact Or.inl ⟨hr, row_missed { r with stop_requests := true } n a hs hp ha hlt'⟩
  | setError a ha hlt x hx hnone e' he hr =>
    have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
    obtain ⟨hoff, hav⟩ := row_found { r with stop_requests := true } n a hs hp ha hlt'
    change offOf r n < r.pending.val at hoff
    change a.val = (r.start.val + offOf r n) % P.val at hav
    have hrows := fun k hk => rowAt_set r r' a _ _ (by rw [hr]) (by rw [hr]) hs hav (by omega) k hk
    subst hr
    exact Or.inr ⟨x, _, e', {
      in_range := hoff
      row := by rw [rowAt_off r a _ hav]; exact hx
      state := rfl
      errors_eq := by rw [uadd_ok he, hnone]; simp
      rows_eq := hrows
    }⟩
  | hadError a ha hlt x hx hsome hr =>
    have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
    obtain ⟨hoff, hav⟩ := row_found { r with stop_requests := true } n a hs hp ha hlt'
    change offOf r n < r.pending.val at hoff
    change a.val = (r.start.val + offOf r n) % P.val at hav
    have hrows := fun k hk => rowAt_set r r' a _ _ (by rw [hr]) (by rw [hr]) hs hav (by omega) k hk
    subst hr
    exact Or.inr ⟨x, _, r.errors, {
      in_range := hoff
      row := by rw [rowAt_off r a _ hav]; exact hx
      state := rfl
      errors_eq := by simp [hsome]
      rows_eq := hrows
    }⟩

end Http1EngineRules
