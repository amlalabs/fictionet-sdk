module
public import Http1Engine.Effect.Rules.Row
import all FictionetEngineHttp1.Groups.connection_Rules_content_end
@[expose] public section

/-! # Effect lemma for `connection.Rules.content_end` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.content_end`. -/
inductive ContentEndRun (r : connection.Rules P) (n : U64) (r' : connection.Rules P) : Prop where
  | missed (a : Usize) (ha : connection.Rules.row r n = ok a) (hge : ¬ a < P) (hr : r' = r)
  | updated (a : Usize) (ha : connection.Rules.row r n = ok a) (hlt : a < P)
      (x : connection.Info) (hx : r.rows.val[a.val]? = some x)
      (hr : r' = { r with rows := r.rows.set a { x with received := true, expect := { x.expect with continue_due := false } } })

/-- Two-way effect lemma for `connection.Rules.content_end`. -/
theorem content_end_iff (r : connection.Rules P) (n : U64) (r' : connection.Rules P) :
    connection.Rules.content_end r n = ok r' ↔ ContentEndRun r n r' := by
  have hset2 : ∀ (a : Usize) (y z : connection.Info), (r.rows.set a y).set a z = r.rows.set a z := by
    intro a y z; rw [Array.eq_iff]; simp
  unfold connection.Rules.content_end
  constructor
  · intro h
    ok_simp h
    obtain ⟨a, ha, h⟩ := h
    split at h
    · rename_i hlt
      have hlen : a.val < r.rows.val.length := by rw [rows_length]; simpa using hlt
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
      exact .updated a ha hlt x hxv h.symm
    · exact .missed a ha ‹_› (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | missed a ha hge hr => rw [ha, Std.bind_ok]; simp [hge, hr]
    | updated a ha hlt x hx hr =>
      have hlen : a.val < r.rows.val.length := by rw [rows_length]; simpa using hlt
      have hx1 : (r.rows.set a { x with received := true }).val[a.val]? =
          some { x with received := true } := by
        simp [Array.set_val_eq, List.getElem?_set_self hlen]
      rw [ha, Std.bind_ok]
      simp only [hlt, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx]
      simp [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx1, hset2, hr]

/-- Postcondition when `connection.Rules.content_end` updates a pending row. -/
structure ContentEndPost (r r' : connection.Rules P) (n : U64)
    (info : connection.Info) (rows' : Array connection.Info P) : Prop where
  in_range : offOf r n < r.pending.val
  row : rowAt r (offOf r n) = some info
  state : r' = { r with rows := rows' }
  rows_eq : ∀ k < P.val, rowAt r' k = if k = offOf r n then
    some { info with received := true, expect := { info.expect with continue_due := false } }
    else rowAt r k

theorem content_end_ok (r : connection.Rules P) (n : U64) (r' : connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.content_end r n = ok r') :
    (r' = r ∧ r.pending.val ≤ offOf r n) ∨
      ∃ info rows', ContentEndPost r r' n info rows' := by
  cases (content_end_iff r n r').mp h with
  | missed a ha hge hr =>
    have hlt' : ¬ a.val < P.val := by simpa using hge
    exact Or.inl ⟨hr, row_missed r n a hs hp ha hlt'⟩
  | updated a ha hlt x hxv hr =>
    have hlt' : a.val < P.val := by simpa using hlt
    obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
    subst hr
    exact Or.inr ⟨x, _, {
      in_range := hoff
      row := by rw [rowAt_off r a _ hav]; exact hxv
      state := rfl
      rows_eq := fun k hk => rowAt_set_rows r a _ _ hs hav (by omega) k hk
    }⟩

end Http1EngineRules
