module
public import Http1Engine.Effect.Rules.Slot
import all FictionetEngineHttp1.Groups.connection_Rules_row
@[expose] public section

/-! # Effect lemma for `connection.Rules.row` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.row`. -/
inductive RowRun (r : connection.Rules P) (n : U64) (a : Usize) : Prop where
  | missed (hge : core.num.U64.wrapping_sub n r.first ≥ UScalar.cast .U64 r.pending) (ha : a = P)
  | found (hlt : ¬ core.num.U64.wrapping_sub n r.first ≥ UScalar.cast .U64 r.pending)
      (hslot : connection.Rules.slot r (UScalar.cast .Usize (core.num.U64.wrapping_sub n r.first)) = ok a)

/-- Two-way effect lemma for `connection.Rules.row`. -/
theorem row_iff (r : connection.Rules P) (n : U64) (a : Usize) :
    connection.Rules.row r n = ok a ↔ RowRun r n a := by
  unfold connection.Rules.row
  constructor
  · intro h
    simp only [lift, bind_ok] at h
    split at h
    · exact .missed ‹_› (ok_eq_ok.mp h).symm
    · exact .found ‹_› h
  · intro h
    cases h with
    | missed hge ha => simp only [lift, bind_ok, hge, ↓reduceIte, ha]
    | found hlt hslot => simp only [lift, bind_ok, hlt, ↓reduceIte, hslot]

theorem row_ok (r : connection.Rules P) (n : U64) (a : Usize)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.row r n = ok a) :
    (offOf r n < r.pending.val ∧ a.val = (r.start.val + offOf r n) % P.val ∧ a.val < P.val) ∨
      (r.pending.val ≤ offOf r n ∧ a = P) := by
  have e1 : (core.num.U64.wrapping_sub n r.first).val = offOf r n := by
    simp [offOf, u64_size']
  have hpl := usize_lt r.pending
  have e2 : (UScalar.cast .U64 r.pending).val = r.pending.val := by simp
  cases (row_iff r n a).mp h with
  | missed hge ha =>
    have : r.pending.val ≤ offOf r n := by
      have := (UScalar.le_equiv _ _).mp hge; omega
    exact Or.inr ⟨this, ha⟩
  | found hge hslot =>
    have hlt : offOf r n < r.pending.val := by
      have := (UScalar.le_equiv _ _).not.mp hge; omega
    have ec : (UScalar.cast .Usize (core.num.U64.wrapping_sub n r.first)).val = offOf r n := by
      simp only [UScalar.cast_val_eq, e1]
      rcases System.Platform.numBits_eq with e | e
      · have : r.pending.val < 2 ^ 32 := by
          have h := r.pending.hBounds; simp [UScalarTy.numBits, e] at h; omega
        simp [UScalarTy.numBits, e]; omega
      · simp [UScalarTy.numBits, e]; omega
    have hsl := slot_ok r _ a hs (by omega) hslot
    exact Or.inl ⟨hlt, by rw [hsl.1, ec], hsl.2⟩

/-- `row` found pending request offset `off`. -/
theorem row_found (r : connection.Rules P) (n : U64) (a : Usize)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.row r n = ok a) (ha : a.val < P.val) :
    offOf r n < r.pending.val ∧ a.val = (r.start.val + offOf r n) % P.val := by
  rcases row_ok r n a hs hp h with h | ⟨-, rfl⟩
  · exact ⟨h.1, h.2.1⟩
  · omega

theorem row_missed (r : connection.Rules P) (n : U64) (a : Usize)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.row r n = ok a) (ha : ¬ a.val < P.val) :
    r.pending.val ≤ offOf r n := by
  rcases row_ok r n a hs hp h with h | ⟨h, -⟩
  · omega
  · exact h

end Http1EngineRules
