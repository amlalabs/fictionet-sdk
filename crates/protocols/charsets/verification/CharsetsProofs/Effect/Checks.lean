import Library
import FictionetProtoCharsets

/-! # Effect lemmas for each repertoire check in `repertoire.rs`

Each lemma states one translated function's result in terms of its input and
what its callees returned, with no RFC spec imports. -/

open Aeneas Aeneas.Std Result fictionet_proto_charsets

namespace CharsetsRepertoire

theorem is_numeric_effect (code : U32) :
    repertoire.is_numeric code =
      ok (decide ((0x30 ≤ code.val ∧ code.val ≤ 0x39) ∨ code.val = 0x20)) := by
  unfold repertoire.is_numeric
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv]
  simp only [UScalar.ofNatCore_val_eq]

theorem is_printable_effect (code : U32) :
    repertoire.is_printable code =
      ok (decide ((0x41 ≤ code.val ∧ code.val ≤ 0x5A) ∨ (0x61 ≤ code.val ∧ code.val ≤ 0x7A) ∨
        (0x30 ≤ code.val ∧ code.val ≤ 0x39) ∨ (0x27 ≤ code.val ∧ code.val ≤ 0x29) ∨
        (0x2B ≤ code.val ∧ code.val ≤ 0x2F) ∨ code.val = 0x20 ∨ code.val = 0x3A ∨
        code.val = 0x3D ∨ code.val = 0x3F)) := by
  unfold repertoire.is_printable
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv]
  simp only [UScalar.ofNatCore_val_eq]
  omega

theorem is_ia5_effect (code : U32) :
    repertoire.is_ia5 code = ok (decide (code.val < 0x80)) := by
  unfold repertoire.is_ia5
  congr 1

theorem is_visible_effect (code : U32) :
    repertoire.is_visible code = ok (decide (0x20 ≤ code.val ∧ code.val ≤ 0x7E)) := by
  unfold repertoire.is_visible
  congr 1

theorem is_scalar_effect (code : U32) :
    repertoire.is_scalar code =
      ok (decide (code.val ≤ 0x10FFFF ∧ (code.val < 0xD800 ∨ code.val > 0xDFFF))) := by
  unfold repertoire.is_scalar
  congr 1

theorem is_noncharacter_effect (code : U32) :
    repertoire.is_noncharacter code =
      ok (decide (code.val % 0x10000 = 0xFFFE ∨ code.val % 0x10000 = 0xFFFF ∨
        (0xFDD0 ≤ code.val ∧ code.val ≤ 0xFDEF))) := by
  unfold repertoire.is_noncharacter
  obtain ⟨low, hlow, hlowv⟩ := Library.ok_of_spec (U32.rem_spec code (y := 65536#u32) (by decide))
  rw [hlow, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hl : low.val = code.val % 0x10000 := by simpa using hlowv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv, hl]
  simp only [UScalar.ofNatCore_val_eq]
  omega

theorem is_private_use_2000_effect (code : U32) :
    repertoire.is_private_use_2000 code =
      ok (decide (code.val % 0x10000 < 0xFFFE ∧
        ((0xF0000 ≤ code.val ∧ code.val ≤ 0x10FFFF) ∨
         (0xE00000 ≤ code.val ∧ code.val ≤ 0xFFFFFF) ∨
         (0x60000000 ≤ code.val ∧ code.val ≤ 0x7FFFFFFF)))) := by
  unfold repertoire.is_private_use_2000
  obtain ⟨low, hlow, hlowv⟩ := Library.ok_of_spec (U32.rem_spec code (y := 65536#u32) (by decide))
  rw [hlow, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hl : low.val = code.val % 0x10000 := by simpa using hlowv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, hl]
  simp only [UScalar.ofNatCore_val_eq, or_assoc]

theorem is_ucs_effect {code : U32} {b : Bool}
    (h : repertoire.in_ranges (Array.to_slice repertoire.ASSIGNED_2003) code = ok b) :
    repertoire.is_ucs code = ok b := by
  unfold repertoire.is_ucs
  simp only [lift, bind_ok, h]

theorem is_bmp_effect {code : U32} {b : Bool}
    (h : repertoire.is_ucs code = ok b) :
    repertoire.is_bmp code = ok (decide (code.val < 0x10000) && b) := by
  unfold repertoire.is_bmp
  rw [h, bind_ok]
  congr 1

theorem is_ucs_2000_effect {code : U32} {b1 b2 : Bool}
    (h1 : repertoire.in_ranges (Array.to_slice repertoire.ASSIGNED_2000) code = ok b1)
    (h2 : repertoire.is_private_use_2000 code = ok b2) :
    repertoire.is_ucs_2000 code = ok (b1 || b2) := by
  unfold repertoire.is_ucs_2000
  simp only [lift, bind_ok, h1, h2]

theorem is_bmp_2000_effect {code : U32} {b : Bool}
    (h : repertoire.in_ranges (Array.to_slice repertoire.ASSIGNED_2000) code = ok b) :
    repertoire.is_bmp_2000 code = ok b := by
  unfold repertoire.is_bmp_2000
  simp only [lift, bind_ok, h]

end CharsetsRepertoire
