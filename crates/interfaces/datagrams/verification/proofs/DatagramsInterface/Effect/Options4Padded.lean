import FictionetInterfaceDatagrams
import Library

/-! # `Options4::padded` and `Options4::bytes`, the one place proofs read them -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- Options with zeros up to a 32-bit boundary: "The internet header padding is used to ensure that the internet header
ends on a 32 bit boundary.  The padding is zero." (RFC 791 3.1). -/
def padded (options : List U8) : List U8 :=
  options ++ List.replicate ((options.length + 3) / 4 * 4 - options.length) 0#u8

theorem padded_length (options : List U8) : (padded options).length = (options.length + 3) / 4 * 4 := by
  simp [padded]; omega

theorem Options4.bytes_spec (options : Options4) (short : options.len.val ≤ 40) :
    Options4.bytes options ⦃ octets => octets.val = options.octets.val.take options.len.val ⦄ := by
  unfold Options4.bytes
  simp only [lift, bind_ok]
  rw [ite_eq_left (by scalar_tac)]
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, short, Slice.length, Array.to_slice]

/-- The loop has copied `at` octets, and the others are zero. -/
private theorem loop_spec (options : Slice U8) (short : options.val.length ≤ 40) : ∀ (left : Nat) (at_ : Usize)
    (out : Options4), options.val.length - at_.val ≤ left → at_.val ≤ options.val.length →
      out.octets.val = options.val.take at_.val ++ List.replicate (40 - at_.val) 0#u8 →
      Options4.padded_loop options (Slice.len options) out at_ ⦃ r =>
        r.octets.val = options.val ++ List.replicate (40 - options.val.length) 0#u8 ⦄ := by
  intro left
  induction left with
  | zero =>
    intro at_ out less le is
    rw [Options4.padded_loop, ite_eq_right (by scalar_tac), WP.spec_ok, is, show at_.val = options.val.length by omega,
      List.take_length]
  | succ left ih =>
    intro at_ out less le is
    rw [Options4.padded_loop]
    split
    · rename_i more
      have more : at_.val < options.val.length := by scalar_tac
      step as ⟨octet, value⟩
      step as ⟨octets, new⟩
      step as ⟨next, at1⟩
      refine ih next _ (by omega) (by omega) ?_
      simp only [new, Array.set_val_eq, is, at1]
      rw [List.take_succ_eq_append_getElem more, List.append_assoc,
        show 40 - at_.val = 40 - (at_.val + 1) + 1 by omega, List.replicate_succ, List.set_append]
      simp [value, Nat.min_eq_left le]
    · rw [WP.spec_ok, is, show at_.val = options.val.length by scalar_tac, List.take_length]

theorem Options4.padded_spec (options : Slice U8) : Options4.padded options ⦃ r => match r with
    | none => 40 < options.val.length
    | some (held, count) => options.val.length ≤ 40 ∧ count.len = held.len ∧
        held.len.val = (padded options.val).length ∧ held.octets.val.take held.len.val = padded options.val ⦄ := by
  unfold Options4.padded
  dsimp only
  split
  · rw [WP.spec_ok]; scalar_tac
  have short : options.val.length ≤ 40 := by scalar_tac
  obtain ⟨words, ran, lo, hi⟩ := Library.ok_of_spec (core.num.Usize.div_ceil.spec_bounds (Slice.len options) 4#usize
    (by scalar_tac))
  rw [ran, bind_ok]
  have words_is : words.val = (options.val.length + 3) / 4 := by simp at lo hi; omega
  step as ⟨size, size_is⟩
  unfold Leading.new
  step as ⟨rest, rest_is⟩
  rw [ite_eq_right (by simp; scalar_tac)]
  simp only [lift, bind_ok]
  obtain ⟨out, ran, octets⟩ := Library.ok_of_spec (loop_spec options short _ 0#usize Options4.NONE le_rfl (by simp)
    (by simp [Options4.NONE, Array.repeat]))
  rw [ran, bind_ok, WP.spec_ok]
  have count : (UScalar.cast .U8 size).val = (padded options.val).length := by
    rw [padded_length]; simp; omega
  refine ⟨short, rfl, count, ?_⟩
  dsimp only
  rw [octets, count, padded_length, List.take_append, List.take_of_length_le (by omega), List.take_replicate,
    Nat.min_eq_left (by omega)]
  rfl

/-- What `padded` answers, and the octets of the options it makes. -/
theorem Options4.bytes_of_padded {options : Slice U8} {held : Options4} {count : Leading}
    (made : Options4.padded options = ok (some (held, count))) : Options4.bytes held ⦃ octets =>
      octets.val = padded options.val ∧ options.val.length ≤ 40 ∧ count.len.val = octets.length ⦄ := by
  have facts := Options4.padded_spec options
  rw [made, WP.spec_ok] at facts
  obtain ⟨short, same, size, is⟩ := facts
  obtain ⟨octets, ran, value⟩ := Library.ok_of_spec (Options4.bytes_spec held (by rw [size, padded_length]; omega))
  rw [ran, WP.spec_ok]
  rw [is] at value
  exact ⟨value, short, by rw [same, size, Slice.length, value]⟩

end DatagramsEffect
