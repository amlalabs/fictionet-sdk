module

public import HuffmanProofs.Effect.Table
import all FictionetProtoHuffman.Groups.huffman_encoded_len
import all FictionetProtoHuffman.Groups.huffman_long_len_loop
import all FictionetProtoHuffman.Groups.huffman_short_len_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman

namespace HuffmanProofs.Effect

/-- Code bit length of octet `b` from the Rust table `huffman.LENGTHS`. -/
def tableLen (b : U8) : Nat :=
  (huffman.LENGTHS.val[b.val]'(by have := u8_lt b; simp; omega)).val

/-- Total code bit length of a list of octets from `huffman.LENGTHS`. -/
def sumTableLens : List U8 → Nat
  | [] => 0
  | b :: bs => tableLen b + sumTableLens bs

theorem sumTableLens_append (a b : List U8) :
    sumTableLens (a ++ b) = sumTableLens a + sumTableLens b := by
  induction a with
  | nil => simp [sumTableLens]
  | cons x xs ih => simp [sumTableLens, ih, Nat.add_assoc]

theorem sumTableLens_take_succ (l : List U8) (i : Nat) (hi : i < l.length) :
    sumTableLens (l.take (i + 1)) = sumTableLens (l.take i) + tableLen l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, sumTableLens_append]
  simp [sumTableLens]

theorem sumTableLens_le (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (l : List U8) : sumTableLens l ≤ 30 * l.length := by
  induction l with
  | nil => simp [sumTableLens]
  | cons x xs ih =>
    have hb := (hbounds x).2
    simp only [sumTableLens, List.length_cons]
    omega

theorem length_index_effect (x : U8) :
    ∃ n, Array.index_usize huffman.LENGTHS (UScalar.cast .Usize x) = ok n ∧
      n.val = tableLen x := by
  obtain ⟨n, hn, hnv⟩ := ok_of_spec (Array.index_usize_spec huffman.LENGTHS
    (UScalar.cast .Usize x) (by rw [cast_usize_of_u8]; have := u8_lt x; simp [Array.length]; omega))
  refine ⟨n, hn, ?_⟩
  rw [hnv]
  simp only [cast_usize_of_u8, tableLen]

theorem length_usize_lt : Usize.max < 2 ^ 64 := by
  rw [Usize.max_def, Usize.numBits_def]
  show 2 ^ System.Platform.numBits - 1 < 2 ^ 64
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem length_u128_max : U128.max = 2 ^ 128 - 1 := by
  rw [U128.max_def, U128.numBits_def]
  rfl

theorem length_usize_min : 255 ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_def]
  change 255 ≤ 2 ^ System.Platform.numBits - 1
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem long_len_loop_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (plain : Slice U8) (bits : U128) (i : Usize)
    (hi : i.val ≤ plain.length)
    (hb : bits.val = sumTableLens (plain.val.take i.val)) :
    ∃ r, huffman.long_len_loop plain bits i = ok r ∧
      r.val = sumTableLens plain.val := by
  rw [huffman.long_len_loop]
  by_cases ht : i.val < plain.length
  · have : i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec plain i ht)
    obtain ⟨n, hn, hnv⟩ := length_index_effect x
    have hlen : (UScalar.cast .U128 n).val = tableLen x := by
      rw [UScalar.cast_val_eq, hnv]
      exact Nat.mod_eq_of_lt (by have := (hbounds x).2; simp; omega)
    have hstep : sumTableLens (plain.val.take (i.val + 1)) = bits.val + tableLen x := by
      rw [sumTableLens_take_succ _ _ ht, hb, hxv]
    have hbound : bits.val + tableLen x ≤ U128.max := by
      rw [← hstep]
      have h1 := sumTableLens_le hbounds (plain.val.take (i.val + 1))
      have h2 : (plain.val.take (i.val + 1)).length ≤ Usize.max := by
        simp only [List.length_take]
        have := Slice.length_ineq plain
        omega
      have := length_usize_lt
      rw [length_u128_max]
      omega
    obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (U128.add_spec
      (x := bits) (y := UScalar.cast .U128 n) (by rw [hlen]; exact hbound))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec
      (x := i) (y := 1#usize) (by scalar_tac))
    simp only [hx, lift, hn, hb1, hi1, bind_ok]
    exact long_len_loop_effect hbounds plain b1 i1 (by rw [hi1v]; simp; omega)
      (by rw [hb1v, hlen, hi1v, ← hstep]; rfl)
  · have : ¬ i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    refine ⟨bits, rfl, ?_⟩
    have hpl : plain.length = plain.val.length := rfl
    rw [hb, show i.val = plain.val.length by omega, List.take_length]
termination_by plain.length - i.val
decreasing_by simp_wf; have : i.val < plain.val.length := ht; scalar_tac

theorem long_len_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30) (plain : Slice U8) :
    ∃ n, huffman.long_len plain = ok n ∧
      n.val = min ((sumTableLens plain.val + 7) / 8) Usize.max := by
  obtain ⟨bits, hb, hbv⟩ := long_len_loop_effect hbounds plain 0#u128 0#usize (by simp)
    (by simp [sumTableLens])
  have hle := sumTableLens_le hbounds plain.val
  have hm := length_usize_lt
  have hs := Slice.length_ineq plain
  have hnative : sumTableLens plain.val ≤ 30 * Usize.max :=
    le_trans hle (Nat.mul_le_mul_left 30 hs)
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U128.add_spec (x := bits) (y := 7#u128) (by
    rw [hbv, length_u128_max]; have : (7#u128).val = 7 := rfl; omega))
  obtain ⟨o, ho, hov, _⟩ := ok_of_spec (U128.ShiftRight_IScalar_spec
    i 3#i32 (by decide) (by decide))
  have h3 : (3#i32).toNat = 3 := rfl
  rw [h3, Nat.shiftRight_eq_div_pow] at hov
  have hov' : o.val = (sumTableLens plain.val + 7) / 8 := by
    rw [hov, hiv, hbv]; rfl
  have hcmax : (UScalar.cast .U128 core.num.Usize.MAX).val = Usize.max := by
    rw [UScalar.cast_val_eq]
    show Usize.max % 2 ^ 128 = Usize.max
    exact Nat.mod_eq_of_lt (by omega)
  unfold huffman.long_len
  simp only [hb, hi, ho, lift, bind_ok]
  by_cases hlarge : Usize.max < o.val
  · have hcmp : o > UScalar.cast .U128 core.num.Usize.MAX := by
      simpa only [gt_iff_lt, UScalar.lt_equiv, hcmax] using hlarge
    simp only [hcmp, ↓reduceIte]
    exact ⟨_, rfl, by change Usize.max = _; rw [← hov']; omega⟩
  · have hcmp : ¬ o > UScalar.cast .U128 core.num.Usize.MAX := by
      simpa only [gt_iff_lt, UScalar.lt_equiv, hcmax] using hlarge
    simp only [hcmp, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    have hsize : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
      rw [Usize.max_def, Usize.numBits_def]
      have := Nat.one_le_two_pow (n := UScalarTy.Usize.numBits)
      omega
    rw [Nat.mod_eq_of_lt (by omega), ← hov']
    omega

theorem short_len_loop_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (plain : Slice U8) (short : plain.length ≤ Usize.max / 32)
    (bits i : Usize) (hi : i.val ≤ plain.length)
    (hb : bits.val = sumTableLens (plain.val.take i.val)) :
    ∃ r, huffman.short_len_loop plain bits i = ok r ∧
      r.val = sumTableLens plain.val := by
  rw [huffman.short_len_loop]
  by_cases ht : i.val < plain.length
  · have : i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec plain i ht)
    obtain ⟨n, hn, hnv⟩ := length_index_effect x
    have hlen : (UScalar.cast .Usize n).val = tableLen x := by
      rw [cast_usize_of_u8, hnv]
    have hstep : sumTableLens (plain.val.take (i.val + 1)) = bits.val + tableLen x := by
      rw [sumTableLens_take_succ _ _ ht, hb, hxv]
    have hbound : bits.val + tableLen x ≤ Usize.max := by
      rw [← hstep]
      have h1 := sumTableLens_le hbounds (plain.val.take (i.val + 1))
      have h2 : (plain.val.take (i.val + 1)).length ≤ Usize.max / 32 := by
        rw [List.length_take]; omega
      omega
    obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Usize.add_spec
      (x := bits) (y := UScalar.cast .Usize n) (by rw [hlen]; exact hbound))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec
      (x := i) (y := 1#usize) (by scalar_tac))
    simp only [hx, lift, hn, hb1, hi1, bind_ok]
    exact short_len_loop_effect hbounds plain short b1 i1 (by rw [hi1v]; simp; omega)
      (by rw [hb1v, hlen, hi1v, ← hstep]; rfl)
  · have : ¬ i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    refine ⟨bits, rfl, ?_⟩
    have hpl : plain.length = plain.val.length := rfl
    rw [hb, show i.val = plain.val.length by omega, List.take_length]
termination_by plain.length - i.val
decreasing_by simp_wf; have : i.val < plain.val.length := ht; scalar_tac

theorem short_len_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (plain : Slice U8) (short : plain.length ≤ Usize.max / 32) :
    ∃ n, huffman.short_len plain = ok n ∧
      n.val = (sumTableLens plain.val + 7) / 8 := by
  obtain ⟨bits, hb, hbv⟩ := short_len_loop_effect hbounds plain short 0#usize 0#usize (by simp)
    (by simp [sumTableLens])
  have hle := sumTableLens_le hbounds plain.val
  have hm := length_usize_min
  have hpl : plain.length = plain.val.length := rfl
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := bits) (y := 7#usize) (by
    rw [hbv]; have : (7#usize).val = 7 := rfl; omega))
  obtain ⟨o, ho, hov, _⟩ := ok_of_spec (Usize.ShiftRight_IScalar_spec
    i 3#i32 (by decide) (by
      change (3 : Int) < ↑UScalarTy.Usize.numBits
      have := numBits_ge
      change 32 ≤ UScalarTy.Usize.numBits at this
      omega))
  have h3 : (3#i32).toNat = 3 := rfl
  rw [h3, Nat.shiftRight_eq_div_pow] at hov
  refine ⟨o, ?_, ?_⟩
  · unfold huffman.short_len
    simp only [hb, hi, ho, bind_ok]
  · rw [hov, hiv, hbv]; rfl

theorem encoded_len_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30) (plain : Slice U8) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      n.val = min ((sumTableLens plain.val + 7) / 8) Usize.max := by
  obtain ⟨empty, he, hev⟩ := ok_of_spec (core.slice.Slice.is_empty_spec plain)
  unfold huffman.encoded_len
  rw [he, bind_ok]
  simp only [hev]
  by_cases hz : plain.length = 0
  · simp only [hz, ↓reduceIte]
    refine ⟨0#usize, rfl, ?_⟩
    have hl : plain.val = [] := List.eq_nil_of_length_eq_zero hz
    simp [hl, sumTableLens]
  · simp only [hz, ↓reduceIte]
    obtain ⟨limit, hlimit, hlimitv⟩ := ok_of_spec (Usize.div_spec
      (x := core.num.Usize.MAX) (y := 32#usize) (by decide))
    have hlimitv' : limit.val = Usize.max / 32 := hlimitv
    simp only [hlimit, bind_ok]
    by_cases hsmall : plain.length ≤ Usize.max / 32
    · have hcmp : Slice.len plain ≤ limit := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      obtain ⟨n, hn, hnv⟩ := short_len_effect hbounds plain hsmall
      refine ⟨n, hn, ?_⟩
      have hle := sumTableLens_le hbounds plain.val
      have hm := length_usize_min
      have hpl : plain.length = plain.val.length := rfl
      rw [hnv]
      omega
    · have hcmp : ¬ Slice.len plain ≤ limit := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      exact long_len_effect hbounds plain

end HuffmanProofs.Effect
