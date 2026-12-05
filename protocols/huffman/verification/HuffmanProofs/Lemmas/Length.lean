module

public import HuffmanProofs.Lemmas.Decode

@[expose] public section

open Aeneas Aeneas.Std Result Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

def lengthPlain (s : Slice U8) : List UInt8 := s.val.map oct

theorem lengths_match : ∀ n : Fin 256,
    (huffman.LENGTHS.val[n.val]'(by simp; omega)).val =
      (codeTable.getD n.val (0, 0)).2 := by decide +kernel

theorem length_at (x : U8) :
    ∃ n, Array.index_usize huffman.LENGTHS (UScalar.cast .Usize x) = ok n ∧
      n.val = (code (octetSym (oct x))).2 := by
  obtain ⟨n, hn, hnv⟩ := ok_of_spec (Array.index_usize_spec huffman.LENGTHS
    (UScalar.cast .Usize x) (by rw [cast_usize_of_u8]; simp [Array.length]; have := u8_lt x; omega))
  refine ⟨n, hn, ?_⟩
  rw [hnv]
  simp only [cast_usize_of_u8]
  have hc : code (octetSym (oct x)) = codeTable.getD x.val (0, 0) := by
    simp only [code, octetSym, oct_toNat]
  rw [hc]
  exact lengths_match ⟨x.val, u8_lt x⟩

theorem length_usize_lt : Usize.max < 2 ^ 64 := by
  rw [Usize.max_def, Usize.numBits_def]
  show 2 ^ System.Platform.numBits - 1 < 2 ^ 64
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem length_u128_max : U128.max = 2 ^ 128 - 1 := by
  rw [U128.max_def, U128.numBits_def]; rfl

theorem length_loop_spec (plain : Slice U8) (bits : U128) (i : Usize)
    (hi : i.val ≤ plain.length)
    (hb : bits.val = (huffBits ((lengthPlain plain).take i.val)).length) :
    ∃ r, huffman.long_len_loop plain bits i = ok r ∧
      r.val = (huffBits (lengthPlain plain)).length := by
  rw [huffman.long_len_loop]
  have hsl : (lengthPlain plain).length = plain.length := by simp [lengthPlain]
  by_cases ht : i.val < plain.length
  · have : i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec plain i ht)
    obtain ⟨n, hn, hnv⟩ := length_at x
    have hlen : (UScalar.cast .U128 n).val = (code (octetSym (oct x))).2 := by
      rw [UScalar.cast_val_eq, hnv]
      exact Nat.mod_eq_of_lt (by have := code_length_le (octetSym (oct x)); simp; omega)
    have hl : i.val < (lengthPlain plain).length := by rw [hsl]; exact ht
    have hstep : (huffBits ((lengthPlain plain).take (i.val + 1))).length =
        bits.val + (code (octetSym (oct x))).2 := by
      rw [huffBits_take_succ _ _ hl, List.length_append, ← hb]
      simp [lengthPlain, hxv, symBits, length_bitsOf]
    have hbound : bits.val + (code (octetSym (oct x))).2 ≤ U128.max := by
      rw [← hstep]
      have h1 := huffBits_length_le ((lengthPlain plain).take (i.val + 1))
      have h2 : ((lengthPlain plain).take (i.val + 1)).length ≤ Usize.max := by
        simp only [List.length_take, lengthPlain, List.length_map]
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
    exact length_loop_spec plain b1 i1 (by rw [hi1v]; simp; omega)
      (by rw [hb1v, hlen, hi1v, ← hstep]; rfl)
  · have : ¬ i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    refine ⟨bits, rfl, ?_⟩
    rw [hb, show i.val = (lengthPlain plain).length by omega, List.take_length]
termination_by plain.length - i.val
decreasing_by simp_wf; have : i.val < plain.val.length := ht; scalar_tac

/-- Exact bit counting on every translated slice, then saturation of the
octet count only. No prefix of the input is discarded on overflow. -/
theorem long_length_spec (plain : Slice U8) :
    ∃ n, huffman.long_len plain = ok n ∧
      n.val = min (((huffBits (lengthPlain plain)).length + 7) / 8) Usize.max := by
  obtain ⟨bits, hb, hbv⟩ := length_loop_spec plain 0#u128 0#usize (by simp)
    (by simp [huffBits, symsBits])
  have hle := huffBits_length_le (lengthPlain plain)
  have hsl : (lengthPlain plain).length = plain.length := by simp [lengthPlain]
  have hm := length_usize_lt
  have hs := Slice.length_ineq plain
  have hnative : (huffBits (lengthPlain plain)).length ≤ 30 * Usize.max := by
    exact le_trans hle (Nat.mul_le_mul_left 30 (by
      simpa only [lengthPlain, List.length_map] using hs))
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U128.add_spec (x := bits) (y := 7#u128) (by
    rw [hbv, length_u128_max]; have : (7#u128).val = 7 := rfl; omega))
  obtain ⟨o, ho, hov, _⟩ := ok_of_spec (U128.ShiftRight_IScalar_spec
    i 3#i32 (by decide) (by decide))
  have h3 : (3#i32).toNat = 3 := rfl
  rw [h3, Nat.shiftRight_eq_div_pow] at hov
  have hov' : o.val = ((huffBits (lengthPlain plain)).length + 7) / 8 := by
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

theorem length_usize_min : 255 ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_def]
  change 255 ≤ 2 ^ System.Platform.numBits - 1
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem short_loop_spec (plain : Slice U8) (short : plain.length ≤ Usize.max / 32)
    (bits i : Usize) (hi : i.val ≤ plain.length)
    (hb : bits.val = (huffBits ((lengthPlain plain).take i.val)).length) :
    ∃ r, huffman.short_len_loop plain bits i = ok r ∧
      r.val = (huffBits (lengthPlain plain)).length := by
  rw [huffman.short_len_loop]
  have hsl : (lengthPlain plain).length = plain.length := by simp [lengthPlain]
  by_cases ht : i.val < plain.length
  · have : i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec plain i ht)
    obtain ⟨n, hn, hnv⟩ := length_at x
    have hlen : (UScalar.cast .Usize n).val = (code (octetSym (oct x))).2 := by
      rw [cast_usize_of_u8, hnv]
    have hl : i.val < (lengthPlain plain).length := by rw [hsl]; exact ht
    have hstep : (huffBits ((lengthPlain plain).take (i.val + 1))).length =
        bits.val + (code (octetSym (oct x))).2 := by
      rw [huffBits_take_succ _ _ hl, List.length_append, ← hb]
      simp [lengthPlain, hxv, symBits, length_bitsOf]
    have hbound : bits.val + (code (octetSym (oct x))).2 ≤ Usize.max := by
      rw [← hstep]
      have h1 := huffBits_length_le ((lengthPlain plain).take (i.val + 1))
      have h2 : ((lengthPlain plain).take (i.val + 1)).length ≤ Usize.max / 32 := by
        rw [List.length_take, hsl]; omega
      omega
    obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Usize.add_spec
      (x := bits) (y := UScalar.cast .Usize n) (by rw [hlen]; exact hbound))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec
      (x := i) (y := 1#usize) (by scalar_tac))
    simp only [hx, lift, hn, hb1, hi1, bind_ok]
    exact short_loop_spec plain short b1 i1 (by rw [hi1v]; simp; omega)
      (by rw [hb1v, hlen, hi1v, ← hstep]; rfl)
  · have : ¬ i < Slice.len plain := by scalar_tac
    simp only [this, ↓reduceIte]
    refine ⟨bits, rfl, ?_⟩
    rw [hb, show i.val = (lengthPlain plain).length by omega, List.take_length]
termination_by plain.length - i.val
decreasing_by simp_wf; have : i.val < plain.val.length := ht; scalar_tac

theorem short_length_spec (plain : Slice U8) (short : plain.length ≤ Usize.max / 32) :
    ∃ n, huffman.short_len plain = ok n ∧
      n.val = ((huffBits (lengthPlain plain)).length + 7) / 8 := by
  obtain ⟨bits, hb, hbv⟩ := short_loop_spec plain short 0#usize 0#usize (by simp)
    (by simp [huffBits, symsBits])
  have hle := huffBits_length_le (lengthPlain plain)
  have hsl : (lengthPlain plain).length = plain.length := by simp [lengthPlain]
  have hm := length_usize_min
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

theorem encoded_length_spec (plain : Slice U8) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      n.val = min (((huffBits (lengthPlain plain)).length + 7) / 8) Usize.max := by
  obtain ⟨empty, he, hev⟩ := ok_of_spec (core.slice.Slice.is_empty_spec plain)
  unfold huffman.encoded_len
  rw [he, bind_ok]
  simp only [hev]
  by_cases hz : plain.length = 0
  · simp only [hz, ↓reduceIte]
    refine ⟨0#usize, rfl, ?_⟩
    have hl : lengthPlain plain = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa only [lengthPlain, List.length_map] using hz
    simp [hl, huffBits, symsBits]
  · simp only [hz, ↓reduceIte]
    obtain ⟨limit, hlimit, hlimitv⟩ := ok_of_spec (Usize.div_spec
      (x := core.num.Usize.MAX) (y := 32#usize) (by decide))
    have hlimitv' : limit.val = Usize.max / 32 := hlimitv
    simp only [hlimit, bind_ok]
    by_cases hsmall : plain.length ≤ Usize.max / 32
    · have hcmp : Slice.len plain ≤ limit := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      obtain ⟨n, hn, hnv⟩ := short_length_spec plain hsmall
      refine ⟨n, hn, ?_⟩
      have hle := huffBits_length_le (lengthPlain plain)
      have hsl : (lengthPlain plain).length = plain.length := by simp [lengthPlain]
      have hm := length_usize_min
      rw [hnv]
      omega
    · have hcmp : ¬ Slice.len plain ≤ limit := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      exact long_length_spec plain

theorem encoded_length_exact (plain : Slice U8)
    (fits : ((huffBits (lengthPlain plain)).length + 7) / 8 ≤ Usize.max) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      n.val = ((huffBits (lengthPlain plain)).length + 7) / 8 := by
  obtain ⟨n, hn, hnv⟩ := encoded_length_spec plain
  exact ⟨n, hn, hnv.trans (Nat.min_eq_left fits)⟩

theorem encoded_length_bounded (plain : Slice U8) (bound : plain.length ≤ Usize.max / 4) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      n.val = ((huffBits (lengthPlain plain)).length + 7) / 8 := by
  apply encoded_length_exact
  have hle := huffBits_length_le (lengthPlain plain)
  have hsl : (lengthPlain plain).length = plain.length := by simp [lengthPlain]
  have hm := length_usize_min
  omega

#print axioms encoded_length_spec
#print axioms encoded_length_exact
#print axioms encoded_length_bounded

end HuffmanRefines
