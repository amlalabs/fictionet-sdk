module

public import FictionetProtoHuffman
public import Library
import all FictionetProtoHuffman.Groups.huffman_Error
import all FictionetProtoHuffman.Groups.huffman_Error_Insts_CoreCmpPartialEqError_eq
import all FictionetProtoHuffman.Groups.huffman_FAIL
import all FictionetProtoHuffman.Groups.huffman_emits
import all FictionetProtoHuffman.Groups.huffman_padded
import all FictionetProtoHuffman.Groups.huffman_padding
import all FictionetProtoHuffman.Groups.huffman_row

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman

namespace HuffmanProofs.Effect

theorem fail_eq : huffman.FAIL = 65535#u16 := by
  unfold huffman.FAIL
  rfl

theorem u8_lt (b : U8) : b.val < 256 := by
  have := b.hmax
  simp at this
  omega

theorem u16_lt (b : U16) : b.val < 65536 := by
  have := b.hmax
  simp at this
  omega

theorem cast_u8_of_u16 (r : U16) : (UScalar.cast .U8 r).val = r.val % 256 := by
  rw [UScalar.cast_val_eq]
  rfl

theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_big : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) numBits_ge

theorem usize_size_big : 2 ^ 32 ≤ Usize.size := by
  rw [Usize.size, Usize.numBits]
  exact usize_big

theorem cast_usize_of_u8 (r : U8) : (UScalar.cast .Usize r).val = r.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (u8_lt r) (Nat.le_trans (by decide) usize_big))

theorem cast_usize_of_u16 (r : U16) : (UScalar.cast .Usize r).val = r.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (u16_lt r) (Nat.le_trans (by decide) usize_big))

theorem getElem_getD {α : Type} (l : List α) (d : α) (i k : Nat) (hi : i < l.length) (h : i = k) :
    l[i] = l.getD k d := by
  subst h
  simp [List.getD_eq_getElem?_getD, hi]

theorem cast_u8_of_usize_small (r : Usize) (h : r.val < 256) :
    (UScalar.cast .U8 r).val = r.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

theorem u8_eq_of_val {a b : U8} (h : a.val = b.val) : a = b :=
  UScalar.val_eq_imp a b h

/-- Raw 16-bit table entry for state `s` and nibble `n` from `huffman.DECODE`. -/
def rowNat (s n : Nat) : Nat :=
  ((huffman.DECODE.val.getD (s * 4 + n / 4) 0#u64).val >>> (n % 4 * 16)) % 65536

/-- Accepting padding states of the Rust decoder (`0..4` and `15..19`). -/
def isPadded (s : Nat) : Prop :=
  s < 4 ∨ (15 ≤ s ∧ s < 19)

instance (s : Nat) : Decidable (isPadded s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Error reported by `huffman.padding` for a non-accepting state. -/
def padErrVal (s : Nat) : huffman.Error :=
  if s < 75 then .PaddingNotEos else .PaddingTooLong

theorem row_effect (st nib : U8) (hn : nib.val < 16) :
    ∃ r, huffman.row st nib = ok r ∧ r.val = rowNat st.val nib.val := by
  have hs := u8_lt st
  unfold huffman.row
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec (Usize.ShiftLeft_IScalar_spec (UScalar.cast .Usize st)
    2#i32 (by decide) (by have := numBits_ge; scalar_tac))
  obtain ⟨i2, hi2, hi2v, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec nib 2#i32 (by decide) (by decide))
  have h2 : (2#i32).toNat = 2 := rfl
  rw [h2, cast_usize_of_u8] at hi1v
  rw [h2] at hi2v
  have hi1v' : i1.val = st.val * 4 := by
    rw [hi1v, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    have := usize_size_big
    omega
  have hi2v' : i2.val = nib.val / 4 := by
    rw [hi2v, Nat.shiftRight_eq_div_pow]
  have hor : (i1 ||| UScalar.cast .Usize i2).val = st.val * 4 + nib.val / 4 := by
    rw [UScalar.val_or, cast_usize_of_u8, hi1v', hi2v']
    rw [show st.val * 4 = st.val <<< 2 by rw [Nat.shiftLeft_eq]]
    exact (Nat.shiftLeft_add_eq_or_of_lt (by omega) st.val).symm
  have hlen : (huffman.DECODE).val.length = 1024 := by
    simp
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (Array.index_usize_spec huffman.DECODE
    (i1 ||| UScalar.cast .Usize i2) (by simp only [Array.length, hlen, hor]; omega))
  have hand : (nib &&& 3#u8).val = nib.val % 4 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod nib.val 2
  obtain ⟨i6, hi6, hi6v, _⟩ := ok_of_spec (U8.ShiftLeft_IScalar_spec (nib &&& 3#u8) 4#i32
    (by decide) (by decide))
  have h4 : (4#i32).toNat = 4 := rfl
  rw [h4, hand, Nat.shiftLeft_eq] at hi6v
  have hi6v' : i6.val = nib.val % 4 * 16 := by
    rw [hi6v]
    apply Nat.mod_eq_of_lt
    simp [U8.size, U8.numBits]
    omega
  obtain ⟨i7, hi7, hi7v, _⟩ := ok_of_spec (UScalar.ShiftRight_spec w i6 (by
    rw [hi6v']
    simp
    omega))
  simp only [lift, hi1, hi2, hw, hi6, hi7, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq, hi7v, hi6v', hwv,
    getElem_getD _ 0#u64 _ (st.val * 4 + nib.val / 4) _ hor]
  rfl

theorem emits_effect (r : U16) :
    ∃ e, huffman.emits r = ok e ∧ e.val = if r.val % 256 < 15 then 1 else 0 := by
  unfold huffman.emits
  have hand : (r &&& 255#u16).val = r.val % 256 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod r.val 8
  have hc : (UScalar.cast .Usize (r &&& 255#u16)).val = r.val % 256 := by
    rw [cast_usize_of_u16, hand]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize (r &&& 255#u16))
    (y := 241#usize) (by rw [hc]; have := Nat.mod_lt r.val (show 256 > 0 by decide); scalar_tac))
  obtain ⟨i3, hi3, hi3v, _⟩ := ok_of_spec (Usize.ShiftRight_IScalar_spec i2 8#i32 (by decide)
    (by have := numBits_ge; scalar_tac))
  have h8 : (8#i32).toNat = 8 := rfl
  rw [h8, Nat.shiftRight_eq_div_pow, hi2v, hc] at hi3v
  have h241 : (241#usize).val = 241 := rfl
  rw [h241] at hi3v
  have hle : i3.val ≤ 1 := by
    rw [hi3v]
    have := Nat.mod_lt r.val (show 256 > 0 by decide)
    omega
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.sub_spec (x := 1#usize) (y := i3) (by simpa using hle))
  simp only [lift, hi2, hi3, he, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hev.1, hi3v]
  have := Nat.mod_lt r.val (show 256 > 0 by decide)
  split <;> simp <;> omega

theorem padded_effect (st : U8) : huffman.padded st = ok (decide (isPadded st.val)) := by
  unfold huffman.padded
  by_cases h4 : st < 4#u8
  · have h := (UScalar.lt_equiv _ _).1 h4
    simp only [h4, ↓reduceIte, ok.injEq]
    exact (decide_eq_true (show isPadded st.val by unfold isPadded; scalar_tac)).symm
  · have h := fun x => h4 ((UScalar.lt_equiv _ _).2 x)
    simp only [h4, ↓reduceIte]
    by_cases h15 : st < 15#u8
    · have h' := (UScalar.lt_equiv _ _).1 h15
      simp only [h15, ↓reduceIte, ok.injEq]
      exact (decide_eq_false (show ¬ isPadded st.val by unfold isPadded; scalar_tac)).symm
    · have h' := fun x => h15 ((UScalar.lt_equiv _ _).2 x)
      simp only [h15, ↓reduceIte, UScalar.lt_equiv, ok.injEq]
      exact decide_eq_decide.mpr (by unfold isPadded; constructor <;> intro <;> scalar_tac)

theorem padding_effect (st : U8) :
    huffman.padding st = ok (if isPadded st.val then .Ok () else .Err (padErrVal st.val)) := by
  unfold huffman.padding
  rw [padded_effect]
  by_cases hp : isPadded st.val
  · simp [hp]
  · by_cases hl : st.val < 75
    · have h : st < 75#u8 := (UScalar.lt_equiv _ _).2 (by simpa using hl)
      simp [hp, h, padErrVal, hl]
    · have h : ¬ st < 75#u8 := fun x => hl (by have := (UScalar.lt_equiv _ _).1 x; simpa using this)
      simp [hp, h, padErrVal, hl]

theorem error_eq_effect (a b : huffman.Error) :
    ∃ r, huffman.Error.Insts.CoreCmpPartialEqError.eq a b = ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [huffman.Error.read_discriminant]⟩

end HuffmanProofs.Effect
