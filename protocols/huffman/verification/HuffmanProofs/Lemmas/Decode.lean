module

public import HuffmanProofs.Lemmas.Table
public import FictionetProtoHuffman

@[expose] public section

/-! # The decoder's translated functions

One theorem per translated function of `Decode`: `row`, `emits`, `padded`,
`new`, `reset`, `full`, `byte`, `next` and `end`.
`Holds data out s` (in `HuffmanFacts`) is the invariant: the bits of the coded
octets taken are the codes of the symbols decoded, then the bits of state `s`.
-/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

/-- A translated octet as a spec octet. -/
def oct (b : U8) : UInt8 := UInt8.ofNat b.val

theorem oct_toNat (b : U8) : (oct b).toNat = b.val := by
  simp only [oct]
  exact Nat.mod_eq_of_lt (by have := b.hmax; simp at this; omega)

theorem fail_eq : huffman.FAIL = 65535#u16 := by unfold huffman.FAIL; rfl

theorem u8_lt (b : U8) : b.val < 256 := by have := b.hmax; simp at this; omega
theorem u16_lt (b : U16) : b.val < 65536 := by have := b.hmax; simp at this; omega

theorem cast_u8_of_u16 (r : U16) : (UScalar.cast .U8 r).val = r.val % 256 := by
  rw [UScalar.cast_val_eq]; rfl

theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_big : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) numBits_ge

theorem usize_size_big : 2 ^ 32 ≤ Usize.size := by
  rw [Usize.size, Usize.numBits]; exact usize_big

theorem cast_usize_of_u8 (r : U8) : (UScalar.cast .Usize r).val = r.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (u8_lt r) (Nat.le_trans (by decide) usize_big))

theorem cast_usize_of_u16 (r : U16) : (UScalar.cast .Usize r).val = r.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (u16_lt r) (Nat.le_trans (by decide) usize_big))

theorem getElem_getD {α : Type} (l : List α) (d : α) (i k : Nat) (hi : i < l.length) (h : i = k) :
    l[i] = l.getD k d := by
  subst h; simp [List.getD_eq_getElem?_getD, hi]

theorem cast_u8_of_usize_small (r : Usize) (h : r.val < 256) : (UScalar.cast .U8 r).val = r.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

theorem u8_eq_of_val {a b : U8} (h : a.val = b.val) : a = b := UScalar.val_eq_imp a b h

/-! ## `row`, `emits`, `padded` -/

/-- `row state nibble` reads the row `HuffmanRefines.row` names. -/
theorem row_spec (st nib : U8) (hn : nib.val < 16) :
    ∃ r, huffman.row st nib = ok r ∧ r.val = row st.val nib.val := by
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
  have hi2v' : i2.val = nib.val / 4 := by rw [hi2v, Nat.shiftRight_eq_div_pow]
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
    rw [hi6v]; apply Nat.mod_eq_of_lt; simp [U8.size, U8.numBits]; omega
  obtain ⟨i7, hi7, hi7v, _⟩ := ok_of_spec (UScalar.ShiftRight_spec w i6 (by
    rw [hi6v']; simp; omega))
  simp only [lift, hi1, hi2, hw, hi6, hi7, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq, hi7v, hi6v', hwv,
    getElem_getD _ 0#u64 _ (st.val * 4 + nib.val / 4) _ hor]
  rfl

/-- `emits r` is 1 exactly when the row's next state is below 15. -/
theorem emits_spec (r : U16) :
    ∃ e, huffman.emits r = ok e ∧ e.val = if r.val % 256 < 15 then 1 else 0 := by
  unfold huffman.emits
  have hand : (r &&& 255#u16).val = r.val % 256 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod r.val 8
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
  have hle : i3.val ≤ 1 := by rw [hi3v]; have := Nat.mod_lt r.val (show 256 > 0 by decide); omega
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.sub_spec (x := 1#usize) (y := i3) (by
    simpa using hle))
  simp only [lift, hi2, hi3, he, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hev.1, hi3v]
  have := Nat.mod_lt r.val (show 256 > 0 by decide)
  split <;> simp <;> omega

/-- `padded state` decides `Padded`. -/
theorem padded_spec (st : U8) : huffman.padded st = ok (decide (Padded st.val)) := by
  unfold huffman.padded
  by_cases h4 : st < 4#u8
  · have h := (UScalar.lt_equiv _ _).1 h4
    simp only [h4, ↓reduceIte, ok.injEq]
    exact (decide_eq_true (show Padded st.val by unfold Padded; scalar_tac)).symm
  · have h := fun x => h4 ((UScalar.lt_equiv _ _).2 x)
    simp only [h4, ↓reduceIte]
    by_cases h15 : st < 15#u8
    · have h' := (UScalar.lt_equiv _ _).1 h15
      simp only [h15, ↓reduceIte, ok.injEq]
      exact (decide_eq_false (show ¬ Padded st.val by unfold Padded; scalar_tac)).symm
    · have h' := fun x => h15 ((UScalar.lt_equiv _ _).2 x)
      simp only [h15, ↓reduceIte, UScalar.lt_equiv, ok.injEq]
      exact decide_eq_decide.mpr (by unfold Padded; constructor <;> intro <;> scalar_tac)

/-- The padding error `padding` reports for an unpadded state: longer than
seven bits from state 75 on, not EOS's bits below. -/
def padErr (s : Nat) : huffman.Error := if s < 75 then .PaddingNotEos else .PaddingTooLong

theorem padErr_cases (s : Nat) : padErr s = .PaddingNotEos ∨ padErr s = .PaddingTooLong := by
  unfold padErr; split <;> simp

/-- Two states with the same bits have the same padding error. -/
theorem padErr_of_pre {s t : Nat} (hs : s < 256) (ht : t < 256) (h : pre s = pre t) :
    padErr s = padErr t := by
  have hs' := pre_long s hs
  have ht' := pre_long t ht
  rw [h] at hs'
  unfold padErr
  by_cases h1 : s < 75 <;> by_cases h2 : t < 75 <;> simp [h1, h2] <;> omega

/-- `padding state`: accepted exactly in a padded state, otherwise `padErr`. -/
theorem padding_state_spec (st : U8) :
    huffman.padding st = ok (if Padded st.val then .Ok () else .Err (padErr st.val)) := by
  unfold huffman.padding
  rw [padded_spec]
  by_cases hp : Padded st.val
  · simp [hp]
  · by_cases hl : st.val < 75
    · have h : st < 75#u8 := (UScalar.lt_equiv _ _).2 (by simpa using hl)
      simp [hp, h, padErr, hl]
    · have h : ¬ st < 75#u8 := fun x => hl (by have := (UScalar.lt_equiv _ _).1 x; simpa using this)
      simp [hp, h, padErr, hl]

/-! ## The state -/

/-- The symbols held for `next`, in order. -/
def pend (d : huffman.Decode) : List UInt8 :=
  if d.count.val = 0 then [] else if d.count.val = 1 then [oct d.first] else [oct d.first, oct d.second]

/-- A decoder that holds nothing back, has seen no EOS and has not ended,
after taking the octets `data` and decoding the symbols `out`. -/
def Ready (data out : List UInt8) (d : huffman.Decode) : Prop :=
  d.count.val = 0 ∧ d.error = false ∧ d.failed = false ∧ d.ended = false ∧
    Holds data out d.state.val

theorem new_spec : ∃ d, huffman.Decode.new = ok d ∧ Ready [] [] d :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, holds_nil⟩

theorem reset_spec (d : huffman.Decode) : huffman.Decode.reset d = huffman.Decode.new := by
  unfold huffman.Decode.reset; rfl

theorem full_spec (d : huffman.Decode) :
    huffman.Decode.Insts.Fictionet_codecParseBytewise.full d =
      ok (decide (d.count.val ≠ 0) || d.error || d.failed || d.ended) := by
  unfold huffman.Decode.Insts.Fictionet_codecParseBytewise.full
  by_cases hc : d.count.val = 0
  · have : ¬ d.count != 0#u8 := by simp; scalar_tac
    simp only [this, hc]
    cases d.error <;> simp
  · have : d.count != 0#u8 := by simp; scalar_tac
    simp [this, hc]

/-! ## `byte` -/

/-- What one coded octet leaves: either a ready-to-drain decoder with the
symbols it completed held, or EOS among its bits. -/
def ByteResult (data out : List UInt8) (d' : huffman.Decode) : Prop :=
  d'.ended = false ∧ d'.count.val ≤ 2 ∧
    ((d'.error = false ∧ d'.failed = false ∧ Holds data (out ++ pend d') d'.state.val) ∨
     (d'.error = true ∧ d'.failed = true ∧
       ∃ r more, octetsBits data = huffBits (out ++ pend d') ++ (symBits eos ++ r) ++ more))

theorem byte_bits (data out : List UInt8) (b : U8) (st : Nat)
    (h : octetsBits data = huffBits out ++ pre st) :
    octetsBits (data ++ [oct b]) =
      huffBits out ++ pre st ++ bitsOf (b.val / 16) 4 ++ bitsOf (b.val % 16) 4 := by
  rw [octetsBits_append, h, octetsBits_cons, byteBits_nibbles, oct_toNat]
  simp [octetsBits, List.append_assoc]

theorem byte_spec (data out : List UInt8) (d : huffman.Decode) (b : U8) (hd : Ready data out d) :
    ∃ d', huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d b = ok d' ∧
      ByteResult (data ++ [oct b]) out d' := by
  obtain ⟨hc, he, hf, hend, hst, hbits⟩ := hd
  have hb := byte_bits data out b d.state.val hbits
  have hfull := full_spec d
  rw [hc, he, hf, hend] at hfull
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.or_self] at hfull
  obtain ⟨n1, hn1, hn1v, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32 (by decide) (by decide))
  have h4 : (4#i32).toNat = 4 := rfl
  rw [h4, Nat.shiftRight_eq_div_pow] at hn1v
  have hbl := u8_lt b
  obtain ⟨high, hhigh, hhv⟩ := row_spec d.state n1 (by rw [hn1v]; simp; omega)
  rw [hn1v] at hhv
  simp only [Nat.reducePow] at hhv
  unfold huffman.Decode.Insts.Fictionet_codecParseBytewise.byte
  simp only [hfull, hn1, hhigh, bind_ok, Bool.false_eq_true, ↓reduceIte]
  by_cases hr : row d.state.val (b.val / 16) = 65535
  · -- EOS in the high nibble
    obtain ⟨r, hre⟩ := nibble_eos out d.state.val (b.val / 16) hst (by omega) hr
    have : high = huffman.FAIL := by rw [fail_eq]; exact UScalar.val_eq_imp _ _ (by rw [hhv, hr]; rfl)
    simp only [this, ↓reduceIte, ok.injEq, exists_eq_left']
    refine ⟨hend, by simp [hc], Or.inr ⟨rfl, rfl, r, bitsOf (b.val % 16) 4, ?_⟩⟩
    simp only [pend, hc, ↓reduceIte, List.append_nil]
    rw [hb, List.append_assoc (huffBits out), hre]
  have hgo := nibble_go out d.state.val (b.val / 16) hst (by omega) hr
  rw [← hhv] at hgo hr
  have hne : high ≠ huffman.FAIL := by
    rw [fail_eq]; intro h; apply hr; rw [h]; rfl
  simp only [hne, ↓reduceIte]
  obtain ⟨e, he_, hev⟩ := emits_spec high
  obtain ⟨i2, hi2, hi2v, _⟩ := ok_of_spec (U16.ShiftRight_IScalar_spec high 8#i32 (by decide) (by decide))
  have h8 : (8#i32).toNat = 8 := rfl
  rw [h8, Nat.shiftRight_eq_div_pow] at hi2v
  have hlo : (b &&& 15#u8).val = b.val % 16 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod b.val 4
  have hmid : (UScalar.cast .U8 high).val = high.val % 256 := cast_u8_of_u16 high
  obtain ⟨low, hlow, hlv⟩ := row_spec (UScalar.cast .U8 high) (b &&& 15#u8) (by rw [hlo]; omega)
  rw [hmid, hlo] at hlv
  simp only [lift, he_, hi2, hlow, bind_ok]
  have hmidlt : high.val % 256 < 256 := Nat.mod_lt _ (by decide)
  have hi3 : oct (UScalar.cast .U8 i2) = UInt8.ofNat (high.val / 256 % 256) := by
    simp only [oct, cast_u8_of_u16, hi2v]
  have hfirst : (UScalar.cast .U8 e).val = e.val := by
    rw [cast_u8_of_usize_small e (by rw [hev]; split <;> omega)]
  -- the symbols the high nibble completed
  have hp1 : ∀ d' : huffman.Decode, d'.count = UScalar.cast .U8 e → d'.first = UScalar.cast .U8 i2 →
      pend d' = emitted high.val := by
    intro d' h1 h2
    simp only [pend, emitted, h1, h2, hfirst, hev, hi3]
    by_cases hh : high.val % 256 < 15 <;> simp [hh]
  have hbits := hb
  rw [hgo] at hbits
  by_cases hr2 : row (high.val % 256) (b.val % 16) = 65535
  · -- EOS in the low nibble
    obtain ⟨r2, hre2⟩ := nibble_eos (out ++ emitted high.val) (high.val % 256) (b.val % 16)
      hmidlt (by omega) hr2
    have : low = huffman.FAIL := by rw [fail_eq]; exact UScalar.val_eq_imp _ _ (by rw [hlv, hr2]; rfl)
    simp only [this, ↓reduceIte, ok.injEq, exists_eq_left']
    refine ⟨hend, by simp only; rw [hfirst, hev]; split <;> omega, Or.inr ⟨rfl, rfl, r2, [], ?_⟩⟩
    rw [hp1 _ rfl rfl, hbits, List.append_assoc (huffBits _), hre2, List.append_nil]
  -- the low nibble completes no EOS
  have hgo2 := nibble_go (out ++ emitted high.val) (high.val % 256) (b.val % 16) hmidlt (by omega) hr2
  rw [← hlv] at hgo2 hr2
  have hne2 : low ≠ huffman.FAIL := by
    rw [fail_eq]; intro h; apply hr2; rw [h]; rfl
  simp only [hne2, ↓reduceIte]
  obtain ⟨e2, he2, he2v⟩ := emits_spec low
  obtain ⟨j2, hj2, hj2v, _⟩ := ok_of_spec (U16.ShiftRight_IScalar_spec low 8#i32 (by decide) (by decide))
  rw [h8, Nat.shiftRight_eq_div_pow] at hj2v
  have hj3 : oct (UScalar.cast .U8 j2) = UInt8.ofNat (low.val / 256 % 256) := by
    simp only [oct, cast_u8_of_u16, hj2v]
  have hsecond : (UScalar.cast .U8 e2).val = e2.val := by
    rw [cast_u8_of_usize_small e2 (by rw [he2v]; split <;> omega)]
  obtain ⟨c, hcadd, hcv⟩ := ok_of_spec (U8.add_spec (x := UScalar.cast .U8 e) (y := UScalar.cast .U8 e2)
    (by rw [hfirst, hsecond, hev, he2v]; split <;> split <;> simp <;> scalar_tac))
  have hcount : c.val = e.val + e2.val := by rw [hcv, hfirst, hsecond]
  have hfin : Holds (data ++ [oct b]) (out ++ (emitted high.val ++ emitted low.val))
      (UScalar.cast .U8 low).val := by
    refine ⟨u8_lt _, ?_⟩
    rw [cast_u8_of_u16, hbits, hgo2, List.append_assoc]
  by_cases h0 : UScalar.cast .U8 e = 0#u8
  · have he0 : e.val = 0 := by rw [← hfirst, h0]; rfl
    have hhs : ¬ high.val % 256 < 15 := by rw [hev] at he0; split at he0 <;> simp_all
    simp only [hj2, bind_ok, he2, hcadd]
    simp only [h0, ↓reduceIte, bind_ok]
    refine ⟨⟨UScalar.cast .U8 low, UScalar.cast .U8 j2, d.second, c, d.error, d.failed, d.ended⟩,
      rfl, hend, by rw [hcount, he0, he2v]; split <;> omega, Or.inl ⟨he, hf, ?_⟩⟩
    have hp : ∀ d' : huffman.Decode, d'.count = c → d'.first = UScalar.cast .U8 j2 →
        pend d' = emitted high.val ++ emitted low.val := by
      intro d' h1 h2
      simp only [pend, emitted, hhs, ↓reduceIte, List.nil_append, h1, h2, hcount, he0, he2v, hj3]
      by_cases hh : low.val % 256 < 15 <;> simp [hh]
    rw [hp _ rfl rfl]
    exact hfin
  · have he1 : e.val = 1 := by
      rw [hev]; split
      · rfl
      · exfalso; apply h0; apply UScalar.val_eq_imp; rw [hfirst, hev]; simp_all
    have hhs : high.val % 256 < 15 := by rw [hev] at he1; split at he1 <;> simp_all
    simp only [hj2, bind_ok, he2, hcadd]
    simp only [h0, ↓reduceIte, bind_ok]
    refine ⟨⟨UScalar.cast .U8 low, UScalar.cast .U8 i2, UScalar.cast .U8 j2, c, d.error, d.failed,
      d.ended⟩, rfl, hend, by rw [hcount, he1, he2v]; split <;> omega, Or.inl ⟨he, hf, ?_⟩⟩
    have hp : ∀ d' : huffman.Decode, d'.count = c → d'.first = UScalar.cast .U8 i2 →
        d'.second = UScalar.cast .U8 j2 → pend d' = emitted high.val ++ emitted low.val := by
      intro d' h1 h2 h3
      simp only [pend, emitted, hhs, ↓reduceIte, h1, h2, h3, hcount, he1, he2v, hj3, hi3]
      by_cases hh : low.val % 256 < 15 <;> simp [hh]
    rw [hp _ rfl rfl rfl]
    exact hfin

/-! ## `next` and `end` -/

theorem next_spec (d : huffman.Decode) (hc : d.count.val ≤ 2) :
    ∃ r d', huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (r, d') ∧
      d'.state = d.state ∧ d'.failed = d.failed ∧ d'.ended = d.ended ∧
      ((d.count.val ≠ 0 ∧ r = some (.Ok d.first) ∧ d'.count.val + 1 = d.count.val ∧
          pend d = oct d.first :: pend d' ∧ d'.error = d.error) ∨
        (d.count.val = 0 ∧ d.error = true ∧ r = some (.Err .Code) ∧ d'.count.val = 0 ∧
          d'.error = false) ∨
        (d.count.val = 0 ∧ d.error = false ∧ r = none ∧ d' = d)) := by
  unfold huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next
  by_cases h0 : d.count.val = 0
  · have : ¬ d.count != 0#u8 := by simp; scalar_tac
    simp only [this]
    cases hE : d.error
    · exact ⟨_, _, rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩)⟩
    · exact ⟨_, _, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨h0, rfl, rfl, h0, rfl⟩)⟩
  · have : d.count != 0#u8 := by simp; scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨c, hcs, hcv⟩ := ok_of_spec (U8.sub_spec (x := d.count) (y := 1#u8) (by simp; omega))
    simp only [hcs, bind_ok]
    refine ⟨_, _, rfl, rfl, rfl, rfl, Or.inl ⟨h0, rfl, by simp only; rw [hcv.1]; simp; omega, ?_, rfl⟩⟩
    simp only [pend, hcv.1]
    have : (1#u8).val = 1 := rfl
    rw [this]
    rcases (show d.count.val = 1 ∨ d.count.val = 2 by omega) with h | h <;> simp [h]

/-- A drain either stops, reports EOS, or removes one pending symbol. This
holds even for an arbitrary machine count, so a caller's drain-loop bound
does not assume a successfully validated header or a ready decoder. -/
theorem next_progress (d : huffman.Decode) :
    ∃ output after, huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (output, after) ∧
      ((output = some (.Ok d.first) ∧ after.count.val + 1 = d.count.val) ∨
        (output = some (.Err .Code) ∧ d.count.val = 0) ∨
        (output = none ∧ d.count.val = 0)) := by
  unfold huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next
  by_cases zero : d.count.val = 0
  · have guard : ¬ d.count != 0#u8 := by simp; scalar_tac
    simp only [guard]
    cases d.error
    · exact ⟨_, _, rfl, .inr (.inr ⟨rfl, zero⟩)⟩
    · exact ⟨_, _, rfl, .inr (.inl ⟨rfl, zero⟩)⟩
  · have guard : d.count != 0#u8 := by simp; scalar_tac
    simp only [guard, ↓reduceIte]
    obtain ⟨count, executes, value⟩ := ok_of_spec
      (U8.sub_spec (x := d.count) (y := 1#u8) (by simp; omega))
    simp only [executes, bind_ok]
    refine ⟨_, _, rfl, .inl ⟨rfl, ?_⟩⟩
    simp only
    rw [value.1]
    simp
    omega

/-- `end` on a ready decoder accepts exactly in a padded state. -/
theorem end_spec (data out : List UInt8) (d : huffman.Decode) (hd : Ready data out d) :
    ∃ d', huffman.Decode.end d =
      ok (if Padded d.state.val then .Ok () else .Err (padErr d.state.val), d') := by
  obtain ⟨_, _, hf, _, _⟩ := hd
  unfold huffman.Decode.end
  simp only [hf, padding_state_spec, Bool.false_eq_true, ↓reduceIte, bind_ok]
  by_cases hp : Padded d.state.val <;> simp [hp]

end HuffmanRefines
