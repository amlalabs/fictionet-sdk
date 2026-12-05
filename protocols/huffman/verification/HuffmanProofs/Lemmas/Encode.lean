module

public import HuffmanProofs.Lemmas.Length

@[expose] public section

open Aeneas Aeneas.Std Result Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

/-- Bits of emitted octets, in transmission order. -/
def outBits (l : List U8) : Bits := octetsBits (l.map oct)

theorem outBits_append (a b : List U8) : outBits (a ++ b) = outBits a ++ outBits b := by
  simp [outBits, octetsBits_append]

theorem outBits_single (x : U8) : outBits [x] = bitsOf x.val 8 := by
  simp [outBits, octetsBits, byteBits, oct_toNat]

def plainOf (s : Slice U8) : List UInt8 := s.val.map oct


/-- Already emitted bits, pending low bits, and the codewords still to read. -/
def Coded (before : Bits) (whole : List UInt8) (rest : Slice U8) (p n : Nat) : Prop :=
  before ++ bitsOf p n ++ huffBits (plainOf rest) = huffBits whole

def Ended (before : Bits) (whole : List UInt8) (rest : Slice U8) (n : Nat) : Prop :=
  rest.length = 0 ∧ n = 0 ∧ before = target whole

def EncState (before : Bits) (whole : List UInt8) (rest : Slice U8) (p n : Nat) : Prop :=
  (Coded before whole rest p n ∧ n < 32) ∨ Ended before whole rest n

theorem codes_match : ∀ n : Fin 256,
    (huffman.CODES.val[n.val]'(by simp)).val =
      (codeTable.getD n.val (0, 0)).1 := by decide +kernel

theorem codes_at (x : U8) :
    ∃ c, Array.index_usize huffman.CODES (UScalar.cast .Usize x) = ok c ∧
      c.val = (code (octetSym (oct x))).1 := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec huffman.CODES
    (UScalar.cast .Usize x) (by rw [cast_usize_of_u8]; simp [Array.length]; exact u8_lt x))
  refine ⟨c, hc, ?_⟩
  rw [hcv]
  simp only [cast_usize_of_u8]
  have he : code (octetSym (oct x)) = codeTable.getD x.val (0, 0) := by
    simp only [code, octetSym, oct_toNat]
  rw [he]
  exact codes_match ⟨x.val, u8_lt x⟩

theorem length_bounds (x : U8) : 5 ≤ (code (octetSym (oct x))).2 ∧
    (code (octetSym (oct x))).2 ≤ 30 := by
  have h : ∀ n : Fin 256, 5 ≤ (codeTable.getD n.val (0, 0)).2 ∧
      (codeTable.getD n.val (0, 0)).2 ≤ 30 := by decide +kernel
  simpa only [code, octetSym, oct_toNat] using h ⟨x.val, u8_lt x⟩


theorem shifted_bits (p : U64) (n : U32) (x : U8) (l : U8) (c : U32)
    (hl : l.val = (code (octetSym (oct x))).2)
    (hc : c.val = (code (octetSym (oct x))).1) (hn : n.val ≤ 31) :
    ∃ q m, p <<< UScalar.cast .U32 l = ok q ∧ n + UScalar.cast .U32 l = ok m ∧
      m.val = n.val + (code (octetSym (oct x))).2 ∧
      bitsOf (q ||| UScalar.cast .U64 c).val m.val =
        bitsOf p.val n.val ++ symBits (octetSym (oct x)) := by
  have hb := length_bounds x
  have hcl := code_lt (octetSym (oct x))
  have hlv : (UScalar.cast .U32 l).val = l.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := l.hmax; simp at *; omega)
  have hcv : (UScalar.cast .U64 c).val = c.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := c.hmax; simp at *; omega)
  obtain ⟨q, hq, hqv, _⟩ := ok_of_spec (U64.ShiftLeft_spec p (UScalar.cast .U32 l)
    (by rw [hlv, hl]; omega))
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (U32.add_spec (x := n) (y := UScalar.cast .U32 l)
    (by rw [hlv, hl]; scalar_tac))
  have hm' : m.val = n.val + (code (octetSym (oct x))).2 := by rw [hmv, hlv, hl]
  refine ⟨q, m, hq, hm, hm', ?_⟩
  rw [hm', UScalar.val_or, hqv, hlv, hcv, hl, hc]
  simp only [U64.size, U64.numBits, UScalarTy.numBits]
  have he : (p.val <<< (code (octetSym (oct x))).2) % 2 ^ 64 |||
      (code (octetSym (oct x))).1 =
      ((p.val <<< (code (octetSym (oct x))).2) ||| (code (octetSym (oct x))).1) % 2 ^ 64 := by
    rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcl
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [he, bits_mod_le _ _ _ (by omega), ← Nat.shiftLeft_add_eq_or_of_lt hcl,
    Nat.shiftLeft_eq, bitsOf_join _ _ _ _ hcl]
  rfl

/-- The slice's first octet and its exact remaining suffix. -/
theorem first_rest (s : Slice U8) (h : 0 < s.length) :
    ∃ x rest, Slice.index_usize s 0#usize = ok x ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        s ⟨1#usize⟩ = ok rest ∧
      rest.val = s.val.drop 1 ∧ rest.length + 1 = s.length ∧
      huffBits (plainOf s) = symBits (octetSym (oct x)) ++ huffBits (plainOf rest) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s 0#usize h)
  obtain ⟨rest, hr, hrv, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ s (by scalar_tac))
  change rest.val = s.val.drop 1 at hrv
  refine ⟨x, rest, hx, hr, hrv, ?_, ?_⟩
  · change rest.val.length + 1 = s.val.length
    rw [hrv, List.length_drop]
    have hh : 0 < s.val.length := h
    omega
  · cases hs : s.val with
    | nil => simp [hs] at h
    | cons b bs =>
      have he : x = b := by simpa [hs] using hxv
      simp [plainOf, hrv, hs, he, huffBits, symsBits]

theorem fill_loop_spec (before : Bits) (whole : List UInt8) (s : Slice U8) (p : U64) (n : U32)
    (hn : n.val ≤ 37) (hc : Coded before whole s p.val n.val) :
    ∃ s' p' n', huffman.Encode.fill_loop s p n = ok (s', p', n') ∧
      n'.val ≤ 37 ∧ Coded before whole s' p'.val n'.val ∧
      (s'.length = 0 ∨ 8 ≤ n'.val) ∧
      (s.length = 0 → s' = s ∧ p' = p ∧ n' = n) := by
  rw [huffman.Encode.fill_loop]
  by_cases h8 : n.val < 8
  · have : n < 8#u32 := by scalar_tac
    simp only [this, ↓reduceIte, core.slice.Slice.is_empty, bind_ok]
    by_cases he : s.length = 0
    · simp only [he]
      exact ⟨s, p, n, rfl, hn, hc, Or.inl he, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · simp only [he]
      obtain ⟨x, rest, hx, hr, _, hrl, hbits⟩ := first_rest s (by omega)
      obtain ⟨l, hl, hlv⟩ := length_at x
      obtain ⟨c, hcode, hcv⟩ := codes_at x
      obtain ⟨q, m, hq, hm, hmv, hpush⟩ := shifted_bits p n x l c hlv hcv (by omega)
      simp only [hx, lift, hl, hq, hcode, hm, hr, bind_ok]
      have hc1 : Coded before whole rest (q ||| UScalar.cast .U64 c).val m.val := by
        unfold Coded at hc ⊢
        rw [hpush]
        simpa only [hbits, List.append_assoc] using hc
      have hn1 : m.val ≤ 37 := by have := length_bounds x; omega
      obtain ⟨s', p', n', hh, h1, h2, h3, _⟩ :=
        fill_loop_spec before whole rest (q ||| UScalar.cast .U64 c) m hn1 hc1
      exact ⟨s', p', n', hh, h1, h2, h3, fun h => False.elim h⟩
  · have : ¬ n < 8#u32 := by scalar_tac
    simp only [this, ↓reduceIte]
    exact ⟨s, p, n, rfl, hn, hc, Or.inr (by omega), fun _ => ⟨rfl, rfl, rfl⟩⟩
termination_by s.length
decreasing_by simp_wf; simp only [Slice.length] at *; omega

theorem fill_spec (before : Bits) (whole : List UInt8) (e : huffman.Encode)
    (hn : e.bits.val ≤ 37) (hc : Coded before whole e.rest e.pending.val e.bits.val) :
    ∃ e', huffman.Encode.fill e = ok e' ∧ e'.bits.val ≤ 37 ∧
      Coded before whole e'.rest e'.pending.val e'.bits.val ∧
      (e'.rest.length = 0 ∨ 8 ≤ e'.bits.val) ∧ (e.rest.length = 0 → e' = e) := by
  obtain ⟨s', p', n', h, hn', hc', hstop, hempty⟩ :=
    fill_loop_spec before whole e.rest e.pending e.bits hn hc
  unfold huffman.Encode.fill
  simp only [h, bind_ok]
  refine ⟨_, rfl, hn', hc', hstop, ?_⟩
  intro he
  obtain ⟨rfl, rfl, rfl⟩ := hempty he
  rfl


theorem take_set4 (l : List U8) (w : Nat) (a b c d : U8) (h : w + 3 < l.length) :
    ((((l.set w a).set (w + 1) b).set (w + 2) c).set (w + 3) d).take (w + 4) =
      l.take w ++ [a, b, c, d] := by
  rw [show w + 4 = (w + 3) + 1 by omega, take_set_succ _ _ _ (by simp; omega),
    take_set_succ _ _ _ (by simp; omega), take_set_succ _ _ _ (by simp; omega),
    take_set_succ _ _ _ (by omega)]
  simp

theorem update_eq {α : Type} (v : Slice α) (i : Usize) (x : α) (h : i.val < v.length) :
    v.update i x = ok (v.set i x) := by
  obtain ⟨nv, hnv, hv⟩ := ok_of_spec (Slice.update_spec v i x h)
  rw [hnv, hv]

/-- Four octets of a word written from position `w`: the bits of the word. -/
theorem write_word (out : Slice U8) (w : Usize) (word : U32) (hw : w.val + 3 < out.length) :
    ∃ s1 : Slice U8, (∀ {β : Type} (k : Slice U8 → Result β), (do
        let i9 ← word >>> 24#i32
        let out1 ← Slice.update out w (UScalar.cast .U8 i9)
        let i11 ← word >>> 16#i32
        let i12 ← w + 1#usize
        let out2 ← Slice.update out1 i12 (UScalar.cast .U8 i11)
        let i14 ← word >>> 8#i32
        let i15 ← w + 2#usize
        let out3 ← Slice.update out2 i15 (UScalar.cast .U8 i14)
        let i17 ← w + 3#usize
        let s1 ← Slice.update out3 i17 (UScalar.cast .U8 word)
        k s1) = k s1) ∧
      s1.length = out.length ∧
      outBits (s1.val.take (w.val + 4)) = outBits (out.val.take w.val) ++ bitsOf word.val 32 := by
  have hw' : w.val + 3 < out.val.length := hw
  obtain ⟨i9, hi9, hi9v, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec word 24#i32 (by decide) (by decide))
  obtain ⟨i11, hi11, hi11v, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec word 16#i32 (by decide) (by decide))
  obtain ⟨i14, hi14, hi14v, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec word 8#i32 (by decide) (by decide))
  obtain ⟨i12, hi12, hi12v⟩ := ok_of_spec (Usize.add_spec (x := w) (y := 1#usize) (by scalar_tac))
  obtain ⟨i15, hi15, hi15v⟩ := ok_of_spec (Usize.add_spec (x := w) (y := 2#usize) (by scalar_tac))
  obtain ⟨i17, hi17, hi17v⟩ := ok_of_spec (Usize.add_spec (x := w) (y := 3#usize) (by scalar_tac))
  have e1 : i12.val = w.val + 1 := by rw [hi12v]; rfl
  have e2 : i15.val = w.val + 2 := by rw [hi15v]; rfl
  have e3 : i17.val = w.val + 3 := by rw [hi17v]; rfl
  have h0 : w.val < out.length := by omega
  have h1 : i12.val < (out.set w (UScalar.cast .U8 i9)).length := by rw [e1]; simp; omega
  have h2 : i15.val < ((out.set w (UScalar.cast .U8 i9)).set i12 (UScalar.cast .U8 i11)).length := by
    rw [e2]; simp; omega
  have h3 : i17.val < (((out.set w (UScalar.cast .U8 i9)).set i12 (UScalar.cast .U8 i11)).set i15
      (UScalar.cast .U8 i14)).length := by rw [e3]; simp; omega
  refine ⟨(((out.set w (UScalar.cast .U8 i9)).set i12 (UScalar.cast .U8 i11)).set i15
      (UScalar.cast .U8 i14)).set i17 (UScalar.cast .U8 word), ?_, by simp, ?_⟩
  · intro β k
    simp only [hi9, hi11, hi14, hi12, hi15, hi17, bind_ok, update_eq _ _ _ h0, update_eq _ _ _ h1,
      update_eq _ _ _ h2, update_eq _ _ _ h3]
  simp only [Slice.set_val_eq, e1, e2, e3]
  rw [take_set4 _ _ _ _ _ _ (by omega), outBits_append, word_bits]
  have h8 : ∀ (v : U32), (UScalar.cast .U8 v).val = v.val % 256 := fun v => by
    rw [UScalar.cast_val_eq]; rfl
  simp only [outBits, List.map_cons, List.map_nil, octetsBits, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, byteBits, oct_toNat, h8, hi9v, hi11v, hi14v]
  simp [Nat.shiftRight_eq_div_pow, List.append_assoc]

theorem words_loop_spec (before : Bits) (whole : List UInt8) (out : Slice U8)
    (w : Usize) (s : Slice U8) (p : U64) (n : U32)
    (hw : w.val ≤ out.length) (hn : n.val < 32)
    (hc : Coded (before ++ outBits (out.val.take w.val)) whole s p.val n.val) :
    ∃ out' w' s' p' n', huffman.Encode.words_loop out w s p n = ok (out', w', s', p', n') ∧
      out'.length = out.length ∧ w'.val ≤ out.length ∧ n'.val < 32 ∧
      Coded (before ++ outBits (out'.val.take w'.val)) whole s' p'.val n'.val := by
  rw [huffman.Encode.words_loop]
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases he : s.length = 0
  · simp only [he]
    exact ⟨out, w, s, p, n, rfl, rfl, hw, hn, hc⟩
  · simp only [he]
    obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (Usize.sub_spec
      (x := Slice.len out) (y := w) (by rw [Slice.len_val]; exact hw))
    rw [Slice.len_val] at hroomv
    have hroomv' := hroomv.1
    simp only [hroom, bind_ok]
    by_cases hr : room.val < 4
    · have : room < 4#usize := by scalar_tac
      simp only [this, ↓reduceIte]
      exact ⟨out, w, s, p, n, rfl, rfl, hw, hn, hc⟩
    · have : ¬ room < 4#usize := by scalar_tac
      simp only [this, ↓reduceIte]
      obtain ⟨x, rest, hx, hrest, _, hrl, hbits⟩ := first_rest s (by omega)
      obtain ⟨l, hl, hlv⟩ := length_at x
      obtain ⟨c, hcode, hcv⟩ := codes_at x
      obtain ⟨q, m, hq, hm, hmv, hpush⟩ := shifted_bits p n x l c hlv hcv (by omega)
      simp only [hx, lift, hl, hq, hcode, hm, hrest, bind_ok]
      set p1 := q ||| UScalar.cast .U64 c
      have hc1 : Coded (before ++ outBits (out.val.take w.val)) whole rest p1.val m.val := by
        unfold Coded at hc ⊢
        rw [hpush]
        simpa only [hbits, List.append_assoc] using hc
      have hlen := length_bounds x
      by_cases hfull : 32 ≤ m.val
      · have : m ≥ 32#u32 := by scalar_tac
        simp only [this, ↓reduceIte]
        obtain ⟨n2, hn2, hn2v⟩ := ok_of_spec (U32.sub_spec (x := m) (y := 32#u32) (by scalar_tac))
        have hn2' : n2.val = m.val - 32 := by rw [hn2v.1]; rfl
        obtain ⟨shifted, hshifted, hshiftedv, _⟩ :=
          ok_of_spec (U64.ShiftRight_spec p1 n2 (by omega))
        have hwbits : bitsOf (UScalar.cast .U32 shifted).val 32 =
            bitsOf (p1.val / 2 ^ n2.val) 32 := by
          rw [UScalar.cast_val_eq]
          change bitsOf (shifted.val % 2 ^ 32) 32 = _
          rw [bitsOf_mod, hshiftedv, Nat.shiftRight_eq_div_pow]
        have hsplit : bitsOf p1.val m.val =
            bitsOf (UScalar.cast .U32 shifted).val 32 ++ bitsOf p1.val n2.val := by
          rw [show m.val = 32 + n2.val by omega, bitsOf_add, hwbits]
        obtain ⟨out1, hout1, hout1l, hout1b⟩ :=
          write_word out w (UScalar.cast .U32 shifted) (by omega)
        obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := w) (y := 4#usize) (by scalar_tac))
        have hw1' : w1.val = w.val + 4 := by rw [hw1v]; rfl
        simp only [hn2, hshifted, bind_ok, hout1, hw1]
        have hc2 : Coded (before ++ outBits (out1.val.take w1.val)) whole rest p1.val n2.val := by
          unfold Coded at hc1 ⊢
          rw [hw1', hout1b]
          rw [hsplit] at hc1
          simpa only [List.append_assoc] using hc1
        obtain ⟨out', w', s', p', n', hrec, h1, h2, h3, h4⟩ :=
          words_loop_spec before whole out1 w1 rest p1 n2 (by rw [hw1', hout1l]; omega) (by omega) hc2
        exact ⟨out', w', s', p', n', hrec, h1.trans hout1l, by rw [← hout1l]; exact h2, h3, h4⟩
      · have : ¬ m ≥ 32#u32 := by scalar_tac
        simp only [this, ↓reduceIte]
        exact words_loop_spec before whole out w rest p1 m hw (by omega) hc1
termination_by s.length
decreasing_by all_goals (simp_wf; simp only [Slice.length] at *; omega)

theorem words_spec (before : Bits) (whole : List UInt8) (e : huffman.Encode) (out : Slice U8)
    (hn : e.bits.val < 32) (hc : Coded before whole e.rest e.pending.val e.bits.val) :
    ∃ w e' out', huffman.Encode.words e out = ok (w, e', out') ∧
      out'.length = out.length ∧ w.val ≤ out.length ∧ e'.bits.val < 32 ∧
      Coded (before ++ outBits (out'.val.take w.val)) whole e'.rest e'.pending.val e'.bits.val := by
  have hc0 : Coded (before ++ outBits (out.val.take (0#usize).val)) whole e.rest e.pending.val e.bits.val := by
    simpa [outBits, octetsBits] using hc
  obtain ⟨out', w', s', p', n', h, h1, h2, h3, h4⟩ :=
    words_loop_spec before whole out 0#usize e.rest e.pending e.bits (by simp) hn hc0
  unfold huffman.Encode.words
  by_cases hr : out.length < 4
  · have : Slice.len out < 4#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    exact ⟨0#usize, e, out, rfl, rfl, by simp, hn, hc0⟩
  · have : ¬ Slice.len out < 4#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    by_cases hs : e.rest.length < 8
    · have : Slice.len e.rest < 8#usize := by scalar_tac
      simp only [this, ↓reduceIte]
      exact ⟨0#usize, e, out, rfl, rfl, by simp, hn, hc0⟩
    · have : ¬ Slice.len e.rest < 8#usize := by scalar_tac
      simp only [this, ↓reduceIte, h, bind_ok]
      exact ⟨w', _, out', rfl, h1, h2, h3, h4⟩


theorem padding_spec (p : U64) (n : U32) (hn : 0 < n.val ∧ n.val < 8) :
    ∃ k q ones, 8#u32 - n = ok k ∧ p <<< k = ok q ∧ 255#u8 >>> n = ok ones ∧
      bitsOf (UScalar.cast .U8 q ||| ones).val 8 =
        bitsOf p.val n.val ++ (symBits eos).take (8 - n.val) := by
  obtain ⟨k, hk, hkv⟩ := ok_of_spec (U32.sub_spec (x := 8#u32) (y := n) (by scalar_tac))
  have hk' : k.val = 8 - n.val := by rw [hkv.1]; rfl
  obtain ⟨q, hq, hqv, _⟩ := ok_of_spec (U64.ShiftLeft_spec p k (by omega))
  obtain ⟨ones, ho, hov, _⟩ := ok_of_spec (U8.ShiftRight_spec 255#u8 n (by omega))
  have hq' : (UScalar.cast .U8 q).val = p.val % 2 ^ n.val * 2 ^ (8 - n.val) := by
    rw [UScalar.cast_val_eq, hqv, hk', Nat.shiftLeft_eq]
    simp only [U64.size, U64.numBits, UScalarTy.numBits]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
    have hp : 2 ^ 8 = 2 ^ n.val * 2 ^ (8 - n.val) := by
      rw [← Nat.pow_add, show n.val + (8 - n.val) = 8 by omega]
    rw [hp, Nat.mul_mod_mul_right]
  have ho' : ones.val = 2 ^ (8 - n.val) - 1 := by
    rw [hov, show (255#u8).val = 255 from rfl, ones_shift _ hn.2]
  have hlow : 2 ^ (8 - n.val) - 1 < 2 ^ (8 - n.val) := by
    have := Nat.one_le_two_pow (n := 8 - n.val); omega
  refine ⟨k, q, ones, hk, hq, ho, ?_⟩
  rw [UScalar.val_or, hq', ho', ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hlow, Nat.shiftLeft_eq]
  have hj := bitsOf_join (p.val % 2 ^ n.val) (2 ^ (8 - n.val) - 1) n.val (8 - n.val) hlow
  rw [show n.val + (8 - n.val) = 8 by omega] at hj
  rw [hj, bitsOf_mod, eos_take _ (by omega)]

def OctInv (before : Bits) (whole : List UInt8) (s : Slice U8) (p n w room : Nat) : Prop :=
  (Coded before whole s p n ∧ n ≤ 37 ∧ (32 ≤ n → w < room)) ∨ Ended before whole s n

theorem update_take (out : Slice U8) (w : Usize) (x : U8) (h : w.val < out.length) :
    (out.set w x).val.take (w.val + 1) = out.val.take w.val ++ [x] := by
  rw [Slice.set_val_eq]; exact take_set_succ _ _ _ h

theorem fill_state (before : Bits) (whole : List UInt8) (e : huffman.Encode) (w room : Nat)
    (hi : OctInv before whole e.rest e.pending.val e.bits.val w room) :
    ∃ e', huffman.Encode.fill e = ok e' ∧ e'.bits.val ≤ 37 ∧
      (Coded before whole e'.rest e'.pending.val e'.bits.val ∨ Ended before whole e'.rest e'.bits.val) ∧
      (e'.rest.length = 0 ∨ 8 ≤ e'.bits.val) := by
  rcases hi with ⟨hc, hn, _⟩ | hend
  · obtain ⟨e', h, h1, h2, h3, _⟩ := fill_spec before whole e hn hc
    exact ⟨e', h, h1, Or.inl h2, h3⟩
  · have hend' := hend
    obtain ⟨he, hn, _⟩ := hend
    have hc : Coded [] [] e.rest e.pending.val e.bits.val := by
      have hr : e.rest.val = [] := List.eq_nil_of_length_eq_zero he
      simp [Coded, plainOf, hn, hr, bitsOf, huffBits, symsBits]
    obtain ⟨e', h, _, _, _, hz⟩ := fill_spec [] [] e (by omega) hc
    have he' := hz he
    subst e'
    exact ⟨e, h, by omega, Or.inr hend', Or.inl he⟩

theorem octets_loop_spec (before : Bits) (hb8 : before.length % 8 = 0) (whole : List UInt8)
    (s : Slice U8) (p : U64) (n : U32) (out : Slice U8) (w : Usize)
    (hw : w.val ≤ out.length)
    (hi : OctInv (before ++ outBits (out.val.take w.val)) whole s p.val n.val w.val out.length) :
    ∃ s' p' n' out' w', huffman.Encode.octets_loop s p n out w = ok (s', p', n', out', w') ∧
      out'.length = out.length ∧ w'.val ≤ out.length ∧
      EncState (before ++ outBits (out'.val.take w'.val)) whole s' p'.val n'.val ∧
      (w'.val = out.length ∨ (s'.length = 0 ∧ n'.val = 0)) := by
  rw [huffman.Encode.octets_loop]
  by_cases hr : w.val < out.length
  · have : w < Slice.len out := by scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨e, hfill, hn, hstate, hstop⟩ :=
      fill_state (before ++ outBits (out.val.take w.val)) whole ⟨s, p, n⟩ w.val out.length hi
    simp only [hfill, bind_ok]
    by_cases hz : e.bits.val = 0
    · have : e.bits = 0#u32 := UScalar.val_eq_imp _ _ hz
      simp only [this, ↓reduceIte]
      refine ⟨e.rest, e.pending, 0#u32, out, w, rfl, rfl, hw, ?_, Or.inr ?_⟩
      · rcases hstate with hc | he
        · exact Or.inl ⟨by simpa only [this] using hc, by decide⟩
        · exact Or.inr (by simpa only [this] using he)
      · exact ⟨by rcases hstop with h | h <;> omega, rfl⟩
    · have : ¬ e.bits = 0#u32 := by intro h; rw [h] at hz; exact hz rfl
      simp only [this, ↓reduceIte]
      have hc : Coded (before ++ outBits (out.val.take w.val)) whole e.rest e.pending.val e.bits.val := by
        rcases hstate with h | ⟨_, hn0, _⟩
        · exact h
        · contradiction
      obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := w) (y := 1#usize) (by scalar_tac))
      have hw1' : w1.val = w.val + 1 := by rw [hw1v]; rfl
      by_cases h8 : 8 ≤ e.bits.val
      · have : e.bits ≥ 8#u32 := by scalar_tac
        simp only [this, ↓reduceIte]
        obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (U32.sub_spec (x := e.bits) (y := 8#u32) (by scalar_tac))
        have hn1' : n1.val = e.bits.val - 8 := by rw [hn1v.1]; rfl
        obtain ⟨q, hq, hqv, _⟩ := ok_of_spec (U64.ShiftRight_spec e.pending n1 (by omega))
        have hbyte : bitsOf (UScalar.cast .U8 q).val 8 = bitsOf (e.pending.val / 2 ^ n1.val) 8 := by
          rw [UScalar.cast_val_eq]
          change bitsOf (q.val % 2 ^ 8) 8 = _
          rw [bitsOf_mod, hqv, Nat.shiftRight_eq_div_pow]
        simp only [hn1, hq, lift, update_eq _ _ _ hr, bind_ok, hw1]
        have hc1 : Coded
            (before ++ outBits ((out.set w (UScalar.cast .U8 q)).val.take w1.val))
            whole e.rest e.pending.val n1.val := by
          unfold Coded at hc ⊢
          rw [hw1', update_take _ _ _ hr, outBits_append, outBits_single, hbyte]
          rw [show e.bits.val = 8 + n1.val by omega, bitsOf_add] at hc
          simpa only [List.append_assoc] using hc
        obtain ⟨s', p', n', out', w', hrec, h1, h2, h3, h4⟩ :=
          octets_loop_spec before hb8 whole e.rest e.pending n1 (out.set w (UScalar.cast .U8 q)) w1
            (by rw [hw1']; simp; omega) (Or.inl ⟨hc1, by omega, by omega⟩)
        simp only [Slice.set_length] at h1 h2 h4
        exact ⟨s', p', n', out', w', hrec, h1, h2, h3, h4⟩
      · have : ¬ e.bits ≥ 8#u32 := by scalar_tac
        simp only [this, ↓reduceIte]
        have he : e.rest.length = 0 := by rcases hstop with h | h <;> omega
        have her : e.rest.val = [] := List.eq_nil_of_length_eq_zero he
        obtain ⟨k, q, ones, hk, hq, ho, hpad⟩ := padding_spec e.pending e.bits (by omega)
        simp only [hk, hq, ho, lift, update_eq _ _ _ hr, bind_ok, hw1]
        have hc' : before ++ outBits (out.val.take w.val) ++ bitsOf e.pending.val e.bits.val = huffBits whole := by
          simpa [Coded, plainOf, her, huffBits, symsBits] using hc
        have hlen : (before ++ outBits (out.val.take w.val)).length % 8 = 0 := by
          simp [outBits, length_octetsBits]; omega
        have hpadlen : padLen (huffBits whole).length = 8 - e.bits.val := by
          rw [← hc', List.length_append, length_bitsOf]
          unfold padLen; omega
        have hend : Ended
            (before ++ outBits ((out.set w (UScalar.cast .U8 q ||| ones)).val.take w1.val)) whole e.rest 0 := by
          refine ⟨he, rfl, ?_⟩
          rw [hw1', update_take _ _ _ hr, outBits_append, outBits_single, hpad,
            Facts.target, hpadlen, ← hc']
          simp only [List.append_assoc]
        obtain ⟨s', p', n', out', w', hrec, h1, h2, h3, h4⟩ :=
          octets_loop_spec before hb8 whole e.rest e.pending 0#u32
            (out.set w (UScalar.cast .U8 q ||| ones)) w1 (by rw [hw1']; simp; omega) (Or.inr hend)
        simp only [Slice.set_length] at h1 h2 h4
        exact ⟨s', p', n', out', w', hrec, h1, h2, h3, h4⟩
  · have : ¬ w < Slice.len out := by scalar_tac
    simp only [this, ↓reduceIte]
    refine ⟨s, p, n, out, w, rfl, rfl, hw, ?_, Or.inl (by omega)⟩
    rcases hi with ⟨hc, _, h32⟩ | hend
    · exact Or.inl ⟨hc, by by_contra h; exact hr (h32 (by omega))⟩
    · exact Or.inr hend
termination_by out.length - w.val
decreasing_by all_goals (simp_wf; rw [hw1']; simp only [Slice.length] at *; omega)

theorem octets_spec (before : Bits) (hb8 : before.length % 8 = 0) (whole : List UInt8)
    (e : huffman.Encode) (out : Slice U8) (w : Usize) (hw : w.val ≤ out.length)
    (hi : EncState (before ++ outBits (out.val.take w.val)) whole e.rest e.pending.val e.bits.val) :
    ∃ w' done e' out', huffman.Encode.octets e out w = ok ((w', done), e', out') ∧
      out'.length = out.length ∧ w'.val ≤ out.length ∧
      EncState (before ++ outBits (out'.val.take w'.val)) whole e'.rest e'.pending.val e'.bits.val ∧
      (done = true ↔ e'.rest.length = 0 ∧ e'.bits.val = 0) ∧
      (done = false → w'.val = out.length) := by
  have h0 : OctInv (before ++ outBits (out.val.take w.val)) whole e.rest e.pending.val e.bits.val w.val out.length := by
    rcases hi with ⟨hc, hn⟩ | hend
    · exact Or.inl ⟨hc, by omega, by omega⟩
    · exact Or.inr hend
  obtain ⟨s', p', n', out', w', h, h1, h2, h3, h4⟩ :=
    octets_loop_spec before hb8 whole e.rest e.pending e.bits out w hw h0
  unfold huffman.Encode.octets
  simp only [h, bind_ok, core.slice.Slice.is_empty]
  refine ⟨w', _, ⟨s', p', n'⟩, out', rfl, h1, h2, h3, ?_, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr Iff.rfl ⟨fun h => by rw [h]; rfl, fun h => UScalar.val_eq_imp _ _ h⟩
  · intro hf
    rcases h4 with h | ⟨hs, hn⟩
    · exact h
    · have hn' : n' = 0#u32 := UScalar.val_eq_imp _ _ hn
      simp [hs, hn'] at hf

theorem encode_new_spec (plain : Slice U8) :
    huffman.Encode.new plain = ok ⟨plain, 0#u64, 0#u32⟩ := rfl

theorem new_coded (plain : Slice U8) :
    Coded [] (plainOf plain) plain (0#u64).val (0#u32).val := by
  simp [Coded, bitsOf]

theorem words_empty (e : huffman.Encode) (out : Slice U8) (he : e.rest.length = 0) :
    huffman.Encode.words e out = ok (0#usize, e, out) := by
  unfold huffman.Encode.words
  have hs : Slice.len e.rest < 8#usize := by scalar_tac
  by_cases hr : Slice.len out < 4#usize
  · simp only [hr, ↓reduceIte]
  · simp only [hr, ↓reduceIte, hs]

/-- Every buffer size, including no room: emission returns normally, preserves
the encoding invariant, and fills the buffer whenever more output remains. -/
theorem emit_spec (before : Bits) (hb8 : before.length % 8 = 0) (whole : List UInt8)
    (e : huffman.Encode) (out : Slice U8)
    (hi : EncState before whole e.rest e.pending.val e.bits.val) :
    ∃ w done e' out', huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = ok ((w, done), e', out') ∧
      out'.length = out.length ∧ w.val ≤ out.length ∧
      EncState (before ++ outBits (out'.val.take w.val)) whole e'.rest e'.pending.val e'.bits.val ∧
      (done = true ↔ e'.rest.length = 0 ∧ e'.bits.val = 0) ∧
      (done = false → w.val = out.length) := by
  have hi0 : EncState (before ++ outBits (out.val.take (0#usize).val)) whole e.rest e.pending.val e.bits.val := by
    simpa [outBits, octetsBits] using hi
  unfold huffman.Encode.Insts.Fictionet_codecEmitEmit.emit
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases he : e.rest.length = 0 ∧ e.bits = 0#u32
  · have hb : (decide (e.rest.length = 0) && decide (e.bits = 0#u32)) = true := by
      simp [he.1, he.2]
    simp only [hb]
    refine ⟨0#usize, true, e, out, rfl, rfl, by simp, hi0, ?_, ?_⟩
    · constructor
      · intro _
        exact ⟨he.1, by rw [he.2]; rfl⟩
      · intro _
        rfl
    · intro h
      cases h
  · have hb : ¬ (decide (e.rest.length = 0) && decide (e.bits = 0#u32)) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using he
    simp only [hb]
    rcases hi with ⟨hc, hn⟩ | hend
    · obtain ⟨w1, e1, out1, hwords, h1, h2, h3, h4⟩ := words_spec before whole e out hn hc
      obtain ⟨w2, done, e2, out2, hoctets, ho1, ho2, ho3, ho4, ho5⟩ :=
        octets_spec before hb8 whole e1 out1 w1 (by rw [h1]; exact h2) (Or.inl ⟨h4, h3⟩)
      simp only [hwords, bind_ok]
      exact ⟨w2, done, e2, out2, hoctets, ho1.trans h1, by omega, ho3, ho4, by intro h; rw [ho5 h, h1]⟩
    · rw [words_empty e out hend.1, bind_ok]
      exact octets_spec before hb8 whole e out 0#usize (by simp) hi0

#print axioms fill_spec
#print axioms words_spec
#print axioms padding_spec
#print axioms emit_spec

end HuffmanRefines
