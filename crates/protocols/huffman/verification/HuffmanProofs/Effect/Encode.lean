module

public import FictionetProtoHuffman.Groups.huffman_Body_Insts_Fictionet_codecEmitEmit_emit
public import HuffmanProofs.Effect.Length
import all FictionetProtoHuffman.Groups.huffman_Body_Insts_Fictionet_codecEmitEmit_emit
import all FictionetProtoHuffman.Groups.huffman_Encode_Insts_Fictionet_codecEmitEmit_emit
import all FictionetProtoHuffman.Groups.huffman_Encode_fill_loop
import all FictionetProtoHuffman.Groups.huffman_Encode_new
import all FictionetProtoHuffman.Groups.huffman_Encode_octets_loop
import all FictionetProtoHuffman.Groups.huffman_Encode_words_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman

namespace HuffmanProofs.Effect

/-- The low `len` bits of `v`, most significant bit first. -/
def lowBits (v len : Nat) : List Bool :=
  (List.range len).reverse.map (fun i => v.testBit i)

/-- Bits of a list of octets, MSB first per octet. -/
def bytesBits (bs : List U8) : List Bool :=
  bs.flatMap (fun b => lowBits b.val 8)

/-- Codeword value of octet `b` from `huffman.CODES`. -/
def tableCode (b : U8) : Nat :=
  (huffman.CODES.val[b.val]'(by simp; exact u8_lt b)).val

/-- Codeword bits of octet `b` from `huffman.CODES` and `huffman.LENGTHS`. -/
def tableSymBits (b : U8) : List Bool :=
  lowBits (tableCode b) (tableLen b)

/-- Concatenated codeword bits of a list of octets. -/
def tableBits (bs : List U8) : List Bool :=
  bs.flatMap tableSymBits

/-- Bit string padded with one-bits to the next octet boundary. -/
def paddedBits (bits : List Bool) : List Bool :=
  let k := (8 - bits.length % 8) % 8
  bits ++ lowBits (2 ^ k - 1) k

theorem length_lowBits (v n : Nat) : (lowBits v n).length = n := by
  simp [lowBits]

theorem bytesBits_append (a b : List U8) : bytesBits (a ++ b) = bytesBits a ++ bytesBits b := by
  simp [bytesBits]

theorem bytesBits_single (x : U8) : bytesBits [x] = lowBits x.val 8 := by
  simp [bytesBits]

theorem length_bytesBits (bs : List U8) : (bytesBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => simp [bytesBits]
  | cons b bs ih =>
    simp only [bytesBits, List.flatMap_cons, List.length_append, length_lowBits, List.length_cons]
    change 8 + (bytesBits bs).length = _
    omega

theorem lowBits_add (v a b : Nat) : lowBits v (a + b) = lowBits (v / 2 ^ b) a ++ lowBits v b := by
  simp only [lowBits]
  rw [Nat.add_comm a b, List.range_add, List.reverse_append, List.map_append]
  congr 1
  simp only [List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.testBit_div_two_pow, Nat.add_comm]

theorem lowBits_mod (v n : Nat) : lowBits (v % 2 ^ n) n = lowBits v n := by
  simp only [lowBits]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

theorem lowBits_mod_le (p n k : Nat) (h : n ≤ k) : lowBits (p % 2 ^ k) n = lowBits p n := by
  simp only [lowBits]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, show i < k by omega]

theorem lowBits_join (p c n l : Nat) (hc : c < 2 ^ l) :
    lowBits (p * 2 ^ l + c) (n + l) = lowBits p n ++ lowBits c l := by
  rw [lowBits_add, ← lowBits_mod (p * 2 ^ l + c) l]
  have h1 : (p * 2 ^ l + c) / 2 ^ l = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos l), Nat.div_eq_of_lt hc, Nat.add_zero]
  have h2 : (p * 2 ^ l + c) % 2 ^ l = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [h1, h2]

theorem word_lowBits (w : Nat) :
    lowBits w 32 = lowBits (w / 2 ^ 24 % 256) 8 ++ lowBits (w / 2 ^ 16 % 256) 8 ++
      lowBits (w / 2 ^ 8 % 256) 8 ++ lowBits (w % 256) 8 := by
  have e : ∀ v, lowBits (v % 256) 8 = lowBits v 8 := fun v => lowBits_mod v 8
  rw [e, e, e, e]
  rw [show (32 : Nat) = 8 + 24 from rfl, lowBits_add,
    show (24 : Nat) = 8 + 16 from rfl, lowBits_add,
    show (16 : Nat) = 8 + 8 from rfl, lowBits_add]
  simp [List.append_assoc]

theorem ones_shift_val (n : Nat) (hn : n < 8) : 255 >>> n = 2 ^ (8 - n) - 1 := by
  have h : ∀ i : Fin 8, 255 >>> i.val = 2 ^ (8 - i.val) - 1 := by decide +kernel
  exact h ⟨n, hn⟩

theorem code_index_effect (x : U8) :
    ∃ c, Array.index_usize huffman.CODES (UScalar.cast .Usize x) = ok c ∧
      c.val = tableCode x := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec huffman.CODES
    (UScalar.cast .Usize x) (by rw [cast_usize_of_u8]; simp [Array.length]; exact u8_lt x))
  refine ⟨c, hc, ?_⟩
  rw [hcv]
  simp only [cast_usize_of_u8, tableCode]

/-- Pure encoder bit-stream invariant before padding is emitted. -/
def EncCoded (before stream : List Bool) (rest : Slice U8) (p n : Nat) : Prop :=
  before ++ lowBits p n ++ tableBits rest.val = stream

/-- Pure encoder invariant once the final padded octet has been emitted. -/
def EncEnded (before stream : List Bool) (rest : Slice U8) (n : Nat) : Prop :=
  rest.length = 0 ∧ n = 0 ∧ before = paddedBits stream

/-- Pure encoder state invariant between `emit` calls. -/
def EncLoopState (before stream : List Bool) (rest : Slice U8) (p n : Nat) : Prop :=
  (EncCoded before stream rest p n ∧ n < 32) ∨ EncEnded before stream rest n

/-- Pure octet-loop invariant (may temporarily hold up to 37 bits while room remains). -/
def OctLoopInv (before stream : List Bool) (s : Slice U8) (p n w room : Nat) : Prop :=
  (EncCoded before stream s p n ∧ n ≤ 37 ∧ (32 ≤ n → w < room)) ∨ EncEnded before stream s n

/-- Result of pushing one symbol's code into the 64-bit shift register. -/
structure ShiftedStep (p : U64) (n : U32) (x l : U8) (c : U32) where
  shifted : U64
  bits : U32
  shiftEq : p <<< UScalar.cast .U32 l = ok shifted
  addEq : n + UScalar.cast .U32 l = ok bits
  bitsVal : bits.val = n.val + tableLen x
  bitsEq : lowBits (shifted ||| UScalar.cast .U64 c).val bits.val =
    lowBits p.val n.val ++ tableSymBits x

theorem shifted_step (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (p : U64) (n : U32) (x l : U8) (c : U32)
    (hl : l.val = tableLen x) (hc : c.val = tableCode x) (hn : n.val ≤ 31) :
    Nonempty (ShiftedStep p n x l c) := by
  have hb := hbounds x
  have hcl := hcodeLt x
  have hlv : (UScalar.cast .U32 l).val = l.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := l.hmax; simp at *; omega)
  have hcv : (UScalar.cast .U64 c).val = c.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := c.hmax; simp at *; omega)
  obtain ⟨q, hq, hqv, _⟩ := ok_of_spec (U64.ShiftLeft_spec p (UScalar.cast .U32 l)
    (by rw [hlv, hl]; omega))
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (U32.add_spec (x := n) (y := UScalar.cast .U32 l)
    (by rw [hlv, hl]; scalar_tac))
  have hm' : m.val = n.val + tableLen x := by rw [hmv, hlv, hl]
  refine ⟨{
    shifted := q
    bits := m
    shiftEq := hq
    addEq := hm
    bitsVal := hm'
    bitsEq := ?_
  }⟩
  rw [hm', UScalar.val_or, hqv, hlv, hcv, hl, hc]
  simp only [U64.size, U64.numBits, UScalarTy.numBits]
  have he : (p.val <<< tableLen x) % 2 ^ 64 ||| tableCode x =
      ((p.val <<< tableLen x) ||| tableCode x) % 2 ^ 64 := by
    rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcl
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [he, lowBits_mod_le _ _ _ (by omega), ← Nat.shiftLeft_add_eq_or_of_lt hcl,
    Nat.shiftLeft_eq, lowBits_join _ _ _ _ hcl]
  rfl

/-- First octet and remaining slice of a non-empty input slice. -/
structure FirstRest (s : Slice U8) where
  head : U8
  tail : Slice U8
  indexEq : Slice.index_usize s 0#usize = ok head
  sliceEq : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
    s ⟨1#usize⟩ = ok tail
  tailVal : tail.val = s.val.drop 1
  tailLen : tail.length + 1 = s.length
  bitsEq : tableBits s.val = tableSymBits head ++ tableBits tail.val

theorem first_rest_step (s : Slice U8) (h : 0 < s.length) : Nonempty (FirstRest s) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s 0#usize h)
  obtain ⟨rest, hr, hrv, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ s (by scalar_tac))
  change rest.val = s.val.drop 1 at hrv
  refine ⟨{
    head := x
    tail := rest
    indexEq := hx
    sliceEq := hr
    tailVal := hrv
    tailLen := by
      change rest.val.length + 1 = s.val.length
      rw [hrv, List.length_drop]
      have hh : 0 < s.val.length := h
      omega
    bitsEq := ?_
  }⟩
  cases hs : s.val with
  | nil => simp [hs] at h
  | cons b bs =>
    have he : x = b := by simpa [hs] using hxv
    simp [tableBits, hrv, hs, he]

/-- Outcome of `Encode::fill_loop`. -/
structure FillLoopOutcome (before stream : List Bool) (s : Slice U8) (p : U64) (n : U32) where
  rest : Slice U8
  pending : U64
  bits : U32
  call : huffman.Encode.fill_loop s p n = ok (rest, pending, bits)
  bitsLe : bits.val ≤ 37
  coded : EncCoded before stream rest pending.val bits.val
  stopped : rest.length = 0 ∨ 8 ≤ bits.val
  emptyUnchanged : s.length = 0 → rest = s ∧ pending = p ∧ bits = n

theorem fill_loop_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before stream : List Bool) (s : Slice U8) (p : U64) (n : U32)
    (hn : n.val ≤ 37) (hc : EncCoded before stream s p.val n.val) :
    Nonempty (FillLoopOutcome before stream s p n) := by
  by_cases h8 : n.val < 8
  · have hlt : n < 8#u32 := by scalar_tac
    by_cases he : s.length = 0
    · refine ⟨{
        rest := s
        pending := p
        bits := n
        call := by
          rw [huffman.Encode.fill_loop]
          simp only [hlt, ↓reduceIte, core.slice.Slice.is_empty, bind_ok, he, decide_true]
        bitsLe := hn
        coded := hc
        stopped := Or.inl he
        emptyUnchanged := fun _ => ⟨rfl, rfl, rfl⟩
      }⟩
    · obtain ⟨fr⟩ := first_rest_step s (by omega)
      obtain ⟨l, hl, hlv⟩ := length_index_effect fr.head
      obtain ⟨c, hcode, hcv⟩ := code_index_effect fr.head
      obtain ⟨sh⟩ := shifted_step hbounds hcodeLt p n fr.head l c hlv hcv (by omega)
      have hc1 : EncCoded before stream fr.tail (sh.shifted ||| UScalar.cast .U64 c).val sh.bits.val := by
        unfold EncCoded at hc ⊢
        rw [sh.bitsEq]
        simpa only [fr.bitsEq, List.append_assoc] using hc
      have hn1 : sh.bits.val ≤ 37 := by
        have := (hbounds fr.head).2
        have := sh.bitsVal
        omega
      have hdec : fr.tail.length < s.length := by have := fr.tailLen; omega
      obtain ⟨rec⟩ := fill_loop_effect hbounds hcodeLt before stream fr.tail (sh.shifted ||| UScalar.cast .U64 c)
        sh.bits hn1 hc1
      exact ⟨{
        rest := rec.rest
        pending := rec.pending
        bits := rec.bits
        call := by
          rw [huffman.Encode.fill_loop]
          simp only [hlt, ↓reduceIte, core.slice.Slice.is_empty, bind_ok, he, decide_false,
            Bool.false_eq_true, fr.indexEq, lift, hl, sh.shiftEq, hcode, sh.addEq, fr.sliceEq,
            rec.call]
        bitsLe := rec.bitsLe
        coded := rec.coded
        stopped := rec.stopped
        emptyUnchanged := fun h => absurd h he
      }⟩
  · have hge : ¬ n < 8#u32 := by scalar_tac
    exact ⟨{
      rest := s
      pending := p
      bits := n
      call := by
        rw [huffman.Encode.fill_loop]
        simp only [hge, ↓reduceIte]
      bitsLe := hn
      coded := hc
      stopped := Or.inr (by omega)
      emptyUnchanged := fun _ => ⟨rfl, rfl, rfl⟩
    }⟩
termination_by s.length
decreasing_by simp_wf; simp only [Slice.length] at *; omega

/-- Outcome of `Encode::fill`. -/
structure FillOutcome (before stream : List Bool) (e : huffman.Encode) where
  enc : huffman.Encode
  call : huffman.Encode.fill e = ok enc
  bitsLe : enc.bits.val ≤ 37
  coded : EncCoded before stream enc.rest enc.pending.val enc.bits.val
  stopped : enc.rest.length = 0 ∨ 8 ≤ enc.bits.val
  emptyUnchanged : e.rest.length = 0 → enc = e

theorem fill_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before stream : List Bool) (e : huffman.Encode)
    (hn : e.bits.val ≤ 37) (hc : EncCoded before stream e.rest e.pending.val e.bits.val) :
    Nonempty (FillOutcome before stream e) := by
  obtain ⟨fl⟩ := fill_loop_effect hbounds hcodeLt before stream e.rest e.pending e.bits hn hc
  refine ⟨{
    enc := huffman.Encode.mk fl.rest fl.pending fl.bits
    call := by
      unfold huffman.Encode.fill
      simp only [fl.call, bind_ok]
      rfl
    bitsLe := fl.bitsLe
    coded := fl.coded
    stopped := fl.stopped
    emptyUnchanged := ?_
  }⟩
  intro he
  obtain ⟨h1, h2, h3⟩ := fl.emptyUnchanged he
  cases e
  simp only at h1 h2 h3
  rw [h1, h2, h3]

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

theorem write_word_effect (out : Slice U8) (w : Usize) (word : U32) (hw : w.val + 3 < out.length) :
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
      bytesBits (s1.val.take (w.val + 4)) = bytesBits (out.val.take w.val) ++ lowBits word.val 32 := by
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
  rw [take_set4 _ _ _ _ _ _ (by omega), bytesBits_append, word_lowBits]
  have h8 : ∀ (v : U32), (UScalar.cast .U8 v).val = v.val % 256 := fun v => by
    rw [UScalar.cast_val_eq]; rfl
  simp only [bytesBits, List.flatMap_cons, List.flatMap_nil, List.append_nil, h8, hi9v, hi11v, hi14v]
  simp [Nat.shiftRight_eq_div_pow, List.append_assoc]

/-- Outcome of `Encode::words_loop`. -/
structure WordsLoopOutcome (before stream : List Bool) (out : Slice U8)
    (w : Usize) (s : Slice U8) (p : U64) (n : U32) where
  out' : Slice U8
  w' : Usize
  rest' : Slice U8
  pending' : U64
  bits' : U32
  call : huffman.Encode.words_loop out w s p n = ok (out', w', rest', pending', bits')
  outLen : out'.length = out.length
  writtenLe : w'.val ≤ out.length
  bitsLt : bits'.val < 32
  coded : EncCoded (before ++ bytesBits (out'.val.take w'.val)) stream rest' pending'.val bits'.val

theorem words_loop_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before stream : List Bool) (out : Slice U8)
    (w : Usize) (s : Slice U8) (p : U64) (n : U32)
    (hw : w.val ≤ out.length) (hn : n.val < 32)
    (hc : EncCoded (before ++ bytesBits (out.val.take w.val)) stream s p.val n.val) :
    Nonempty (WordsLoopOutcome before stream out w s p n) := by
  by_cases he : s.length = 0
  · exact ⟨{
      out' := out
      w' := w
      rest' := s
      pending' := p
      bits' := n
      call := by
        rw [huffman.Encode.words_loop]
        simp only [core.slice.Slice.is_empty, bind_ok, he, decide_true, ↓reduceIte]
      outLen := rfl
      writtenLe := hw
      bitsLt := hn
      coded := hc
    }⟩
  · obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (Usize.sub_spec
      (x := Slice.len out) (y := w) (by rw [Slice.len_val]; exact hw))
    rw [Slice.len_val] at hroomv
    have hroomv' := hroomv.1
    by_cases hr : room.val < 4
    · have hlt : room < 4#usize := by scalar_tac
      exact ⟨{
        out' := out
        w' := w
        rest' := s
        pending' := p
        bits' := n
        call := by
          rw [huffman.Encode.words_loop]
          simp only [core.slice.Slice.is_empty, bind_ok, he, decide_false, Bool.false_eq_true,
            hroom, hlt, ↓reduceIte]
        outLen := rfl
        writtenLe := hw
        bitsLt := hn
        coded := hc
      }⟩
    · have hge : ¬ room < 4#usize := by scalar_tac
      obtain ⟨fr⟩ := first_rest_step s (by omega)
      obtain ⟨l, hl, hlv⟩ := length_index_effect fr.head
      obtain ⟨c, hcode, hcv⟩ := code_index_effect fr.head
      obtain ⟨sh⟩ := shifted_step hbounds hcodeLt p n fr.head l c hlv hcv (by omega)
      set p1 := sh.shifted ||| UScalar.cast .U64 c
      have hc1 : EncCoded (before ++ bytesBits (out.val.take w.val)) stream fr.tail p1.val sh.bits.val := by
        unfold EncCoded at hc ⊢
        rw [sh.bitsEq]
        simpa only [fr.bitsEq, List.append_assoc] using hc
      have hlen := hbounds fr.head
      have hbitsv := sh.bitsVal
      have hdec : fr.tail.length < s.length := by have := fr.tailLen; omega
      by_cases hfull : 32 ≤ sh.bits.val
      · have hge32 : sh.bits ≥ 32#u32 := by scalar_tac
        obtain ⟨n2, hn2, hn2v⟩ := ok_of_spec (U32.sub_spec (x := sh.bits) (y := 32#u32) (by scalar_tac))
        have hn2' : n2.val = sh.bits.val - 32 := by rw [hn2v.1]; rfl
        obtain ⟨shifted, hshifted, hshiftedv, _⟩ :=
          ok_of_spec (U64.ShiftRight_spec p1 n2 (by omega))
        have hwbits : lowBits (UScalar.cast .U32 shifted).val 32 =
            lowBits (p1.val / 2 ^ n2.val) 32 := by
          rw [UScalar.cast_val_eq]
          change lowBits (shifted.val % 2 ^ 32) 32 = _
          rw [lowBits_mod, hshiftedv, Nat.shiftRight_eq_div_pow]
        have hsplit : lowBits p1.val sh.bits.val =
            lowBits (UScalar.cast .U32 shifted).val 32 ++ lowBits p1.val n2.val := by
          rw [show sh.bits.val = 32 + n2.val by omega, lowBits_add, hwbits]
        obtain ⟨out1, hout1, hout1l, hout1b⟩ :=
          write_word_effect out w (UScalar.cast .U32 shifted) (by omega)
        obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := w) (y := 4#usize) (by scalar_tac))
        have hw1' : w1.val = w.val + 4 := by rw [hw1v]; rfl
        have hc2 : EncCoded (before ++ bytesBits (out1.val.take w1.val)) stream fr.tail p1.val n2.val := by
          unfold EncCoded at hc1 ⊢
          rw [hw1', hout1b]
          rw [hsplit] at hc1
          simpa only [List.append_assoc] using hc1
        obtain ⟨rec⟩ := words_loop_effect hbounds hcodeLt before stream out1 w1 fr.tail p1 n2
          (by rw [hw1', hout1l]; omega) (by omega) hc2
        exact ⟨{
          out' := rec.out'
          w' := rec.w'
          rest' := rec.rest'
          pending' := rec.pending'
          bits' := rec.bits'
          call := by
            rw [huffman.Encode.words_loop]
            simp only [core.slice.Slice.is_empty, bind_ok, he, decide_false, Bool.false_eq_true,
              hroom, hge, ↓reduceIte, fr.indexEq, lift, hl, sh.shiftEq, hcode, sh.addEq, fr.sliceEq,
              hge32, hn2]
            rw [show sh.shifted ||| UScalar.cast .U64 c = p1 from rfl]
            simp only [hshifted, bind_ok, hout1, hw1, rec.call]
          outLen := rec.outLen.trans hout1l
          writtenLe := by rw [← hout1l]; exact rec.writtenLe
          bitsLt := rec.bitsLt
          coded := rec.coded
        }⟩
      · have hlt32 : ¬ sh.bits ≥ 32#u32 := by scalar_tac
        obtain ⟨rec⟩ := words_loop_effect hbounds hcodeLt before stream out w fr.tail p1 sh.bits hw (by omega) hc1
        exact ⟨{
          out' := rec.out'
          w' := rec.w'
          rest' := rec.rest'
          pending' := rec.pending'
          bits' := rec.bits'
          call := by
            rw [huffman.Encode.words_loop]
            simp only [core.slice.Slice.is_empty, bind_ok, he, decide_false, Bool.false_eq_true,
              hroom, hge, ↓reduceIte, fr.indexEq, lift, hl, sh.shiftEq, hcode, sh.addEq, fr.sliceEq,
              hlt32]
            exact rec.call
          outLen := rec.outLen
          writtenLe := rec.writtenLe
          bitsLt := rec.bitsLt
          coded := rec.coded
        }⟩
termination_by s.length
decreasing_by all_goals (simp_wf; simp only [Slice.length] at *; omega)

/-- Outcome of `Encode::words`. -/
structure WordsOutcome (before stream : List Bool) (e : huffman.Encode) (out : Slice U8) where
  w : Usize
  enc : huffman.Encode
  out' : Slice U8
  call : huffman.Encode.words e out = ok (w, enc, out')
  outLen : out'.length = out.length
  writtenLe : w.val ≤ out.length
  bitsLt : enc.bits.val < 32
  coded : EncCoded (before ++ bytesBits (out'.val.take w.val)) stream enc.rest enc.pending.val enc.bits.val

theorem words_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before stream : List Bool) (e : huffman.Encode) (out : Slice U8)
    (hn : e.bits.val < 32) (hc : EncCoded before stream e.rest e.pending.val e.bits.val) :
    Nonempty (WordsOutcome before stream e out) := by
  have hc0 : EncCoded (before ++ bytesBits (out.val.take (0#usize).val)) stream
      e.rest e.pending.val e.bits.val := by
    simpa [bytesBits] using hc
  obtain ⟨wl⟩ := words_loop_effect hbounds hcodeLt before stream out 0#usize e.rest e.pending e.bits (by simp) hn hc0
  by_cases hr : out.length < 4
  · have hlt : Slice.len out < 4#usize := by scalar_tac
    exact ⟨{
      w := 0#usize
      enc := e
      out' := out
      call := by unfold huffman.Encode.words; simp only [hlt, ↓reduceIte]
      outLen := rfl
      writtenLe := by simp
      bitsLt := hn
      coded := hc0
    }⟩
  · have hge : ¬ Slice.len out < 4#usize := by scalar_tac
    by_cases hs : e.rest.length < 8
    · have hlt : Slice.len e.rest < 8#usize := by scalar_tac
      exact ⟨{
        w := 0#usize
        enc := e
        out' := out
        call := by unfold huffman.Encode.words; simp only [hge, hlt, ↓reduceIte]
        outLen := rfl
        writtenLe := by simp
        bitsLt := hn
        coded := hc0
      }⟩
    · have hge2 : ¬ Slice.len e.rest < 8#usize := by scalar_tac
      exact ⟨{
        w := wl.w'
        enc := huffman.Encode.mk wl.rest' wl.pending' wl.bits'
        out' := wl.out'
        call := by
          unfold huffman.Encode.words
          simp only [hge, hge2, ↓reduceIte, wl.call, bind_ok]
          rfl
        outLen := wl.outLen
        writtenLe := wl.writtenLe
        bitsLt := wl.bitsLt
        coded := wl.coded
      }⟩

theorem words_empty_effect (e : huffman.Encode) (out : Slice U8) (he : e.rest.length = 0) :
    huffman.Encode.words e out = ok (0#usize, e, out) := by
  unfold huffman.Encode.words
  have hs : Slice.len e.rest < 8#usize := by scalar_tac
  by_cases hr : Slice.len out < 4#usize
  · simp only [hr, ↓reduceIte]
  · simp only [hr, ↓reduceIte, hs]

/-- Pure padding-byte assembly for the trailing `0 < n < 8` bits. -/
structure PadByteStep (p : U64) (n : U32) where
  k : U32
  q : U64
  ones : U8
  subEq : 8#u32 - n = ok k
  shlEq : p <<< k = ok q
  shrEq : 255#u8 >>> n = ok ones
  bitsEq : lowBits (UScalar.cast .U8 q ||| ones).val 8 =
    lowBits p.val n.val ++ lowBits (2 ^ (8 - n.val) - 1) (8 - n.val)

theorem pad_byte_step (p : U64) (n : U32) (hn : 0 < n.val ∧ n.val < 8) :
    Nonempty (PadByteStep p n) := by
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
    rw [hov, show (255#u8).val = 255 from rfl, ones_shift_val _ hn.2]
  have hlow : 2 ^ (8 - n.val) - 1 < 2 ^ (8 - n.val) := by
    have := Nat.one_le_two_pow (n := 8 - n.val)
    omega
  refine ⟨{
    k := k
    q := q
    ones := ones
    subEq := hk
    shlEq := hq
    shrEq := ho
    bitsEq := ?_
  }⟩
  rw [UScalar.val_or, hq', ho', ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hlow, Nat.shiftLeft_eq]
  have hj := lowBits_join (p.val % 2 ^ n.val) (2 ^ (8 - n.val) - 1) n.val (8 - n.val) hlow
  rw [show n.val + (8 - n.val) = 8 by omega] at hj
  rw [hj, lowBits_mod]

theorem update_take_effect (out : Slice U8) (w : Usize) (x : U8) (h : w.val < out.length) :
    (out.set w x).val.take (w.val + 1) = out.val.take w.val ++ [x] := by
  rw [Slice.set_val_eq]
  exact take_set_succ _ _ _ h

/-- Outcome of `Encode::fill` under `OctLoopInv`. -/
structure FillStateOutcome (before stream : List Bool) (e : huffman.Encode) where
  enc : huffman.Encode
  call : huffman.Encode.fill e = ok enc
  bitsLe : enc.bits.val ≤ 37
  state : EncCoded before stream enc.rest enc.pending.val enc.bits.val ∨
    EncEnded before stream enc.rest enc.bits.val
  stopped : enc.rest.length = 0 ∨ 8 ≤ enc.bits.val

theorem fill_state_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before stream : List Bool) (e : huffman.Encode) (w room : Nat)
    (hi : OctLoopInv before stream e.rest e.pending.val e.bits.val w room) :
    Nonempty (FillStateOutcome before stream e) := by
  rcases hi with ⟨hc, hn, _⟩ | hend
  · obtain ⟨fl⟩ := fill_effect hbounds hcodeLt before stream e hn hc
    exact ⟨{
      enc := fl.enc
      call := fl.call
      bitsLe := fl.bitsLe
      state := Or.inl fl.coded
      stopped := fl.stopped
    }⟩
  · have hend' := hend
    obtain ⟨he, hn, _⟩ := hend
    have hc : EncCoded [] [] e.rest e.pending.val e.bits.val := by
      have hr : e.rest.val = [] := List.eq_nil_of_length_eq_zero he
      simp [EncCoded, hn, hr, lowBits, tableBits]
    obtain ⟨fl⟩ := fill_effect hbounds hcodeLt [] [] e (by omega) hc
    have he' := fl.emptyUnchanged he
    exact ⟨{
      enc := e
      call := fl.call.trans (congrArg ok he')
      bitsLe := by omega
      state := Or.inr hend'
      stopped := Or.inl he
    }⟩

/-- Outcome of `Encode::octets_loop`. -/
structure OctetsLoopOutcome (before stream : List Bool) (s : Slice U8) (p : U64) (n : U32)
    (out : Slice U8) (w : Usize) where
  rest' : Slice U8
  pending' : U64
  bits' : U32
  out' : Slice U8
  w' : Usize
  call : huffman.Encode.octets_loop s p n out w = ok (rest', pending', bits', out', w')
  outLen : out'.length = out.length
  writtenLe : w'.val ≤ out.length
  state : EncLoopState (before ++ bytesBits (out'.val.take w'.val)) stream rest' pending'.val bits'.val
  progress : w'.val = out.length ∨ (rest'.length = 0 ∧ bits'.val = 0)

theorem octets_loop_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before : List Bool) (hb8 : before.length % 8 = 0) (stream : List Bool)
    (s : Slice U8) (p : U64) (n : U32) (out : Slice U8) (w : Usize)
    (hw : w.val ≤ out.length)
    (hi : OctLoopInv (before ++ bytesBits (out.val.take w.val)) stream s p.val n.val w.val out.length) :
    Nonempty (OctetsLoopOutcome before stream s p n out w) := by
  by_cases hr : w.val < out.length
  · have hlt : w < Slice.len out := by scalar_tac
    obtain ⟨fl⟩ := fill_state_effect hbounds hcodeLt (before ++ bytesBits (out.val.take w.val)) stream
      (huffman.Encode.mk s p n) w.val out.length hi
    by_cases hz : fl.enc.bits.val = 0
    · have hbits0 : fl.enc.bits = 0#u32 := UScalar.val_eq_imp _ _ hz
      exact ⟨{
        rest' := fl.enc.rest
        pending' := fl.enc.pending
        bits' := 0#u32
        out' := out
        w' := w
        call := by
          rw [huffman.Encode.octets_loop]
          simp only [hlt, ↓reduceIte, fl.call, bind_ok, hbits0]
        outLen := rfl
        writtenLe := hw
        state := by
          rcases fl.state with hc | he
          · exact Or.inl ⟨by simpa only [hbits0] using hc, by decide⟩
          · exact Or.inr (by simpa only [hbits0] using he)
        progress := Or.inr ⟨by rcases fl.stopped with h | h <;> omega, rfl⟩
      }⟩
    · have hne0 : ¬ fl.enc.bits = 0#u32 := fun h => hz (by rw [h]; rfl)
      have hc : EncCoded (before ++ bytesBits (out.val.take w.val)) stream
          fl.enc.rest fl.enc.pending.val fl.enc.bits.val := by
        rcases fl.state with h | ⟨_, hn0, _⟩
        · exact h
        · contradiction
      obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := w) (y := 1#usize) (by scalar_tac))
      have hw1' : w1.val = w.val + 1 := by rw [hw1v]; rfl
      by_cases h8 : 8 ≤ fl.enc.bits.val
      · have hge8 : fl.enc.bits ≥ 8#u32 := by scalar_tac
        obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (U32.sub_spec (x := fl.enc.bits) (y := 8#u32) (by scalar_tac))
        have hn1' : n1.val = fl.enc.bits.val - 8 := by rw [hn1v.1]; rfl
        obtain ⟨q, hq, hqv, _⟩ := ok_of_spec (U64.ShiftRight_spec fl.enc.pending n1
          (by have := fl.bitsLe; omega))
        have hbyte : lowBits (UScalar.cast .U8 q).val 8 = lowBits (fl.enc.pending.val / 2 ^ n1.val) 8 := by
          rw [UScalar.cast_val_eq]
          change lowBits (q.val % 2 ^ 8) 8 = _
          rw [lowBits_mod, hqv, Nat.shiftRight_eq_div_pow]
        have hc1 : EncCoded
            (before ++ bytesBits ((out.set w (UScalar.cast .U8 q)).val.take w1.val))
            stream fl.enc.rest fl.enc.pending.val n1.val := by
          unfold EncCoded at hc ⊢
          rw [hw1', update_take_effect _ _ _ hr, bytesBits_append, bytesBits_single, hbyte]
          rw [show fl.enc.bits.val = 8 + n1.val by omega, lowBits_add] at hc
          simpa only [List.append_assoc] using hc
        have hdec : (out.set w (UScalar.cast .U8 q)).length - w1.val < out.length - w.val := by
          rw [Slice.set_length, hw1']; omega
        obtain ⟨rec⟩ := octets_loop_effect hbounds hcodeLt before hb8 stream fl.enc.rest fl.enc.pending n1
          (out.set w (UScalar.cast .U8 q)) w1
          (by rw [hw1']; simp; omega) (Or.inl ⟨hc1, by have := fl.bitsLe; omega, by have := fl.bitsLe; omega⟩)
        have hlen1 : rec.out'.length = out.length := by simpa only [Slice.set_length] using rec.outLen
        have hwle1 : rec.w'.val ≤ out.length := by simpa only [Slice.set_length] using rec.writtenLe
        have hprog1 : rec.w'.val = out.length ∨ (rec.rest'.length = 0 ∧ rec.bits'.val = 0) := by
          simpa only [Slice.set_length] using rec.progress
        exact ⟨{
          rest' := rec.rest'
          pending' := rec.pending'
          bits' := rec.bits'
          out' := rec.out'
          w' := rec.w'
          call := by
            rw [huffman.Encode.octets_loop]
            simp only [hlt, ↓reduceIte, fl.call, bind_ok, hne0, hge8, hn1, hq, lift,
              update_eq _ _ _ hr, hw1]
            exact rec.call
          outLen := hlen1
          writtenLe := hwle1
          state := rec.state
          progress := hprog1
        }⟩
      · have hlt8 : ¬ fl.enc.bits ≥ 8#u32 := by scalar_tac
        have he : fl.enc.rest.length = 0 := by rcases fl.stopped with h | h <;> omega
        have her : fl.enc.rest.val = [] := List.eq_nil_of_length_eq_zero he
        obtain ⟨pb⟩ := pad_byte_step fl.enc.pending fl.enc.bits (by omega)
        have hc' : before ++ bytesBits (out.val.take w.val) ++ lowBits fl.enc.pending.val fl.enc.bits.val =
            stream := by
          simpa [EncCoded, her, tableBits] using hc
        have hlen : (before ++ bytesBits (out.val.take w.val)).length % 8 = 0 := by
          simp [length_bytesBits]
          omega
        have hpadlen : (8 - stream.length % 8) % 8 = 8 - fl.enc.bits.val := by
          have hsl : stream.length =
              (before ++ bytesBits (out.val.take w.val) ++ lowBits fl.enc.pending.val fl.enc.bits.val).length :=
            congrArg List.length hc'.symm
          rw [hsl, List.length_append, length_lowBits]
          omega
        have hend : EncEnded
            (before ++ bytesBits ((out.set w (UScalar.cast .U8 pb.q ||| pb.ones)).val.take w1.val))
            stream fl.enc.rest 0 := by
          refine ⟨he, rfl, ?_⟩
          rw [hw1', update_take_effect _ _ _ hr, bytesBits_append, bytesBits_single, pb.bitsEq,
            paddedBits, hpadlen]
          simp only [← List.append_assoc, hc']
        have hdec : (out.set w (UScalar.cast .U8 pb.q ||| pb.ones)).length - w1.val < out.length - w.val := by
          rw [Slice.set_length, hw1']; omega
        obtain ⟨rec⟩ := octets_loop_effect hbounds hcodeLt before hb8 stream fl.enc.rest fl.enc.pending 0#u32
          (out.set w (UScalar.cast .U8 pb.q ||| pb.ones)) w1 (by rw [hw1']; simp; omega) (Or.inr hend)
        have hlen1 : rec.out'.length = out.length := by simpa only [Slice.set_length] using rec.outLen
        have hwle1 : rec.w'.val ≤ out.length := by simpa only [Slice.set_length] using rec.writtenLe
        have hprog1 : rec.w'.val = out.length ∨ (rec.rest'.length = 0 ∧ rec.bits'.val = 0) := by
          simpa only [Slice.set_length] using rec.progress
        exact ⟨{
          rest' := rec.rest'
          pending' := rec.pending'
          bits' := rec.bits'
          out' := rec.out'
          w' := rec.w'
          call := by
            rw [huffman.Encode.octets_loop]
            simp only [hlt, ↓reduceIte, fl.call, bind_ok, hne0, hlt8, pb.subEq, pb.shlEq, pb.shrEq,
              lift, update_eq _ _ _ hr, hw1]
            exact rec.call
          outLen := hlen1
          writtenLe := hwle1
          state := rec.state
          progress := hprog1
        }⟩
  · have hge : ¬ w < Slice.len out := by scalar_tac
    exact ⟨{
      rest' := s
      pending' := p
      bits' := n
      out' := out
      w' := w
      call := by
        rw [huffman.Encode.octets_loop]
        simp only [hge, ↓reduceIte]
      outLen := rfl
      writtenLe := hw
      state := by
        rcases hi with ⟨hc, _, h32⟩ | hend
        · exact Or.inl ⟨hc, by by_contra h; exact hr (h32 (by omega))⟩
        · exact Or.inr hend
      progress := Or.inl (by omega)
    }⟩
termination_by out.length - w.val
decreasing_by all_goals (simp_wf; rw [hw1']; simp only [Slice.length] at *; omega)

/-- Outcome of `Encode::octets`. -/
structure OctetsOutcome (before stream : List Bool) (e : huffman.Encode) (out : Slice U8) (w : Usize) where
  w' : Usize
  done : Bool
  enc : huffman.Encode
  out' : Slice U8
  call : huffman.Encode.octets e out w = ok ((w', done), enc, out')
  outLen : out'.length = out.length
  writtenLe : w'.val ≤ out.length
  state : EncLoopState (before ++ bytesBits (out'.val.take w'.val)) stream enc.rest enc.pending.val enc.bits.val
  doneIff : done = true ↔ enc.rest.length = 0 ∧ enc.bits.val = 0
  fullWhenNotDone : done = false → w'.val = out.length

theorem octets_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before : List Bool) (hb8 : before.length % 8 = 0) (stream : List Bool)
    (e : huffman.Encode) (out : Slice U8) (w : Usize) (hw : w.val ≤ out.length)
    (hi : EncLoopState (before ++ bytesBits (out.val.take w.val)) stream e.rest e.pending.val e.bits.val) :
    Nonempty (OctetsOutcome before stream e out w) := by
  have h0 : OctLoopInv (before ++ bytesBits (out.val.take w.val)) stream
      e.rest e.pending.val e.bits.val w.val out.length := by
    rcases hi with ⟨hc, hn⟩ | hend
    · exact Or.inl ⟨hc, by omega, by omega⟩
    · exact Or.inr hend
  obtain ⟨ol⟩ := octets_loop_effect hbounds hcodeLt before hb8 stream e.rest e.pending e.bits out w hw h0
  refine ⟨{
    w' := ol.w'
    done := decide (ol.rest'.length = 0) && decide (ol.bits' = 0#u32)
    enc := huffman.Encode.mk ol.rest' ol.pending' ol.bits'
    out' := ol.out'
    call := by
      unfold huffman.Encode.octets
      simp only [ol.call, bind_ok, core.slice.Slice.is_empty]
      rfl
    outLen := ol.outLen
    writtenLe := ol.writtenLe
    state := ol.state
    doneIff := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact and_congr Iff.rfl ⟨fun h => by rw [h]; rfl, fun h => UScalar.val_eq_imp _ _ h⟩
    fullWhenNotDone := by
      intro hf
      rcases ol.progress with h | ⟨hs, hn⟩
      · exact h
      · have hn' : ol.bits' = 0#u32 := UScalar.val_eq_imp _ _ hn
        simp [hs, hn'] at hf
  }⟩

theorem encode_new_effect (plain : Slice U8) :
    huffman.Encode.new plain = ok (huffman.Encode.mk plain 0#u64 0#u32) := by rfl

/-- Outcome of `Encode::emit`. -/
structure EmitOutcome (before stream : List Bool) (e : huffman.Encode) (out : Slice U8) where
  w : Usize
  done : Bool
  enc : huffman.Encode
  out' : Slice U8
  call : huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = ok ((w, done), enc, out')
  outLen : out'.length = out.length
  writtenLe : w.val ≤ out.length
  state : EncLoopState (before ++ bytesBits (out'.val.take w.val)) stream enc.rest enc.pending.val enc.bits.val
  doneIff : done = true ↔ enc.rest.length = 0 ∧ enc.bits.val = 0
  fullWhenNotDone : done = false → w.val = out.length

theorem emit_effect (hbounds : ∀ b, 5 ≤ tableLen b ∧ tableLen b ≤ 30)
    (hcodeLt : ∀ b, tableCode b < 2 ^ tableLen b)
    (before : List Bool) (hb8 : before.length % 8 = 0) (stream : List Bool)
    (e : huffman.Encode) (out : Slice U8)
    (hi : EncLoopState before stream e.rest e.pending.val e.bits.val) :
    Nonempty (EmitOutcome before stream e out) := by
  have hi0 : EncLoopState (before ++ bytesBits (out.val.take (0#usize).val)) stream
      e.rest e.pending.val e.bits.val := by
    simpa [bytesBits] using hi
  by_cases he : e.rest.length = 0 ∧ e.bits = 0#u32
  · have hb : (decide (e.rest.length = 0) && decide (e.bits = 0#u32)) = true := by
      simp [he.1, he.2]
    exact ⟨{
      w := 0#usize
      done := true
      enc := e
      out' := out
      call := by
        unfold huffman.Encode.Insts.Fictionet_codecEmitEmit.emit
        simp only [core.slice.Slice.is_empty, bind_ok, hb, ↓reduceIte]
      outLen := rfl
      writtenLe := by simp
      state := hi0
      doneIff := ⟨fun _ => ⟨he.1, by rw [he.2]; rfl⟩, fun _ => rfl⟩
      fullWhenNotDone := fun h => by cases h
    }⟩
  · have hb : (decide (e.rest.length = 0) && decide (e.bits = 0#u32)) = false := by
      apply Bool.eq_false_iff.mpr
      simpa only [ne_eq, Bool.and_eq_true, decide_eq_true_eq] using he
    rcases hi with ⟨hc, hn⟩ | hend
    · obtain ⟨wo⟩ := words_effect hbounds hcodeLt before stream e out hn hc
      obtain ⟨oo⟩ := octets_effect hbounds hcodeLt before hb8 stream wo.enc wo.out' wo.w
        (by rw [wo.outLen]; exact wo.writtenLe) (Or.inl ⟨wo.coded, wo.bitsLt⟩)
      exact ⟨{
        w := oo.w'
        done := oo.done
        enc := oo.enc
        out' := oo.out'
        call := by
          unfold huffman.Encode.Insts.Fictionet_codecEmitEmit.emit
          simp only [core.slice.Slice.is_empty, bind_ok, hb, Bool.false_eq_true, ↓reduceIte,
            wo.call]
          exact oo.call
        outLen := oo.outLen.trans wo.outLen
        writtenLe := by have := oo.writtenLe; have := wo.outLen; omega
        state := oo.state
        doneIff := oo.doneIff
        fullWhenNotDone := fun h => by rw [oo.fullWhenNotDone h, wo.outLen]
      }⟩
    · obtain ⟨oo⟩ := octets_effect hbounds hcodeLt before hb8 stream e out 0#usize (by simp) hi0
      exact ⟨{
        w := oo.w'
        done := oo.done
        enc := oo.enc
        out' := oo.out'
        call := by
          unfold huffman.Encode.Insts.Fictionet_codecEmitEmit.emit
          simp only [core.slice.Slice.is_empty, bind_ok, hb, Bool.false_eq_true, ↓reduceIte,
            words_empty_effect e out hend.1]
          exact oo.call
        outLen := oo.outLen
        writtenLe := oo.writtenLe
        state := oo.state
        doneIff := oo.doneIff
        fullWhenNotDone := oo.fullWhenNotDone
      }⟩

/-- `huffman::Body::emit` on a plain body delegates to `PutBytes::emit`. -/
theorem body_emit_plain_eq (pb : fictionet_codec.emit.PutBytes) (out : Slice U8) :
    huffman.Body.Insts.Fictionet_codecEmitEmit.emit (.Plain pb) out = (do
      let (p, pb1, out1) ←
        fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out
      ok (p, .Plain pb1, out1)) := by
  unfold huffman.Body.Insts.Fictionet_codecEmitEmit.emit
  rfl

/-- `huffman::Body::emit` on a Huffman body delegates to `Encode::emit`. -/
theorem body_emit_huffman_eq (e : huffman.Encode) (out : Slice U8) :
    huffman.Body.Insts.Fictionet_codecEmitEmit.emit (.Huffman e) out = (do
      let (p, e1, out1) ←
        huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out
      ok (p, .Huffman e1, out1)) := by
  unfold huffman.Body.Insts.Fictionet_codecEmitEmit.emit
  rfl

end HuffmanProofs.Effect
