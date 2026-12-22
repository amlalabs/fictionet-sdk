module

public import QpackProofs.Effect.Huffman
import all FictionetProtoQpack.Groups.decoder_huffman_flag
import all FictionetProtoQpack.Groups.decoder_read_str
import all FictionetProtoQpack.Groups.decoder_read_str8

@[expose] public section

set_option autoImplicit false

/-! # String literals

`readStrAt` is `Qpack.readStr` at the front of a byte list; `readStr8_eq`:
`Qpack.readStr8` is `readStrAt` with an 8-bit prefix. `TextHolds` says
which string a translated `Text` stands for: its octets in the block, read
through `Qpack.huffmanDecode` when its Huffman flag is set.

`read_str_spec`: `decoder::read_str` is `readStrAt` at its position. It reads
the length with `read_int` at prefix `p - 1`, then checks it against
`string_max` (`overLimit`) and the octets left (`truncated`), in the spec's
order, then decodes Huffman data with `huffman_length`. The block's length
is bounded so that `huffman_length`'s count fits in a `usize`. -/

open Aeneas Aeneas.Std Result
open Library PrefixIntRefines
open fictionet_proto_qpack

namespace QpackRefines

/-- A string literal at the front of `bytes`, with an `n`-bit prefix (`Qpack.readStr8` is
`readStrAt lim 8`). -/
def readStrAt (lim : Qpack.Limits) (n : Nat) : Qpack.Bytes → Except Qpack.Fail (Qpack.Bytes × Qpack.Bytes)
  | [] => .error .truncated
  | b :: rest => Qpack.readStr lim n b rest

theorem readStr8_eq (lim : Qpack.Limits) (bytes : Qpack.Bytes) :
    Qpack.readStr8 lim bytes = readStrAt lim 8 bytes := by
  cases bytes <;> rfl

/-- A text's place in the block and the string it stands for. -/
def TextHolds (block : List U8) (t : decoder.Text) (s : List UInt8) : Prop :=
  t.start.val ≤ t.end.val ∧ t.end.val ≤ block.length ∧ t.length.val = s.length ∧
    (if t.huffman then Qpack.huffmanDecode (dataOf block t.start.val t.end.val) = some s
     else dataOf block t.start.val t.end.val = s)

/-! ## Octets and bits -/

theorem and_two_pow_ne (n k : Nat) : n &&& 2 ^ k ≠ 0 ↔ n / 2 ^ k % 2 = 1 := by
  rw [Nat.land_comm, Nat.two_pow_and, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : n / 2 ^ k % 2 = 1
  · simp [h]
  · simp [h]

/-- The flag `w = 2^k` of an octet, tested as the translation tests it, is
the spec's test. -/
theorem and_bit (x w : U8) (k : Nat) (hw : w.val = 2 ^ k) :
    (x &&& w != 0#u8) = (x.val / 2 ^ k % 2 == 1) := by
  have h : (x &&& w = 0#u8) ↔ ¬ x.val / 2 ^ k % 2 = 1 := by
    rw [UScalar.eq_equiv, UScalar.val_and, hw, ← and_two_pow_ne]
    simp
  by_cases hb : x.val / 2 ^ k % 2 = 1
  · have : ¬ (x &&& w = 0#u8) := fun e => h.mp e hb
    simp [this, hb]
  · have : x &&& w = 0#u8 := h.mpr hb
    simp [this, hb]

theorem octs_drop_cons (block : Slice U8) (here : Usize) (hat : here.val < block.val.length) :
    octs (block.val.drop here.val) =
      oct (block.val[here.val]'hat) :: octs (block.val.drop (here.val + 1)) := by
  rw [List.drop_eq_getElem_cons hat]
  rfl

theorem readIntAt_cons (lim : Qpack.Limits) (u : Qpack.IntUse) (n : Nat) (b : UInt8)
    (rest : Qpack.Bytes) : readIntAt lim u n (b :: rest) = Qpack.readInt lim u n b rest := rfl

theorem octs_length (l : List U8) : (octs l).length = l.length := by
  simp [octs]

theorem octs_take_drop (block : List U8) (start k : Nat) :
    (octs (block.drop start)).take k = dataOf block start (start + k) := by
  simp [dataOf, octs, List.map_take]

theorem octs_drop_drop (block : List U8) (start k : Nat) :
    (octs (block.drop start)).drop k = octs (block.drop (start + k)) := by
  rw [← octs_drop, List.drop_drop]

theorem huffman_flag_spec (p : U8) (N : Nat) (hN : N = 8 ∨ N = 6 ∨ N = 4) (hp : p.val = N) :
    ∃ f, decoder.huffman_flag p = ok f ∧ f.val = 2 ^ (N - 1) := by
  have h8 : (8#u8).val = 8 := rfl
  have h6 : (6#u8).val = 6 := rfl
  unfold decoder.huffman_flag
  rcases hN with rfl | rfl | rfl
  · have e : p = 8#u8 := UScalar.val_eq_imp _ _ (by rw [hp, h8])
    simp only [e, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  · have e : p = 6#u8 := UScalar.val_eq_imp _ _ (by rw [hp, h6])
    simp only [e, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  · have n8 : ¬ p = 8#u8 := fun e => by rw [e, h8] at hp; cases hp
    have n6 : ¬ p = 6#u8 := fun e => by rw [e, h6] at hp; cases hp
    simp only [n8, n6, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩

/-! ## `read_str` -/

theorem limitsOf_string (L : decoder.Limits) : (limitsOf L).maxStringLength = L.string_max.val := rfl

/-- Named outcome when `read_str` or `read_str8` succeeds. -/
structure ReadStrOk (L : decoder.Limits) (N : Nat) (block : Slice U8) (here : Usize)
    (t : decoder.Text) (next : Usize) where
  str : Qpack.Bytes
  reads : readStrAt (limitsOf L) N (octs (block.val.drop here.val)) =
    .ok (str, octs (block.val.drop next.val))
  holds : TextHolds block.val t str
  nextEq : next = t.end
  lt : here.val < next.val

theorem ReadStrOk.reads8 {L : decoder.Limits} {block : Slice U8} {here : Usize}
    {t : decoder.Text} {next : Usize} (h : ReadStrOk L 8 block here t next) :
    Qpack.readStr8 (limitsOf L) (octs (block.val.drop here.val)) =
      .ok (h.str, octs (block.val.drop next.val)) := by
  rw [readStr8_eq]; exact h.reads

theorem read_str_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize)
    (p : U8) (N : Nat) (hN : N = 8 ∨ N = 6 ∨ N = 4) (hp : p.val = N)
    (hat : here.val ≤ block.val.length) :
    ∃ r, decoder.read_str block here p L = ok r ∧
      match r with
      | .Ok (t, next) => Nonempty (ReadStrOk L N block here t next)
      | .Err f => readStrAt (limitsOf L) N (octs (block.val.drop here.val)) = .error (failOf f) := by
  have hmax := block.property
  by_cases hin : here.val < block.val.length
  swap
  · have hge : here ≥ Slice.len block := by
      apply (UScalar.le_equiv _ _).mpr
      simp only [Slice.len_val, Slice.length]
      omega
    have hnil : block.val.drop here.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨.Err .Truncated, ?_, ?_⟩
    · unfold decoder.read_str
      simp only [hge, ↓reduceIte]
    · simp only [hnil, octs, List.map_nil, readStrAt, failOf]
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block here (by simpa using hin))
  have hcons := octs_drop_cons block here hin
  rw [← hxv] at hcons
  have hge : ¬ here ≥ Slice.len block := by
    intro h
    have := (UScalar.le_equiv _ _).mp h
    simp only [Slice.len_val, Slice.length] at this
    omega
  obtain ⟨f, hf, hfv⟩ := huffman_flag_spec p N hN hp
  have hflag := and_bit x f (N - 1) hfv
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (U8.sub_spec (x := p) (y := 1#u8)
    (by have : (1#u8).val = 1 := rfl; rw [this, hp]; omega))
  have hi4n : i4.val = N - 1 := by
    have : (1#u8).val = 1 := rfl
    simp only [this, hp] at hi4v
    omega
  obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .stringLength block here i4
    ⟨N - 1, by omega, by omega⟩ hi4n hat
  rw [hcons, readIntAt_cons] at hspec
  unfold decoder.read_str
  simp only [hge, ↓reduceIte, hx, hf, bind_ok, lift, hi4, hr]
  have hoct : (oct x).toNat = x.val := oct_toNat x
  cases r with
  | Err e =>
    refine ⟨.Err e, rfl, ?_⟩
    rw [hcons]
    simp only [readStrAt, Qpack.readStr, hspec]
  | Ok found =>
    obtain ⟨v, next⟩ := found
    obtain ⟨hint, hlt, hnext⟩ := hspec
    dsimp only at hint
    have hR : (octs (block.val.drop next.val)).length = block.val.length - next.val := by
      rw [octs_length, List.length_drop]
    rw [hcons]
    simp only [readStrAt, Qpack.readStr, hint, hoct, limitsOf_string, hR, octs_take_drop,
      octs_drop_drop, beq_iff_eq, uncurry_apply_pair]
    by_cases hover : v.val > L.string_max.val
    · have hgt : v > L.string_max := (UScalar.lt_equiv _ _).mpr hover
      refine ⟨.Err .OverLimit, by simp only [hgt, ↓reduceIte], ?_⟩
      simp only [hover, ↓reduceIte, failOf]
    have hngt : ¬ v > L.string_max := fun h => hover ((UScalar.lt_equiv _ _).mp h)
    simp only [hngt, hover, ↓reduceIte]
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len block) (y := next)
      (by simp only [Slice.len_val, Slice.length]; omega))
    simp only [Slice.len_val, Slice.length] at hi6v
    have hi7 : (UScalar.cast .U64 i6).val = block.val.length - next.val := by
      rw [UScalar.cast_val_eq, ← hi6v.1]
      have big : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i6.hmax big)
    simp only [hi6, bind_ok]
    by_cases hshort : block.val.length - next.val < v.val
    · have hgt : v > UScalar.cast .U64 i6 := (UScalar.lt_equiv _ _).mpr (by rw [hi7]; exact hshort)
      refine ⟨.Err .Truncated, by simp only [hgt, ↓reduceIte], ?_⟩
      simp only [hshort, ↓reduceIte, failOf]
    have hngt7 : ¬ v > UScalar.cast .U64 i6 := fun h => hshort (by
      have := (UScalar.lt_equiv _ _).mp h; rw [hi7] at this; exact this)
    simp only [hngt7, hshort, ↓reduceIte]
    have hi8 : (UScalar.cast .Usize v).val = v.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : v.val ≤ i6.val) i6.hmax)
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := next) (y := UScalar.cast .Usize v)
      (by rw [hi8]; omega))
    rw [hi8] at hev
    simp only [he, bind_ok]
    have hel : e.val ≤ block.val.length := by omega
    have hdrop : octs (block.val.drop (next.val + v.val)) = octs (block.val.drop e.val) := by
      rw [hev]
    rw [hflag, hdrop, ← hev]
    by_cases hh : x.val / 2 ^ (N - 1) % 2 = 1
    · simp only [hh, beq_self_eq_true, ↓reduceIte]
      obtain ⟨r1, hr1, hres⟩ := huffman_length_spec block next e (by omega) hel (by omega)
      rw [hr1, bind_ok]
      cases r1 with
      | Ok n =>
        obtain ⟨s, hs, hn⟩ := hres
        exact ⟨_, rfl, ⟨{
          str := s
          reads := by
            rw [hcons]
            simp only [readStrAt, Qpack.readStr, hint, hoct, limitsOf_string, hR, octs_take_drop,
              octs_drop_drop, hover, hshort, ↓reduceIte, hh, beq_self_eq_true, hdrop]
            rw [← hev, hs]
          holds := ⟨by dsimp only; omega, hel, hn, by simp only [↓reduceIte]; exact hs⟩
          nextEq := rfl
          lt := by omega
        }⟩⟩
      | Err f' =>
        obtain ⟨rfl, hnone⟩ := hres
        refine ⟨_, rfl, ?_⟩
        simp only [hnone, failOf]
    · have hb' : (x.val / 2 ^ (N - 1) % 2 == 1) = false := by simpa using hh
      simp only [hh, hb', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i9, hi9, hi9v⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := next) (by omega))
      rw [hi9, bind_ok]
      exact ⟨_, rfl, ⟨{
        str := dataOf block.val next.val e.val
        reads := by
          rw [hcons]
          simp only [readStrAt, Qpack.readStr, hint, hoct, limitsOf_string, hR, octs_take_drop,
            octs_drop_drop, hover, hshort, ↓reduceIte, hb', Bool.false_eq_true, hdrop]
          rw [← hev]
        holds := ⟨by dsimp only; omega, hel, by
          simp only [dataOf, octs_length, List.length_take, List.length_drop]; omega,
          by simp only [Bool.false_eq_true, ↓reduceIte]⟩
        nextEq := rfl
        lt := by omega
      }⟩⟩

theorem read_str8_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val ≤ block.val.length) :
    ∃ r, decoder.read_str8 block here L = ok r ∧
      match r with
      | .Ok (t, next) => Nonempty (ReadStrOk L 8 block here t next)
      | .Err f => Qpack.readStr8 (limitsOf L) (octs (block.val.drop here.val)) = .error (failOf f) := by
  rw [readStr8_eq]
  unfold decoder.read_str8
  exact read_str_spec L hL block hb here 8#u8 8 (Or.inl rfl) rfl hat

end QpackRefines
