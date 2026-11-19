module

public import CodecMeaning.Uint
public import CodecMeaning.Array
public import CodecMeaning.Checksum

@[expose] public section

/-! # Reading a value straight from a slice

`Layout::read` reads a value from the start of a slice without a parser.
It gives the value and the count of bytes it takes only when the parser,
from its start, gives that value on those bytes (`ReadSound`): a value read
from the slice is one the parser reads. When it gives nothing, the bytes go
to the parser, which says what they are.

A number (`Uint::read`) and an array (`ReadArray::read`) read exactly what
their parsers read: a value whenever the verdict is a value
(`uint_read`, `array_read`). -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- A slice read agrees with the verdict `D`: it always returns, and a value
it gives, with the count of bytes it takes, is the verdict's value. -/
def ReadSound {α ε : Type} (read : Slice U8 → Result (Option (α × Usize)))
    (D : Bytes → Verdict α ε) : Prop :=
  ∀ bytes, ∃ o, read bytes = ok o ∧ ∀ v (n : Usize), o = some (v, n) → D bytes.val = .last v n.val

/-! ## A number in one load -/

/-- What a byte order's `number` computes, read with `wire` (`beNat` or
`leNat`): the number of a field of at most eight bytes. -/
structure NumberOf {E : Type} (endian : parse.Endian E) (wire : Bytes → Nat) : Prop where
  number : ∀ field : Slice U8, field.val.length ≤ 8 →
    ∃ v : U64, endian.number field = ok v ∧ v.val = wire field.val

/-- `byte_or_zero` is the byte at `at`, or zero past the end. -/
theorem byte_or_zero_spec (bytes : Slice U8) (at_ : Usize) :
    parse.byte_or_zero bytes at_ = ok (bytes.val.getD at_.val 0#u8) := by
  unfold parse.byte_or_zero
  rw [get_usize, bind_ok]
  split
  · rename_i h
    simp [List.getD, h]
  · rename_i b h
    simp [List.getD, h]

/-- The bytes of a list of at most eight, then zeros, is the list of its
first eight bytes or zero. -/
theorem front_bytes (l : Bytes) (h : l.length ≤ 8) :
    [l.getD 0 0#u8, l.getD 1 0#u8, l.getD 2 0#u8, l.getD 3 0#u8, l.getD 4 0#u8, l.getD 5 0#u8,
      l.getD 6 0#u8, l.getD 7 0#u8] = l ++ List.replicate (8 - l.length) 0#u8 := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp at h; omega

/-- `front_word` puts the field's bytes first and zeros after them. -/
theorem front_word_spec (field : Slice U8) (h : field.val.length ≤ 8) :
    ∃ w : Array U8 8#usize, parse.front_word field = ok w ∧
      w.val = field.val ++ List.replicate (8 - field.val.length) 0#u8 := by
  unfold parse.front_word
  simp only [byte_or_zero_spec, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [← front_bytes field.val h]
  rfl

/-- Zeros after a big-endian number shift it up a byte each. -/
theorem beNat_append_zeros (l : Bytes) (k : Nat) :
    beNat (l ++ List.replicate k 0#u8) = beNat l * 256 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, beNat_append_byte, ih]
    simp [pow_succ, Nat.mul_assoc]

/-- Zeros after a little-endian number add nothing. -/
theorem leNat_append_zeros (l : Bytes) (k : Nat) :
    leNat (l ++ List.replicate k 0#u8) = leNat l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, leNat_append_byte, ih]
    simp

/-- `Be::number` is the big-endian number of the field. -/
theorem be_number : NumberOf parse.Be.Insts.Fictionet_codecParseEndian beNat := by
  refine ⟨fun field h => ?_⟩
  obtain ⟨w, hw, hwv⟩ := front_word_spec field h
  have hv : (core.num.U64.from_be_bytes w).val = beNat field.val * 256 ^ (8 - field.val.length) := by
    rw [u64_from_be_bytes, hwv, beNat_append_zeros]
  have hc := Usize.checked_sub_bv_spec 8#usize (Slice.len field)
  cases hcs : Usize.checked_sub 8#usize (Slice.len field) with
  | none =>
    rw [hcs] at hc
    simp [Slice.len] at hc
    omega
  | some zeros =>
    rw [hcs] at hc
    have hz : zeros.val = 8 - field.val.length := by
      have := hc.2.1
      simp [Slice.len] at this
      omega
    by_cases hlt : zeros.val < 8
    · obtain ⟨sh, hsh, hshv⟩ := ok_of_spec (Usize.mul_spec (x := zeros) (y := 8#usize)
        (by scalar_tac))
      obtain ⟨r, hr, hrv, -⟩ := ok_of_spec (U64.ShiftRight_spec (core.num.U64.from_be_bytes w) sh
        (by simp at hshv; omega))
      refine ⟨r, ?_, ?_⟩
      · simp only [parse.Be.Insts.Fictionet_codecParseEndian.number, hw, lift, bind_ok, hcs,
          show zeros < 8#usize by scalar_tac, ↓reduceIte, hsh, hr]
      · rw [hrv, hv, Nat.shiftRight_eq_div_pow]
        simp at hshv
        rw [hshv, hz, show (256 : Nat) ^ (8 - field.val.length) = 2 ^ ((8 - field.val.length) * 8) by
          rw [Nat.mul_comm, Nat.pow_mul]]
        exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    · have h0 : field.val = [] := by
        apply List.eq_nil_of_length_eq_zero; omega
      refine ⟨0#u64, ?_, by simp [h0]⟩
      simp only [parse.Be.Insts.Fictionet_codecParseEndian.number, hw, lift, bind_ok, hcs,
        show ¬ zeros < 8#usize by scalar_tac, ↓reduceIte]

/-- `Le::number` is the little-endian number of the field. -/
theorem le_number : NumberOf parse.Le.Insts.Fictionet_codecParseEndian leNat := by
  refine ⟨fun field h => ?_⟩
  obtain ⟨w, hw, hwv⟩ := front_word_spec field h
  refine ⟨core.num.U64.from_le_bytes w, ?_, ?_⟩
  · simp [parse.Le.Insts.Fictionet_codecParseEndian.number, hw]
  · rw [u64_from_le_bytes, hwv, leNat_append_zeros]

section Uint

variable {E T : Type} (N : Usize) (endian : parse.Endian E) (number : parse.Number T)
variable {wire : Bytes → Nat} {max : Nat} {ofNat : Nat → T}

/-- `Uint::read` reads what the parser reads: the number of the first `N`
bytes when the verdict is that number, and nothing otherwise. -/
theorem uint_read (hw : NumberOf endian wire) (hn : NumberReads number max ofNat)
    (bytes : Slice U8) :
    ∃ o, parse.Uint.read N endian number bytes = ok o ∧
      ∀ v (n : Usize), o = some (v, n) ↔ uintReads N wire max ofNat bytes.val = .last v n.val := by
  by_cases hbad : N.val = 0 ∨ 8 < N.val
  · refine ⟨none, ?_, ?_⟩
    · unfold parse.Uint.read
      rcases hbad with h | h
      · have h0 : N = 0#usize := by scalar_tac
        simp [h0]
      · have h0 : N ≠ 0#usize := by intro h0; rw [h0] at h; simp at h
        have h8 : N > 8#usize := by scalar_tac
        simp [h0, h8]
    · intro v n
      simp [uintReads, hbad]
  have h0 : N ≠ 0#usize := by intro h0; apply hbad; left; rw [h0]; rfl
  have h8 : ¬ N > 8#usize := by scalar_tac
  have hlen := bytes.property
  by_cases hshort : N.val ≤ bytes.val.length
  · let field : Slice U8 := Slice.from (bytes.val.slice 0 N.val) (by
      simp only [List.slice, List.drop_zero, List.length_take]; scalar_tac)
    have hfv : field.val = bytes.val.take N.val := by simp [field, List.slice]
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
        { «end» := N } = ok (some field) := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show N ≤ bytes.length by scalar_tac, field]
    obtain ⟨s, hs, hsv⟩ := hw.number field (by rw [hfv, List.length_take]; omega)
    rw [hfv] at hsv
    have hnr := uint_narrow number hn s
    by_cases hm : s.val ≤ max
    · refine ⟨some (ofNat s.val, N), ?_, ?_⟩
      · unfold parse.Uint.read
        simp [h0, h8, hget, hs, hnr, hm]
      · intro v n
        simp only [uintReads, hbad, ↓reduceIte, hshort, ← hsv, hm, Option.some.injEq,
          Prod.mk.injEq, Verdict.last.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, hn⟩; exact ⟨rfl, UScalar.eq_of_val_eq hn⟩
    · refine ⟨none, ?_, ?_⟩
      · unfold parse.Uint.read
        simp [h0, h8, hget, hs, hnr, hm]
      · intro v n
        simp [uintReads, hbad, hshort, ← hsv, hm]
  · refine ⟨none, ?_, ?_⟩
    · have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
          { «end» := N } = ok none := by
        simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
        scalar_tac
      unfold parse.Uint.read
      simp [h0, h8, hget]
    · intro v n
      simp only [uintReads, hbad, ↓reduceIte, hshort, reduceCtorEq]

/-- What `Uint::read` returns, as a value: the number of the first `N`
bytes and `N`, when the width is one to eight, there are `N` bytes, and `T`
holds the number; nothing otherwise. -/
theorem uint_read_eq (hw : NumberOf endian wire) (hn : NumberReads number max ofNat)
    (bytes : Slice U8) :
    parse.Uint.read N endian number bytes =
      ok (if N.val ≠ 0 ∧ N.val ≤ 8 ∧ N.val ≤ bytes.val.length ∧
          wire (bytes.val.take N.val) ≤ max
        then some (ofNat (wire (bytes.val.take N.val)), N) else none) := by
  obtain ⟨o, ho, hiff⟩ := uint_read N endian number hw hn bytes
  rw [ho]
  congr 1
  split
  · rename_i hc
    obtain ⟨h0, h8, hl, hm⟩ := hc
    have hv : uintReads N wire max ofNat bytes.val =
        .last (ofNat (wire (bytes.val.take N.val))) N.val := by
      simp [uintReads, h0, show ¬ 8 < N.val by omega, hl, hm]
    exact (hiff _ N).mpr hv
  · rename_i hc
    cases o with
    | none => rfl
    | some p =>
      obtain ⟨v, n⟩ := p
      have hv := (hiff v n).mp rfl
      exfalso
      apply hc
      unfold uintReads at hv
      split at hv
      · simp at hv
      · rename_i hbad
        split at hv
        · rename_i hl
          split at hv
          · rename_i hm
            exact ⟨by omega, by omega, hl, hm⟩
          · simp at hv
        · simp at hv

end Uint

/-- `ReadArray::read` reads what the parser reads: the first `N` bytes when
there are `N`, and nothing otherwise. -/
theorem array_read (N : Usize) (bytes : Slice U8) :
    ∃ o, parse.ReadArray.read N bytes = ok o ∧
      ∀ v (n : Usize), o = some (v, n) ↔ arrayReads N bytes.val = .last v n.val := by
  have hlen := bytes.property
  by_cases hshort : N.val ≤ bytes.val.length
  · let field : Slice U8 := Slice.from (bytes.val.slice 0 N.val) (by
      simp only [List.slice, List.drop_zero, List.length_take]; scalar_tac)
    have hfv : field.val = bytes.val.take N.val := by simp [field, List.slice]
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
        { «end» := N } = ok (some field) := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show N ≤ bytes.length by scalar_tac, field]
    have hfl : field.length = N.val := by
      simp [Slice.length, hfv]
      omega
    let held : Array U8 N := Array.from (bytes.val.take N.val) (by rw [List.length_take]; omega)
    refine ⟨some (held, N), ?_, ?_⟩
    · unfold parse.ReadArray.read
      simp only [hget, bind_ok, core.array.TryFromArrayCopySlice.try_from, hfl, ↓reduceDIte]
      congr 2
      simp [held, hfv]
    · intro v n
      simp only [arrayReads, hshort, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
        Verdict.last.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, hn⟩; exact ⟨rfl, UScalar.eq_of_val_eq hn⟩
  · refine ⟨none, ?_, ?_⟩
    · have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
          { «end» := N } = ok none := by
        simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
        scalar_tac
      unfold parse.ReadArray.read
      simp [hget]
    · intro v n
      simp only [arrayReads, hshort, ↓reduceDIte, reduceCtorEq]

/-- A read that gives exactly the verdict's values is sound. -/
theorem ReadSound.of_exact {α ε : Type} {read : Slice U8 → Result (Option (α × Usize))}
    {D : Bytes → Verdict α ε}
    (h : ∀ bytes, ∃ o, read bytes = ok o ∧ ∀ v (n : Usize), o = some (v, n) ↔ D bytes.val = .last v n.val) :
    ReadSound read D := by
  intro bytes
  obtain ⟨o, ho, hiff⟩ := h bytes
  exact ⟨o, ho, fun v n hv => (hiff v n).mp hv⟩

/-! ## The layouts that read a number or an array -/

theorem u8_read_sound :
    ReadSound U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.read
      (uintReads 1#usize beNat 255 (uintOf .U8)) :=
  ReadSound.of_exact (uint_read 1#usize _ _ be_number u8_number)

theorem u16_be_read_sound :
    ReadSound
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
        parse.Be.Insts.Fictionet_codecParseEndian)
      (uintReads 2#usize beNat 65535 (uintOf .U16)) :=
  ReadSound.of_exact (uint_read 2#usize _ _ be_number u16_number)

theorem u16_le_read_sound :
    ReadSound
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
        parse.Le.Insts.Fictionet_codecParseEndian)
      (uintReads 2#usize leNat 65535 (uintOf .U16)) :=
  ReadSound.of_exact (uint_read 2#usize _ _ le_number u16_number)

theorem u32_be_read_sound :
    ReadSound
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.read
        parse.Be.Insts.Fictionet_codecParseEndian)
      (uintReads 4#usize beNat 4294967295 (uintOf .U32)) :=
  ReadSound.of_exact (uint_read 4#usize _ _ be_number u32_number)

theorem u32_le_read_sound :
    ReadSound
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.read
        parse.Le.Insts.Fictionet_codecParseEndian)
      (uintReads 4#usize leNat 4294967295 (uintOf .U32)) :=
  ReadSound.of_exact (uint_read 4#usize _ _ le_number u32_number)

theorem u64_be_read_sound :
    ReadSound
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError.read
        parse.Be.Insts.Fictionet_codecParseEndian)
      (uintReads 8#usize beNat 18446744073709551615 (uintOf .U64)) :=
  ReadSound.of_exact (uint_read 8#usize _ _ be_number u64_number)

theorem u64_le_read_sound :
    ReadSound
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError.read
        parse.Le.Insts.Fictionet_codecParseEndian)
      (uintReads 8#usize leNat 18446744073709551615 (uintOf .U64)) :=
  ReadSound.of_exact (uint_read 8#usize _ _ le_number u64_number)

theorem array_read_sound (N : Usize) :
    ReadSound (ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.read N)
      (arrayReads N) :=
  ReadSound.of_exact (array_read N)

#print axioms uint_read
#print axioms array_read
#print axioms u8_read_sound
#print axioms u16_be_read_sound
#print axioms u16_le_read_sound
#print axioms u32_be_read_sound
#print axioms u32_le_read_sound
#print axioms u64_be_read_sound
#print axioms u64_le_read_sound
#print axioms array_read_sound

end CodecMeaning
