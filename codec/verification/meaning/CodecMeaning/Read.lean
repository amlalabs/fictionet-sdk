module

public import CodecMeaning.Uint
public import CodecMeaning.Array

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

section Uint

variable {E T : Type} (N : Usize) (endian : parse.Endian E) (number : parse.Number T)
variable {wire : Bytes → Nat} {max : Nat} {ofNat : Nat → T}

/-- The loop of `Uint::read` over the `N` bytes `field`, from `have` of
them read into `so_far`: the number of all of them. -/
theorem uint_read_loop (he : PushReads endian wire) (field : Slice U8)
    (hN : N.val ≤ 8) (hf : field.val.length = N.val) :
    ∀ k (have_ : Usize) (so_far : U64), N.val - have_.val = k → have_.val ≤ N.val →
      so_far.val = wire (field.val.take have_.val) →
      ∃ s, parse.Uint.read_loop N endian field so_far have_ = ok s ∧
        s.val = wire field.val := by
  intro k
  induction k with
  | zero =>
    intro have_ so_far hk hle hso
    have heq : have_.val = N.val := by omega
    refine ⟨so_far, ?_, ?_⟩
    · rw [parse.Uint.read_loop]
      have : ¬ have_ < N := by scalar_tac
      simp [this]
    · rw [hso, heq, ← hf, List.take_length]
  | succ k ih =>
    intro have_ so_far hk hle hso
    have hlt : have_.val < N.val := by omega
    have hlt' : have_ < N := by scalar_tac
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) field have_ =
        ok (some field.val[have_.val]) := by
      simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem (show have_.val < field.val.length by omega)]
    have hcast : (UScalar.cast .U32 have_).val = (field.val.take have_.val).length := by
      rw [UScalar.cast_val_eq, List.length_take]
      simp only [UScalarTy.numBits]
      omega
    obtain ⟨v, hv, hvv⟩ := he.push (field.val.take have_.val) so_far (UScalar.cast .U32 have_)
      field.val[have_.val] (by rw [List.length_take]; omega) hcast hso
    obtain ⟨h1, hh1, hh1v⟩ := ok_of_spec (Usize.add_spec (x := have_) (y := 1#usize)
      (by scalar_tac))
    have hnext : v.val = wire (field.val.take h1.val) := by
      have h1v : h1.val = have_.val + 1 := by simp [hh1v]
      rw [hvv, h1v, List.take_succ_eq_append_getElem (by omega)]
    obtain ⟨s, hs, hsv⟩ := ih h1 v (by rw [hh1v]; simp; omega) (by rw [hh1v]; simp; omega)
      hnext
    refine ⟨s, ?_, hsv⟩
    rw [parse.Uint.read_loop]
    simp [hlt', hget, lift, hv, hh1, hs]

/-- `Uint::read` reads what the parser reads: the number of the first `N`
bytes when the verdict is that number, and nothing otherwise. -/
theorem uint_read (he : PushReads endian wire) (hn : NumberReads number max ofNat)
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
    obtain ⟨s, hs, hsv⟩ := uint_read_loop N endian he field (by omega)
      (by rw [hfv, List.length_take]; omega) _ 0#usize 0#u64 rfl (by simp)
      (by simp [he.nil])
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
theorem uint_read_eq (he : PushReads endian wire) (hn : NumberReads number max ofNat)
    (bytes : Slice U8) :
    parse.Uint.read N endian number bytes =
      ok (if N.val ≠ 0 ∧ N.val ≤ 8 ∧ N.val ≤ bytes.val.length ∧
          wire (bytes.val.take N.val) ≤ max
        then some (ofNat (wire (bytes.val.take N.val)), N) else none) := by
  obtain ⟨o, ho, hiff⟩ := uint_read N endian number he hn bytes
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
  ReadSound.of_exact (uint_read 1#usize _ _ be_push u8_number)

theorem u16_be_read_sound :
    ReadSound
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
        parse.Be.Insts.Fictionet_codecParseEndian)
      (uintReads 2#usize beNat 65535 (uintOf .U16)) :=
  ReadSound.of_exact (uint_read 2#usize _ _ be_push u16_number)

theorem u16_le_read_sound :
    ReadSound
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
        parse.Le.Insts.Fictionet_codecParseEndian)
      (uintReads 2#usize leNat 65535 (uintOf .U16)) :=
  ReadSound.of_exact (uint_read 2#usize _ _ le_push u16_number)

theorem u32_be_read_sound :
    ReadSound
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.read
        parse.Be.Insts.Fictionet_codecParseEndian)
      (uintReads 4#usize beNat 4294967295 (uintOf .U32)) :=
  ReadSound.of_exact (uint_read 4#usize _ _ be_push u32_number)

theorem u32_le_read_sound :
    ReadSound
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.read
        parse.Le.Insts.Fictionet_codecParseEndian)
      (uintReads 4#usize leNat 4294967295 (uintOf .U32)) :=
  ReadSound.of_exact (uint_read 4#usize _ _ le_push u32_number)

theorem u64_be_read_sound :
    ReadSound
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError.read
        parse.Be.Insts.Fictionet_codecParseEndian)
      (uintReads 8#usize beNat 18446744073709551615 (uintOf .U64)) :=
  ReadSound.of_exact (uint_read 8#usize _ _ be_push u64_number)

theorem u64_le_read_sound :
    ReadSound
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError.read
        parse.Le.Insts.Fictionet_codecParseEndian)
      (uintReads 8#usize leNat 18446744073709551615 (uintOf .U64)) :=
  ReadSound.of_exact (uint_read 8#usize _ _ le_push u64_number)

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
