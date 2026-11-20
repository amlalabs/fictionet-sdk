import CodecMeaning.RecordRead
import CodecMeaning.Read
import CodecMeaning.Pull

/-! # A whole fixed record read straight from the slice

`Layout::read` of a `layout!` record is sound (`ReadSound`, in each record's
file): a value it gives is the parser's. The Modbus readers hand it inputs
that hold the whole record, so they need the other half too: on such an
input it gives a value. These lemmas give it field by field, for the
big-endian `u16` and the `u8` fields Modbus records are made of. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire CodecMeaning

namespace ModbusRecordRead

/-- The code returns, and gives a value. -/
def GivesSome {β : Type} (m : Result (Option β)) : Prop := ∃ b, m = ok (some b)

/-- The end of the fields gives where it is. -/
theorem tuple_read_some (bytes : Slice U8) (at_ : Usize) :
    GivesSome ((Tuple.Insts.Fictionet_codecLayoutWiresTuple).read bytes at_) :=
  ⟨((), at_), rfl⟩

/-- A record's `read` calls its fields' `Wires::read` by name; the lemmas
below state it through the instance. -/
theorem pair_read_proj {W R V Vs E P Em C : Type} (LW : layout.Layout W V E P Em C)
    (WR : layout.Wires R Vs) (bytes : Slice U8) (at_ : Usize) :
    Pair.Insts.Fictionet_codecLayoutWiresPair.read LW WR bytes at_ =
      (Pair.Insts.Fictionet_codecLayoutWiresPair LW WR).read bytes at_ := rfl

/-- A field, then the rest: when the field's read gives a value on the bytes
from `at` and the rest gives one from the place after it, the pair does. -/
theorem pair_read_some {W R V Vs E P Em C : Type} (LW : layout.Layout W V E P Em C)
    (WR : layout.Wires R Vs) (hshift : ∀ v p, LW.shifted v p = ok (.Ok v))
    (bytes : Slice U8) (at_ n : Usize)
    (hread : ∀ s : Slice U8, s.val = bytes.val.drop at_.val → ∃ v, LW.read s = ok (some (v, n)))
    (hfit : at_.val + n.val ≤ Usize.max)
    (hR : ∀ next : Usize, next.val = at_.val + n.val → GivesSome (WR.read bytes next)) :
    GivesSome ((Pair.Insts.Fictionet_codecLayoutWiresPair LW WR).read bytes at_) := by
  show GivesSome (Pair.Insts.Fictionet_codecLayoutWiresPair.read LW WR bytes at_)
  unfold Pair.Insts.Fictionet_codecLayoutWiresPair.read
  obtain ⟨s, hs, hsv⟩ := rest_spec bytes at_
  obtain ⟨v, hv⟩ := hread s hsv
  rw [hs, bind_ok, hv, bind_ok]
  change GivesSome (Std.bind (LW.shifted v at_) fun r => _)
  rw [hshift, bind_ok]
  obtain ⟨next, hc, hnext⟩ := checked_add_ok at_ n hfit
  change GivesSome (Std.bind (lift (Usize.checked_add at_ n)) fun o => _)
  rw [hc, show lift (some next) = ok (some next) from rfl, bind_ok]
  obtain ⟨w, hw⟩ := hR next hnext
  change GivesSome (Std.bind (WR.read bytes next) fun o => _)
  rw [hw, bind_ok]
  exact ⟨_, rfl⟩

/-- A big-endian `u16` read from a slice of two bytes or more. -/
theorem u16_be_read_some (s : Slice U8) (h : 2 ≤ s.val.length) :
    ∃ v, (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
      parse.Be.Insts.Fictionet_codecParseEndian).read s = ok (some (v, 2#usize)) := by
  have he : (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
      parse.Be.Insts.Fictionet_codecParseEndian).read s = _ :=
    uint_read_eq 2#usize _ _ be_number u16_number s
  have hb : beNat (s.val.take 2) ≤ 65535 := by
    have hn := beNat_lt (s.val.take 2)
    have h2 : (s.val.take 2).length ≤ 2 := by simp
    have : 256 ^ (s.val.take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by omega) h2
    omega
  rw [he, ite_eq_left_of_eq_true _ _ (eq_true (show (2#usize).val ≠ 0 ∧ (2#usize).val ≤ 8 ∧
    (2#usize).val ≤ s.val.length ∧ beNat (s.val.take (2#usize).val) ≤ 65535 from
    ⟨by decide, by decide, h, hb⟩))]
  exact ⟨_, rfl⟩

/-- `Int::<u16, Be>::read`, called directly: the number of the first two
bytes when there are two, and nothing otherwise. -/
theorem u16_be_read_eq (s : Slice U8) :
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
      parse.Be.Insts.Fictionet_codecParseEndian s =
      ok (if 2 ≤ s.val.length then some (uintOf .U16 (beNat (s.val.take 2)), 2#usize)
        else none) := by
  have he : layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
      parse.Be.Insts.Fictionet_codecParseEndian s = _ :=
    uint_read_eq 2#usize _ _ be_number u16_number s
  rw [he]
  by_cases h : 2 ≤ s.val.length
  · have hb : beNat (s.val.take 2) ≤ 65535 := by
      have hn := beNat_lt (s.val.take 2)
      have h2 : (s.val.take 2).length ≤ 2 := by simp
      have : 256 ^ (s.val.take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by omega) h2
      omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show (2#usize).val ≠ 0 ∧ (2#usize).val ≤ 8 ∧
      (2#usize).val ≤ s.val.length ∧ beNat (s.val.take (2#usize).val) ≤ 65535 from
      ⟨by decide, by decide, h, hb⟩)), ite_eq_left_of_eq_true _ _ (eq_true h)]
    all_goals rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬((2#usize).val ≠ 0 ∧ (2#usize).val ≤ 8 ∧
      (2#usize).val ≤ s.val.length ∧ beNat (s.val.take (2#usize).val) ≤ 65535) from
      fun hc => h hc.2.2.1)), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- A `u8` read from a slice of one byte or more. -/
theorem u8_read_some (s : Slice U8) (h : 1 ≤ s.val.length) :
    ∃ v, (U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError).read s =
      ok (some (v, 1#usize)) := by
  have he : (U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError).read s = _ :=
    uint_read_eq 1#usize _ _ be_number u8_number s
  have hb : beNat (s.val.take 1) ≤ 255 := by
    have hn := beNat_lt (s.val.take 1)
    have h1 : (s.val.take 1).length ≤ 1 := by simp
    have : 256 ^ (s.val.take 1).length ≤ 256 ^ 1 := Nat.pow_le_pow_right (by omega) h1
    omega
  rw [he, ite_eq_left_of_eq_true _ _ (eq_true (show (1#usize).val ≠ 0 ∧ (1#usize).val ≤ 8 ∧
    (1#usize).val ≤ s.val.length ∧ beNat (s.val.take (1#usize).val) ≤ 255 from
    ⟨by decide, by decide, h, hb⟩))]
  exact ⟨_, rfl⟩

/-- A sound read that gives a value gives the verdict's value. -/
theorem read_of_some {α ε : Type} {read : Slice U8 → Result (Option (α × Usize))}
    {D : Bytes → Verdict α ε} (hs : ReadSound read D) (bytes : Slice U8)
    (hg : GivesSome (read bytes)) :
    ∃ v n, read bytes = ok (some (v, n)) ∧ D bytes.val = .last v n.val := by
  obtain ⟨⟨v, n⟩, hw⟩ := hg
  obtain ⟨o, ho, hd⟩ := hs bytes
  rw [hw] at ho
  have hoo : o = some (v, n) := by simpa only [ok.injEq] using ho.symm
  subst hoo
  exact ⟨v, n, hw, hd v n rfl⟩

/-- A sound read gives nothing where the verdict is not a value. -/
theorem read_none {α ε : Type} {read : Slice U8 → Result (Option (α × Usize))}
    {D : Bytes → Verdict α ε} (hs : ReadSound read D) (bytes : Slice U8)
    (hd : ∀ v n, D bytes.val ≠ .last v n) : read bytes = ok none := by
  obtain ⟨o, ho, hv⟩ := hs bytes
  cases o with
  | none => exact ho
  | some p => exact absurd (hv p.1 p.2 rfl) (hd _ _)

#print axioms pair_read_some
#print axioms u16_be_read_some
#print axioms u8_read_some
#print axioms read_of_some
#print axioms read_none

end ModbusRecordRead
