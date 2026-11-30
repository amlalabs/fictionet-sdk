module

public import Huffman.Facts.ProtoSpec
public import Huffman.Spec.IntEquivalence

section

@[expose] public section

namespace Fictionet.Spec.Huffman.Before
open Fictionet.Spec.Huffman
end Fictionet.Spec.Huffman.Before
namespace Fictionet.Spec.Huffman.IntEquivalence
open Fictionet.Spec.Huffman
theorem ofShared_toShared (lim : Before.IntLimits) : ofShared (toShared lim) = lim := rfl

theorem toShared_ofShared (lim : IntLimits) : toShared (ofShared lim) = lim := rfl

/-! ## The representation -/

theorem prefixSize_iff (N : Nat) : Before.PrefixSize N ↔ PrefixSize N := Iff.rfl

/-- The old continuation-octet conditions are the prefix-int continuation
list. -/
theorem isContList_iff : ∀ cont : List Byte,
    PrefixInt.isContList cont = true ↔
      cont ≠ [] ∧ (∀ b ∈ cont.dropLast, 128 ≤ b.toNat) ∧ (∀ b ∈ cont.getLast?, b.toNat < 128)
  | [] => by simp [PrefixInt.isContList]
  | [c] => by simp [PrefixInt.isContList, PrefixInt.contFlag]
  | c :: d :: rest => by
    have ih := isContList_iff (d :: rest)
    simp only [PrefixInt.isContList, Bool.and_eq_true, PrefixInt.contFlag, decide_eq_true_eq,
      ih, List.dropLast_cons_cons, List.getLast?_cons_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hc, -, hd, hl⟩
      exact ⟨List.cons_ne_nil _ _, ⟨hc, hd⟩, hl⟩
    · rintro ⟨-, ⟨hc, hd⟩, hl⟩
      exact ⟨hc, List.cons_ne_nil _ _, hd, hl⟩

theorem intRep_iff (N v : Nat) (first : Byte) (cont : List Byte) :
    Before.IntRep N v first cont ↔ IntRep N v first cont := by
  have hp : prefixOf N first = first.toNat % 2 ^ N := rfl
  have hle : first.toNat % 2 ^ N ≤ 2 ^ N - 1 := by
    have := Nat.mod_lt first.toNat (Nat.two_pow_pos N)
    omega
  constructor
  · rintro ⟨hN, h⟩
    refine ⟨hN, ?_⟩
    rw [PrefixInt.represents_iff_shape]
    change (if first.toNat % 2 ^ N < 2 ^ N - 1 then cont = [] ∧ v = first.toNat % 2 ^ N
      else first.toNat % 2 ^ N = 2 ^ N - 1 ∧ PrefixInt.isContList cont = true ∧
        v = 2 ^ N - 1 + contValue cont)
    split at h
    · obtain ⟨rfl, rfl⟩ := h
      split
      · exact ⟨rfl, rfl⟩
      · omega
    · obtain ⟨hne, hd, hl, rfl⟩ := h
      split
      · omega
      · exact ⟨by omega, (isContList_iff cont).mpr ⟨hne, hd, hl⟩, rfl⟩
  · rintro ⟨hN, h⟩
    refine ⟨hN, ?_⟩
    rw [PrefixInt.represents_iff_shape] at h
    change (if first.toNat % 2 ^ N < 2 ^ N - 1 then cont = [] ∧ v = first.toNat % 2 ^ N
      else first.toNat % 2 ^ N = 2 ^ N - 1 ∧ PrefixInt.isContList cont = true ∧
        v = 2 ^ N - 1 + contValue cont) at h
    split at h
    · obtain ⟨rfl, rfl⟩ := h
      split
      · exact ⟨rfl, rfl⟩
      · omega
    · obtain ⟨-, hc, rfl⟩ := h
      split
      · omega
      · exact ⟨(isContList_iff cont).mp hc |>.1, (isContList_iff cont).mp hc |>.2.1,
          (isContList_iff cont).mp hc |>.2.2, rfl⟩

theorem withinLimits_iff (lim : Before.IntLimits) (v : Nat) (first : Byte) (cont : List Byte) :
    Before.WithinLimits lim v cont ↔ PrefixInt.Within (toShared lim) (first :: cont) v := by
  simp only [Before.WithinLimits, PrefixInt.Within, toShared, List.length_cons]
  omega

theorem intEncodes_iff (N v high : Nat) (out : List Byte) :
    Before.IntEncodes N v high out ↔ IntEncodes N v high out := by
  constructor
  · rintro ⟨first, cont, rfl, hr, hf⟩
    obtain ⟨hN, hr'⟩ := (intRep_iff N v first cont).mp hr
    exact ⟨hN, hr', first, cont, rfl, hf⟩
  · rintro ⟨hN, hr, first, cont, rfl, hf⟩
    exact ⟨first, cont, rfl, (intRep_iff N v first cont).mpr ⟨hN, hr⟩, hf⟩

theorem intRepMinimal_iff (N v : Nat) (first : Byte) (cont : List Byte) :
    Before.IntRepMinimal N v first cont ↔ IntRepMinimal N v first cont := by
  unfold Before.IntRepMinimal IntRepMinimal PrefixInt.IsMinimal
  rw [intRep_iff]
  apply and_congr_right
  intro _
  cases cont with
  | nil => simp
  | cons c cs =>
    cases h : (c :: cs).getLast? with
    | none => simp at h
    | some l =>
      have hz : l.toNat = 0 ↔ l = 0 :=
        ⟨fun e => UInt8.toNat_inj.mp (by simpa using e), fun e => by subst e; rfl⟩
      have hn : cs.length + 1 = 1 ↔ cs.length + 1 + 1 ≤ 2 := by omega
      rw [List.getLast?_cons_cons, h]
      simp only [Option.mem_def, Option.some.injEq, forall_eq', List.length_cons, ne_eq, hz, hn]

theorem intEncoderCorrect_iff (N : Nat) (enc : Nat → Nat → List Byte) :
    Before.IntEncoderCorrect N enc ↔ IntEncoderCorrect N enc := by
  unfold Before.IntEncoderCorrect IntEncoderCorrect
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply forall_congr'
  intro high
  rw [intEncodes_iff]

/-! ## The contracts built on the representation -/

theorem intErrorApplies_iff (lim : Before.IntLimits) (N : Nat) (bytes : List Byte)
    (e : IntError) :
    Before.IntErrorApplies lim N bytes e ↔ IntErrorApplies (toShared lim) N bytes e := by
  cases e with
  | incomplete =>
    simp only [Before.IntErrorApplies, IntErrorApplies, intRep_iff]
  | exceedsLimit => exact Iff.rfl

theorem intDecoderCorrect_iff (lim : Before.IntLimits) (N : Nat)
    (dec : List Byte → Except IntError (Nat × List Byte)) :
    Before.IntDecoderCorrect lim N dec ↔ IntDecoderCorrect (toShared lim) N dec := by
  unfold Before.IntDecoderCorrect IntDecoderCorrect
  simp only [prefixSize_iff, intRep_iff, intErrorApplies_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro bytes
  apply and_congr_left
  intro _
  apply forall_congr'
  intro v
  apply forall_congr'
  intro rest
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨first, cont, h1, h2, h3⟩
    exact ⟨first, cont, h1, h2, (withinLimits_iff lim v first cont).mp h3⟩
  · rintro ⟨first, cont, h1, h2, h3⟩
    exact ⟨first, cont, h1, h2, (withinLimits_iff lim v first cont).mpr h3⟩

theorem stringRep_iff (v : List Byte) (first : Byte) (cont data : List Byte) :
    Before.StringRep v first cont data ↔ StringRep v first cont data := by
  unfold Before.StringRep StringRep
  rw [intRep_iff]

theorem stringErrorApplies_iff (lim : Before.IntLimits) (bytes : List Byte) (e : StringError) :
    Before.StringErrorApplies lim bytes e ↔ StringErrorApplies (toShared lim) bytes e := by
  cases e with
  | length e => exact intErrorApplies_iff lim 7 bytes e
  | incomplete =>
    simp only [Before.StringErrorApplies, StringErrorApplies, intRep_iff]
    constructor
    · rintro ⟨n, first, cont, rest, h1, h2, h3, h4⟩
      exact ⟨n, first, cont, rest, h1, h2, (withinLimits_iff lim n first cont).mp h3, h4⟩
    · rintro ⟨n, first, cont, rest, h1, h2, h3, h4⟩
      exact ⟨n, first, cont, rest, h1, h2, (withinLimits_iff lim n first cont).mpr h3, h4⟩
  | huffman e =>
    simp only [Before.StringErrorApplies, StringErrorApplies, intRep_iff]
    constructor
    · rintro ⟨first, cont, data, rest, h1, h2, h3, h4⟩
      exact ⟨first, cont, data, rest, h1, h2,
        (withinLimits_iff lim data.length first cont).mp h3, h4⟩
    · rintro ⟨first, cont, data, rest, h1, h2, h3, h4⟩
      exact ⟨first, cont, data, rest, h1, h2,
        (withinLimits_iff lim data.length first cont).mpr h3, h4⟩

theorem stringDecoderCorrect_iff (lim : Before.IntLimits)
    (dec : List Byte → Except StringError (List Byte × List Byte)) :
    Before.StringDecoderCorrect lim dec ↔ StringDecoderCorrect (toShared lim) dec := by
  unfold Before.StringDecoderCorrect StringDecoderCorrect
  apply forall_congr'
  intro bytes
  apply and_congr
  · apply forall_congr'
    intro v
    apply forall_congr'
    intro rest
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨first, cont, data, h1, h2, h3⟩
      exact ⟨first, cont, data, h1, (stringRep_iff v first cont data).mp h2,
        (withinLimits_iff lim data.length first cont).mp h3⟩
    · rintro ⟨first, cont, data, h1, h2, h3⟩
      exact ⟨first, cont, data, h1, (stringRep_iff v first cont data).mpr h2,
        (withinLimits_iff lim data.length first cont).mpr h3⟩
  · apply forall_congr'
    intro e
    rw [stringErrorApplies_iff]

theorem stringEncodes_iff (v out : List Byte) : Before.StringEncodes v out ↔ StringEncodes v out := by
  unfold Before.StringEncodes StringEncodes
  simp only [stringRep_iff]

theorem stringEncoderCorrect_iff (enc : Bool → List Byte → List Byte) :
    Before.StringEncoderCorrect enc ↔ StringEncoderCorrect enc := by
  unfold Before.StringEncoderCorrect StringEncoderCorrect
  simp only [stringEncodes_iff]

/-! ## The reference functions -/

theorem decodeInt_go_eq (lim : Before.IntLimits) : ∀ (i m count : Nat) (bytes : List Byte),
    Before.decodeInt.go lim i m count bytes =
      ofContRead (PrefixInt.readCont (toShared lim) i m count bytes)
  | _, _, _, [] => rfl
  | i, m, count, b :: bs => by
    rw [PrefixInt.readCont_cons]
    unfold Before.decodeInt.go
    dsimp only
    split
    · rename_i over
      simp only [Bool.or_eq_true, decide_eq_true_eq] at over
      have over' : (toShared lim).maxOctets < count + 1 ∨
          (toShared lim).maxValue < i + PrefixInt.contBits b * 2 ^ m := over.symm
      rw [ite_eq_left over']
      rfl
    · rename_i fits
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at fits
      have fits' : ¬ ((toShared lim).maxOctets < count + 1 ∨
          (toShared lim).maxValue < i + PrefixInt.contBits b * 2 ^ m) :=
        fun h => h.elim fits.2 fits.1
      rw [ite_eq_right fits']
      split
      · rename_i flag
        have flag' : PrefixInt.contFlag b = true := by simpa [PrefixInt.contFlag] using flag
        rw [ite_eq_left flag']
        exact decodeInt_go_eq lim _ _ _ bs
      · rename_i flag
        have flag' : ¬ PrefixInt.contFlag b = true := by simpa [PrefixInt.contFlag] using flag
        rw [ite_eq_right flag']
        rfl

theorem decodeInt_eq (lim : Before.IntLimits) (N : Nat) (bytes : List Byte) :
    Before.decodeInt lim N bytes = decodeInt (toShared lim) N bytes := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
    simp only [Before.decodeInt, decodeInt, decodeInt_go_eq]
    rfl

theorem encodeInt_go_eq : ∀ (i fuel : Nat), i < fuel →
    Before.encodeInt.go i fuel = PrefixInt.contEncode i
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | i, fuel + 1, h => by
    simp only [Before.encodeInt.go]
    by_cases large : 128 ≤ i
    · rw [ite_eq_left large, PrefixInt.contEncode_of_ge large,
        encodeInt_go_eq (i / 128) fuel (by omega)]
    · rw [ite_eq_right large, PrefixInt.contEncode_of_lt (by omega)]

theorem encodeInt_eq (N v high : Nat) : Before.encodeInt N v high = encodeInt N v high := by
  unfold Before.encodeInt encodeInt
  split
  · rfl
  · rw [encodeInt_go_eq _ _ (by omega)]

theorem decodeString_eq (lim : Before.IntLimits) (bytes : List Byte) :
    Before.decodeString lim bytes = decodeString (toShared lim) bytes := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
    simp only [Before.decodeString, decodeString, decodeInt_eq]
    rfl

theorem encodeString_eq (huff : Bool) (v : List Byte) :
    Before.encodeString huff v = encodeString huff v := by
  unfold Before.encodeString encodeString
  simp only [encodeInt_eq]

/-! ## The reference writer is the prefix-int RFC encoder

With a prefix size the RFC defines, `encodeInt` writes what
`PrefixInt.rfcEncode` writes, the high bits passed as the flag bits. -/

theorem encodeInt_rfcEncode (N : PrefixInt.PrefixSize) (v high : Nat) :
    encodeInt N.n v high = PrefixInt.rfcEncode N high v := rfl

end Fictionet.Spec.Huffman.IntEquivalence

end
