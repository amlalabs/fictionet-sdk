module

public import HuffmanProtoSpec

@[expose] public section

/-!
# The Huffman spec's integer model before it used the prefix-int spec

The string-literal part of the Huffman spec (`HuffmanProtoSpec`) used to
carry its own model of the RFC 7541 Section 5.1 integer: its own
representation relation, limits structure, encoder rule, minimal form,
reference reader and reference writer. They now come from the prefix-int
spec (`PrefixIntProtoSpec`): `IntRep` is `PrefixInt.RepresentsAt`,
`IntLimits` is `PrefixInt.Limits`, the within-limits check is
`PrefixInt.Within`, `IntEncodes` is `PrefixInt.EncoderMayAt`, the minimal form
uses `PrefixInt.IsMinimal`, `decodeInt` reads continuation octets with
`PrefixInt.readCont` and `encodeInt` writes them with `PrefixInt.contEncode`.

The definitions they had before are kept here, unchanged, under
`Fictionet.Spec.Huffman.Before`, together with every definition built on them
(the integer and string-literal contracts and reference functions), and each
is proved equal or equivalent to the current one. Nothing else imports this
file.

What stays in the Huffman spec, because prefix-int has no counterpart:

* `IntError` (`incomplete`, `exceedsLimit`) and the decoder contract
  `IntDecoderCorrect` with `IntErrorApplies`, `IntStart` and `startValue`.
  This contract lets a decoder report `incomplete` for a truncated integer
  even when every completion of it would exceed the limits; the prefix-int
  rule `PrefixInt.DecoderMust` requires the decoding error at once in that
  case. These are two readings of the last paragraph of RFC 7541 Section 5.1
  and they are not equivalent, so neither replaces the other. Both are stated
  over the shared representation.
* `prefixOf`, the prefix of a first octet for a prefix size given as a number.

The equivalences live beside the user rather than beside the shared
definitions, because they mention the Huffman spec's own definitions and the
prefix-int spec cannot import it.
-/

namespace Fictionet.Spec.Huffman.Before

open Fictionet.Spec.Huffman

/-- `PrefixSize` as it was. -/
def PrefixSize (N : Nat) : Prop := 1 ≤ N ∧ N ≤ 8

/-- `IntRep` as it was. -/
def IntRep (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  PrefixSize N ∧
  if prefixOf N first < 2 ^ N - 1 then
    cont = [] ∧ v = prefixOf N first
  else
    cont ≠ [] ∧
    (∀ b ∈ cont.dropLast, 128 ≤ b.toNat) ∧
    (∀ b ∈ cont.getLast?, b.toNat < 128) ∧
    v = 2 ^ N - 1 + contValue cont

/-- `IntLimits` as it was. -/
structure IntLimits where
  /-- The largest value accepted. -/
  maxValue : Nat
  /-- The most octets accepted, counting the prefix octet. -/
  maxOctets : Nat

/-- `WithinLimits` as it was. -/
def WithinLimits (lim : IntLimits) (v : Nat) (cont : List Byte) : Prop :=
  v ≤ lim.maxValue ∧ 1 + cont.length ≤ lim.maxOctets

/-- `IntErrorApplies` as it was. -/
def IntErrorApplies (lim : IntLimits) (N : Nat) (bytes : List Byte) : IntError → Prop
  | .incomplete =>
      ¬ ∃ v first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont
  | .exceedsLimit =>
      ∃ first cont rest, bytes = first :: (cont ++ rest) ∧ IntStart N first cont ∧
        (lim.maxOctets < 1 + cont.length ∨ lim.maxValue < startValue N first cont)

/-- `IntDecoderCorrect` as it was. -/
def IntDecoderCorrect (lim : IntLimits) (N : Nat)
    (dec : List Byte → Except IntError (Nat × List Byte)) : Prop :=
  PrefixSize N ∧
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont ∧
        WithinLimits lim v cont) ∧
    (∀ e, dec bytes = .error e → IntErrorApplies lim N bytes e)

/-- `IntEncodes` as it was. -/
def IntEncodes (N v high : Nat) (out : List Byte) : Prop :=
  ∃ first cont, out = first :: cont ∧ IntRep N v first cont ∧
    first.toNat / 2 ^ N = high

/-- `IntRepMinimal` as it was. -/
def IntRepMinimal (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  IntRep N v first cont ∧ (∀ b ∈ cont.getLast?, cont.length = 1 ∨ b.toNat ≠ 0)

/-- `IntEncoderCorrect` as it was. -/
def IntEncoderCorrect (N : Nat) (enc : Nat → Nat → List Byte) : Prop :=
  PrefixSize N ∧ ∀ v high, high < 2 ^ (8 - N) → IntEncodes N v high (enc v high)

/-- `StringRep` as it was. -/
def StringRep (v : List Byte) (first : Byte) (cont data : List Byte) : Prop :=
  IntRep 7 data.length first cont ∧
  (if hFlag first then HuffmanDecodesTo data v else data = v)

/-- `StringErrorApplies` as it was. -/
def StringErrorApplies (lim : IntLimits) (bytes : List Byte) : StringError → Prop
  | .length e => IntErrorApplies lim 7 bytes e
  | .incomplete =>
      ∃ n first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep 7 n first cont ∧
        WithinLimits lim n cont ∧ rest.length < n
  | .huffman e =>
      ∃ first cont data rest, bytes = first :: (cont ++ data ++ rest) ∧
        IntRep 7 data.length first cont ∧ WithinLimits lim data.length cont ∧
        hFlag first = true ∧ HuffmanErrorApplies data e

/-- `StringDecoderCorrect` as it was. -/
def StringDecoderCorrect (lim : IntLimits)
    (dec : List Byte → Except StringError (List Byte × List Byte)) : Prop :=
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont data, bytes = first :: (cont ++ data ++ rest) ∧
        StringRep v first cont data ∧ WithinLimits lim data.length cont) ∧
    (∀ e, dec bytes = .error e → StringErrorApplies lim bytes e)

/-- `StringEncodes` as it was. -/
def StringEncodes (v out : List Byte) : Prop :=
  ∃ first cont data, out = first :: (cont ++ data) ∧ StringRep v first cont data

/-- `StringEncoderCorrect` as it was. -/
def StringEncoderCorrect (enc : Bool → List Byte → List Byte) : Prop :=
  ∀ huff v, StringEncodes v (enc huff v) ∧
    ∃ first rest, enc huff v = first :: rest ∧ hFlag first = huff

/-- `decodeInt` as it was. -/
def decodeInt (lim : IntLimits) (N : Nat) (bytes : List Byte) :
    Except IntError (Nat × List Byte) :=
  match bytes with
  | [] => .error .incomplete
  | first :: rest =>
      let p := prefixOf N first
      if p < 2 ^ N - 1 then
        if lim.maxValue < p || lim.maxOctets < 1 then .error .exceedsLimit
        else .ok (p, rest)
      else go p 0 1 rest
where
  go (i m count : Nat) : List Byte → Except IntError (Nat × List Byte)
    | [] => .error .incomplete
    | b :: bs =>
        let i' := i + (b.toNat % 128) * 2 ^ m
        if lim.maxValue < i' || lim.maxOctets < count + 1 then .error .exceedsLimit
        else if 128 ≤ b.toNat then go i' (m + 7) (count + 1) bs
        else .ok (i', bs)

/-- `encodeInt` as it was. -/
def encodeInt (N v high : Nat) : List Byte :=
  if v < 2 ^ N - 1 then [UInt8.ofNat (high * 2 ^ N + v)]
  else UInt8.ofNat (high * 2 ^ N + (2 ^ N - 1)) :: go (v - (2 ^ N - 1)) (v + 1)
where
  go (i fuel : Nat) : List Byte :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
        if 128 ≤ i then UInt8.ofNat (i % 128 + 128) :: go (i / 128) fuel
        else [UInt8.ofNat i]

/-- `decodeString` as it was, over the old integer decoder. -/
def decodeString (lim : IntLimits) (bytes : List Byte) :
    Except StringError (List Byte × List Byte) :=
  match bytes with
  | [] => .error (.length .incomplete)
  | first :: _ =>
      match decodeInt lim 7 bytes with
      | .error e => .error (.length e)
      | .ok (n, rest) =>
          if rest.length < n then .error .incomplete
          else
            let data := rest.take n
            if hFlag first then
              match decodeHuffman data with
              | .ok v => .ok (v, rest.drop n)
              | .error e => .error (.huffman e)
            else .ok (data, rest.drop n)

/-- `encodeString` as it was, over the old integer encoder. -/
def encodeString (huff : Bool) (v : List Byte) : List Byte :=
  if huff then
    let d := encodeHuffman v
    encodeInt 7 d.length 1 ++ d
  else encodeInt 7 v.length 0 ++ v

end Fictionet.Spec.Huffman.Before

namespace Fictionet.Spec.Huffman.IntEquivalence

open Fictionet.Spec.Huffman

/-! ## Limits: the old structure and the shared one are the same data -/

/-- The old limits as the shared limits. -/
def toShared (lim : Before.IntLimits) : IntLimits := ⟨lim.maxValue, lim.maxOctets⟩

/-- The shared limits as the old limits. -/
def ofShared (lim : IntLimits) : Before.IntLimits := ⟨lim.maxValue, lim.maxOctets⟩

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

#print axioms intRep_iff
#print axioms withinLimits_iff
#print axioms intEncodes_iff
#print axioms intRepMinimal_iff
#print axioms intEncoderCorrect_iff
#print axioms intErrorApplies_iff
#print axioms intDecoderCorrect_iff
#print axioms stringRep_iff
#print axioms stringErrorApplies_iff
#print axioms stringDecoderCorrect_iff
#print axioms stringEncodes_iff
#print axioms stringEncoderCorrect_iff
#print axioms decodeInt_eq
#print axioms encodeInt_eq
#print axioms decodeString_eq
#print axioms encodeString_eq
#print axioms encodeInt_rfcEncode

end Fictionet.Spec.Huffman.IntEquivalence
