import Asn1ProtoSpec

set_option autoImplicit false

/-!
Work of DER header and TLV readers, in visited octets and scalar arithmetic
operations. The counter follows the same branches as the executable readers.
It counts taking, checking, decoding and dropping a prefix. No operation
walks the suffix after that prefix. Arithmetic on the mathematical tag and
length values is a scalar operation here; this is not a bound on bignum bit
operations.
-/

namespace Asn1Spec.Work

set_option maxRecDepth 2048

theorem prefix_short (bytes : Bytes) (count : Nat) :
    (bytes.take count).length < count ↔ bytes.length < count := by
  simp only [List.length_take]
  omega

/-- Sharing the encoded child list changes no DER bytes. Its length and
contents now use the same computed list rather than recomputing the tree. -/
theorem encode_constructed (tag : Tag) (children : List Node) :
    (Node.cons tag children).encode =
      identifierOctets tag true ++ lengthOctets (Node.encodeAll children).length ++ Node.encodeAll children := rfl

/-- The bounded prefix check has exactly the old length-field semantics. -/
theorem readLength_agrees (bytes : Bytes) :
    readLength bytes = match bytes with
    | [] => .error .truncated
    | b :: rest =>
      if b.toNat < 128 then .ok (b.toNat, rest)
      else if b.toNat = 128 then .error .indefiniteLength
      else if b.toNat = 255 then .error .lengthReserved
      else
        let k := b.toNat - 128
        if rest.length < k then .error .truncated
        else
          let ds := rest.take k
          if (ds.head?.map UInt8.toNat) = some 0 ∨ bigEndian ds < 128 then
            .error .lengthNotMinimal
          else .ok (bigEndian ds, rest.drop k) := by
  cases bytes with
  | nil => rfl
  | cons b rest => simp only [readLength, prefix_short]

/-- Taking the contents prefix first does not change accepted bytes, errors
or the unconsumed suffix. X.690 8.1.2, 8.1.3 and 10.1 are unchanged. -/
theorem readTlv_agrees (bytes : Bytes) :
    readTlv bytes =
      match readIdentifier bytes with
      | .error e => .error e
      | .ok (tag, constructed, r1) =>
        match readLength r1 with
        | .error e => .error e
        | .ok (length, r2) =>
          if r2.length < length then .error .truncated
          else .ok (⟨tag, constructed, length⟩, r2.take length, r2.drop length) := by
  simp only [readTlv, prefix_short]
  rfl

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def tagNumber : Bytes → Nat
  | [] => 1
  | b :: rest => 8 + if b.toNat ≥ 128 then tagNumber rest else 0

theorem tagNumber_bound (bytes : Bytes) : tagNumber bytes ≤ 8 * bytes.length + 1 := by
  induction bytes with
  | nil => simp [tagNumber]
  | cons b rest ih => simp only [tagNumber, List.length_cons]; split <;> omega

theorem tagNumber_consumed {bytes rest : Bytes} {acc value : Nat}
    (read : readTagNumber bytes acc = .ok (value, rest)) :
    rest.length < bytes.length ∧ tagNumber bytes ≤ 8 * (bytes.length - rest.length) := by
  induction bytes generalizing acc with
  | nil => simp [readTagNumber] at read
  | cons b tail ih =>
    simp only [readTagNumber] at read
    simp only [tagNumber, List.length_cons]
    split at read
    · rename_i continued
      obtain ⟨shorter, cost⟩ := ih read
      simp only [continued, ↓reduceIte]
      omega
    · rename_i ended
      cases read
      simp only [ended, ↓reduceIte]
      omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- The identifier inspects one first octet, and, only in high-tag form,
one continuation stream. The first subsequent octet is checked twice. -/
def identifier : Bytes → Nat
  | [] => 1
  | b :: rest =>
    if b.toNat % 32 < 31 then 12
    else match rest with
      | [] => 12
      | s :: _ => if s.toNat % 128 = 0 then 16 else 16 + tagNumber rest

theorem identifier_bound (bytes : Bytes) : identifier bytes ≤ 24 * (bytes.length + 1) := by
  cases bytes with
  | nil => simp [identifier]
  | cons b rest =>
    have tail := tagNumber_bound rest
    simp only [identifier, List.length_cons]
    split
    · omega
    · cases rest with
      | nil => simp
      | cons s tail => simp only; split <;> simp only [List.length_cons] at * <;> omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- Long lengths have at most 126 subsequent octets by X.690 8.1.3.5.
The cost charges take, prefix length, two value folds and drop separately. -/
def length : Bytes → Nat
  | [] => 1
  | b :: rest =>
    if b.toNat < 128 ∨ b.toNat = 128 ∨ b.toNat = 255 then 12
    else 20 + 12 * min (b.toNat - 128) rest.length

theorem length_bound (bytes : Bytes) : length bytes ≤ 1540 := by
  cases bytes with
  | nil => simp [length]
  | cons b rest =>
    have byteBound : b.toNat < 256 := b.toNat_lt_size
    simp only [length]
    split
    · omega
    · have := Nat.min_le_left (b.toNat - 128) rest.length
      omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def tlv (bytes : Bytes) : Nat :=
  identifier bytes +
    match readIdentifier bytes with
    | .error _ => 1
    | .ok (_, _, r1) =>
      length r1 +
        match readLength r1 with
        | .error _ => 1
        | .ok (count, r2) => 4 * min count r2.length + 3

theorem identifier_suffix {bytes rest : Bytes} {tag : Tag} {constructed : Bool}
    (read : readIdentifier bytes = .ok (tag, constructed, rest)) : rest.length < bytes.length := by
  cases bytes with
  | nil => simp [readIdentifier] at read
  | cons b tail =>
    simp only [readIdentifier] at read
    split at read
    · cases read; simp
    · split at read
      · cases read
      · split at read
        · cases read
        · split at read
          · cases read
          · rename_i n r parsed
            have smaller := (tagNumber_consumed parsed).1
            split at read
            · cases read
            · cases read; simp_all only [List.length_cons]; omega

theorem identifier_consumed {bytes rest : Bytes} {tag : Tag} {constructed : Bool}
    (read : readIdentifier bytes = .ok (tag, constructed, rest)) :
    identifier bytes ≤ 24 * (bytes.length - rest.length) := by
  cases bytes with
  | nil => simp [readIdentifier] at read
  | cons b tail =>
    by_cases low : b.toNat % 32 < 31
    · simp only [readIdentifier, low, ↓reduceIte] at read
      cases read
      simp only [identifier, low, ↓reduceIte, List.length_cons]
      omega
    · cases tail with
      | nil => simp [readIdentifier, low] at read
      | cons s tail =>
        by_cases zero : s.toNat % 128 = 0
        · simp [readIdentifier, low, zero] at read
        · cases parsed : readTagNumber (s :: tail) 0 with
          | error e => simp [readIdentifier, low, zero, parsed] at read
          | ok result =>
            rcases result with ⟨n, suffix⟩
            have used := tagNumber_consumed parsed
            simp only [readIdentifier, low, zero, parsed, ↓reduceIte] at read
            split at read
            · cases read
            · cases read
              simp only [identifier, low, zero, ↓reduceIte, List.length_cons] at *
              omega

theorem length_suffix {bytes rest : Bytes} {value : Nat}
    (read : readLength bytes = .ok (value, rest)) : rest.length < bytes.length := by
  cases bytes with
  | nil => simp [readLength] at read
  | cons b tail =>
    simp only [readLength] at read
    split at read
    · cases read; simp
    · split at read
      · cases read
      · split at read
        · cases read
        · split at read
          · cases read
          · split at read
            · cases read
            · cases read; simp only [List.length_drop, List.length_cons]; omega

theorem length_consumed {bytes rest : Bytes} {value : Nat}
    (read : readLength bytes = .ok (value, rest)) :
    length bytes ≤ 1540 * (bytes.length - rest.length) := by
  have shorter := length_suffix read
  exact Nat.le_trans (length_bound bytes) (Nat.le_mul_of_pos_right _ (by omega))

/-- Every input, including malformed or truncated input, has linear visited
octets/scalar-operation work. The suffix is never charged as a length scan. -/
theorem tlv_bound (bytes : Bytes) : tlv bytes ≤ 28 * bytes.length + 1570 := by
  have id := identifier_bound bytes
  unfold tlv
  cases hi : readIdentifier bytes with
  | error e => simp only; omega
  | ok result =>
    rcases result with ⟨tag, constructed, r1⟩
    have r1Bound := identifier_suffix hi
    have len := length_bound r1
    cases hl : readLength r1 with
    | error e => simp only [hl]; omega
    | ok result =>
      rcases result with ⟨count, r2⟩
      have r2Bound := length_suffix hl
      have contents : 4 * min count r2.length + 3 ≤ 4 * r2.length + 3 := by omega
      simp only [hl]
      calc
        _ ≤ 24 * (bytes.length + 1) + (1540 + (4 * r2.length + 3)) :=
          Nat.add_le_add id (Nat.add_le_add len contents)
        _ ≤ _ := by omega

/-- On success, cost is charged only to the returned TLV's consumed prefix,
so a sequence of small siblings does not repeatedly pay for its suffix. -/
theorem tlv_consumed {bytes contents rest : Bytes} {header : Header}
    (read : readTlv bytes = .ok (header, contents, rest)) :
    rest.length < bytes.length ∧ tlv bytes ≤ 1600 * (bytes.length - rest.length) := by
  unfold readTlv at read
  cases hi : readIdentifier bytes with
  | error e => simp only [hi] at read; cases read
  | ok result =>
    rcases result with ⟨tag, constructed, r1⟩
    have idCost := identifier_consumed hi
    have idShort := identifier_suffix hi
    cases hl : readLength r1 with
    | error e => simp only [hi, hl] at read; cases read
    | ok result =>
      rcases result with ⟨count, r2⟩
      have lenCost := length_consumed hl
      have lenShort := length_suffix hl
      simp only [hi, hl] at read
      split at read
      · cases read
      · rename_i fits
        have countBound : count ≤ r2.length := by
          simp only [List.length_take] at fits
          omega
        cases read
        simp only [tlv, hi, hl, List.length_drop, Nat.min_eq_left countBound]
        constructor
        · omega
        · calc
            _ ≤ 24 * (bytes.length - r1.length) +
                (1540 * (r1.length - r2.length) + (4 * count + 3)) :=
              Nat.add_le_add idCost (Nat.add_le_add_right lenCost _)
            _ ≤ _ := by omega

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- Cost of consuming the successful sibling decomposition supplied by
`SplitTlvs`; each recursive call is the reader's actual suffix. -/
inductive Siblings : Bytes → Nat → Prop where
  | nil : Siblings [] 0
  | cons {bytes contents rest : Bytes} {header : Header} {tailCost : Nat} :
      readTlv bytes = .ok (header, contents, rest) → Siblings rest tailCost →
      Siblings bytes (tlv bytes + tailCost)

theorem siblings_bound {bytes : Bytes} {cost : Nat} (run : Siblings bytes cost) :
    cost ≤ 1600 * bytes.length := by
  induction run with
  | nil => simp
  | @cons bytes contents rest header tailCost read tail ih =>
    have head := tlv_consumed read
    omega

/-- Every sibling decomposition in the existing DER relation has a
cost-labelled reading with the same prefixes and an input-linear bound. -/
theorem split_work {bytes : Bytes} {parts : List Bytes} (split : SplitTlvs bytes parts) :
    ∃ cost, Siblings bytes cost ∧ cost ≤ 1600 * bytes.length := by
  induction split with
  | nil => exact ⟨0, .nil, by simp⟩
  | cons read _ _ ih =>
    obtain ⟨tailCost, tail, _⟩ := ih
    exact ⟨_, .cons read tail, siblings_bound (.cons read tail)⟩

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- A sibling reader may also stop at its first malformed/truncated value.
The final failure is a real call of the same reader, not a discarded input. -/
inductive Schedule : Bytes → Nat → Prop where
  | nil : Schedule [] 0
  | error {bytes : Bytes} {error : Error} : readTlv bytes = .error error → Schedule bytes (tlv bytes)
  | next {bytes contents rest : Bytes} {header : Header} {tailCost : Nat} :
      readTlv bytes = .ok (header, contents, rest) → Schedule rest tailCost →
      Schedule bytes (tlv bytes + tailCost)

theorem schedule_bound {bytes : Bytes} {cost : Nat} (run : Schedule bytes cost) :
    cost ≤ 1600 * bytes.length + 1570 := by
  induction run with
  | nil => simp
  | @error input error read => have := tlv_bound input; omega
  | @next bytes contents rest header tailCost read tail ih =>
    have head := tlv_consumed read
    omega

/-- Every byte string has a complete sibling-reading schedule, stopping at
end of input or the first actual decoding error. No fuel or extra cap is
required: every successful call consumes a nonempty prefix. -/
theorem schedule_exists (bytes : Bytes) : ∃ cost, Schedule bytes cost := by
  have total : ∀ n, ∀ input : Bytes, input.length = n → ∃ cost, Schedule input cost := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro input size
      cases input with
      | nil => exact ⟨0, .nil⟩
      | cons b rest =>
        cases read : readTlv (b :: rest) with
        | error error => exact ⟨_, .error read⟩
        | ok result =>
          rcases result with ⟨header, contents, suffix⟩
          have smaller := (tlv_consumed read).1
          obtain ⟨tailCost, tail⟩ := ih suffix.length (by omega) suffix rfl
          exact ⟨_, .next read tail⟩
  exact total bytes.length bytes rfl

theorem every_input_work (bytes : Bytes) :
    ∃ cost, Schedule bytes cost ∧ cost ≤ 1600 * bytes.length + 1570 := by
  obtain ⟨cost, run⟩ := schedule_exists bytes
  exact ⟨cost, run, schedule_bound run⟩

/-- A small sibling costs the same for every suffix, including an arbitrarily
long list of following siblings. -/
theorem integer_prefix (suffix : Bytes) :
    readTlv ([2, 1, 0] ++ suffix) = .ok (⟨Tag.univ 2, false, 1⟩, [0], suffix) ∧
      tlv ([2, 1, 0] ++ suffix) = 31 := by
  constructor
  · rfl
  · simp [tlv, identifier, length, readIdentifier, readLength]

end Asn1Spec.Work
