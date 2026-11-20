module

public import SignatureBase.Query

@[expose] public section

namespace SignatureBase

private theorem utf8_tail_forward (first : Nat) (needed : Nat) :
    ∀ position tail, position ≤ (utf8TailExtent first position needed tail).1 := by
  induction needed with
  | zero => intro position tail; exact Nat.le_refl _
  | succ needed ih =>
    intro position tail
    cases tail with
    | nil => exact Nat.le_refl _
    | cons byte rest =>
      rw [utf8TailExtent]
      split
      · exact Nat.le_trans (Nat.le_succ _) (ih (position + 1) rest)
      · exact Nat.le_refl _

private theorem decode_utf8_tail (first : Nat) (needed : Nat) (more : 0 < needed) :
    ∀ (position value : Nat) (tail : List UInt8), 1 ≤ position →
      let limit := if position = 1 then utf8ContinuationBounds first else (128, 191)
      let extent := utf8TailExtent first position needed tail
      ∃ char, decodeUtf8 tail (.continuation needed value limit.1 limit.2) =
          char :: decodeUtf8 (tail.drop (extent.1 - position)) .initial ∧
        (extent.2 = .replacement → char = '�') := by
  induction needed with
  | zero => omega
  | succ needed ih =>
    intro position value tail initial limit extent
    cases tail with
    | nil => exact ⟨'�', by simp [decodeUtf8], fun _ => rfl⟩
    | cons byte rest =>
      have checks : utf8Continuation first position byte.toNat =
          (decide (limit.1 ≤ byte.toNat) && decide (byte.toNat ≤ limit.2)) := by
        simp [utf8Continuation, limit]
      by_cases accepted : limit.1 ≤ byte.toNat ∧ byte.toNat ≤ limit.2
      · have tracked : utf8Continuation first position byte.toNat = true := by
          simp [checks, accepted.1, accepted.2]
        cases needed with
        | zero =>
          refine ⟨Char.ofNat (value * 64 + (byte.toNat - 128)), ?_, ?_⟩
          · simp [decodeUtf8, accepted, extent, utf8TailExtent, tracked]
          · simp [extent, utf8TailExtent, tracked]
        | succ needed =>
          let nextValue := value * 64 + (byte.toNat - 128)
          let nextExtent := utf8TailExtent first (position + 1) (needed + 1) rest
          have nextPosition : position + 1 ≠ 1 := by omega
          obtain ⟨char, run, replacement⟩ := ih (by omega) (position + 1) nextValue rest (by omega)
          simp only [nextPosition, ite_false] at run
          have forward : position + 1 ≤ nextExtent.1 := utf8_tail_forward first (needed + 1) _ _
          have split : nextExtent.1 - position = (nextExtent.1 - (position + 1)) + 1 := by omega
          have same : extent = nextExtent := by simp [extent, nextExtent, utf8TailExtent, tracked]
          refine ⟨char, ?_, ?_⟩
          · rw [same, split, List.drop_succ_cons]
            simpa [decodeUtf8, accepted, nextValue] using run
          · rw [same]
            exact replacement
      · have tracked : utf8Continuation first position byte.toNat = false := by
          simpa [checks] using accepted
        refine ⟨'�', ?_, fun _ => rfl⟩
        simp [decodeUtf8, accepted, extent, utf8TailExtent, tracked]

private theorem decode_utf8_pending (first : UInt8) (tail : List UInt8) (needed value : Nat)
    (positive : 0 < needed)
    (leading : utf8Lead first.toNat = (none, .continuation needed value
      (utf8ContinuationBounds first.toNat).1 (utf8ContinuationBounds first.toNat).2)) :
    let extent := utf8TailExtent first.toNat 1 needed tail
    ∃ char, decodeUtf8 (first :: tail) .initial =
        char :: decodeUtf8 ((first :: tail).drop extent.1) .initial ∧
      (extent.2 = .replacement → char = '�') := by
  intro extent
  obtain ⟨char, run, replacement⟩ := decode_utf8_tail first.toNat needed positive 1 value tail (by decide)
  have forward : 1 ≤ extent.1 := utf8_tail_forward _ _ _ _
  have split : extent.1 = (extent.1 - 1) + 1 := by omega
  refine ⟨char, ?_, replacement⟩
  rw [split, List.drop_succ_cons]
  simpa [decodeUtf8, leading] using run

/-- An extent corresponds to exactly the first UTF-8 decoding result.
    Malformed subsequences emit one replacement and preserve the remaining
    input, including the first non-continuation octet. -/
theorem decode_utf8_unit (first : UInt8) (tail : List UInt8) :
    let extent := utf8UnitExtent first tail
    ∃ char, decodeUtf8 (first :: tail) .initial =
        char :: decodeUtf8 ((first :: tail).drop extent.1) .initial ∧
      (extent.2 = .replacement → char = '�') := by
  by_cases ascii : first.toNat < 128
  · refine ⟨Char.ofNat first.toNat, ?_, ?_⟩
    · simp [decodeUtf8, utf8Lead, utf8UnitExtent, ascii]
    · simp [utf8UnitExtent, ascii]
  · by_cases two : 194 ≤ first.toNat ∧ first.toNat ≤ 223
    · simpa [utf8UnitExtent, ascii, two] using
        decode_utf8_pending first tail 1 (first.toNat - 192) (by decide) (by simp [utf8Lead, ascii, two])
    · by_cases three : 224 ≤ first.toNat ∧ first.toNat ≤ 239
      · simpa [utf8UnitExtent, ascii, two, three] using decode_utf8_pending first tail 2
          (first.toNat - 224) (by decide) (by simp [utf8Lead, ascii, two, three])
      · by_cases four : 240 ≤ first.toNat ∧ first.toNat ≤ 244
        · simpa [utf8UnitExtent, ascii, two, three, four] using decode_utf8_pending first tail 3
            (first.toNat - 240) (by decide) (by simp [utf8Lead, ascii, two, three, four])
        · refine ⟨'�', ?_, fun _ => rfl⟩
          simp [decodeUtf8, utf8Lead, utf8UnitExtent, ascii, two, three, four]

private theorem utf8_continuation_bounds (first position : Nat) (byte : UInt8)
    (accepted : utf8Continuation first position byte.toNat = true) :
    128 ≤ byte.toNat ∧ byte.toNat ≤ 191 := by
  simp only [utf8Continuation, Bool.and_eq_true, decide_eq_true_eq] at accepted
  split at accepted
  · unfold utf8ContinuationBounds at accepted
    split at accepted <;> simp_all <;> omega
  · exact accepted

private theorem utf8_first_continuation (first : Nat) (byte : UInt8)
    (accepted : utf8Continuation first 1 byte.toNat = true) :
    (first = 224 → 160 ≤ byte.toNat) ∧ (first = 237 → byte.toNat ≤ 159) ∧
    (first = 240 → 144 ≤ byte.toNat) ∧ (first = 244 → byte.toNat ≤ 143) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro same <;> subst first <;>
    simp_all [utf8Continuation, utf8ContinuationBounds]

private theorem ofNat_val (n : Nat) (valid : Char.isValidCharNat n) :
    (Char.ofNat n).val.toNat = n := by
  change (if h : Char.isValidCharNat n then Char.ofNatAux n h else Char.ofNat 0).val.toNat = n
  rw [dite_eq_left valid]
  exact UInt32.toNat_ofNatLT

private theorem ascii_round_trip (first : UInt8) (ascii : first.toNat < 128) :
    String.utf8EncodeChar (Char.ofNat first.toNat) = [first] := by
  rw [String.utf8EncodeChar, ofNat_val _ (Or.inl (by omega)), ite_eq_left (by omega)]
  simp

private theorem scalar_2_round_trip (first b : UInt8)
    (lead : 194 ≤ first.toNat ∧ first.toNat ≤ 223)
    (bRange : 128 ≤ b.toNat ∧ b.toNat ≤ 191) :
    String.utf8EncodeChar (Char.ofNat ((first.toNat - 192) * 64 + (b.toNat - 128))) = [first, b] := by
  let value := (first.toNat - 192) * 64 + (b.toNat - 128)
  change String.utf8EncodeChar (Char.ofNat value) = _
  have valid : Char.isValidCharNat value := by omega
  have lowerBound : 128 ≤ value := by omega
  have upperBound : value ≤ 2047 := by omega
  have at127 : ¬ value ≤ 127 := by omega
  have at2047 : value ≤ 2047 := by exact upperBound
  rw [String.utf8EncodeChar, ofNat_val _ valid, ite_eq_right at127, ite_eq_left at2047]
  simp only [List.cons.injEq, and_true, UInt8.ofNat_eq_iff_mod_eq_toNat]
  dsimp [value]
  omega

private theorem scalar_3_round_trip (first b c : UInt8)
    (lead : 224 ≤ first.toNat ∧ first.toNat ≤ 239)
    (bRange : 128 ≤ b.toNat ∧ b.toNat ≤ 191)
    (cRange : 128 ≤ c.toNat ∧ c.toNat ≤ 191)
    (special : (first.toNat = 224 → 160 ≤ b.toNat) ∧ (first.toNat = 237 → b.toNat ≤ 159) ∧
      (first.toNat = 240 → 144 ≤ b.toNat) ∧ (first.toNat = 244 → b.toNat ≤ 143)) :
    String.utf8EncodeChar (Char.ofNat (((first.toNat - 224) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128))) = [first, b, c] := by
  let value := ((first.toNat - 224) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128)
  change String.utf8EncodeChar (Char.ofNat value) = _
  have valid : Char.isValidCharNat value := by
    obtain ⟨lower, surrogate, _, _⟩ := special
    by_cases edge : first.toNat = 224
    · have := lower edge
      omega
    · by_cases edge : first.toNat = 237
      · have := surrogate edge
        omega
      · omega
  have lowerBound : 2048 ≤ value := by
    obtain ⟨lower, surrogate, _, _⟩ := special
    by_cases edge : first.toNat = 224
    · have := lower edge
      omega
    · by_cases edge : first.toNat = 237
      · have := surrogate edge
        omega
      · omega
  have upperBound : value ≤ 65535 := by omega
  have at127 : ¬ value ≤ 127 := by omega
  have at2047 : ¬ value ≤ 2047 := by omega
  have at65535 : value ≤ 65535 := by exact upperBound
  rw [String.utf8EncodeChar, ofNat_val _ valid, ite_eq_right at127, ite_eq_right at2047, ite_eq_left at65535]
  simp only [List.cons.injEq, and_true, UInt8.ofNat_eq_iff_mod_eq_toNat]
  dsimp [value]
  omega

private theorem scalar_4_round_trip (first b c d : UInt8)
    (lead : 240 ≤ first.toNat ∧ first.toNat ≤ 244)
    (bRange : 128 ≤ b.toNat ∧ b.toNat ≤ 191)
    (cRange : 128 ≤ c.toNat ∧ c.toNat ≤ 191)
    (dRange : 128 ≤ d.toNat ∧ d.toNat ≤ 191)
    (special : (first.toNat = 224 → 160 ≤ b.toNat) ∧ (first.toNat = 237 → b.toNat ≤ 159) ∧
      (first.toNat = 240 → 144 ≤ b.toNat) ∧ (first.toNat = 244 → b.toNat ≤ 143)) :
    String.utf8EncodeChar (Char.ofNat ((((first.toNat - 240) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128)) * 64 + (d.toNat - 128))) = [first, b, c, d] := by
  let value := (((first.toNat - 240) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128)) * 64 + (d.toNat - 128)
  change String.utf8EncodeChar (Char.ofNat value) = _
  have valid : Char.isValidCharNat value := by
    obtain ⟨_, _, lower, upper⟩ := special
    by_cases edge : first.toNat = 240
    · have := lower edge
      omega
    · by_cases edge : first.toNat = 244
      · have := upper edge
        omega
      · omega
  have lowerBound : 65536 ≤ value := by
    obtain ⟨_, _, lower, upper⟩ := special
    by_cases edge : first.toNat = 240
    · have := lower edge
      omega
    · by_cases edge : first.toNat = 244
      · have := upper edge
        omega
      · omega

  have at127 : ¬ value ≤ 127 := by omega
  have at2047 : ¬ value ≤ 2047 := by omega
  have at65535 : ¬ value ≤ 65535 := by omega
  rw [String.utf8EncodeChar, ofNat_val _ valid, ite_eq_right at127, ite_eq_right at2047, ite_eq_right at65535]
  simp only [List.cons.injEq, and_true, UInt8.ofNat_eq_iff_mod_eq_toNat]
  dsimp [value]
  omega

private theorem continuation_check (first position : Nat) (byte : UInt8)
    (yes : utf8Continuation first position byte.toNat = true) :
    let limit := if position = 1 then utf8ContinuationBounds first else (128, 191)
    limit.1 ≤ byte.toNat ∧ byte.toNat ≤ limit.2 := by
  simpa [utf8Continuation] using yes

private theorem decode_scalar_2 (first : UInt8) (rest : List UInt8)
    (lead : 194 ≤ first.toNat ∧ first.toNat ≤ 223)
    (leading : utf8Lead first.toNat = (none, .continuation 1 (first.toNat - 192)
      (utf8ContinuationBounds first.toNat).1 (utf8ContinuationBounds first.toNat).2)) :
    let extent := utf8TailExtent first.toNat 1 1 rest
    extent.2 = .scalar →
      ∃ char, decodeUtf8 (first :: rest) .initial =
          char :: decodeUtf8 ((first :: rest).drop extent.1) .initial ∧
        String.utf8EncodeChar char = (first :: rest).take extent.1 := by
  intro extent
  dsimp only [extent]
  cases rest with
  | nil => simp [utf8TailExtent]
  | cons b rest =>
    by_cases bOk : utf8Continuation first.toNat 1 b.toNat = true
    · simp only [utf8TailExtent, bOk, ite_true]
      intro _
      refine ⟨Char.ofNat ((first.toNat - 192) * 64 + (b.toNat - 128)), ?_, ?_⟩
      · have firstOk := continuation_check _ 1 _ bOk
        simp only [ite_true] at firstOk
        have firstOk : (utf8ContinuationBounds first.toNat).1 ≤ b.toNat ∧
            b.toNat ≤ (utf8ContinuationBounds first.toNat).2 := by simpa using firstOk
        simp [decodeUtf8, leading, firstOk]
      · exact scalar_2_round_trip first b lead
          (utf8_continuation_bounds _ 1 _ bOk)
    · simp [utf8TailExtent, bOk]

private theorem decode_scalar_3 (first : UInt8) (rest : List UInt8)
    (lead : 224 ≤ first.toNat ∧ first.toNat ≤ 239)
    (leading : utf8Lead first.toNat = (none, .continuation 2 (first.toNat - 224)
      (utf8ContinuationBounds first.toNat).1 (utf8ContinuationBounds first.toNat).2)) :
    let extent := utf8TailExtent first.toNat 1 2 rest
    extent.2 = .scalar →
      ∃ char, decodeUtf8 (first :: rest) .initial =
          char :: decodeUtf8 ((first :: rest).drop extent.1) .initial ∧
        String.utf8EncodeChar char = (first :: rest).take extent.1 := by
  intro extent
  dsimp only [extent]
  cases rest with
  | nil => simp [utf8TailExtent]
  | cons b rest =>
    by_cases bOk : utf8Continuation first.toNat 1 b.toNat = true
    · simp only [utf8TailExtent, bOk, ite_true]
      cases rest with
      | nil => simp [utf8TailExtent]
      | cons c rest =>
        by_cases cOk : utf8Continuation first.toNat 2 c.toNat = true
        · simp only [utf8TailExtent, cOk, ite_true]
          intro _
          refine ⟨Char.ofNat (((first.toNat - 224) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128)), ?_, ?_⟩
          · have firstOk := continuation_check _ 1 _ bOk
            simp only [ite_true] at firstOk
            have firstOk : (utf8ContinuationBounds first.toNat).1 ≤ b.toNat ∧
                b.toNat ≤ (utf8ContinuationBounds first.toNat).2 := by simpa using firstOk
            simp [decodeUtf8, leading, firstOk, utf8_continuation_bounds _ 2 _ cOk]
          · exact scalar_3_round_trip first b c lead
              (utf8_continuation_bounds _ 1 _ bOk)
              (utf8_continuation_bounds _ 2 _ cOk)
              (utf8_first_continuation _ _ bOk)
        · simp [utf8TailExtent, cOk]
    · simp [utf8TailExtent, bOk]

private theorem decode_scalar_4 (first : UInt8) (rest : List UInt8)
    (lead : 240 ≤ first.toNat ∧ first.toNat ≤ 244)
    (leading : utf8Lead first.toNat = (none, .continuation 3 (first.toNat - 240)
      (utf8ContinuationBounds first.toNat).1 (utf8ContinuationBounds first.toNat).2)) :
    let extent := utf8TailExtent first.toNat 1 3 rest
    extent.2 = .scalar →
      ∃ char, decodeUtf8 (first :: rest) .initial =
          char :: decodeUtf8 ((first :: rest).drop extent.1) .initial ∧
        String.utf8EncodeChar char = (first :: rest).take extent.1 := by
  intro extent
  dsimp only [extent]
  cases rest with
  | nil => simp [utf8TailExtent]
  | cons b rest =>
    by_cases bOk : utf8Continuation first.toNat 1 b.toNat = true
    · simp only [utf8TailExtent, bOk, ite_true]
      cases rest with
      | nil => simp [utf8TailExtent]
      | cons c rest =>
        by_cases cOk : utf8Continuation first.toNat 2 c.toNat = true
        · simp only [utf8TailExtent, cOk, ite_true]
          cases rest with
          | nil => simp [utf8TailExtent]
          | cons d rest =>
            by_cases dOk : utf8Continuation first.toNat 3 d.toNat = true
            · simp only [utf8TailExtent, dOk, ite_true]
              intro _
              refine ⟨Char.ofNat ((((first.toNat - 240) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128)) * 64 + (d.toNat - 128)), ?_, ?_⟩
              · have firstOk := continuation_check _ 1 _ bOk
                simp only [ite_true] at firstOk
                have firstOk : (utf8ContinuationBounds first.toNat).1 ≤ b.toNat ∧
                    b.toNat ≤ (utf8ContinuationBounds first.toNat).2 := by simpa using firstOk
                simp [decodeUtf8, leading, firstOk, utf8_continuation_bounds _ 2 _ cOk, utf8_continuation_bounds _ 3 _ dOk]
              · exact scalar_4_round_trip first b c d lead
                  (utf8_continuation_bounds _ 1 _ bOk)
                  (utf8_continuation_bounds _ 2 _ cOk)
                  (utf8_continuation_bounds _ 3 _ dOk)
                  (utf8_first_continuation _ _ bOk)
            · simp [utf8TailExtent, dOk]
        · simp [utf8TailExtent, cOk]
    · simp [utf8TailExtent, bOk]

/-- A well-formed unit has exactly the UTF-8 octets of the scalar it decodes to. -/
theorem decode_utf8_scalar (first : UInt8) (rest : List UInt8) :
    let extent := utf8UnitExtent first rest
    extent.2 = .scalar →
      ∃ char, decodeUtf8 (first :: rest) .initial =
          char :: decodeUtf8 ((first :: rest).drop extent.1) .initial ∧
        String.utf8EncodeChar char = (first :: rest).take extent.1 := by
  intro extent
  dsimp only [extent]
  by_cases ascii : first.toNat < 128
  · intro _
    exact ⟨Char.ofNat first.toNat, by simp [decodeUtf8, utf8Lead, utf8UnitExtent, ascii],
      by simpa [utf8UnitExtent, ascii] using ascii_round_trip first ascii⟩
  · by_cases two : 194 ≤ first.toNat ∧ first.toNat ≤ 223
    · simpa [utf8UnitExtent, ascii, two] using
        decode_scalar_2 first rest two (by simp [utf8Lead, ascii, two])
    · by_cases three : 224 ≤ first.toNat ∧ first.toNat ≤ 239
      · simpa [utf8UnitExtent, ascii, two, three] using
          decode_scalar_3 first rest three (by simp [utf8Lead, ascii, two, three])
      · by_cases four : 240 ≤ first.toNat ∧ first.toNat ≤ 244
        · simpa [utf8UnitExtent, ascii, two, three, four] using
            decode_scalar_4 first rest four (by simp [utf8Lead, ascii, two, three, four])
        · simp [utf8UnitExtent, ascii, two, three, four]

private theorem upper_hex_ascii (value : Nat) (small : value < 16) :
    (UInt8.ofNat (upperHexValue value)).toNat < 128 := by
  simp [upperHexValue]
  split <;> omega

private theorem encode_form_byte_ascii (byte octet : UInt8) (member : octet ∈ encodeFormByte byte) :
    octet.toNat < 128 := by
  by_cases unchanged : formUnescaped byte = true
  · have eq : octet = byte := by simpa [encodeFormByte, unchanged] using member
    subst octet
    simp [formUnescaped] at unchanged
    omega
  · have range := byte.toNat_lt
    change byte.toNat < 256 at range
    simp [encodeFormByte, unchanged] at member
    rcases member with same | same | same <;> subst octet
    · decide
    · exact upper_hex_ascii _ (by omega)
    · exact upper_hex_ascii _ (by omega)

private theorem byte_array_to_list_loop (bytes : ByteArray) (index : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes index acc = acc.reverse ++ bytes.data.toList.drop index := by
  rw [ByteArray.toList.loop]
  by_cases inside : index < bytes.size
  · have bound : index < bytes.data.toList.length := by simpa only [Array.length_toList, ByteArray.size_data] using inside
    have step := byte_array_to_list_loop bytes (index + 1) (bytes.get! index :: acc)
    rw [ite_eq_left inside, step, List.drop_eq_getElem_cons bound, List.reverse_cons, List.append_assoc]
    have getEq : bytes.get! index = bytes.data[index] := by
      have h : index < bytes.data.size := by rwa [ByteArray.size_data]
      change bytes.data[index]! = bytes.data[index]
      exact getElem!_pos bytes.data index h
    rw [getEq]
    simp
  · have past : bytes.data.toList.length ≤ index := by simpa only [Array.length_toList, ByteArray.size_data] using Nat.le_of_not_gt inside
    simp [inside, List.drop_eq_nil_of_le past]
  termination_by bytes.size - index
  decreasing_by omega

private theorem byte_array_to_list (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  simpa [ByteArray.toList] using byte_array_to_list_loop bytes 0 []

/-- The percent-encoded form text has exactly the emitted ASCII octets. -/
theorem encode_form_text_utf8 (text : List Char) :
    (encodeFormText text).toUTF8.toList = (text.flatMap String.utf8EncodeChar).flatMap encodeFormByte := by
  have stringBytes (chars : List Char) :
      (String.ofList chars).toUTF8.toList = chars.flatMap String.utf8EncodeChar := by
    simp [String.toByteArray_ofList, List.utf8Encode, byte_array_to_list]
  simp only [encodeFormText, stringBytes, List.flatMap_map]
  generalize hexEq : (text.flatMap String.utf8EncodeChar).flatMap encodeFormByte = hex
  have ascii (octet : UInt8) (mem : octet ∈ hex) : octet.toNat < 128 := by
    rw [← hexEq, List.mem_flatMap] at mem
    obtain ⟨byte, _, member⟩ := mem
    exact encode_form_byte_ascii byte octet member
  clear hexEq
  induction hex with
  | nil => rfl
  | cons octet rest ih =>
    have restAscii (next : UInt8) (mem : next ∈ rest) : next.toNat < 128 :=
      ascii next (List.mem_cons_of_mem _ mem)
    simp [List.flatMap_cons, ascii_round_trip _ (ascii octet (by simp)), ih restAscii]

end SignatureBase
