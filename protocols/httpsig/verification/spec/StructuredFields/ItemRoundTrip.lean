module

public import StructuredFields.Parameters

@[expose] public section

namespace StructuredFields

private theorem keyStart_token (c : Char) (valid : keyStart c = true) : tokenChar c = true := by
  simp only [keyStart, Bool.or_eq_true, beq_iff_eq] at valid
  rcases valid with lowercase | rfl
  · simp [tokenChar, alpha, lowercase]
  · rfl

private theorem keyChar_token (c : Char) (valid : keyChar c = true) : tokenChar c = true := by
  simp only [keyChar, Bool.or_eq_true] at valid
  rcases valid with (starts | numeric) | punctuation
  · exact keyStart_token c starts
  · simp [tokenChar, numeric]
  · have occurs := List.contains_iff_mem.mp punctuation
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at occurs
    rcases occurs with rfl | rfl | rfl <;> rfl

theorem serializeKey_ascii (name wire : List Char) (encoded : serializeKey name = some wire) :
    wire.all (·.toNat < 128) = true := by
  cases name with
  | nil => simp [serializeKey] at encoded
  | cons c rest =>
    simp only [serializeKey] at encoded
    split at encoded
    · rename_i valid
      simp only [Option.some.injEq] at encoded
      subst wire
      simp only [Bool.and_eq_true] at valid
      rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨tokenChar_ascii c (keyStart_token c valid.1), fun d member =>
        decide_eq_true (tokenChar_ascii d (keyChar_token d (List.all_eq_true.mp valid.2 d member)))⟩
    · contradiction

private theorem serializeParameter_ascii (parameter : Key × Bare) (wire : List Char)
    (encoded : serializeParameter parameter = some wire) : wire.all (·.toNat < 128) = true := by
  rcases parameter with ⟨name, value⟩
  cases nameEncoded : serializeKey name with
  | none => simp [serializeParameter, nameEncoded] at encoded
  | some nameWire =>
    have ascii := serializeKey_ascii name nameWire nameEncoded
    simp only [serializeParameter, nameEncoded, bind, Option.bind_some] at encoded
    split at encoded
    · injection encoded with eq
      subst wire
      simpa using ascii
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at encoded
      obtain ⟨valueWire, valueEncoded, rfl⟩ := encoded
      simp [List.all_append, ascii, serializeBare_ascii _ _ valueEncoded]

theorem serializeParameters_ascii (entries : Parameters) (wire : List Char)
    (encoded : serializeParameters entries = some wire) : wire.all (·.toNat < 128) = true := by
  unfold serializeParameters at encoded
  split at encoded
  · rename_i keys
    obtain ⟨parts, partsEncoded, rfl⟩ := Option.map_eq_some_iff.mp encoded
    clear keys encoded
    induction entries generalizing parts with
    | nil =>
      change some [] = some parts at partsEncoded
      cases partsEncoded
      rfl
    | cons parameter entries ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at partsEncoded
      obtain ⟨head, headEncoded, tail, tailEncoded, rfl⟩ := partsEncoded
      simp [List.all_append, serializeParameter_ascii _ _ headEncoded, ih tail tailEncoded]
  · contradiction

private theorem parameterWire_boundary (entries : Parameters) (wire tail : List Char)
    (encoded : serializeParameters entries = some wire) (boundary : ParameterBoundary tail) :
    BareBoundary (wire ++ tail) := by
  unfold serializeParameters at encoded
  split at encoded
  · obtain ⟨parts, partsEncoded, rfl⟩ := Option.map_eq_some_iff.mp encoded
    cases entries with
    | nil =>
      change some [] = some parts at partsEncoded
      cases partsEncoded
      exact parameter_boundary_is_bare_boundary boundary
    | cons parameter entries =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at partsEncoded
      obtain ⟨head, headEncoded, rest, _, rfl⟩ := partsEncoded
      obtain ⟨_, rfl⟩ := parameter_wire_start parameter head headEncoded
      exact .inl rfl
  · contradiction

theorem item_prefix_roundTrip (value : Item) (wire tail : List Char)
    (encoded : serializeItem value = some wire) (boundary : ParameterBoundary tail) :
    item (wire ++ tail) = some (value, tail) := by
  simp only [serializeItem, bind, Option.bind_eq_some_iff, Option.some.injEq] at encoded
  obtain ⟨bareWire, bareEncoded, parameterWire, parameterEncoded, rfl⟩ := encoded
  have readBare := bare_prefix_roundTrip _ _ _ bareEncoded
    (parameterWire_boundary _ _ tail parameterEncoded boundary)
  have readParameters := parameters_prefix_roundTrip _ _ tail parameterEncoded boundary
  cases value
  simp only [List.append_assoc, item, readBare, bind, Option.bind_some, readParameters]

private theorem bare_delimiter (c : Char) (rest : List Char)
    (delimiter : c = ' ' ∨ c = '\t' ∨ c = '(' ∨ c = ')') : bare (c :: rest) = none := by
  rcases delimiter with rfl | rfl | rfl | rfl <;> rw [bare.eq_7] <;>
    first | rfl | (intros; contradiction)

private theorem serialized_bare_opening (value : Bare) (wire : List Char)
    (encoded : serializeBare value = some wire) :
    ∃ c rest, wire = c :: rest ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '(' ∧ c ≠ ')' := by
  have read := bare_prefix_roundTrip value wire [] encoded trivial
  rw [List.append_nil] at read
  cases wire with
  | nil => simp [bare] at read
  | cons c rest =>
    have notDelimiter : ¬(c = ' ' ∨ c = '\t' ∨ c = '(' ∨ c = ')') := by
      intro delimiter
      rw [bare_delimiter c rest delimiter] at read
      contradiction
    exact ⟨c, rest, rfl, fun eq => notDelimiter (.inl eq),
      fun eq => notDelimiter (.inr (.inl eq)), fun eq => notDelimiter (.inr (.inr (.inl eq))),
      fun eq => notDelimiter (.inr (.inr (.inr eq)))⟩

theorem serialized_item_opening (value : Item) (wire : List Char)
    (encoded : serializeItem value = some wire) :
    ∃ c rest, wire = c :: rest ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '(' ∧ c ≠ ')' := by
  simp only [serializeItem, bind, Option.bind_eq_some_iff, Option.some.injEq] at encoded
  obtain ⟨body, bodyEncoded, params, _, rfl⟩ := encoded
  obtain ⟨c, rest, rfl, hh⟩ := serialized_bare_opening value.bare body bodyEncoded
  exact ⟨c, rest ++ params, rfl, hh⟩

theorem serializeItem_ascii (value : Item) (wire : List Char)
    (encoded : serializeItem value = some wire) : wire.all (·.toNat < 128) = true := by
  simp only [serializeItem, bind, Option.bind_eq_some_iff, Option.some.injEq] at encoded
  obtain ⟨body, bodyEncoded, params, paramsEncoded, rfl⟩ := encoded
  simp only [List.all_append, serializeBare_ascii _ _ bodyEncoded, serializeParameters_ascii _ _ paramsEncoded,
    Bool.and_self]

/-- Every serializable Item, including all eight Bare Item types and
    arbitrary ordered Parameters, round-trips through the RFC octet codec. -/
theorem item_roundTrip (value : Item) (wire : List UInt8)
    (encoded : serializeBytes (.item value) = some wire) :
    parseBytes .item wire = some (.item value) := by
  simp only [serializeBytes, serialize] at encoded
  obtain ⟨chars, charsEncoded, rfl⟩ := Option.map_eq_some_iff.mp encoded
  have parsed := item_prefix_roundTrip value chars [] charsEncoded trivial
  rw [List.append_nil] at parsed
  have ascii := serializeItem_ascii value chars charsEncoded
  obtain ⟨c, rest, rfl, noSpace, _, _, _⟩ := serialized_item_opening value chars charsEncoded
  rw [parseBytes, ascii_octet_roundTrip _ ascii, parse]
  simp only [ascii, Bool.not_true, Bool.false_eq_true, ite_false,
    List.dropWhile_cons_of_neg (p := sp) (a := c) (by simpa [sp] using noSpace)]
  simp [parsed]

end StructuredFields
