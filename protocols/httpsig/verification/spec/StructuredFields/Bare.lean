module

public import StructuredFields.Numeric
public import StructuredFields.Display

@[expose] public section

namespace StructuredFields

private theorem tokenStart_range (c : Char) (h : tokenStart c = true) :
    65 ≤ c.toNat ∧ c.toNat ≤ 122 ∨ c = '*' := by
  simp only [tokenStart, alpha, lower, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
  rcases h with (lower | upper) | rfl
  · change 97 ≤ c.toNat ∧ c.toNat ≤ 122 at lower
    exact .inl ⟨by omega, lower.2⟩
  · change 65 ≤ c.toNat ∧ c.toNat ≤ 90 at upper
    exact .inl ⟨upper.1, by omega⟩
  · exact .inr rfl

private theorem token_dispatch (c : Char) (more : List Char) (start : tokenStart c = true) :
    bare (c :: more) = (token (c :: more)).map (fun (value, suffix) => (.token value, suffix)) := by
  have notMarker : ∀ marker : Char, marker.toNat < 65 → marker ≠ '*' → c ≠ marker := by
    intro marker low excludes eq
    subst marker
    rcases tokenStart_range c start with range | rfl
    · omega
    · exact excludes rfl
  have notNumber : digits c = false := by
    cases numeric : digits c with
    | false => rfl
    | true =>
      simp only [digits, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
        UInt32.le_iff_toNat_le] at numeric
      change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at numeric
      rcases tokenStart_range c start with range | rfl
      · omega
      · contradiction
  rw [bare.eq_7 c more (notMarker '"' (by decide) (by decide))
    (fun _ eq _ => notMarker '%' (by decide) (by decide) eq)
    (notMarker ':' (by decide) (by decide)) (fun _ eq _ => notMarker '?' (by decide) (by decide) eq)
    (fun _ eq _ => notMarker '?' (by decide) (by decide) eq) (notMarker '@' (by decide) (by decide))]
  have notSign := notMarker '-' (by decide) (by decide)
  simp [notSign, notNumber]
  cases token (c :: more) <;> rfl

private theorem tokenBoundary (tail : List Char) (boundary : BareBoundary tail) :
    (tail.head?.map tokenChar).getD false = false := by
  cases tail with
  | nil => rfl
  | cons c more =>
    rcases boundary with rfl | rfl | rfl | rfl <;> rfl

theorem token_prefix_roundTrip (value wire tail : List Char)
    (encoded : serializeBare (.token value) = some wire) (boundary : BareBoundary tail) :
    bare (wire ++ tail) = some (.token value, tail) := by
  cases value with
  | nil => simp [serializeBare] at encoded
  | cons c more =>
    simp only [serializeBare] at encoded
    split at encoded
    · rename_i valid
      simp only [Bool.and_eq_true] at valid
      have ⟨start, rest⟩ := valid
      simp only [Option.some.injEq] at encoded
      subst wire
      rw [List.cons_append, token_dispatch c (more ++ tail) start]
      simp [token, word, start, takeWhile_append_stop tokenChar more tail rest (tokenBoundary tail boundary)]
    · contradiction

/-- RFC 9651 §4.1 serialization and §4.2.3.1 parsing agree for every Bare Item
    before a canonical delimiter or the end of the field. -/
theorem bare_prefix_roundTrip (value : Bare) (wire tail : List Char)
    (encoded : serializeBare value = some wire) (boundary : BareBoundary tail) :
    bare (wire ++ tail) = some (value, tail) := by
  cases value with
  | integer n => exact integer_bare_roundTrip n wire tail encoded boundary
  | decimal n => exact decimal_bare_roundTrip n wire tail encoded boundary
  | date n => exact date_prefix_roundTrip n wire tail encoded boundary
  | token value => exact token_prefix_roundTrip value wire tail encoded boundary
  | bytes value => exact bytes_prefix_roundTrip value wire tail encoded
  | display value => exact display_prefix_roundTrip value wire tail encoded
  | string value =>
    simp only [serializeBare] at encoded
    split at encoded
    · rename_i valid
      simp only [Option.some.injEq] at encoded
      subst wire
      simp [List.append_assoc, bare.eq_1, parseString_roundTrip value tail valid]
    · contradiction
  | boolean value =>
    simp only [serializeBare, Option.some.injEq] at encoded
    subst wire
    cases value <;> rfl

theorem tokenChar_ascii (c : Char) (valid : tokenChar c = true) : c.toNat < 128 := by
  simp only [tokenChar, Bool.or_eq_true] at valid
  rcases valid with (letters | numeric) | punctuation
  · have start : tokenStart c = true := by simp [tokenStart, letters]
    rcases tokenStart_range c start with range | rfl
    · omega
    · decide
  · simp only [digits, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
      UInt32.le_iff_toNat_le] at numeric
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at numeric
    omega
  · have setAscii : "!#$%&'*+-.^_`|~:/".toList.all (·.toNat < 128) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp setAscii c (List.contains_iff_mem.mp punctuation))

theorem serializeBare_ascii (value : Bare) (wire : List Char)
    (encoded : serializeBare value = some wire) : wire.all (·.toNat < 128) = true := by
  cases value with
  | integer n => exact serializeInteger_ascii n wire encoded
  | decimal n => exact serializeDecimal_ascii n wire encoded
  | date n =>
    simp only [serializeBare] at encoded
    obtain ⟨rest, written, rfl⟩ := Option.map_eq_some_iff.mp encoded
    simp [serializeInteger_ascii n rest written]
  | bytes value =>
    simp [serializeBare] at encoded
    subst wire
    simp [List.all_append, encode64_ascii]
  | display value =>
    simp [serializeBare] at encoded
    subst wire
    simp only [List.all_cons, List.all_append, displayBody_ascii]
    decide
  | string value =>
    simp only [serializeBare] at encoded
    split at encoded
    · rename_i valid
      simp only [Option.some.injEq] at encoded
      subst wire
      simp [List.all_append, stringEscape_ascii value valid]
    · contradiction
  | token value =>
    cases value with
    | nil => simp [serializeBare] at encoded
    | cons c more =>
      simp only [serializeBare] at encoded
      split at encoded
      · rename_i valid
        simp only [Option.some.injEq] at encoded
        subst wire
        simp only [Bool.and_eq_true] at valid
        have start : c.toNat < 128 := by
          rcases tokenStart_range c valid.1 with range | rfl
          · omega
          · decide
        rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨start, fun d member => decide_eq_true (tokenChar_ascii d (List.all_eq_true.mp valid.2 d member))⟩
      · contradiction
  | boolean value =>
    simp only [serializeBare, Option.some.injEq] at encoded
    subst wire
    cases value <;> rfl

end StructuredFields
