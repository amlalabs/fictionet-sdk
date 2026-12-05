module

public import HttpsigProofs.Top.FieldRfc
public import StructuredFields.Emission
import all HttpsigProofs.Top.FieldRfc

/-! # Emitting a Structured Field against RFC 9651 §4.1

`sf::write_node` on the root of a parsed field writes the field value; for
an empty List or Dictionary it writes nothing and returns zero, which the
crate documents as the signal to omit the field line. `emit_field_line_rfc`
states that against `StructuredFields.emitFieldLine`: the writer returns
zero exactly when the RFC omits the field line, and otherwise writes the
line's value. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem decimalDigits_succ_ne_nil (fuel : Nat) : ∀ (n : Nat) (digits : List Char),
    StructuredFields.decimalDigits (fuel + 1) n digits ≠ [] := by
  induction fuel with
  | zero =>
    intro n digits
    unfold StructuredFields.decimalDigits
    split
    · simp
    · unfold StructuredFields.decimalDigits; simp
  | succ fuel ih =>
    intro n digits
    unfold StructuredFields.decimalDigits
    split
    · simp
    · exact ih _ _

private theorem natDigits_ne_nil (n : Nat) : StructuredFields.natDigits n ≠ [] :=
  decimalDigits_succ_ne_nil 14 n []

private theorem bare_ne_nil (bare : StructuredFields.Bare) (wire : List Char)
    (encoded : StructuredFields.serializeBare bare = some wire) : wire ≠ [] := by
  cases bare with
  | integer n =>
    simp only [StructuredFields.serializeBare, StructuredFields.serializeInteger] at encoded
    split at encoded
    · cases encoded; simp [natDigits_ne_nil]
    · cases encoded
  | decimal n =>
    simp only [StructuredFields.serializeBare, StructuredFields.serializeDecimal] at encoded
    split at encoded
    · cases encoded; simp
    · cases encoded
  | string value =>
    simp only [StructuredFields.serializeBare] at encoded
    split at encoded
    · cases encoded; simp
    · cases encoded
  | token value =>
    cases value with
    | nil => simp [StructuredFields.serializeBare] at encoded
    | cons c rest =>
      simp only [StructuredFields.serializeBare] at encoded
      split at encoded
      · cases encoded; simp
      · cases encoded
  | bytes value => simp only [StructuredFields.serializeBare] at encoded; cases encoded; simp
  | boolean value => simp only [StructuredFields.serializeBare] at encoded; cases encoded; simp
  | date n =>
    simp only [StructuredFields.serializeBare] at encoded
    obtain ⟨digits, _, rfl⟩ := Option.map_eq_some_iff.mp encoded
    simp
  | display value => simp only [StructuredFields.serializeBare] at encoded; cases encoded; simp

private theorem item_ne_nil (item : StructuredFields.Item) (wire : List Char)
    (encoded : StructuredFields.serializeItem item = some wire) : wire ≠ [] := by
  simp only [StructuredFields.serializeItem, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at encoded
  obtain ⟨bare, bareWire, _, _, rfl⟩ := encoded
  intro empty
  exact bare_ne_nil _ bare bareWire (List.append_eq_nil_iff.mp empty).1

private theorem member_ne_nil (member : StructuredFields.Member) (wire : List Char)
    (encoded : StructuredFields.serializeMember member = some wire) : wire ≠ [] := by
  cases member with
  | item item => exact item_ne_nil item wire encoded
  | inner values parameters =>
    simp only [StructuredFields.serializeMember, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at encoded
    obtain ⟨_, _, _, _, rfl⟩ := encoded
    simp

private theorem entry_ne_nil (entry : StructuredFields.Key × StructuredFields.Member) (wire : List Char)
    (encoded : StructuredFields.serializeEntry entry = some wire) : wire ≠ [] := by
  obtain ⟨key, member⟩ := entry
  simp only [StructuredFields.serializeEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at encoded
  obtain ⟨keyWire, keyEncoded, rest⟩ := encoded
  have keyNonempty : keyWire ≠ [] := by
    cases key with
    | nil => simp [StructuredFields.serializeKey] at keyEncoded
    | cons c more =>
      simp only [StructuredFields.serializeKey] at keyEncoded
      split at keyEncoded
      · cases keyEncoded; simp
      · cases keyEncoded
  split at rest <;>
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
    obtain ⟨_, _, rfl⟩ := rest
    intro empty
    exact keyNonempty (List.append_eq_nil_iff.mp empty).1

private theorem intercalate_ne_nil (first : List Char) (rest : List (List Char)) (nonempty : first ≠ []) :
    List.intercalate [',', ' '] (first :: rest) ≠ [] := by
  cases rest with
  | nil => simpa using nonempty
  | cons second more =>
    rw [List.intercalate_cons_cons]
    intro empty
    exact nonempty (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp empty).1).1

/-- A field serializes to no octets exactly when it is an empty List or an
    empty Dictionary. -/
private theorem serialized_empty_iff (value : StructuredFields.Field) (wire : List UInt8)
    (encoded : StructuredFields.Serializes value wire) :
    wire = [] ↔ value = .list [] ∨ value = .dictionary [] := by
  simp only [StructuredFields.Serializes, StructuredFields.serializeBytes] at encoded
  obtain ⟨chars, serialized, rfl⟩ := Option.map_eq_some_iff.mp encoded
  simp only [List.map_eq_nil_iff]
  constructor
  · intro empty
    subst empty
    cases value with
    | item item => exact absurd rfl (item_ne_nil item [] serialized)
    | list values =>
      cases values with
      | nil => exact Or.inl rfl
      | cons first more =>
        cases hf : StructuredFields.serializeMember first with
        | none => simp [StructuredFields.serialize, List.mapM_cons, hf] at serialized
        | some fw =>
          cases hm : more.mapM StructuredFields.serializeMember with
          | none => simp [StructuredFields.serialize, List.mapM_cons, hf, hm] at serialized
          | some mw =>
            have whole : StructuredFields.serialize (.list (first :: more)) =
                some (List.intercalate [',', ' '] (fw :: mw)) := by
              simp [StructuredFields.serialize, List.mapM_cons, hf, hm]
            rw [whole] at serialized
            exact absurd (Option.some.inj serialized)
              (intercalate_ne_nil _ _ (member_ne_nil first fw hf))
    | dictionary entries =>
      cases entries with
      | nil => exact Or.inr rfl
      | cons first more =>
        by_cases unique : StructuredFields.uniqueKeys (first :: more) = true
        · cases hf : StructuredFields.serializeEntry first with
          | none => simp [StructuredFields.serialize, unique, List.mapM_cons, hf] at serialized
          | some fw =>
            cases hm : more.mapM StructuredFields.serializeEntry with
            | none => simp [StructuredFields.serialize, unique, List.mapM_cons, hf, hm] at serialized
            | some mw =>
              have whole : StructuredFields.serialize (.dictionary (first :: more)) =
                  some (List.intercalate [',', ' '] (fw :: mw)) := by
                simp [StructuredFields.serialize, unique, List.mapM_cons, hf, hm]
              rw [whole] at serialized
              exact absurd (Option.some.inj serialized)
                (intercalate_ne_nil _ _ (entry_ne_nil first fw hf))
        · simp [StructuredFields.serialize, unique] at serialized
  · rintro (rfl | rfl)
    · simp [StructuredFields.serialize] at serialized; exact serialized
    · simp [StructuredFields.serialize, StructuredFields.uniqueKeys] at serialized; exact serialized

/-- RFC 9651 §4.1 step 1 and the field line it otherwise sends: on the
    octets the RFC parses to `value`, the public parser succeeds, and the
    public writer on the root of its arena returns zero exactly when
    `emitFieldLine` omits the field line (an empty List or Dictionary), and
    otherwise writes exactly the value of the line `emitFieldLine` sends,
    given room for the field's serialization. -/
theorem emit_field_line_rfc (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind)
    (location : StructuredFields.Section) (fieldName : List Char)
    (room : input.val.length + 1 < nodes.val.length) :
    ∀ value, StructuredFields.Parses kind (input.val.map fun b => UInt8.ofNat b.val) value →
      ∃ used stored, sf.parse input (match kind with
        | .item => .Item | .list => .List | .dictionary => .Dictionary) nodes = .ok (.Ok used, stored) ∧
        ∀ out : Slice U8, (∀ wire, StructuredFields.Serializes value wire → wire.length ≤ out.val.length) →
          ∃ written encoded, sf.serialize.write_node input stored 0#usize out = .ok (.Ok written, encoded) ∧
            (StructuredFields.emitFieldLine location fieldName value = some .omit ↔ written.val = 0) ∧
            ∀ line, StructuredFields.emitFieldLine location fieldName value = some (.send line) →
              line.location = location ∧ line.name = fieldName ∧
              (encoded.val.take written.val).map (fun b => UInt8.ofNat b.val) = line.value := by
  intro value accepted
  have parsed := accepted
  simp only [StructuredFields.Parses, StructuredFields.parseBytes, octets_chars] at parsed
  obtain ⟨store, _, agrees⟩ := translated_field_grammar input nodes kind room
  rw [parsed] at agrees
  obtain ⟨used, read, _, _, represented⟩ := agrees
  obtain ⟨_, chars, canonical⟩ := StructuredFields.parsed_field_serializes kind _ value parsed
  have serializes : StructuredFields.Serializes value (chars.map fun c => UInt8.ofNat c.toNat) := by
    simp [StructuredFields.Serializes, StructuredFields.serializeBytes, canonical]
  refine ⟨used, store, by cases kind <;> exact read, fun target fits => ?_⟩
  have fits' := fits _ serializes
  simp only [List.length_map] at fits'
  obtain ⟨written, encoded, octets, write, count, named, layout⟩ :=
    write_represented_field input target used 0#usize store value chars represented canonical fits'
  have size : octets.length = written.val := by
    rw [count, ← named, List.length_map]
  have wireIs : (encoded.val.take written.val).map (fun b => UInt8.ofNat b.val) =
      chars.map fun c => UInt8.ofNat c.toNat := by
    rw [layout, ← size, List.take_left, ← named, chars_octets]
  have writtenLen : written.val = chars.length := by
    rw [count, ← named, List.length_map]
  have empty := serialized_empty_iff value _ serializes
  refine ⟨written, encoded, write, ?_, ?_⟩
  · rw [writtenLen]
    constructor
    · intro omitted
      have collection : value = .list [] ∨ value = .dictionary [] := by
        unfold StructuredFields.emitFieldLine at omitted
        split at omitted
        · exact Or.inl rfl
        · exact Or.inr rfl
        · obtain ⟨_, _, sent⟩ := Option.map_eq_some_iff.mp omitted
          cases sent
      simpa using empty.mpr collection
    · intro zero
      have none : (chars.map fun c => UInt8.ofNat c.toNat) = [] := by simpa using zero
      rcases empty.mp none with rfl | rfl <;> rfl
  · intro line sent
    unfold StructuredFields.emitFieldLine at sent
    split at sent
    · cases sent
    · cases sent
    · obtain ⟨bytes, encodedBytes, same⟩ := Option.map_eq_some_iff.mp sent
      cases same
      have : bytes = chars.map fun c => UInt8.ofNat c.toNat := by
        have := serializes
        simp only [StructuredFields.Serializes] at this
        rw [this] at encodedBytes
        exact (Option.some.inj encodedBytes).symm
      exact ⟨rfl, rfl, by rw [wireIs, this]⟩

end HttpsigInterface
