module

public import HttpsigProofs.Lemmas.FieldCombination
public import HttpsigProofs.Lemmas.FieldPrefix
import all FictionetProtoHttpsig.Groups.signature_value_write_field

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem output_prefix (out encoded : Slice U8) (wire : List U8)
    (layout : encoded.val = wire ++ out.val.drop wire.length)
    (room : wire.length ≤ out.val.length) : OutputAt out encoded 0 wire := by
  refine ⟨?_, ?_⟩
  · rw [layout, List.length_append, List.length_drop]
    omega
  · intro i
    rw [layout]
    by_cases inside : i < wire.length
    · simp [inside, List.getElem?_append_left]
    · rw [List.getElem?_append_right (by omega)]
      simp [inside, List.getElem?_drop, show wire.length + (i - wire.length) = i by omega]

/-- The pieces of scratch state used by strict Structured Field component
    processing, with the parsed arena value and exact prefix preserved. -/
theorem read_normalized_combined_structured (identifier : Slice U8) (context : signature.Context)
    (fields : Slice signature.Field) (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier context.bytes fields.val values)
    (value : StructuredFields.Field)
    (registered : values.head?.bind Prod.snd = some (fieldKind value))
    (grammar : StructuredFields.parse (StructuredFields.Kind.ofField value)
      ((combinedNormalizedFieldSuffix .Absent values).map charOf) = some value)
    (scratch : signature.Scratch)
    (roomBytes : (combinedNormalizedFieldSuffix .Absent values).length ≤ scratch.bytes.val.length)
    (roomNodes : (combinedNormalizedFieldSuffix .Absent values).length + 1 < scratch.nodes.val.length) :
    ∃ length input buffer used arena nodes,
      signature.value.combine_fields identifier fields context.bytes scratch.bytes =
        .ok (.Ok ⟨length, some (fieldKind value)⟩, buffer) ∧
      buffer.val.length = scratch.bytes.val.length ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨length⟩ buffer = .ok input ∧
      sf.parse input (fieldKind value) scratch.nodes = .ok (.Ok used, arena) ∧
      arena.val.length = scratch.nodes.val.length ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨used⟩ arena = .ok nodes ∧
      FieldRepresents input used nodes 0#usize value := by
  obtain ⟨result, buffer, combined, layout, resultModel⟩ :=
    combine_normalized_fields_refines identifier context.bytes fields values model scratch.bytes roomBytes
  cases values with
  | nil => simp at registered
  | cons head rest =>
    obtain ⟨first, kind⟩ := head
    simp only [List.head?_cons, Option.bind_some] at registered
    subst kind
    obtain ⟨length, rfl, count⟩ := resultModel
    let wire := combinedNormalizedFieldSuffix .Absent ((first, some (fieldKind value)) :: rest)
    have lengthEq : length.val = wire.length := count
    have room : length.val ≤ buffer.val.length := by
      rw [layout.1, lengthEq]
      exact roomBytes
    obtain ⟨input, readPrefix, prefixBytes, _⟩ := returns
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨length⟩ buffer (by simpa))
    have inputPrefix : input.val = buffer.val.take length.val := by simpa using prefixBytes
    have bytes : input.val = wire := by
      rw [inputPrefix, outputAt_zero _ _ _ layout, count, List.take_left]
    have parsed : StructuredFields.parse (StructuredFields.Kind.ofField value) (input.val.map charOf) =
        some value := by rwa [bytes]
    obtain ⟨used, arena, parseRun, sameSize, bounded, _, represented⟩ :=
      parse_field_complete input scratch.nodes value parsed (by rwa [bytes])
    obtain ⟨nodes, readNodes, preserved⟩ := used_field_prefix input used 0#usize arena value represented bounded
    exact ⟨length, input, buffer, used, arena, nodes, combined, layout.1, readPrefix,
      parseRun, sameSize, readNodes, preserved⟩

/-- The strict `sf` component selects its registered parser and emits the
    RFC canonical value after combining field occurrences. -/
theorem write_normalized_strict_structured_field_refines (identifier key : Slice U8) (flags : U8)
    (fields : signature.Fields) (context : signature.Context) (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if flags &&& signature.TR = 0#u8 then fields.headers else fields.trailers) = .ok (.Ok selected))
    (structured : flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (noKey : flags &&& signature.KEY = 0#u8) (noBinary : flags &&& signature.BS = 0#u8)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier context.bytes selected.val values)
    (value : StructuredFields.Field) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some (fieldKind value))
    (grammar : StructuredFields.parse (StructuredFields.Kind.ofField value)
      ((combinedNormalizedFieldSuffix .Absent values).map charOf) = some value)
    (serialized : StructuredFields.serialize value = some (wire.map charOf))
    (scratch : signature.Scratch) (out : Slice U8)
    (roomBytes : (combinedNormalizedFieldSuffix .Absent values).length ≤ scratch.bytes.val.length)
    (roomNodes : (combinedNormalizedFieldSuffix .Absent values).length + 1 < scratch.nodes.val.length)
    (room : wire.length ≤ out.val.length) :
    ∃ written after encoded,
      signature.value.write_field identifier key flags fields context scratch out =
        .ok (.Ok written, after, (fun s => s), encoded) ∧
      written.val = wire.length ∧ OutputAt out encoded 0 wire ∧
      after.bytes.val.length = scratch.bytes.val.length ∧ after.nodes.val.length = scratch.nodes.val.length := by
  obtain ⟨length, input, buffer, used, arena, nodes, combined, bytesSize, readInput, parsed, nodeSize,
    readNodes, represented⟩ :=
    read_normalized_combined_structured identifier context selected values model value registered grammar scratch roomBytes roomNodes
  obtain ⟨written, encoded, octets, write, count, chars, layout⟩ :=
    write_represented_field input out used 0#usize nodes value (wire.map charOf) represented serialized (by simpa)
  have byteEq : octets = wire := (List.map_inj_right (fun _ _ eq => byte_char_injective eq)).mp chars
  subst octets
  refine ⟨written, ⟨buffer, arena⟩, encoded, ?_, by simpa using count,
    output_prefix out encoded wire layout room, bytesSize, nodeSize⟩
  unfold signature.value.write_field
  by_cases trailers : flags &&& signature.TR = 0#u8
  · rw [ite_eq_left trailers] at read
    simp [lift, trailers, read, try_ok, structured, noBinary, noKey, combined, readInput, parsed, readNodes, write]
  · rw [ite_eq_right trailers] at read
    simp [lift, trailers, read, try_ok, structured, noBinary, noKey, combined, readInput, parsed, readNodes, write]

/-- The `sf` write contract uses the Structured Field type assigned by
    the HTTP adapter for the selected field block. -/
theorem normalized_structured_field_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier key : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok key)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (structured : component.flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (noKey : component.flags &&& signature.KEY = 0#u8) (noBinary : component.flags &&& signature.BS = 0#u8)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier context.bytes selected.val values)
    (value : StructuredFields.Field) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some (fieldKind value))
    (grammar : StructuredFields.parse (StructuredFields.Kind.ofField value)
      ((combinedNormalizedFieldSuffix .Absent values).map charOf) = some value)
    (serialized : StructuredFields.serialize value = some (wire.map charOf))
    (capacity : SignatureScratchCapacity)
    (roomBytes : (combinedNormalizedFieldSuffix .Absent values).length ≤ capacity.bytes)
    (roomNodes : (combinedNormalizedFieldSuffix .Absent values).length + 1 < capacity.nodes) :
    SignatureValueWrites input component context capacity wire := by
  intro scratch out supplied room
  obtain ⟨written, after, encoded, finish, count, layout, bytesSize, nodeSize⟩ :=
    write_normalized_strict_structured_field_refines identifier key component.flags fields context selected read
      structured noKey noBinary values model value wire registered grammar serialized scratch out
      (roomBytes.trans supplied.1) (Nat.lt_of_lt_of_le roomNodes supplied.2) room
  refine ⟨written, after, (fun s => s), encoded, ?_, count, layout, ?_⟩
  · rw [component_writes_from_fields input component context fields identifier key target readId readArgument scratch out]
    exact finish
  · exact ⟨bytesSize ▸ supplied.1, nodeSize ▸ supplied.2⟩

theorem read_combined_structured (identifier : Slice U8) (context : signature.Context)
    (fields : Slice signature.Field) (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Ascii identifier context.bytes fields.val values)
    (value : StructuredFields.Field)
    (registered : values.head?.bind Prod.snd = some (fieldKind value))
    (grammar : StructuredFields.parse (StructuredFields.Kind.ofField value)
      ((combinedFieldSuffix .Absent values).map charOf) = some value)
    (scratch : signature.Scratch)
    (roomBytes : (combinedFieldSuffix .Absent values).length ≤ scratch.bytes.val.length)
    (roomNodes : (combinedFieldSuffix .Absent values).length + 1 < scratch.nodes.val.length) :
    ∃ length input buffer used arena nodes,
      signature.value.combine_fields identifier fields context.bytes scratch.bytes =
        .ok (.Ok ⟨length, some (fieldKind value)⟩, buffer) ∧
      buffer.val.length = scratch.bytes.val.length ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨length⟩ buffer = .ok input ∧
      sf.parse input (fieldKind value) scratch.nodes = .ok (.Ok used, arena) ∧
      arena.val.length = scratch.nodes.val.length ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨used⟩ arena = .ok nodes ∧
      FieldRepresents input used nodes 0#usize value :=
  read_normalized_combined_structured identifier context fields _ model.normalized
    value (by simpa using registered) grammar scratch roomBytes roomNodes

theorem write_strict_structured_field_refines (identifier key : Slice U8) (flags : U8)
    (fields : signature.Fields) (context : signature.Context) (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if flags &&& signature.TR = 0#u8 then fields.headers else fields.trailers) = .ok (.Ok selected))
    (structured : flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (noKey : flags &&& signature.KEY = 0#u8) (noBinary : flags &&& signature.BS = 0#u8)
    (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Ascii identifier context.bytes selected.val values)
    (value : StructuredFields.Field) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some (fieldKind value))
    (grammar : StructuredFields.parse (StructuredFields.Kind.ofField value)
      ((combinedFieldSuffix .Absent values).map charOf) = some value)
    (serialized : StructuredFields.serialize value = some (wire.map charOf))
    (scratch : signature.Scratch) (out : Slice U8)
    (roomBytes : (combinedFieldSuffix .Absent values).length ≤ scratch.bytes.val.length)
    (roomNodes : (combinedFieldSuffix .Absent values).length + 1 < scratch.nodes.val.length)
    (room : wire.length ≤ out.val.length) :
    ∃ written after encoded,
      signature.value.write_field identifier key flags fields context scratch out =
        .ok (.Ok written, after, (fun s => s), encoded) ∧
      written.val = wire.length ∧ OutputAt out encoded 0 wire ∧
      after.bytes.val.length = scratch.bytes.val.length ∧ after.nodes.val.length = scratch.nodes.val.length :=
  write_normalized_strict_structured_field_refines identifier key flags fields context selected read
    structured noKey noBinary _ model.normalized value wire (by simpa using registered) grammar serialized
    scratch out roomBytes roomNodes room

theorem structured_field_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier key : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok key)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (structured : component.flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (noKey : component.flags &&& signature.KEY = 0#u8) (noBinary : component.flags &&& signature.BS = 0#u8)
    (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Ascii identifier context.bytes selected.val values)
    (value : StructuredFields.Field) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some (fieldKind value))
    (grammar : StructuredFields.parse (StructuredFields.Kind.ofField value)
      ((combinedFieldSuffix .Absent values).map charOf) = some value)
    (serialized : StructuredFields.serialize value = some (wire.map charOf))
    (capacity : SignatureScratchCapacity)
    (roomBytes : (combinedFieldSuffix .Absent values).length ≤ capacity.bytes)
    (roomNodes : (combinedFieldSuffix .Absent values).length + 1 < capacity.nodes) :
    SignatureValueWrites input component context capacity wire :=
  normalized_structured_field_value_writes input component context fields identifier key target
    readId readArgument selected read structured noKey noBinary _ model.normalized value wire
    (by simpa using registered) grammar serialized capacity roomBytes roomNodes

end HttpsigInterface
