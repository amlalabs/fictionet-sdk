module

public import HttpsigProofs.Lemmas.FieldStructured
public import HttpsigProofs.Lemmas.SignatureRefinement
import all FictionetProtoHttpsig.Groups.signature_lookup_loop
import all FictionetProtoHttpsig.Groups.signature_span
import all FictionetProtoHttpsig.Groups.signature_value_write_field

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem lookup_dictionary_chain (input argument : Slice U8) (nodes : Slice sf.Node)
    (used first last : Usize) (floor : Nat) (slots indices : List Usize)
    (entries : StructuredFields.OrderedMap StructuredFields.Member)
    (walk : OrderedArenaChain (DictionaryValue input floor used nodes slots) used nodes first last indices entries)
    (key : StructuredFields.Key) (member : StructuredFields.Member)
    (argumentName : argument.val.map charOf = key)
    (found : StructuredFields.byKey entries key = some member) :
    ∃ index origin finish node,
      signature.lookup_loop input nodes argument first = .ok (.Ok index) ∧
      nodes.val[index.val]? = some node ∧ MemberNodeRepresents input finish nodes origin node member := by
  induction walk with
  | empty => simp [StructuredFields.byKey] at found
  | entry index node last indices entry entries live bound fresh read model rest ih =>
    obtain ⟨memberName, value⟩ := entry
    obtain ⟨valid, chars, origin, finish, _, _, _, represented⟩ := model
    obtain ⟨spelling, selected, exactSpan, _⟩ := returns
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        ⟨node.key.start, node.key.end⟩ input (by simpa using valid.1) (by simpa using valid.2))
    have emitsName : spelling.val.map charOf = memberName := by
      simpa [exactSpan, parameterKeyChars] using chars
    have readSpelling : signature.span input node.key = .ok spelling := by
      simpa [signature.span] using selected
    have readNode : Slice.index_usize nodes index = .ok node := by simp [Slice.index_usize, read]
    have sameName : spelling.val = argument.val ↔ memberName = key := by
      rw [← emitsName, ← argumentName]
      exact (List.map_inj_right (fun _ _ eq => byte_char_injective eq)).symm
    rw [StructuredFields.byKey] at found
    by_cases equal : memberName = key
    · rw [ite_eq_left equal] at found
      have picked : signature.equal spelling argument = .ok true := by
        simp [signature_equal_refines, sameName.mpr equal]
      have same : member = value := (Option.some.inj found).symm
      subst member
      refine ⟨index, origin, finish, node, ?_, read, represented⟩
      rw [signature.lookup_loop.eq_1]
      simp [live, readNode, readSpelling, picked]
    · rw [ite_eq_right equal] at found
      have different : spelling.val ≠ argument.val := fun h => equal (sameName.mp h)
      have skipped : signature.equal spelling argument = .ok false := by
        simp [signature_equal_refines, different]
      obtain ⟨index, origin, finish, node, lookup, stored, memberRep⟩ := ih found
      refine ⟨index, origin, finish, node, ?_, stored, memberRep⟩
      rw [signature.lookup_loop.eq_1]
      simp [live, readNode, readSpelling, skipped, lookup]

/-- The translated `key` lookup selects the RFC member, even when an earlier
    Dictionary slot was overwritten by a later occurrence of the same key. -/
theorem lookup_dictionary_member_refines (input argument : Slice U8) (nodes : Slice sf.Node)
    (used : Usize) (entries : StructuredFields.OrderedMap StructuredFields.Member)
    (model : DictionaryRepresents input used nodes 0#usize entries)
    (key : StructuredFields.Key) (member : StructuredFields.Member)
    (argumentName : argument.val.map charOf = key)
    (found : StructuredFields.byKey entries key = some member) :
    ∃ index origin finish node,
      signature.lookup input nodes argument = .ok (.Ok index) ∧
      nodes.val[index.val]? = some node ∧ MemberNodeRepresents input finish nodes origin node member := by
  obtain ⟨_, chain, root, slots, walk, _⟩ := model
  change nodes.val[0]? = _ at root
  obtain ⟨index, origin, finish, node, lookup, stored, represented⟩ :=
    lookup_dictionary_chain input argument nodes used chain.first chain.last ((0#usize).val + 1)
      slots slots entries walk key member argumentName found
  exact ⟨index, origin, finish, node, by simp [signature.lookup, Slice.index_usize, root, lookup],
    stored, represented⟩

/-- The `key` path emits the member's canonical value with parameters and
    omits the enclosing Dictionary key. -/
theorem write_normalized_dictionary_field_member_refines (identifier argument : Slice U8) (flags : U8)
    (fields : signature.Fields) (context : signature.Context) (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if flags &&& signature.TR = 0#u8 then fields.headers else fields.trailers) = .ok (.Ok selected))
    (structured : flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (keyActive : flags &&& signature.KEY ≠ 0#u8) (noBinary : flags &&& signature.BS = 0#u8)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier context.bytes selected.val values)
    (entries : StructuredFields.OrderedMap StructuredFields.Member)
    (key : StructuredFields.Key) (member : StructuredFields.Member) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some .Dictionary)
    (grammar : StructuredFields.parse .dictionary ((combinedNormalizedFieldSuffix .Absent values).map charOf) =
      some (.dictionary entries))
    (argumentName : argument.val.map charOf = key)
    (found : StructuredFields.byKey entries key = some member)
    (serialized : StructuredFields.serializeMember member = some (wire.map charOf))
    (scratch : signature.Scratch) (out : Slice U8)
    (roomBytes : (combinedNormalizedFieldSuffix .Absent values).length ≤ scratch.bytes.val.length)
    (roomNodes : (combinedNormalizedFieldSuffix .Absent values).length + 1 < scratch.nodes.val.length)
    (room : wire.length ≤ out.val.length) :
    ∃ written after encoded,
      signature.value.write_field identifier argument flags fields context scratch out =
        .ok (.Ok written, after, (fun s => s), encoded) ∧
      written.val = wire.length ∧ OutputAt out encoded 0 wire ∧
      after.bytes.val.length = scratch.bytes.val.length ∧ after.nodes.val.length = scratch.nodes.val.length := by
  obtain ⟨length, input, buffer, used, arena, nodes, combined, bytesSize, readInput, parsed, nodeSize,
    readNodes, represented⟩ :=
    read_normalized_combined_structured identifier context selected values model (.dictionary entries)
      registered grammar scratch roomBytes roomNodes
  obtain ⟨index, origin, finish, node, lookup, stored, memberRep⟩ :=
    lookup_dictionary_member_refines input argument nodes used entries represented key member argumentName found
  simp only [fieldKind] at combined parsed
  obtain ⟨written, encoded, write, count, layout⟩ :=
    signature_node_serializes_member input nodes finish index origin node member wire stored memberRep serialized out room
  have active : flags.val &&& signature.KEY.val ≠ 0 := by
    intro zero
    apply keyActive
    apply UScalar.eq_imp
    simpa using zero
  refine ⟨written, ⟨buffer, arena⟩, encoded, ?_, count, layout, bytesSize, nodeSize⟩
  unfold signature.value.write_field
  by_cases trailers : flags &&& signature.TR = 0#u8
  · rw [ite_eq_left trailers] at read
    simp [lift, trailers, read, try_ok, structured, noBinary, active, combined, parsed, readInput, readNodes,
      lookup, write]
  · rw [ite_eq_right trailers] at read
    simp [lift, trailers, read, try_ok, structured, noBinary, active, combined, parsed, readInput, readNodes,
      lookup, write]

/-- Resolve an RFC Dictionary member against the selected field block. -/
theorem normalized_dictionary_member_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier argument : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (structured : component.flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (keyActive : component.flags &&& signature.KEY ≠ 0#u8) (noBinary : component.flags &&& signature.BS = 0#u8)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier context.bytes selected.val values)
    (entries : StructuredFields.OrderedMap StructuredFields.Member)
    (key : StructuredFields.Key) (member : StructuredFields.Member) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some .Dictionary)
    (grammar : StructuredFields.parse .dictionary ((combinedNormalizedFieldSuffix .Absent values).map charOf) =
      some (.dictionary entries))
    (argumentName : argument.val.map charOf = key)
    (found : StructuredFields.byKey entries key = some member)
    (serialized : StructuredFields.serializeMember member = some (wire.map charOf))
    (capacity : SignatureScratchCapacity)
    (roomBytes : (combinedNormalizedFieldSuffix .Absent values).length ≤ capacity.bytes)
    (roomNodes : (combinedNormalizedFieldSuffix .Absent values).length + 1 < capacity.nodes) :
    SignatureValueWrites input component context capacity wire := by
  intro scratch out supplied room
  obtain ⟨written, after, encoded, finish, count, layout, bytesSize, nodeSize⟩ :=
    write_normalized_dictionary_field_member_refines identifier argument component.flags fields context selected read
      structured keyActive noBinary values model entries key member wire registered grammar argumentName found
      serialized scratch out (roomBytes.trans supplied.1) (Nat.lt_of_lt_of_le roomNodes supplied.2) room
  refine ⟨written, after, (fun s => s), encoded, ?_, count, layout, ?_⟩
  · rw [component_writes_from_fields input component context fields identifier argument
      target readId readArgument scratch out]
    exact finish
  · exact ⟨bytesSize ▸ supplied.1, nodeSize ▸ supplied.2⟩

theorem write_dictionary_field_member_refines (identifier argument : Slice U8) (flags : U8)
    (fields : signature.Fields) (context : signature.Context) (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if flags &&& signature.TR = 0#u8 then fields.headers else fields.trailers) = .ok (.Ok selected))
    (structured : flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (keyActive : flags &&& signature.KEY ≠ 0#u8) (noBinary : flags &&& signature.BS = 0#u8)
    (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Ascii identifier context.bytes selected.val values)
    (entries : StructuredFields.OrderedMap StructuredFields.Member)
    (key : StructuredFields.Key) (member : StructuredFields.Member) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some .Dictionary)
    (grammar : StructuredFields.parse .dictionary ((combinedFieldSuffix .Absent values).map charOf) =
      some (.dictionary entries))
    (argumentName : argument.val.map charOf = key)
    (found : StructuredFields.byKey entries key = some member)
    (serialized : StructuredFields.serializeMember member = some (wire.map charOf))
    (scratch : signature.Scratch) (out : Slice U8)
    (roomBytes : (combinedFieldSuffix .Absent values).length ≤ scratch.bytes.val.length)
    (roomNodes : (combinedFieldSuffix .Absent values).length + 1 < scratch.nodes.val.length)
    (room : wire.length ≤ out.val.length) :
    ∃ written after encoded,
      signature.value.write_field identifier argument flags fields context scratch out =
        .ok (.Ok written, after, (fun s => s), encoded) ∧
      written.val = wire.length ∧ OutputAt out encoded 0 wire ∧
      after.bytes.val.length = scratch.bytes.val.length ∧ after.nodes.val.length = scratch.nodes.val.length :=
  write_normalized_dictionary_field_member_refines identifier argument flags fields context selected read
    structured keyActive noBinary _ model.normalized entries key member wire
    (by simpa using registered) grammar argumentName found serialized scratch out roomBytes roomNodes room

theorem dictionary_member_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier argument : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (structured : component.flags &&& (signature.KEY ||| signature.SF) ≠ 0#u8)
    (keyActive : component.flags &&& signature.KEY ≠ 0#u8) (noBinary : component.flags &&& signature.BS = 0#u8)
    (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Ascii identifier context.bytes selected.val values)
    (entries : StructuredFields.OrderedMap StructuredFields.Member)
    (key : StructuredFields.Key) (member : StructuredFields.Member) (wire : List U8)
    (registered : values.head?.bind Prod.snd = some .Dictionary)
    (grammar : StructuredFields.parse .dictionary ((combinedFieldSuffix .Absent values).map charOf) =
      some (.dictionary entries))
    (argumentName : argument.val.map charOf = key)
    (found : StructuredFields.byKey entries key = some member)
    (serialized : StructuredFields.serializeMember member = some (wire.map charOf))
    (capacity : SignatureScratchCapacity)
    (roomBytes : (combinedFieldSuffix .Absent values).length ≤ capacity.bytes)
    (roomNodes : (combinedFieldSuffix .Absent values).length + 1 < capacity.nodes) :
    SignatureValueWrites input component context capacity wire :=
  normalized_dictionary_member_value_writes input component context fields identifier argument target
    readId readArgument selected read structured keyActive noBinary _ model.normalized entries key member wire
    (by simpa using registered) grammar argumentName found serialized capacity roomBytes roomNodes

end HttpsigInterface
