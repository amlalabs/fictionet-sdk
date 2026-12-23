module

public import HttpsigProofs.Lemmas.ParameterWrite
public import HttpsigProofs.Lemmas.Item
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_member
import all FictionetProtoHttpsig.Groups.sf_serialize_write_node

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

/-- The body and Parameters of an Item serialize in RFC order, starting at
    any output cursor with enough room. -/
theorem emit_item_fields (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (node : sf.Node) (value : StructuredFields.Item) (wire : List Char)
    (represented : ItemNodeRepresents input used nodes index node value)
    (serialized : StructuredFields.serializeItem value = some wire) :
    ∃ bare, node.value = .Item bare ∧
      ∀ (writer : sf.payload.Writer) (out : Slice U8),
        writer.at.val + wire.length ≤ out.val.length →
        Emits writer out wire (emitThen (sf.serialize.emit_bare input writer out bare)
          (fun next after => sf.serialize.emit_params input nodes next after node.params)) := by
  obtain ⟨bare, params, matchesBare, kind, _, paramsHead, model⟩ := represented
  unfold StructuredFields.serializeItem at serialized
  obtain ⟨head, serialHead, rest⟩ := Option.bind_eq_some_iff.mp serialized
  obtain ⟨tail, serialTail, shape⟩ := Option.bind_eq_some_iff.mp rest
  have wireEq : head ++ tail = wire := Option.some.inj shape
  refine ⟨bare, kind, ?_⟩
  intro writer out room
  rw [← wireEq] at room ⊢
  apply emits_append writer out head tail _ _ room
  · apply emit_bare_refines input out writer bare value.bare head matchesBare serialHead
    simp only [List.length_append] at room
    omega
  · intro next after enough
    rw [paramsHead]
    exact emit_parameters_refines input next after used nodes _ _ params value.parameters tail model serialTail enough

theorem emit_item_refines (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (node : sf.Node) (value : StructuredFields.Item) (wire : List Char)
    (represented : ItemNodeRepresents input used nodes index node value)
    (serialized : StructuredFields.serializeItem value = some wire)
    (writer : sf.payload.Writer) (out : Slice U8)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_member input nodes writer out node) := by
  obtain ⟨bare, kind, writes⟩ := emit_item_fields input used nodes index node value wire represented serialized
  have run : sf.serialize.emit_member input nodes writer out node =
      emitThen (sf.serialize.emit_bare input writer out bare)
        (fun next after => sf.serialize.emit_params input nodes next after node.params) := by
    rw [sf.serialize.emit_member, kind]
    rfl
  rw [run]
  exact writes writer out room

/-- The public field writer emits the requested RFC value into the output
    prefix and preserves the remaining slots. -/
def FieldWritten (input : Slice U8) (nodes : Slice sf.Node) (index : Usize) (out : Slice U8)
    (wire : List Char) : Prop :=
  ∃ written encoded octets, sf.serialize.write_node input nodes index out = .ok (.Ok written, encoded) ∧
    written.val = wire.length ∧ octets.map charOf = wire ∧
    encoded.val = octets ++ out.val.drop octets.length

theorem write_field_prefix (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (out : Slice U8) (wire : List Char) (run : EmitResult)
    (reaches : ∀ stop encoded, run = .ok (.Ok (), stop, encoded) →
      sf.serialize.write_node input nodes index out = .ok (.Ok stop.at, encoded))
    (emits : Emits ⟨0#usize⟩ out wire run) :
    FieldWritten input nodes index out wire := by
  obtain ⟨stop, encoded, octets, run, cursor, chars, layout⟩ := emits
  have length := congrArg List.length chars
  simp only [List.length_map] at length
  exact ⟨stop.at, encoded, octets, reaches _ _ run, by simpa [length] using cursor, chars,
    outputAt_zero out encoded octets layout⟩

/-- The public translated writer serializes a complete represented Item,
    including its arbitrary Parameter map, to precisely the RFC octets. -/
theorem write_item_refines (input out : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (item : StructuredFields.Item) (wire : List Char)
    (represented : ItemRepresents input used nodes index item)
    (serialized : StructuredFields.serializeItem item = some wire)
    (room : wire.length ≤ out.val.length) :
    FieldWritten input nodes index out wire := by
  obtain ⟨node, root, _, _, model⟩ := represented
  have valueKind : ∃ bare, node.value = .Item bare := by
    obtain ⟨bare, _, _, kind, _, _, _⟩ := model
    exact ⟨bare, kind⟩
  obtain ⟨bare, kind⟩ := valueKind
  have read := serialize_node_at nodes index node root
  apply write_field_prefix input nodes index out wire (sf.serialize.emit_member input nodes ⟨0#usize⟩ out node)
  · intro stop encoded run
    simp [sf.serialize.write_node, read, branch_ok, kind, run]
  · exact emit_item_refines input used nodes index node item wire model serialized ⟨0#usize⟩ out (by simpa)

theorem emit_member_eq (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    sf.serialize.emit_member input nodes w o node =
      match node.value with
      | .Item bare => emitThen (sf.serialize.emit_bare input w o bare)
          (fun w o => sf.serialize.emit_params input nodes w o node.params)
      | .InnerList => emitThen (sf.serialize.emit_inner input nodes w o node.children)
          (fun w o => sf.serialize.emit_params input nodes w o node.params)
      | _ => .ok (.Err .Syntax, w, o) := by
  cases h : node.value <;> simp [sf.serialize.emit_member, h, emitThen] <;> rfl

theorem write_node_eq (input : Slice U8) (nodes : Slice sf.Node) (index : Usize) (out : Slice U8) :
    sf.serialize.write_node input nodes index out = (do
      let read ← sf.serialize.node_at nodes index
      let branch ← core.result.Result.Insts.CoreOpsTry.branch read
      match branch with
      | .Continue node =>
        let (status, writer, out) ←
          (match node.value with
          | .List => sf.serialize.emit_collection input nodes ⟨0#usize⟩ out node
          | .Dictionary => sf.serialize.emit_collection input nodes ⟨0#usize⟩ out node
          | .InnerList => sf.serialize.emit_member input nodes ⟨0#usize⟩ out node
          | .Item _ => sf.serialize.emit_member input nodes ⟨0#usize⟩ out node)
        let branch ← core.result.Result.Insts.CoreOpsTry.branch status
        match branch with
        | .Continue _ => .ok (.Ok writer.at, out)
        | .Break residual =>
          let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Usize (core.convert.FromSame sf.Error) residual
          .ok (error, out)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame sf.Error) residual
        .ok (error, out)) := by
  simp only [sf.serialize.write_node]
  congr 1; funext read; congr 1; funext branch
  cases branch with
  | Break => rfl
  | Continue node =>
    dsimp only
    rcases node with ⟨value, key, children, params, next⟩
    dsimp only
    cases value <;> rfl

theorem write_node_ok_collection (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (out encoded : Slice U8) (node : sf.Node) (stop : sf.payload.Writer)
    (read : sf.serialize.node_at nodes index = .ok (.Ok node))
    (hkind : node.value = .List ∨ node.value = .Dictionary)
    (run : sf.serialize.emit_collection input nodes ⟨0#usize⟩ out node = .ok (.Ok (), stop, encoded)) :
    sf.serialize.write_node input nodes index out = .ok (.Ok stop.at, encoded) := by
  rw [write_node_eq]
  rcases hkind with h | h <;> simp [read, branch_ok, h, run]

theorem write_node_ok_member (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (out encoded : Slice U8) (node : sf.Node) (stop : sf.payload.Writer)
    (read : sf.serialize.node_at nodes index = .ok (.Ok node))
    (hkind : (∃ bare, node.value = .Item bare) ∨ node.value = .InnerList)
    (run : sf.serialize.emit_member input nodes ⟨0#usize⟩ out node = .ok (.Ok (), stop, encoded)) :
    sf.serialize.write_node input nodes index out = .ok (.Ok stop.at, encoded) := by
  rw [write_node_eq]
  rcases hkind with ⟨bare, h⟩ | h <;> simp [read, branch_ok, h, run]

end HttpsigInterface
