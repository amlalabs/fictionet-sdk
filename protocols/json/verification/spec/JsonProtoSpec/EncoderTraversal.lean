module

public import FictionetProtoJson.Groups.Document
public import JsonProtoSpec.EncoderWriter

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- One finite traversal from an indexed node and visit phase to the root's
sentinel. Opening emits the node's prefix before descending into its first
child. Closing ascends to the parent or emits a comma and visits a sibling. -/
inductive EncoderWalk {capacity : Usize} (index : parse.Index capacity)
    (opening : Node → List U8) : Usize → encode.Visit → List U8 → Prop
  | done (visit) : EncoderWalk index opening NO_NODE visit []
  | enter {slot node tail} (occupied : slot ≠ NO_NODE)
      (lookup : Std.Array.index_usize index.nodes slot = ok node)
      (rest : EncoderWalk index opening (if node.first = NO_NODE then slot else node.first)
        (if node.first = NO_NODE then .Close else .Open) tail) :
      EncoderWalk index opening slot .Open (opening node ++ tail)
  | leave {slot node tail} (occupied : slot ≠ NO_NODE)
      (lookup : Std.Array.index_usize index.nodes slot = ok node)
      (rest : EncoderWalk index opening (if node.next = NO_NODE then node.parent else node.next)
        (if node.next = NO_NODE then .Close else .Open) tail) :
      EncoderWalk index opening slot .Close
        (closeBytes node.kind ++ (if node.next = NO_NODE then [] else [44#u8]) ++ tail)

/-- The local opening operation writes a node's complete prefix within the
remaining capacity. -/
abbrev OpensWith (input : Slice U8) (node : Node) : List U8 → Prop :=
  Emits (encode.open input node)

/-- The translated loop emits exactly the bytes of a finite indexed walk.
The opening contract is local to the node's name and value and uses the
remaining writer capacity. -/
theorem encode_loop_emission {capacity : Usize} (index : parse.Index capacity)
    (input : Slice U8) (opening : Node → List U8)
    (openNode : ∀ slot node, Std.Array.index_usize index.nodes slot = ok node →
      OpensWith input node (opening node))
    {slot visit payload} (walk : EncoderWalk index opening slot visit payload)
    (writer : encode.Writer) (back : encode.Writer → Slice U8)
    (limit : writer.position.val + payload.length ≤ writer.bytes_max.val)
    (room : writer.position.val + payload.length ≤ writer.output.length) :
    ∃ next, encode.document_loop back input index writer slot visit =
      ok (.Ok next.position, back (writerRestore writer next)) ∧
      WriterEmission writer next payload := by
  induction walk generalizing writer back with
  | done visit =>
    refine ⟨writer, ?_, WriterEmission.empty writer⟩
    rw [encode.document_loop]
    cases writer
    simp [writerRestore]
  | @enter slot node tail occupied lookup rest ih =>
    simp only [List.length_append] at limit room
    obtain ⟨opened, performed, emission⟩ :=
      openNode slot node lookup writer (by omega) (by omega)
    have ⟨position, length, maximum, _⟩ := emission
    obtain ⟨next, finished, emitted⟩ := ih opened (fun w => back (writerRestore writer w))
      (by rw [maximum]; omega) (by omega)
    refine ⟨next, ?_, emission.append emitted⟩
    rw [encode.document_loop]
    by_cases leaf : node.first = NO_NODE <;>
      simpa [occupied, lookup, performed, core.result.Result.Insts.CoreOpsTry.branch,
        leaf, writerRestore] using finished
  | @leave slot node tail occupied lookup rest ih =>
    simp only [List.length_append] at limit room
    obtain ⟨closed, performed, emission⟩ := close_emission writer node.kind (by omega) (by omega)
    have ⟨position, length, maximum, _⟩ := emission
    by_cases last : node.next = NO_NODE
    · simp only [last, ite_true, List.length_nil, Nat.add_zero] at limit room
      simp only [last, ite_true] at ih ⊢
      obtain ⟨next, finished, emitted⟩ := ih closed (fun w => back (writerRestore writer w))
        (by rw [maximum]; omega) (by omega)
      refine ⟨next, ?_, by simpa using emission.append emitted⟩
      rw [encode.document_loop]
      simpa [occupied, lookup, performed, core.result.Result.Insts.CoreOpsTry.branch,
        last, writerRestore] using finished
    · simp only [last, ite_false, List.length_cons, List.length_nil] at limit room
      simp only [last, ite_false] at ih ⊢
      obtain ⟨comma, written, separator⟩ :=
        put_emission closed 44#u8 (by rw [maximum]; omega) (by omega)
      have ⟨commaPosition, commaLength, commaMaximum, _⟩ := separator
      simp only [List.length_cons, List.length_nil] at commaPosition
      obtain ⟨next, finished, emitted⟩ := ih comma (fun w => back (writerRestore writer w))
        (by rw [commaMaximum, maximum]; omega) (by omega)
      refine ⟨next, ?_, (emission.append separator).append emitted⟩
      rw [encode.document_loop]
      simpa [occupied, lookup, performed, written, core.result.Result.Insts.CoreOpsTry.branch,
        last, writerRestore] using finished

/-- A finite root walk within both limits is written by the translated
public encoder, with its exact length and the caller's suffix preserved. -/
theorem document_encode_emission {capacity : Usize} (document : fictionet_proto_json.Document capacity)
    (output : Slice U8) (opening : Node → List U8) (payload : List U8)
    (openNode : ∀ slot node, Std.Array.index_usize document.index.nodes slot = ok node →
      OpensWith document.input node (opening node))
    (walk : EncoderWalk document.index opening 0#usize .Open payload)
    (limit : payload.length ≤ document.limits.input_bytes_max.val)
    (room : payload.length ≤ output.length) :
    ∃ size result, document.encode output = ok (.Ok size, result) ∧
      size.val = payload.length ∧ result.length = output.length ∧
      ∀ offset, result.val[offset]? =
        if offset < payload.length then payload[offset]? else output.val[offset]? := by
  let writer : encode.Writer := ⟨output, 0#usize, document.limits.input_bytes_max⟩
  obtain ⟨next, finished, emission⟩ := encode_loop_emission document.index document.input
    opening openNode walk writer encode.Writer.output (by simpa [writer] using limit)
    (by simpa [writer] using room)
  obtain ⟨position, length, _, bytes⟩ := emission
  refine ⟨next.position, next.output, ?_, ?_, length, ?_⟩
  · exact finished
  · simpa [writer] using position
  · intro offset
    simpa [writer] using bytes offset

end JsonProtoSpec.Runtime
