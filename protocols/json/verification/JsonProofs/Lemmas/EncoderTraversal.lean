module

public import FictionetProtoJson.Groups.Document
public import JsonProofs.Lemmas.EncoderWriter

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- One finite traversal from an indexed node and visit phase to the root's
sentinel. Opening emits the node's prefix before descending into its first
child. Closing ascends to the parent or emits a comma and visits a sibling. -/
inductive EncoderWalk {capacity : Usize} (index : parse.Index capacity)
    (opening : Node → List U8) : Usize → encode.Visit → List U8 → List Usize → Prop
  | done (visit) : EncoderWalk index opening NO_NODE visit [] []
  | enter {slot node tail opened} (occupied : slot ≠ NO_NODE)
      (lookup : Std.Array.index_usize index.nodes slot = ok node)
      (rest : EncoderWalk index opening (if node.first = NO_NODE then slot else node.first)
        (if node.first = NO_NODE then .Close else .Open) tail opened) :
      EncoderWalk index opening slot .Open (opening node ++ tail) (slot :: opened)
  | leave {slot node tail opened} (occupied : slot ≠ NO_NODE)
      (lookup : Std.Array.index_usize index.nodes slot = ok node)
      (rest : EncoderWalk index opening (if node.next = NO_NODE then node.parent else node.next)
        (if node.next = NO_NODE then .Close else .Open) tail opened) :
      EncoderWalk index opening slot .Close
        (closeBytes node.kind ++ (if node.next = NO_NODE then [] else [44#u8]) ++ tail) opened

/-- The local opening operation writes a node's complete prefix within the
remaining capacity. -/
abbrev OpensWith (input : Slice U8) (node : Node) : List U8 → Prop :=
  Emits (encode.open input node)

/-- The translated loop emits exactly the bytes of a finite indexed walk.
The opening contract is local to the node's name and value and uses the
remaining writer capacity. -/
theorem encode_loop_emission {capacity : Usize} (index : parse.Index capacity)
    (input : Slice U8) (opening : Node → List U8)
    {slot visit payload opened} (walk : EncoderWalk index opening slot visit payload opened)
    (openNode : ∀ slot ∈ opened, ∀ node, Std.Array.index_usize index.nodes slot = ok node →
      OpensWith input node (opening node))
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
  | @enter slot node tail slots occupied lookup rest ih =>
    simp only [List.length_append] at limit room
    obtain ⟨opened, performed, emission⟩ :=
      openNode slot (by simp) node lookup writer (by omega) (by omega)
    have ⟨position, length, maximum, _⟩ := emission
    obtain ⟨next, finished, emitted⟩ := ih
      (fun slot visited => openNode slot (List.mem_cons_of_mem _ visited))
      opened (fun w => back (writerRestore writer w))
      (by rw [maximum]; omega) (by omega)
    refine ⟨next, ?_, emission.append emitted⟩
    rw [encode.document_loop]
    by_cases leaf : node.first = NO_NODE <;>
      simpa [occupied, lookup, performed, core.result.Result.Insts.CoreOpsTry.branch,
        leaf, writerRestore] using finished
  | @leave slot node tail slots occupied lookup rest ih =>
    simp only [List.length_append] at limit room
    obtain ⟨closed, performed, emission⟩ := close_emission writer node.kind (by omega) (by omega)
    have ⟨position, length, maximum, _⟩ := emission
    by_cases last : node.next = NO_NODE
    · simp only [last, ite_true, List.length_nil, Nat.add_zero] at limit room
      simp only [last, ite_true] at ih ⊢
      obtain ⟨next, finished, emitted⟩ := ih openNode closed (fun w => back (writerRestore writer w))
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
      obtain ⟨next, finished, emitted⟩ := ih openNode comma (fun w => back (writerRestore writer w))
        (by rw [commaMaximum, maximum]; omega) (by omega)
      refine ⟨next, ?_, (emission.append separator).append emitted⟩
      rw [encode.document_loop]
      simpa [occupied, lookup, performed, written, core.result.Result.Insts.CoreOpsTry.branch,
        last, writerRestore] using finished

/-- The encoder returns the payload length and changes exactly the returned
prefix of the caller's output slice. -/
def DocumentEmits {capacity : Usize} (document : fictionet_proto_json.Document capacity)
    (output : Slice U8) (payload : List U8) : Prop :=
  ∃ size result, document.encode output = ok (.Ok size, result) ∧
    size.val = payload.length ∧ result.length = output.length ∧
    ∀ offset, result.val[offset]? =
      if offset < payload.length then payload[offset]? else output.val[offset]?

/-- A finite root walk within both limits is written by the translated
public encoder, with its exact length and the caller's suffix preserved. -/
theorem document_encode_emission {capacity : Usize} (document : fictionet_proto_json.Document capacity)
    (output : Slice U8) (opening : Node → List U8) (payload : List U8) {opened : List Usize}
    (openNode : ∀ slot ∈ opened, ∀ node, Std.Array.index_usize document.index.nodes slot = ok node →
      OpensWith document.input node (opening node))
    (walk : EncoderWalk document.index opening 0#usize .Open payload opened)
    (limit : payload.length ≤ document.limits.input_bytes_max.val)
    (room : payload.length ≤ output.length) : DocumentEmits document output payload := by
  let writer : encode.Writer := ⟨output, 0#usize, document.limits.input_bytes_max⟩
  obtain ⟨next, finished, emission⟩ := encode_loop_emission document.index document.input
    opening walk openNode writer encode.Writer.output (by simpa [writer] using limit)
    (by simpa [writer] using room)
  obtain ⟨position, length, _, bytes⟩ := emission
  refine ⟨next.position, next.output, ?_, ?_, length, ?_⟩
  · exact finished
  · simpa [writer] using position
  · intro offset
    simpa [writer] using bytes offset

/-- The indexed children of a parent form a finite sibling list. Each entry
includes its own finite children and the agreed parent link. The accumulated
payload has the recursive JSON order including separators between siblings. -/
inductive EncoderForest {capacity : Usize} (index : parse.Index capacity)
    (opening : Node → List U8) : Usize → Usize → List U8 → List Usize → Prop
  | empty (parent) : EncoderForest index opening NO_NODE parent [] []
  | cons {slot parent node childrenBytes siblingBytes childrenSlots siblingSlots}
      (occupied : slot ≠ NO_NODE)
      (lookup : Std.Array.index_usize index.nodes slot = ok node)
      (parentLink : node.parent = parent)
      (children : EncoderForest index opening node.first slot childrenBytes childrenSlots)
      (siblings : EncoderForest index opening node.next parent siblingBytes siblingSlots) :
      EncoderForest index opening slot parent
        (opening node ++ childrenBytes ++ closeBytes node.kind ++
          (if node.next = NO_NODE then [] else [44#u8]) ++ siblingBytes)
        (slot :: (childrenSlots ++ siblingSlots))

/-- Structural child and sibling evidence supplies a finite translated walk.
After the last sibling closes the traversal continues at the parent. -/
theorem EncoderForest.walk {capacity : Usize} {index : parse.Index capacity}
    {opening : Node → List U8} {first parent : Usize} {bytes : List U8} {slots : List Usize}
    (forest : EncoderForest index opening first parent bytes slots) {tail : List U8} {later : List Usize}
    (after : EncoderWalk index opening parent .Close tail later) :
    EncoderWalk index opening (if first = NO_NODE then parent else first)
      (if first = NO_NODE then .Close else .Open) (bytes ++ tail) (slots ++ later) := by
  induction forest generalizing tail later with
  | empty parent => simpa using after
  | @cons slot parent node childrenBytes siblingBytes childrenSlots siblingSlots occupied lookup parentLink
      children siblings walkChildren walkSiblings =>
    have siblingsThen := walkSiblings after
    rw [← parentLink] at siblingsThen
    have closed := EncoderWalk.leave occupied lookup siblingsThen
    have childrenThen := walkChildren closed
    have entered := EncoderWalk.enter occupied lookup childrenThen
    simpa [occupied, List.append_assoc] using entered

private theorem root_occupied : 0#usize ≠ NO_NODE := by
  intro same
  have values := congrArg UScalar.val same
  rw [NO_NODE, core.num.Usize.MAX, UScalar.ofNatCore_val_eq] at values
  scalar_tac

/-- The root is entered at slot zero and finishes at the sentinel once its
finite descendants have been closed. -/
theorem EncoderForest.root_walk {capacity : Usize} {index : parse.Index capacity}
    {opening : Node → List U8} {bytes : List U8} {slots : List Usize}
    (forest : EncoderForest index opening 0#usize NO_NODE bytes slots) :
    EncoderWalk index opening 0#usize .Open bytes slots := by
  simpa [root_occupied] using forest.walk (EncoderWalk.done .Close)

/-- A root without a child or sibling is encoded by its local opening and
closing contracts. This covers scalar roots and empty containers. -/
theorem document_encode_leaf {capacity : Usize} (document : fictionet_proto_json.Document capacity)
    (output : Slice U8) (node : Node) (opening : List U8)
    (lookup : Std.Array.index_usize document.index.nodes 0#usize = ok node)
    (childless : node.first = NO_NODE) (independent : node.next = NO_NODE)
    (root : node.parent = NO_NODE) (opens : OpensWith document.input node opening)
    (limit : (opening ++ closeBytes node.kind).length ≤ document.limits.input_bytes_max.val)
    (room : (opening ++ closeBytes node.kind).length ≤ output.length) :
    DocumentEmits document output (opening ++ closeBytes node.kind) := by
  let prefixBytes := fun (_ : Node) => opening
  have children : EncoderForest document.index prefixBytes node.first 0#usize [] [] := by
    rw [childless]
    exact .empty _
  have siblings : EncoderForest document.index prefixBytes node.next NO_NODE [] [] := by
    rw [independent]
    exact .empty _
  have forest : EncoderForest document.index prefixBytes 0#usize NO_NODE
      (opening ++ closeBytes node.kind) [0#usize] := by
    simpa [prefixBytes, independent] using
      (EncoderForest.cons root_occupied lookup root children siblings)
  apply document_encode_emission document output prefixBytes _ _ forest.root_walk limit room
  intro slot visited found loaded
  have atRoot : slot = 0#usize := List.mem_singleton.mp visited
  subst slot
  have same := Result.ok_injective (loaded.symm.trans lookup)
  subst found
  exact opens

end JsonProtoSpec.Runtime
