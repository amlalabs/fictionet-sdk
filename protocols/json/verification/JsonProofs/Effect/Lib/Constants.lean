module

public import FictionetProtoJson.Groups.Node_EMPTY
public import FictionetProtoJson.Groups.Node_first_child
public import FictionetProtoJson.Groups.Node_next_sibling
public import FictionetProtoJson.Groups.parse_NO_NAME
public import FictionetProtoJson.Groups.Document
public import FictionetProtoJson.Groups.Node_impl_kind
public import FictionetProtoJson.Groups.string_scalar
public import FictionetProtoJson.Groups.Document_node
public import FictionetProtoJson.Groups.Document_value_count
import all FictionetProtoJson.Groups.Document_node
import all FictionetProtoJson.Groups.Document_value_count
import all FictionetProtoJson.Groups.NO_NODE
import all FictionetProtoJson.Groups.Node_EMPTY
import all FictionetProtoJson.Groups.Node_first_child
import all FictionetProtoJson.Groups.Node_impl_kind
import all FictionetProtoJson.Groups.Node_next_sibling
import all FictionetProtoJson.Groups.parse_NO_NAME
import all FictionetProtoJson.Groups.string_scalar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

theorem NO_NODE_eq : NO_NODE = core.num.Usize.MAX := by
  rw [NO_NODE]

theorem NO_NODE_val : NO_NODE.val = Usize.max := by
  rw [NO_NODE, core.num.Usize.MAX]
  simp [UScalar.ofNatCore_val_eq]

theorem root_occupied : 0#usize ≠ NO_NODE := by
  intro same
  have values := congrArg UScalar.val same
  rw [NO_NODE_val] at values
  scalar_tac

theorem Node_EMPTY_kind : Node.EMPTY.kind = .Null := by
  rw [Node.EMPTY]

theorem Node_EMPTY_span_start : Node.EMPTY.span.start = 0#usize := by
  rw [Node.EMPTY]

theorem Node_EMPTY_span_end : Node.EMPTY.span.end = 0#usize := by
  rw [Node.EMPTY]

theorem Node_EMPTY_name_start : Node.EMPTY.name.start = 0#usize := by
  rw [Node.EMPTY]

theorem Node_EMPTY_name_end : Node.EMPTY.name.end = 0#usize := by
  rw [Node.EMPTY]

theorem Node_EMPTY_parent : Node.EMPTY.parent = NO_NODE := by
  rw [Node.EMPTY]

theorem Node_EMPTY_first : Node.EMPTY.first = NO_NODE := by
  rw [Node.EMPTY]

theorem Node_EMPTY_last : Node.EMPTY.last = NO_NODE := by
  rw [Node.EMPTY]

theorem Node_EMPTY_next : Node.EMPTY.next = NO_NODE := by
  rw [Node.EMPTY]

theorem Node_EMPTY_members : Node.EMPTY.members = 0#usize := by
  rw [Node.EMPTY]

theorem parse_NO_NAME_start : parse.NO_NAME.start = 0#usize := by
  rw [parse.NO_NAME]

theorem parse_NO_NAME_end : parse.NO_NAME.end = 0#usize := by
  rw [parse.NO_NAME]

theorem Node_first_child_eq (node : Node) :
    Node.first_child node = ok (if node.first = NO_NODE then none else some node.first) := by
  unfold Node.first_child
  split <;> rfl

theorem Node_next_sibling_eq (node : Node) :
    Node.next_sibling node = ok (if node.next = NO_NODE then none else some node.next) := by
  unfold Node.next_sibling
  split <;> rfl

theorem Document_node_some {capacity : Usize} (doc : Document capacity) (slot : Usize) (node : Node)
    (below : slot.val < doc.index.len.val)
    (read : Aeneas.Std.Array.index_usize doc.index.nodes slot = ok node) :
    Document.node doc slot = ok (some node) := by
  have notOver : ¬ slot ≥ doc.index.len := by
    intro over
    have := (UScalar.le_equiv _ _).mp over
    omega
  simp [Document.node, notOver, read]

theorem Document_node_none {capacity : Usize} (doc : Document capacity) (slot : Usize)
    (over : doc.index.len.val ≤ slot.val) :
    Document.node doc slot = ok none := by
  have hge : slot ≥ doc.index.len := (UScalar.le_equiv _ _).mpr over
  simp [Document.node, hge]

theorem Document_node_eq_some_iff {capacity : Usize} (doc : Document capacity) (slot : Usize)
    (node : Node) :
    Document.node doc slot = ok (some node) ↔
      slot.val < doc.index.len.val ∧ doc.index.nodes.val[slot.val]? = some node := by
  unfold Document.node
  by_cases out : slot ≥ doc.index.len
  · have hge : doc.index.len.val ≤ slot.val := (UScalar.le_equiv _ _).mp out
    simp [out]
    omega
  · have hlt : slot.val < doc.index.len.val := by
      have := mt (UScalar.le_equiv doc.index.len slot).mpr out
      omega
    simp only [out, ite_false, hlt, true_and, Aeneas.Std.Array.index_usize,
      Aeneas.Std.Array.getElem?_Usize_eq]
    cases h : doc.index.nodes.val[slot.val]? <;> simp

theorem Document_node_eq_none_iff {capacity : Usize} (doc : Document capacity) (slot : Usize) :
    Document.node doc slot = ok none ↔ doc.index.len.val ≤ slot.val := by
  unfold Document.node
  by_cases out : slot ≥ doc.index.len
  · have hge : doc.index.len.val ≤ slot.val := (UScalar.le_equiv _ _).mp out
    simp [out, hge]
  · have hlt : slot.val < doc.index.len.val := by
      have := mt (UScalar.le_equiv doc.index.len slot).mpr out
      omega
    simp only [out, ite_false, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq]
    cases h : doc.index.nodes.val[slot.val]? <;> simp <;> omega

theorem Node_impl_kind_eq (node : Node) :
    Node.impl.kind node = ok node.kind := by
  unfold Node.impl.kind
  rfl

theorem Document_value_count_eq {capacity : Usize} (doc : Document capacity) :
    Document.value_count doc = ok doc.index.len := by
  unfold Document.value_count
  rfl

theorem string_scalar_eq (source : Slice U8) (pos : Usize) :
    string_scalar source pos = lex.decode_scalar source pos := by rfl

end JsonProtoSpec.Runtime
