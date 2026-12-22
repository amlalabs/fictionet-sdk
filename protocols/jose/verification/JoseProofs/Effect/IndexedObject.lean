module

public import FictionetProtoJose.Groups.indexed_IndexedParser_Insts_Fictionet_proto_joseJsonParseObjectIndexedObject_object
import all FictionetProtoJose.Groups.indexed_IndexedObject
import all FictionetProtoJose.Groups.indexed_object
import all FictionetProtoJose.Groups.indexed_snapshot_loop
import all FictionetProtoJose.Groups.indexed_take_node
import all FictionetProtoJson.Groups.Document_node
import all FictionetProtoJson.Groups.Document_value_count
import all FictionetProtoJson.Groups.Node_impl_kind

/-!
# The indexed parser keeps the JSON decoder's nodes

`IndexedParser::object` decodes its input with the JSON crate's `decode`,
refuses a root that is not an object, and copies the decoded nodes into an
`IndexedObject`.

* `object_spec`: when it returns an object, `decode` returned a document
  whose root is an object, and the object's `node` is the document's
  `node` at every index.
-/

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_jose

namespace JoseIndexedObject

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {v : β} (h : (m >>= f) = ok v) :
    ∃ a, m = ok a ∧ f a = ok v := by
  cases m <;> simp_all

private theorem read_index {VALUES : Usize} (index : fictionet_proto_json.parse.Index VALUES)
    (slot : Usize) (n : fictionet_proto_json.Node) (h : index.nodes.val[slot.val]? = some n) :
    Aeneas.Std.Array.index_usize index.nodes slot = ok n := by
  simp [Aeneas.Std.Array.index_usize, h]

/-- The copy loop: when it returns an object, the object's count is `count`
and its nodes agree with the document's below `count`. -/
theorem snapshot_loop_spec {VALUES : Usize} (s : Slice U8)
    (i : fictionet_proto_json.parse.Index VALUES) (l : fictionet_proto_json.Limits)
    (count : Usize) (counted : count = i.len) (fits : count.val ≤ VALUES.val)
    (nodes : Aeneas.Std.Array fictionet_proto_json.Node VALUES) (index : Usize)
    (agree : ∀ j, j < index.val → j < count.val → nodes.val[j]? = i.nodes.val[j]?)
    (obj : indexed.IndexedObject VALUES)
    (run : indexed.snapshot_loop s i l count nodes index = ok (.Ok obj)) :
    obj.count = count ∧ ∀ j, j < count.val → obj.nodes.val[j]? = i.nodes.val[j]? := by
  induction hd : count.val - index.val generalizing nodes index with
  | zero =>
    rw [indexed.snapshot_loop] at run
    have stop : ¬ index < count := by scalar_tac
    simp only [stop, ite_false, ok.injEq, core.result.Result.Ok.injEq] at run
    subst run
    exact ⟨rfl, fun j lt => agree j (by omega) lt⟩
  | succ n ih =>
    have go : index < count := by scalar_tac
    have inLen : index.val < i.len.val := by rw [← counted]; scalar_tac
    have inCap : index.val < VALUES.val := by omega
    obtain ⟨node, nodeAt⟩ : ∃ node, i.nodes.val[index.val]? = some node :=
      ⟨_, List.getElem?_eq_getElem (by have := i.nodes.property; omega)⟩
    have nodeRun : fictionet_proto_json.Document.node
        (fictionet_proto_json.Document.mk s i l) index = ok (some node) := by
      unfold fictionet_proto_json.Document.node
      have notOut : ¬ index ≥ i.len := by scalar_tac
      simp only [notOut, ite_false, read_index i index node nodeAt, bind_ok]
    have nodesLen := nodes.property
    obtain ⟨a, upd⟩ : ∃ a, Aeneas.Std.Array.update nodes index node = ok a := by
      simp [Aeneas.Std.Array.update, List.getElem?_eq_getElem (show index.val < nodes.val.length by omega)]
    have aVal : a.val = nodes.val.set index.val node := by
      simp [Aeneas.Std.Array.update, List.getElem?_eq_getElem (show index.val < nodes.val.length by omega)] at upd
      subst upd
      rw [Aeneas.Std.Array.from_val]
    obtain ⟨index1, index1Run, index1Val⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    rw [indexed.snapshot_loop] at run
    simp [go, indexed.take_node, nodeRun, index1Run, upd] at run
    refine ih a index1 ?_ run (by scalar_tac)
    intro j lt lc
    rw [aVal, List.getElem?_set]
    by_cases at' : index.val = j
    · subst at'
      rw [nodeAt]
      simp [nodesLen, inCap]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h at')]
      exact agree j (by scalar_tac) lc

/-- When `IndexedParser::object` returns an object, the JSON decoder returned
a document whose root is an object, and the object's nodes are the
document's: `node` agrees at every index. -/
theorem object_spec {VALUES : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (obj : indexed.IndexedObject VALUES)
    (run : indexed.object VALUES input limits = ok (.Ok obj)) :
    ∃ document, fictionet_proto_json.decode VALUES input limits = ok (.Ok document) ∧
      (∃ root, fictionet_proto_json.Document.node document 0#usize = ok (some root) ∧
        root.kind = .Object) ∧
      ∀ j, indexed.IndexedObject.node obj j = fictionet_proto_json.Document.node document j := by
  unfold indexed.object at run
  obtain ⟨r, decodeRun, run⟩ := bind_inv run
  cases r with
  | Err e => cases e <;> simp at run
  | Ok document =>
  refine ⟨document, decodeRun, ?_⟩
  obtain ⟨o, rootRun, run⟩ := bind_inv run
  cases o with
  | none => simp at run
  | some root =>
  have kindRun : fictionet_proto_json.Node.impl.kind root = ok root.kind := rfl
  simp only [kindRun, bind_ok] at run
  cases kindIs : root.kind <;> simp only [kindIs] at run <;> try simp at run
  refine ⟨⟨root, rootRun, kindIs⟩, ?_⟩
  unfold indexed.snapshot at run
  simp only [fictionet_proto_json.Document.value_count, bind_ok] at run
  by_cases over : document.index.len > VALUES
  · simp [over] at run
  · simp only [over, ite_false] at run
    have fits : document.index.len.val ≤ VALUES.val := by scalar_tac
    have rootRead : document.index.nodes.val[0]? = some root := by
      unfold fictionet_proto_json.Document.node at rootRun
      by_cases empty : (0#usize) ≥ document.index.len
      · simp [empty] at rootRun
      · simp only [empty, ite_false] at rootRun
        obtain ⟨n, nRun, same⟩ := bind_inv rootRun
        simp only [ok.injEq, Option.some.injEq] at same
        subst same
        simpa [Aeneas.Std.Array.index_usize] using
          (show _ from by
            unfold Aeneas.Std.Array.index_usize at nRun
            split at nRun <;> simp_all)
    obtain ⟨counted, agree⟩ := snapshot_loop_spec document.input document.index document.limits
      document.index.len rfl fits (Aeneas.Std.Array.repeat VALUES root) 1#usize
      (by
        intro j lt _
        have zero : j = 0 := by simp at lt; omega
        subst zero
        have : 0 < VALUES.val := by
          have := (List.getElem?_eq_some_iff.mp rootRead).1
          have := document.index.nodes.property
          omega
        rw [rootRead]
        simp [Aeneas.Std.Array.repeat, this])
      obj run
    intro j
    unfold indexed.IndexedObject.node fictionet_proto_json.Document.node
    rw [counted]
    by_cases out : j ≥ document.index.len
    · simp [out]
    · simp only [out, ite_false]
      have lt : j.val < document.index.len.val := by scalar_tac
      have same := agree j lt
      have objLen := obj.nodes.property
      have docLen := document.index.nodes.property
      simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq, same]

/-- The copy loop always returns an object when the document's count fits. -/
theorem snapshot_loop_total {VALUES : Usize} (s : Slice U8)
    (i : fictionet_proto_json.parse.Index VALUES) (l : fictionet_proto_json.Limits)
    (count : Usize) (counted : count = i.len) (fits : count.val ≤ VALUES.val)
    (nodes : Aeneas.Std.Array fictionet_proto_json.Node VALUES) (index : Usize) :
    ∃ obj, indexed.snapshot_loop s i l count nodes index = ok (.Ok obj) := by
  induction hd : count.val - index.val generalizing nodes index with
  | zero =>
    rw [indexed.snapshot_loop]
    have stop : ¬ index < count := by scalar_tac
    simp [stop]
  | succ n ih =>
    have go : index < count := by scalar_tac
    have inLen : index.val < i.len.val := by rw [← counted]; scalar_tac
    obtain ⟨node, nodeAt⟩ : ∃ node, i.nodes.val[index.val]? = some node :=
      ⟨_, List.getElem?_eq_getElem (by have := i.nodes.property; omega)⟩
    have nodeRun : fictionet_proto_json.Document.node
        (fictionet_proto_json.Document.mk s i l) index = ok (some node) := by
      unfold fictionet_proto_json.Document.node
      have notOut : ¬ index ≥ i.len := by scalar_tac
      simp only [notOut, ite_false, read_index i index node nodeAt, bind_ok]
    have nodesLen := nodes.property
    obtain ⟨a, upd⟩ : ∃ a, Aeneas.Std.Array.update nodes index node = ok a := by
      simp [Aeneas.Std.Array.update, List.getElem?_eq_getElem (show index.val < nodes.val.length by omega)]
    obtain ⟨index1, index1Run, index1Val⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    obtain ⟨obj, run⟩ := ih a index1 (by scalar_tac)
    refine ⟨obj, ?_⟩
    rw [indexed.snapshot_loop]
    simp [go, indexed.take_node, nodeRun, index1Run, upd, run]

/-- When the JSON decoder returns a document whose root is an object and
whose count fits, `IndexedParser::object` returns an object. -/
theorem object_complete {VALUES : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document VALUES)
    (decoded : fictionet_proto_json.decode VALUES input limits = ok (.Ok document))
    (fits : document.index.len.val ≤ VALUES.val) (root : fictionet_proto_json.Node)
    (rootRun : fictionet_proto_json.Document.node document 0#usize = ok (some root))
    (rootKind : root.kind = .Object) :
    ∃ obj, indexed.object VALUES input limits = ok (.Ok obj) := by
  obtain ⟨obj, run⟩ := snapshot_loop_total document.input document.index document.limits
    document.index.len rfl fits (Aeneas.Std.Array.repeat VALUES root) 1#usize
  refine ⟨obj, ?_⟩
  unfold indexed.object indexed.snapshot
  simp [decoded, rootRun, fictionet_proto_json.Node.impl.kind, rootKind,
    fictionet_proto_json.Document.value_count, fits, run]

theorem node_impl_kind_eq (n : fictionet_proto_json.Node) :
    fictionet_proto_json.Node.impl.kind n = ok n.kind := by rfl

theorem document_node_eq_some_iff {VALUES : Usize} (doc : fictionet_proto_json.Document VALUES)
    (slot : Usize) (n : fictionet_proto_json.Node) :
    fictionet_proto_json.Document.node doc slot = ok (some n) ↔
      slot.val < doc.index.len.val ∧ doc.index.nodes.val[slot.val]? = some n := by
  unfold fictionet_proto_json.Document.node
  by_cases out : slot ≥ doc.index.len
  · have hge : doc.index.len.val ≤ slot.val := by scalar_tac
    simp [out]
    omega
  · have hlt : slot.val < doc.index.len.val := by scalar_tac
    simp only [out, ite_false, hlt, true_and, Aeneas.Std.Array.index_usize,
      Aeneas.Std.Array.getElem?_Usize_eq]
    cases h : doc.index.nodes.val[slot.val]? <;> simp

theorem document_node_eq_none_iff {VALUES : Usize} (doc : fictionet_proto_json.Document VALUES)
    (slot : Usize) :
    fictionet_proto_json.Document.node doc slot = ok none ↔ doc.index.len.val ≤ slot.val := by
  unfold fictionet_proto_json.Document.node
  by_cases out : slot ≥ doc.index.len
  · have hge : doc.index.len.val ≤ slot.val := by scalar_tac
    simp [out, hge]
  · have hlt : slot.val < doc.index.len.val := by scalar_tac
    simp only [out, ite_false, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq]
    cases h : doc.index.nodes.val[slot.val]? <;> simp <;> omega
