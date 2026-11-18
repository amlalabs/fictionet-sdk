module

public import FictionetProtoJose.Groups.indexed_snapshot_loop
public import FictionetProtoJose.Groups.indexed_object
public import JoseIndexedAgreement
public import JoseBuffers
import JsonProtoSpec.ParserBounds

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_jose fictionet_proto_json

namespace JoseCodec

/-- The shared accessor selects the stored node at an occupied index. -/
private theorem document_node {capacity : Usize} (doc : Document capacity) (i : Usize)
    (fits : doc.index.len.val ≤ capacity.val) (occupied : i.val < doc.index.len.val) :
    ∃ node, Document.node doc i = ok (some node) ∧ doc.index.nodes.val[i.val]? = some node := by
  have slot : i.val < doc.index.nodes.length := by
    have : doc.index.nodes.length = capacity.val := by simp
    omega
  obtain ⟨node, reads, exactNode⟩ := ok_of_spec (Array.index_usize_spec doc.index.nodes i slot)
  have beforeEnd : ¬ i ≥ doc.index.len := by scalar_tac
  refine ⟨node, by simp [Document.node, beforeEnd, reads], ?_⟩
  rw [List.getElem?_eq_getElem slot, exactNode]

/-- The loop fills precisely the occupied slots from its starting cursor
and preserves every other slot. The remaining occupied count decreases
at each recursive call. -/
theorem translated_snapshot_loop {capacity : Usize} (doc : Document capacity)
    (fits : doc.index.len.val ≤ capacity.val) (nodes : Array Node capacity) (i : Usize) :
    ∃ result, indexed.snapshot_loop doc.input doc.index doc.limits doc.index.len nodes i =
        ok (.Ok result) ∧
      result.count = doc.index.len ∧ result.nodes.val.length = capacity.val ∧
      ∀ offset : Nat, result.nodes.val[offset]? =
        if i.val ≤ offset ∧ offset < doc.index.len.val
        then doc.index.nodes.val[offset]? else nodes.val[offset]? := by
  rw [indexed.snapshot_loop]
  split
  next more =>
    have occupied : i.val < doc.index.len.val := by scalar_tac
    obtain ⟨node, reads, sourceNode⟩ := document_node doc i fits occupied
    have slot : i.val < nodes.val.length := by simpa using (show i.val < capacity.val by omega)
    obtain ⟨updated, writes, newNodes⟩ := ok_of_spec (Array.update_spec nodes i node slot)
    obtain ⟨nextIndex, advance, nextVal⟩ := ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change nextIndex.val = i.val + 1 at nextVal
    obtain ⟨result, continues, count, length, after⟩ :=
      translated_snapshot_loop doc fits updated nextIndex
    refine ⟨result, ?_, count, length, ?_⟩
    · cases doc
      simp [indexed.take_node, reads, writes, advance, continues]
    · intro offset
      rw [after, newNodes, Array.set_val_eq]
      by_cases atCursor : offset = i.val
      · subst offset
        have beforeNext : ¬ (nextIndex.val ≤ i.val ∧ i.val < doc.index.len.val) := by omega
        rw [ite_eq_right beforeNext, ite_eq_left ⟨Nat.le_refl _, occupied⟩,
          List.getElem?_set_self slot, sourceNode]
      · have sameRange : (nextIndex.val ≤ offset ∧ offset < doc.index.len.val) ↔
            (i.val ≤ offset ∧ offset < doc.index.len.val) := by omega
        rw [List.getElem?_set_ne (Ne.symm atCursor)]
        simp [sameRange]
  next done =>
    refine ⟨⟨nodes, doc.index.len⟩, rfl, rfl, by simp, ?_⟩
    intro offset
    have exhausted : doc.index.len.val ≤ i.val := by scalar_tac
    have outside : ¬ (i.val ≤ offset ∧ offset < doc.index.len.val) := by omega
    simp [outside]
termination_by doc.index.len.val - i.val

/-- The translated snapshot retains the shared document's count and
copies all occupied nodes when its supplied root is the first node. -/
theorem translated_snapshot {capacity : Usize} (doc : Document capacity) (root : Node)
    (fits : doc.index.len.val ≤ capacity.val) (rootNode : Document.node doc 0#usize = ok (some root)) :
    ∃ result, indexed.snapshot doc root = ok (.Ok result) ∧
      result.count = doc.index.len ∧ result.nodes.val.length = capacity.val ∧
      ∀ offset : Nat, offset < doc.index.len.val →
        result.nodes.val[offset]? = doc.index.nodes.val[offset]? := by
  obtain ⟨result, runs, count, length, copied⟩ :=
    translated_snapshot_loop doc fits (Array.repeat capacity root) 1#usize
  refine ⟨result, by simp [indexed.snapshot, Document.value_count, fits, runs], count, length, ?_⟩
  intro offset occupied
  rw [copied]
  by_cases first : offset = 0
  · subst offset
    obtain ⟨node, reads, stored⟩ := document_node doc 0#usize fits occupied
    rw [rootNode] at reads
    have same : root = node := by simpa using reads
    have inBounds : 0 < capacity.val := by omega
    have notLater : ¬ ((1#usize : Usize).val ≤ 0 ∧ 0 < doc.index.len.val) := by
      intro h
      exact (by decide : ¬ (1#usize : Usize).val ≤ 0) h.1
    change doc.index.nodes.val[0]? = some node at stored
    rw [ite_eq_right notLater, Array.repeat_val, List.getElem?_replicate, ite_eq_left inBounds, stored, same]
  · have later : (1#usize : Usize).val ≤ offset := by
      change 1 ≤ offset
      omega
    rw [ite_eq_left ⟨later, occupied⟩]

/-- A successful shared JSON read of an object passes through the translated
JOSE parser, retaining the occupied nodes and their links and spans. -/
theorem translated_object_of_json {capacity : Usize} (source : Slice U8) (limits : Limits)
    (doc : Document capacity) (root : Node)
    (read : fictionet_proto_json.decode capacity source limits = ok (.Ok doc))
    (fits : doc.index.len.val ≤ capacity.val)
    (rootNode : Document.node doc 0#usize = ok (some root)) (rootKind : root.kind = .Object) :
    ∃ result, indexed.object capacity source limits = ok (.Ok result) ∧
      result.count = doc.index.len ∧ result.nodes.val.length = capacity.val ∧
      ∀ i : Usize, JoseIndexedAgreement.nodeAt result i =
        if i.val < doc.index.len.val then doc.index.nodes.val[i.val]? else none := by
  obtain ⟨result, snapshot, count, length, copied⟩ := translated_snapshot doc root fits rootNode
  refine ⟨result, ?_, count, length, ?_⟩
  · simp [indexed.object, read, rootNode, Node.impl.kind, rootKind, snapshot]
  · intro i
    by_cases occupied : i.val < doc.index.len.val
    · simp [JoseIndexedAgreement.nodeAt, count, occupied, copied i.val occupied]
    · simp [JoseIndexedAgreement.nodeAt, count, occupied]

/-- An actual successful JSON decode supplies the root observation and the
node bound required by the JOSE snapshot. -/
theorem translated_json_root {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : Document capacity}
    (read : fictionet_proto_json.decode capacity source limits = ok (.Ok doc)) :
    1 ≤ doc.index.len.val ∧ doc.index.len.val ≤ capacity.val ∧
      ∃ root, Document.node doc 0#usize = ok (some root) ∧
        doc.index.nodes.val[0]? = some root := by
  have ⟨occupied, fits⟩ := JsonProtoSpec.Runtime.document_node_bound
    (show decode_with capacity source limits .Alternate = ok (.Ok doc) from read)
  exact ⟨occupied, fits, document_node doc 0#usize fits (by change 0 < doc.index.len.val; omega)⟩

/-- The general JSON reader retains the caller's input slice and limits. -/
theorem translated_json_source {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : Document capacity}
    (read : fictionet_proto_json.decode capacity source limits = ok (.Ok doc)) :
    doc.input = source ∧ doc.limits = limits := by
  unfold fictionet_proto_json.decode decode_with at read
  cases parsed : parse.decode capacity source limits .Alternate with
  | ret result =>
    cases result <;> simp [parsed, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at read
    subst doc
    exact ⟨rfl, rfl⟩
  | vis => simp [parsed] at read
  | div => simp [parsed] at read

/-- The translated adapter succeeds exactly when the shared JSON decoder
returns an object at the root. Both describe the same input bytes. -/
theorem translated_object_acceptance (capacity : Usize) (source : Slice U8) (limits : Limits) :
    (∃ result, indexed.object capacity source limits = ok (.Ok result)) ↔
      ∃ doc : Document capacity, ∃ root : Node,
        fictionet_proto_json.decode capacity source limits = ok (.Ok doc) ∧
        Document.node doc 0#usize = ok (some root) ∧ root.kind = .Object := by
  constructor
  · rintro ⟨result, readObject⟩
    unfold indexed.object at readObject
    cases read : fictionet_proto_json.decode capacity source limits with
    | div => simp [read] at readObject
    | vis => simp [read] at readObject
    | ret parsed =>
      cases parsed with
      | Err error => cases error <;> simp [read] at readObject
      | Ok doc =>
        obtain ⟨_, _, root, rootNode, _⟩ := translated_json_root read
        have objectRoot : root.kind = .Object := by
          cases kind : root.kind <;> simp_all [Node.impl.kind]
        exact ⟨doc, root, rfl, rootNode, objectRoot⟩
  · rintro ⟨doc, root, read, rootNode, rootKind⟩
    obtain ⟨_, fits, _⟩ := translated_json_root read
    obtain ⟨result, runs, _⟩ := translated_object_of_json source limits doc root read fits rootNode rootKind
    exact ⟨result, runs⟩

/-- Every successfully parsed JSON object is copied with its exact node
count, fixed capacity, and original occupied nodes. -/
theorem translated_object_snapshot {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : Document capacity} {root : Node}
    (read : fictionet_proto_json.decode capacity source limits = ok (.Ok doc))
    (storedRoot : doc.index.nodes.val[0]? = some root) (rootKind : root.kind = .Object) :
    ∃ result, indexed.object capacity source limits = ok (.Ok result) ∧
      result.count = doc.index.len ∧ 1 ≤ result.count.val ∧ result.count.val ≤ capacity.val ∧
      result.nodes.val.length = capacity.val ∧
      ∀ i : Usize, JoseIndexedAgreement.nodeAt result i =
        if i.val < doc.index.len.val then doc.index.nodes.val[i.val]? else none := by
  obtain ⟨occupied, fits, decodedRoot, rootNode, stored⟩ := translated_json_root read
  have sameRoot : decodedRoot = root := Option.some.inj (stored.symm.trans storedRoot)
  subst decodedRoot
  obtain ⟨result, runs, count, length, copied⟩ :=
    translated_object_of_json source limits doc root read fits rootNode rootKind
  exact ⟨result, runs, count, count ▸ occupied, count ▸ fits, length, copied⟩

end JoseCodec
