module

public import JoseSnapshotCodec

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_jose fictionet_proto_json

namespace JoseCodec

/-- Each constructor counts one entry into the translated snapshot loop.
The copy step reads a node, writes its slot and advances the cursor. -/
inductive SnapshotChecks {capacity : Usize} (doc : Document capacity) :
    Array Node capacity → Usize → indexed.IndexedObject capacity → Nat → Prop where
  | done {nodes position} (finished : doc.index.len ≤ position) :
      SnapshotChecks doc nodes position ⟨nodes, doc.index.len⟩ 1
  | copy {nodes position node updated next result checks}
      (more : position < doc.index.len)
      (read : Document.node doc position = ok (some node))
      (write : Array.update nodes position node = ok updated)
      (advance : position + 1#usize = ok next)
      (rest : SnapshotChecks doc updated next result checks) :
      SnapshotChecks doc nodes position result (checks + 1)

theorem SnapshotChecks.realizes {capacity : Usize} {doc : Document capacity}
    {nodes position result checks} (run : SnapshotChecks doc nodes position result checks) :
    indexed.snapshot_loop doc.input doc.index doc.limits doc.index.len nodes position =
      ok (.Ok result) := by
  induction run with
  | done finished => rw [indexed.snapshot_loop]; simp [not_lt_of_ge finished]
  | copy more read write advance _ ih =>
    rw [indexed.snapshot_loop]
    cases doc
    simp [more, indexed.take_node, read, write, advance, ih]

/-- Starting from any cursor, the translated loop copies every remaining
occupied slot and charges one final loop entry for termination. -/
theorem translated_snapshot_loop_checks {capacity : Usize} (doc : Document capacity)
    (fits : doc.index.len.val ≤ capacity.val) (nodes : Array Node capacity) (position : Usize) :
    ∃ result, SnapshotChecks doc nodes position result (doc.index.len.val - position.val + 1) := by
  by_cases more : position < doc.index.len
  · have occupied : position.val < doc.index.len.val := by scalar_tac
    have sourceSlot : position.val < doc.index.nodes.length := by
      simpa using (show position.val < capacity.val by omega)
    obtain ⟨node, load, _⟩ := ok_of_spec (Array.index_usize_spec doc.index.nodes position sourceSlot)
    have read : Document.node doc position = ok (some node) := by
      simp [Document.node, not_le_of_gt more, load]
    have destSlot : position.val < nodes.val.length := by
      simpa using (show position.val < capacity.val by omega)
    obtain ⟨updated, write, _⟩ := ok_of_spec (Array.update_spec nodes position node destSlot)
    obtain ⟨next, advance, step⟩ := ok_of_spec
      (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    change next.val = position.val + 1 at step
    obtain ⟨result, tail⟩ := translated_snapshot_loop_checks doc fits updated next
    refine ⟨result, ?_⟩
    have count : doc.index.len.val - next.val + 1 + 1 = doc.index.len.val - position.val + 1 := by omega
    rw [← count]
    exact .copy more read write advance tail
  · have finished : doc.index.len ≤ position := le_of_not_gt more
    have outside : doc.index.len.val ≤ position.val := by scalar_tac
    rw [Nat.sub_eq_zero_of_le outside, Nat.zero_add]
    exact ⟨_, .done finished⟩
termination_by doc.index.len.val - position.val

/-- A snapshot of a nonempty index charges one slot per array initialization
and exactly one loop check per occupied node, including the final check. -/
theorem translated_snapshot_work {capacity : Usize} (doc : Document capacity) (root : Node)
    (nonempty : 1 ≤ doc.index.len.val) (fits : doc.index.len.val ≤ capacity.val) :
    ∃ result,
      indexed.snapshot doc root = ok (.Ok result) ∧
      SnapshotChecks doc (Array.repeat capacity root) 1#usize result doc.index.len.val ∧
      (Array.repeat capacity root).val.length + doc.index.len.val ≤ 2 * capacity.val := by
  obtain ⟨result, run⟩ := translated_snapshot_loop_checks doc fits (Array.repeat capacity root) 1#usize
  have count : doc.index.len.val - (1#usize : Usize).val + 1 = doc.index.len.val := by
    change doc.index.len.val - 1 + 1 = doc.index.len.val
    omega
  rw [count] at run
  refine ⟨result, by simp [indexed.snapshot, Document.value_count, fits, run.realizes], run, ?_⟩
  simp only [Array.repeat_val, List.length_replicate]
  omega

/-- After the shared decoder returns an object, the JOSE adapter's own
index initialization and copy checks are bounded by twice its capacity. -/
theorem translated_object_work {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : Document capacity} {root : Node}
    (read : fictionet_proto_json.decode capacity source limits = ok (.Ok doc))
    (rootNode : Document.node doc 0#usize = ok (some root)) (rootKind : root.kind = .Object) :
    ∃ result,
      indexed.object capacity source limits = ok (.Ok result) ∧
      SnapshotChecks doc (Array.repeat capacity root) 1#usize result doc.index.len.val ∧
      capacity.val + doc.index.len.val ≤ 2 * capacity.val := by
  obtain ⟨nonempty, fits, _⟩ := translated_json_root read
  obtain ⟨result, snapshot, run, work⟩ := translated_snapshot_work doc root nonempty fits
  exact ⟨result, by simp [indexed.object, read, rootNode, Node.impl.kind, rootKind, snapshot], run,
    by simpa only [Array.repeat_val, List.length_replicate] using work⟩

end JoseCodec
