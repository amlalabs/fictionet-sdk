module

public import JsonProtoSpec.IndexMembers

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A row's value opener and optional member name are backed by actual reads
from the parser input. Scalar spans stay exact after the structural updates. -/
structure OpeningOrigin (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (node : Node) : Prop where
  value : ∃ depth parsed, parse.value input node.span.start depth limits mode = ok (.Ok parsed) ∧
    parsed.kind = node.kind ∧
    (node.kind ≠ .Object → node.kind ≠ .Array → parsed.span.end = node.span.end)
  nameSpan : node.name.start = node.name.end ∨
    (node.name.end.val < node.span.start.val ∧ parse.string input node.name.start limits mode = ok (.Ok node.name.end))

def IndexOrigins {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) : Prop :=
  ∀ slot node, slot.val < index.len.val → readNode index slot = ok node → OpeningOrigin input limits mode node

theorem OpeningOrigin.transport {input : Slice U8} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {prior next : Node} (origin : OpeningOrigin input limits mode prior) (opening : SameOpening prior next)
    (sameName : next.name = prior.name) : OpeningOrigin input limits mode next := by
  constructor
  · obtain ⟨depth, parsed, read, kind, ending⟩ := origin.value
    refine ⟨depth, parsed, opening.start.symm ▸ read, kind.trans opening.kind.symm, ?_⟩
    intro notObject notArray
    have scalar := ending (opening.kind ▸ notObject) (opening.kind ▸ notArray)
    exact scalar.trans (opening.ending (opening.kind ▸ notObject) (opening.kind ▸ notArray)).symm
  · simpa only [sameName, opening.start] using origin.nameSpan

theorem IndexOrigins.after_frame {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {edited : Usize}
    (prior : IndexOrigins input index limits mode) (bounded : index.len.val ≤ capacity.val)
    (frame : MemberFrame index next edited)
    (fresh : ∀ slot node, index.len.val ≤ slot.val → slot.val < next.len.val →
      readNode next slot = ok node → OpeningOrigin input limits mode node) : IndexOrigins input next limits mode := by
  intro slot node occupied loaded
  by_cases older : slot.val < index.len.val
  · obtain ⟨before, found⟩ := node_room (index := index) (older.trans_le bounded)
    obtain ⟨changed, read, sameName, _, _, _, opening⟩ := frame.read slot before older found
    have same := ok_injective (loaded.symm.trans read)
    subst changed
    exact (prior slot before older found).transport opening sameName
  · exact fresh slot node (by omega) occupied loaded

private theorem read_value_origin {input : Slice U8} {start depth : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node : Node} (read : parse.value input start depth limits mode = ok (.Ok node)) :
    parse.value input node.span.start depth limits mode = ok (.Ok node) := by
  have same := congrArg (fun row : Node => row.span.start) (value_progress read).1
  change node.span.start = start at same
  rwa [same]

theorem OpeningOrigin.root {input : Slice U8} {start depth : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node : Node} (read : parse.value input start depth limits mode = ok (.Ok node)) :
    OpeningOrigin input limits mode node := by
  refine ⟨⟨depth, node, read_value_origin read, rfl, fun _ _ => rfl⟩, .inl ?_⟩
  rw [(value_progress read).1]
  simp [Node.EMPTY]

theorem OpeningOrigin.child {input : Slice U8} {start position depth : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {node parent : Node} {nameSpan : Span} {owner : Usize}
    (read : parse.value input start depth limits mode = ok (.Ok node))
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan))) :
    OpeningOrigin input limits mode {node with «name» := nameSpan, parent := owner} := by
  refine ⟨⟨depth, node, read_value_origin read, rfl, fun _ _ => rfl⟩, ?_⟩
  by_cases object : parent.kind = .Object
  · obtain ⟨starts, quoted, _, separated⟩ := child_prefix_read object prefixRead
    have valueStart := congrArg (fun row : Node => row.span.start) (value_progress read).1
    change node.span.start = start at valueStart
    exact .inr ⟨valueStart.symm ▸ separated, starts ▸ quoted⟩
  · have noName : nameSpan = parse.NO_NAME := by
      cases kind : parent.kind <;> try contradiction
      all_goals
        have same : position = start ∧ parse.NO_NAME = nameSpan := by
          simpa [parse.child_prefix, kind] using prefixRead
        exact same.2.symm
    exact .inl (by simp [noName, parse.NO_NAME])

theorem IndexOrigins.root_push {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {start slot : Usize} {root : Node} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (read : parse.value input start 0#usize limits mode = ok (.Ok root))
    (pushed : parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root = ok (.Ok slot, index)) :
    IndexOrigins input index limits mode := by
  obtain ⟨slotEq, length, _, found, _⟩ := push_reads pushed
  change index.len.val = 1 at length
  change slot = 0#usize at slotEq
  intro row node occupied loaded
  have atRoot : row = slot := by
    apply UScalar.eq_of_val_eq
    rw [slotEq]
    change row.val = 0
    omega
  subst row
  have same := ok_injective (found.symm.trans loaded)
  exact same ▸ OpeningOrigin.root read

end JsonProtoSpec.Runtime
