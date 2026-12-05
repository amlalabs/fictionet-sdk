module

public import JsonProofs.Lemmas.EncoderTraversal
public import JsonProofs.Lemmas.ParserMembers

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- Each occupied node has finite sibling-linked children, and each child
points back to an occupied parent allocated before it. -/
def EncoderChildren {capacity : Usize} (index : parse.Index capacity) : Prop :=
  ∀ owner node, owner.val < index.len.val → readNode index owner = ok node →
    ∃ slots, SiblingChain index node.first slots ∧
      ∀ slot ∈ slots, OwnedChild index owner slot

/-- Index allocation order bounds descent into children, while each sibling
chain bounds horizontal traversal. Together they supply a finite encoder
forest whose opening slots are all occupied. -/
theorem encoder_forest_of_siblings {capacity : Usize} {index : parse.Index capacity}
    (childrenOf : EncoderChildren index) (opening : Node → List U8)
    (owner first : Usize) (slots : List Usize) (chain : SiblingChain index first slots)
    (owned : ∀ slot ∈ slots, OwnedChild index owner slot) :
    ∃ payload openings, EncoderForest index opening first owner payload openings ∧
      ∀ slot ∈ openings, slot.val < index.len.val := by
  induction rank : index.len.val - owner.val using Nat.strong_induction_on generalizing owner first slots with
  | h remaining ih =>
    subst remaining
    induction chain with
    | empty => exact ⟨[], [], .empty _, by simp⟩
    | @child slot node slots present lookup tail nextInChain =>
      obtain ⟨oi⟩ := (owned slot (by simp)).info
      have sameNode := Result.ok_injective (oi.read.symm.trans lookup)
      have parentEq : node.parent = owner := (congrArg Node.parent sameNode.symm).trans oi.parent
      obtain ⟨children, chain, assigned⟩ := childrenOf slot node oi.occupied lookup
      have decreases : index.len.val - slot.val < index.len.val - owner.val := by
        have := oi.after_owner; have := oi.occupied; omega
      obtain ⟨inner, openedInner, subtrees, innerOccupied⟩ :=
        ih _ decreases slot node.first children chain assigned rfl
      obtain ⟨outer, openedOuter, siblings, outerOccupied⟩ := nextInChain
        (fun other inside => owned other (List.mem_cons_of_mem _ inside))
      refine ⟨_, _, .cons present lookup parentEq subtrees siblings, ?_⟩
      intro opened inside
      rcases List.mem_cons.mp inside with rfl | elsewhere
      · exact oi.occupied
      · rcases List.mem_append.mp elsewhere with descendant | sibling
        · exact innerOccupied opened descendant
        · exact outerOccupied opened sibling

/-- A root with sentinel parent and next links has a complete finite
encoding walk when the occupied index describes finite owned children. -/
theorem encoder_walk_of_index {capacity : Usize} {index : parse.Index capacity}
    (childrenOf : EncoderChildren index) (opening : Node → List U8) (root : Node)
    (occupied : 0 < index.len.val) (read : readNode index 0#usize = ok root)
    (parentless : root.parent = NO_NODE) (siblingless : root.next = NO_NODE) :
    ∃ payload openings, EncoderWalk index opening 0#usize .Open payload openings ∧
      ∀ slot ∈ openings, slot.val < index.len.val := by
  obtain ⟨slots, siblings, owned⟩ := childrenOf 0#usize root occupied read
  obtain ⟨payload, openings, descendants, opened⟩ :=
    encoder_forest_of_siblings childrenOf opening 0#usize root.first slots siblings owned
  have terminal : EncoderForest index opening root.next NO_NODE [] [] := by
    rw [siblingless]
    exact .empty _
  have rootPresent : 0#usize ≠ NO_NODE := slot_not_sentinel_of_lt occupied
  have complete := EncoderForest.cons rootPresent read parentless descendants terminal
  refine ⟨_, _, complete.root_walk, ?_⟩
  intro slot found
  have membership : slot ∈ 0#usize :: openings := by simpa using found
  rcases List.mem_cons.mp membership with rfl | inner
  · exact occupied
  · exact opened _ inner

/-- Every returned document supplies the root and finite linked child lists
needed by the encoder, in either decoding mode. -/
theorem encoder_walk_of_document {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (opening : Node → List U8) :
    ∃ payload openings, EncoderWalk document.index opening 0#usize .Open payload openings ∧
      ∀ slot ∈ openings, slot.val < document.index.len.val := by
  have known := document_members decoded
  have ⟨nonempty, bound⟩ := document_node_bound decoded
  have present : 0 < document.index.len.val := by omega
  obtain ⟨root, read⟩ := node_room (index := document.index) (slot := 0#usize) (present.trans_le bound)
  have ⟨parentless, siblingless⟩ := known.root_links present read
  exact encoder_walk_of_index (fun _ _ occupied found => known.children occupied found)
    opening root present read parentless siblingless

/-- Local node-opening contracts suffice to emit the exact payload of a
decoded document's finite index traversal. -/
theorem encode_decoded_document {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (opening : Node → List U8)
    (openNode : ∀ slot node, slot.val < document.index.len.val →
      readNode document.index slot = ok node → OpensWith input node (opening node)) :
    ∃ payload openings, EncoderWalk document.index opening 0#usize .Open payload openings ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length → DocumentEmits document output payload := by
  obtain ⟨payload, openings, walk, occupied⟩ := encoder_walk_of_document decoded opening
  obtain ⟨retained, sameLimits, _⟩ := document_parse_result decoded
  refine ⟨payload, openings, walk, ?_⟩
  intro output limit room
  apply document_encode_emission document output opening payload _ walk
    (by simpa [sameLimits] using limit) room
  intro slot visited node found
  rw [retained]
  exact openNode slot node (occupied slot visited) found

end JsonProtoSpec.Runtime
