module

public import JsonProofs.Lemmas.ScannedNames
import all JsonProofs.Lemmas.Interface
public import JsonProofs.Lemmas.IndexLink

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem member_search_duplicate (candidate : List Char) (previous : Usize)
    (ordered : (members.map Prod.snd).Pairwise NameBefore)
    (duplicate : candidate ∈ members.map Prod.snd) :
    memberSearch candidate previous members = .Err .DuplicateName := by
  induction members generalizing previous with
  | nil => simp at duplicate
  | cons head tail ih =>
    obtain ⟨current, key⟩ := head
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at ordered duplicate
    by_cases equal : key = candidate
    · simp [memberSearch, (scalarNameOrder_equal _ _).mpr equal]
    · have later := duplicate.resolve_left (Ne.symm equal)
      have before := ordered.1 candidate later
      simp [memberSearch, (scalarNameOrder_before _ _).mpr before, ih current ordered.2 later]

/-- A candidate already present in an ordered object chain is refused by
the translated insertion search, including a duplicate before the last node. -/
theorem insert_before_rejects_duplicate {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    (nameStart bodyStart : Usize) (advance : nameStart + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key)
    (ordered : (members.map Prod.snd).Pairwise NameBefore)
    (duplicate : key ∈ members.map Prod.snd) :
    parse.insert_before input index first nameStart = ok (.Err .DuplicateName) := by
  rw [insert_before_refines chain nameStart bodyStart advance candidate,
    member_search_duplicate key NO_NODE ordered duplicate]

/-- Lookup witness for a member entry inside a finite `MemberChain`. -/
structure MemberLookup {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (slot : Usize) (key : List Char) where
  present : slot ≠ NO_NODE
  node : Node
  bodyStart : Usize
  read : Aeneas.Std.Array.index_usize index.nodes slot = ok node
  advance : node.name.start + 1#usize = ok bodyStart
  decoded : NameScalars input bodyStart key

/-- A child reachable by following sibling links has the stored name used
by the comparator, with an in-bounds index distinct from the sentinel. -/
theorem MemberChain.lookup {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    (member : (slot, key) ∈ members) :
    Nonempty (MemberLookup input index slot key) := by
  induction chain with
  | empty => simp at member
  | child present located advance decoded _ ih =>
    rcases List.mem_cons.mp member with equal | later
    · cases equal
      exact
        ⟨{ present := present
           node := _
           bodyStart := _
           read := located
           advance := advance
           decoded := decoded }⟩
    · exact ih later

/-- The data stored at an index fixes the whole finite chain and each name
along it. -/
theorem MemberChain.unique {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    (left : MemberChain input index first members)
    (right : MemberChain input index first others) : members = others := by
  induction left generalizing others with
  | empty =>
    cases right with
    | empty => rfl
    | child present _ _ _ _ => exact (present rfl).elim
  | child present located advance decoded _ ih =>
    cases right with
    | empty => exact (present rfl).elim
    | child _ otherLookup otherAdvance otherDecoded tail =>
      have sameNode := ok_injective (located.symm.trans otherLookup)
      subst_vars
      have sameStart := ok_injective (advance.symm.trans otherAdvance)
      subst_vars
      rw [decoded.unique otherDecoded, ih tail]

private theorem MemberChain.suffix {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {entry : Usize × List Char} (chain : MemberChain input index first members)
    (present : entry ∈ members) :
    ∃ preceding rest, members = preceding ++ entry :: rest ∧
      MemberChain input index entry.1 (entry :: rest) := by
  induction chain with
  | empty => simp at present
  | @child current _ _ key _ located found advance decoded tail ih =>
    rcases List.mem_cons.mp present with same | later
    · subst entry
      exact ⟨[], _, rfl, .child located found advance decoded tail⟩
    · obtain ⟨preceding, rest, suffix, fromEntry⟩ := ih later
      exact ⟨(current, key) :: preceding, rest, by simp [suffix], fromEntry⟩

/-- Finite member chains have no repeated index. A repeated index would
determine both the full current chain and one of its proper suffixes. -/
theorem MemberChain.distinct_slots {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    (chain : MemberChain input index first members) : (members.map Prod.fst).Nodup := by
  induction chain with
  | empty => simp
  | @child current node start key members located found advance decoded tail ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro repeated
    obtain ⟨⟨slot, key'⟩, inside, same⟩ := List.mem_map.mp repeated
    dsimp only at same
    subst slot
    obtain ⟨preceding, rest, split, suffix⟩ := tail.suffix inside
    have head := MemberChain.child located found advance decoded tail
    have sameChain := congrArg List.length (head.unique suffix)
    have smaller := congrArg List.length split
    simp only [List.length_append, List.length_cons] at sameChain smaller
    omega

/-- Every local member search examines a chain no longer than the index's
configured node capacity. -/
theorem MemberChain.capacity_bound {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members) :
    members.length ≤ capacity.val := by
  let slots := (members.map Prod.fst).map UScalar.val
  have distinct : slots.Nodup :=
    chain.distinct_slots.map (fun _ _ same => UScalar.eq_of_val_eq same)
  have taken : slots ⊆ List.range capacity.val := by
    intro slot member
    obtain ⟨word, childMember, equal⟩ := List.mem_map.mp member
    obtain ⟨⟨child, _⟩, contained, childEq⟩ := List.mem_map.mp childMember
    dsimp only at childEq
    subst word
    obtain ⟨found⟩ := chain.lookup contained
    have inside := (List.getElem?_eq_some_iff.mp (index_lookup_value found.read)).1
    simpa [← equal] using inside
  have bounded := distinct.length_le_of_subset taken
  simpa [slots] using bounded

/-- The translated fallback search follows the charged scalar comparisons.
The count is bounded by the node capacity times the candidate's scalar
length plus one round per node for its closing quote. -/
theorem insert_before_work_bound {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    (nameStart bodyStart : Usize) (advance : nameStart + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key) :
    parse.insert_before input index first nameStart = ok (memberSearch key NO_NODE members) ∧
      memberSearchRounds key members ≤ capacity.val * (key.length + 1) := by
  exact ⟨insert_before_refines chain nameStart bodyStart advance candidate,
    (memberSearchRounds_bound key members).trans (Nat.mul_le_mul_right _ chain.capacity_bound)⟩

/-- A candidate delivered by the bounded scanner makes the logical work
of the fallback search bounded by the node and decoded string capacities. -/
theorem insert_before_scan_work_bound {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    {nameStart ending limit : Usize} {spelling : Spelling}
    (scanned : lex.scan_string input nameStart limit = ok (.Ok (ending, spelling))) :
    ∃ candidate, parse.insert_before input index first nameStart =
      ok (memberSearch candidate NO_NODE members) ∧
      memberSearchRounds candidate members ≤ capacity.val * (limit.val + 1) := by
  obtain ⟨quoted⟩ := (scan_string_iff input nameStart ending limit spelling).mp scanned
  obtain ⟨nb⟩ := quoted.name_budget
  obtain ⟨result, rounds⟩ := insert_before_work_bound chain nameStart nb.first nb.advance nb.names
  exact ⟨nb.chars, result, rounds.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right nb.bounded 1))⟩

/-- The predecessor check refuses every duplicate in an already ordered
object. In general mode it identifies the duplicate even when insertion
falls back to a sibling search. In canonical mode an earlier duplicate
fails the ordering check before the search would be needed. -/
theorem child_predecessor_rejects_duplicate {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {parent : Node} {memberName : Span} {bodyStart : Usize}
    (object : parent.kind = .Object)
    (chain : MemberChain input index parent.first (earlier ++ [(parent.last, last)]))
    (ordered : ((earlier ++ [(parent.last, last)]).map Prod.snd).Pairwise NameBefore)
    (advance : memberName.start + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key)
    (duplicate : key ∈ (earlier ++ [(parent.last, last)]).map Prod.snd)
    (mode : Spelling) :
    parse.child_predecessor input index parent memberName mode =
      ok (.Err (if key = last then .DuplicateName else
        match mode with | .Canonical => .NonCanonical | .Alternate => .DuplicateName)) := by
  obtain ⟨prev⟩ := chain.lookup (slot := parent.last) (key := last) (by simp)
  have comparison := compare_strings_eq prev.node.name.start memberName.start prev.bodyStart bodyStart
    prev.advance advance prev.decoded candidate
  by_cases same : key = last
  · subst key
    have equal := (scalarNameOrder_equal last last).mpr rfl
    rw [equal] at comparison
    rw [child_predecessor_object_eq input index parent prev.node memberName mode object prev.present
      prev.read comparison]
    simp
  · have earlierMember : key ∈ earlier.map Prod.snd := by
      simpa [same] using duplicate
    have before : NameBefore key last := by
      rw [List.map_append] at ordered
      exact (List.pairwise_append.mp ordered).2.2 key earlierMember last (by simp)
    have after : scalarNameOrder last key = .After := by
      cases order : scalarNameOrder last key
      · exact ((List.lex_asymm (r := fun (a b : Char) => a.toNat < b.toNat)
          (fun h opposite => Nat.lt_asymm h opposite) before)
          ((scalarNameOrder_before last key).mp order)).elim
      · exact (same ((scalarNameOrder_equal last key).mp order).symm).elim
      · rfl
    rw [after] at comparison
    rw [child_predecessor_object_eq input index parent prev.node memberName mode object prev.present
      prev.read comparison]
    cases mode with
    | Canonical => simp [same]
    | Alternate =>
      have refused := insert_before_rejects_duplicate chain memberName.start bodyStart advance candidate
        ordered duplicate
      simp [same, refused]

/-- Reserving the next free slot preserves the previously occupied member
chain and all of its scalar-name witnesses. -/
theorem MemberChain.after_push {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {node : Node} {slot : Usize}
    (chain : MemberChain input index first members)
    (occupied : ∀ entry ∈ members, entry.1.val < index.len.val)
    (pushed : parse.Index.push index node = ok (.Ok slot, next)) :
    MemberChain input next first members := by
  have p := push_ok_of_eval pushed
  induction chain with
  | empty => exact .empty
  | @child current prior _ key members present located advance decoded tail ih =>
    have inUse := occupied (current, key) (by simp)
    have distinct : index.len ≠ current := by
      intro equal
      change current.val < index.len.val at inUse
      rw [equal] at inUse
      exact Nat.lt_irrefl _ inUse
    have stillLocated : Aeneas.Std.Array.index_usize next.nodes current = ok prior := by
      rw [p.nodes_eq]
      exact lookup_set_other located distinct node
    exact .child present stillLocated advance decoded
      (ih (fun entry member => occupied entry (List.mem_cons_of_mem _ member)))

/-- A child step cannot commit a duplicate name in an object whose current
member chain is sorted and occupied. The lookup proof survives the slot
reservation inside the child step. -/
theorem child_cannot_add_duplicate {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {parent : Node} {cursor : parse.Cursor}
    {position start bodyStart : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {memberName : Span}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (object : parent.kind = .Object)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, memberName)))
    (chain : MemberChain input index parent.first (earlier ++ [(parent.last, last)]))
    (ordered : ((earlier ++ [(parent.last, last)]).map Prod.snd).Pairwise NameBefore)
    (occupied : ∀ entry ∈ earlier ++ [(parent.last, last)], entry.1.val < index.len.val)
    (advance : memberName.start + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key)
    (duplicate : key ∈ (earlier ++ [(parent.last, last)]).map Prod.snd) :
    ¬ ∃ following next,
      parse.Index.child index input cursor position limits mode = ok (.Ok following, next) := by
  rintro ⟨following, next, added⟩
  obtain ⟨st⟩ := child_ok_of_eval added
  have sameParent : st.parent = parent := ok_injective (st.parent_read.symm.trans parentRead)
  have prefRead' : parse.child_prefix input parent position limits mode = ok (.Ok (st.start, st.nameSpan)) :=
    sameParent ▸ st.prefix_read
  have samePrefix : (st.start, st.nameSpan) = (start, memberName) :=
    core.result.Result.Ok.inj (ok_injective (prefRead'.symm.trans prefixRead))
  obtain ⟨_, hSpan⟩ := Prod.mk.inj samePrefix
  have present := chain.after_push occupied st.pushed
  have refused := child_predecessor_rejects_duplicate object present ordered advance candidate duplicate mode
  have chosen : parse.child_predecessor input st.staged parent memberName mode = ok (.Ok st.previous) := by
    rw [← sameParent, ← hSpan]
    exact st.predecessor
  rw [refused] at chosen
  cases ok_injective chosen

end JsonProtoSpec.Runtime
