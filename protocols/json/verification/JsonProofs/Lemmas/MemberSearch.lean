module

public import JsonProofs.Lemmas.ScannedNames
import all JsonProofs.Lemmas.Interface
public import JsonProofs.Lemmas.IndexLink
public import FictionetProtoJson.Groups.parse_insert_before_loop

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A finite chain of indexed children, pairing each node index with its
decoded member name. The chain follows the translated `next` indices. -/
inductive MemberChain {capacity : Usize} (input : Slice U8) (index : parse.Index capacity) :
    Usize → List (Usize × List Char) → Prop where
  | empty : MemberChain input index NO_NODE []
  | child (present : current ≠ NO_NODE)
      (lookup : Aeneas.Std.Array.index_usize index.nodes current = ok node)
      (advance : node.name.start + 1#usize = ok start)
      (decoded : NameScalars input start key)
      (tail : MemberChain input index node.next members) :
      MemberChain input index current ((current, key) :: members)

/-- The predecessor is the last node whose name sorts before the candidate.
An equal name encountered during the search is a duplicate error. -/
def memberSearch (candidate : List Char) (previous : Usize) :
    List (Usize × List Char) → core.result.Result Usize fictionet_proto_json.Error
  | [] => .Ok previous
  | (current, key) :: tail =>
    match scalarNameOrder key candidate with
    | .Before => memberSearch candidate current tail
    | .Equal => .Err .DuplicateName
    | .After => .Ok previous

/-- Scalar comparison rounds charged along the same branches as the
fallback member search, including its stopping comparison. -/
def memberSearchRounds (candidate : List Char) : List (Usize × List Char) → Nat
  | [] => 0
  | (_, key) :: tail =>
    nameComparisonRounds key candidate +
      match scalarNameOrder key candidate with
      | .Before => memberSearchRounds candidate tail
      | .Equal | .After => 0

theorem memberSearchRounds_bound (candidate : List Char) (members : List (Usize × List Char)) :
    memberSearchRounds candidate members ≤ members.length * (candidate.length + 1) := by
  induction members with
  | nil => simp [memberSearchRounds]
  | cons head tail ih =>
    obtain ⟨_, key⟩ := head
    have comparison := nameComparisonRounds_bound key candidate
    simp only [memberSearchRounds, List.length_cons, Nat.succ_mul]
    split <;> omega

/-- The translated fallback search terminates on a finite member chain and
uses the decoded scalar order at each comparison. -/
theorem insert_before_loop_refines {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    (previous nameStart bodyStart : Usize) (advance : nameStart + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key) :
    parse.insert_before_loop input index nameStart previous first = ok (memberSearch key previous members) := by
  induction chain generalizing previous with
  | empty => rw [parse.insert_before_loop]; simp [memberSearch]
  | child present lookup nextName decoded tail ih =>
    have comparison := compareNames decoded candidate
    rw [parse.insert_before_loop]
    simp only [present, ↓reduceIte, lookup, bind_ok, lex.compare_strings, nextName, advance,
      comparison, core.result.Result.Insts.CoreOpsTry.branch, memberSearch]
    split <;> simp_all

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
  change parse.insert_before_loop input index nameStart NO_NODE first = _
  rw [insert_before_loop_refines chain NO_NODE nameStart bodyStart advance candidate,
    member_search_duplicate key NO_NODE ordered duplicate]

/-- A child reachable by following sibling links has the stored name used
by the comparator, with an in-bounds index distinct from the sentinel. -/
theorem MemberChain.lookup {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    (member : (slot, key) ∈ members) :
    slot ≠ NO_NODE ∧ ∃ node start,
      Aeneas.Std.Array.index_usize index.nodes slot = ok node ∧
      node.name.start + 1#usize = ok start ∧ NameScalars input start key := by
  induction chain with
  | empty => simp at member
  | child present located advance decoded _ ih =>
    rcases List.mem_cons.mp member with equal | later
    · cases equal
      exact ⟨present, _, _, located, advance, decoded⟩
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
    have ⟨_, _, _, read, _, _⟩ := chain.lookup contained
    have inside := (List.getElem?_eq_some_iff.mp (index_lookup_value read)).1
    simpa [← equal] using inside
  have bounded := distinct.length_le_of_subset taken
  simpa [slots] using bounded

/-- The translated fallback search follows the charged scalar comparisons.
The count is bounded by the node capacity times the candidate's scalar
length plus one round per node for its closing quote. -/
theorem insert_before_loop_work_bound {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    (previous nameStart bodyStart : Usize) (advance : nameStart + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key) :
    parse.insert_before_loop input index nameStart previous first = ok (memberSearch key previous members) ∧
      memberSearchRounds key members ≤ capacity.val * (key.length + 1) := by
  exact ⟨insert_before_loop_refines chain previous nameStart bodyStart advance candidate,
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
  have quoted := (scan_string_iff input nameStart ending limit spelling).mp scanned
  obtain ⟨bodyStart, key, advance, names, bounded⟩ := quoted.name_budget
  obtain ⟨result, rounds⟩ := insert_before_loop_work_bound chain NO_NODE nameStart bodyStart advance names
  exact ⟨key, result, rounds.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bounded 1))⟩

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
  obtain ⟨present, previous, previousBody, found, previousAdvance, previousName⟩ :=
    chain.lookup (slot := parent.last) (key := last) (by simp)
  have comparison : lex.compare_strings input previous.name.start memberName.start =
      ok (.Ok (scalarNameOrder last key)) := by
    simp [lex.compare_strings, previousAdvance, advance, compareNames previousName candidate]
  by_cases same : key = last
  · subst key
    have equal := (scalarNameOrder_equal last last).mpr rfl
    simp [parse.child_predecessor, present, object, found, comparison, equal,
      core.result.Result.Insts.CoreOpsTry.branch]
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
    cases mode with
    | Canonical =>
      simp [parse.child_predecessor, present, object, found, comparison, after, same,
        core.result.Result.Insts.CoreOpsTry.branch]
    | Alternate =>
      have refused := insert_before_rejects_duplicate chain memberName.start bodyStart advance candidate
        ordered duplicate
      simp [parse.child_predecessor, present, object, found, comparison, after, refused, same,
        core.result.Result.Insts.CoreOpsTry.branch]

/-- Reserving the next free slot preserves the previously occupied member
chain and all of its scalar-name witnesses. -/
theorem MemberChain.after_push {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {node : Node} {slot : Usize}
    (chain : MemberChain input index first members)
    (occupied : ∀ entry ∈ members, entry.1.val < index.len.val)
    (pushed : parse.Index.push index node = ok (.Ok slot, next)) :
    MemberChain input next first members := by
  have room : index.len.val < capacity.val := by
    by_contra! full
    rw [push_full index node full] at pushed
    have impossible : (core.result.Result.Err fictionet_proto_json.Error.ValueLimit :
        core.result.Result Usize fictionet_proto_json.Error) = .Ok slot :=
      congrArg Prod.fst (ok_injective pushed)
    cases impossible
  obtain ⟨expected, result, nodes, _, _⟩ := push_room index node room
  have same : expected = next := congrArg Prod.snd (ok_injective (result.symm.trans pushed))
  subst expected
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
      rw [nodes]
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
  obtain ⟨loadedParent, loadedStart, loadedName, _, _, _, _,
    loaded, loadedPrefix, _, pushed, chosen, _, _⟩ := child_stages added
  have sameParent : loadedParent = parent := ok_injective (loaded.symm.trans parentRead)
  subst loadedParent
  have samePrefix : (loadedStart, loadedName) = (start, memberName) :=
    core.result.Result.Ok.inj (ok_injective (loadedPrefix.symm.trans prefixRead))
  cases samePrefix
  have present := chain.after_push occupied pushed
  have refused := child_predecessor_rejects_duplicate object present ordered advance candidate duplicate mode
  rw [refused] at chosen
  have impossible := ok_injective chosen
  cases impossible

end JsonProtoSpec.Runtime
