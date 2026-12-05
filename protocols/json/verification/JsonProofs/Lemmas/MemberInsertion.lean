module

public import JsonProofs.Lemmas.MemberSearch
public import JsonProofs.Lemmas.ParserProgress
import all JsonProofs.Lemmas.Interface

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

def lastMemberSlot (otherwise : Usize) (members : List (Usize × List Char)) : Usize :=
  (members.getLast?.map Prod.fst).getD otherwise

theorem lastMemberSlot_cons (otherwise : Usize) (head : Usize × List Char)
    (tail : List (Usize × List Char)) :
    lastMemberSlot otherwise (head :: tail) = lastMemberSlot head.1 tail := by
  cases tail with
  | nil => simp [lastMemberSlot]
  | cons first rest =>
    have someLast := List.getLast?_eq_some_getLast (List.cons_ne_nil first rest)
    simp [lastMemberSlot, someLast]

private theorem scalarNameOrder_after (left right : List Char) :
    scalarNameOrder left right = .After ↔ NameBefore right left := by
  induction left generalizing right with
  | nil => cases right <;> simp [scalarNameOrder, NameBefore]
  | cons a left ih =>
    cases right with
    | nil => simp [scalarNameOrder, NameBefore]
    | cons b right =>
      rw [NameBefore, List.cons_lex_cons_iff]
      by_cases same : a = b
      · subst b
        simpa [scalarNameOrder, NameBefore] using ih right
      · have different : a.toNat ≠ b.toNat := fun eq => same (Char.toNat_inj.mp eq)
        rcases Nat.lt_or_gt_of_ne different with low | high
        · simp [scalarNameOrder, low, Nat.not_lt_of_ge (Nat.le_of_lt low), Ne.symm same]
        · simp [scalarNameOrder, high, Nat.not_lt_of_ge (Nat.le_of_lt high)]

private theorem nameBefore_trans {a b c : List Char} (ab : NameBefore a b) (bc : NameBefore b c) :
    NameBefore a c := List.lex_trans Nat.lt_trans ab bc

/-- Partition of a sorted member chain at the chosen predecessor slot. -/
structure MemberSplit (key : List Char) (previous selected : Usize)
    (members : List (Usize × List Char)) where
  front : List (Usize × List Char)
  back : List (Usize × List Char)
  split : members = front ++ back
  chosen : selected = lastMemberSlot previous front
  low : ∀ entry ∈ front, NameBefore entry.2 key
  high : ∀ entry ∈ back, NameBefore key entry.2

/-- Partition returned by `parse.child_predecessor`, together with canonical
append-only placement. -/
structure PredecessorSplit (key : List Char) (previous : Usize) (mode : Spelling)
    (members : List (Usize × List Char)) where
  front : List (Usize × List Char)
  back : List (Usize × List Char)
  split : members = front ++ back
  chosen : previous = lastMemberSlot NO_NODE front
  low : ∀ entry ∈ front, NameBefore entry.2 key
  high : ∀ entry ∈ back, NameBefore key entry.2
  canonical_append : mode = .Canonical → back = []

/-- In a successful search, the chosen predecessor is the end of a prefix
whose keys precede the candidate. The candidate precedes the entire suffix. -/
theorem memberSearch_split (ordered : (members.map Prod.snd).Pairwise NameBefore)
    (found : memberSearch key previous members = .Ok selected) :
    Nonempty (MemberSplit key previous selected members) := by
  induction members generalizing previous with
  | nil =>
    simp only [memberSearch, core.result.Result.Ok.injEq] at found
    exact ⟨{
      front := []
      back := []
      split := rfl
      chosen := found.symm
      low := by simp
      high := by simp
    }⟩
  | cons head tail ih =>
    obtain ⟨slot, memberKey⟩ := head
    rw [memberSearch] at found
    simp only [List.map_cons, List.pairwise_cons] at ordered
    cases order : scalarNameOrder memberKey key <;> rw [order] at found
    · obtain ⟨rest⟩ := ih ordered.2 found
      refine ⟨{
        front := (slot, memberKey) :: rest.front
        back := rest.back
        split := by simp [rest.split]
        chosen := by rw [lastMemberSlot_cons]; exact rest.chosen
        low := ?_
        high := rest.high
      }⟩
      intro entry inside
      rcases List.mem_cons.mp inside with rfl | inFront
      · exact (scalarNameOrder_before memberKey key).mp order
      · exact rest.low entry inFront
    · cases found
    · have precedes := (scalarNameOrder_after memberKey key).mp order
      simp only [core.result.Result.Ok.injEq] at found
      refine ⟨{
        front := []
        back := (slot, memberKey) :: tail
        split := rfl
        chosen := found.symm
        low := by simp
        high := ?_
      }⟩
      intro entry inside
      rcases List.mem_cons.mp inside with rfl | inTail
      · exact precedes
      · exact nameBefore_trans precedes (ordered.1 _ (List.mem_map_of_mem inTail))

/-- The split established by the predecessor search preserves the strict
member order with the new key at the split point. -/
theorem ordered_member_insertion
    {front back : List (Usize × List Char)}
    (ordered : ((front ++ back).map Prod.snd).Pairwise NameBefore)
    (low : ∀ entry ∈ front, NameBefore entry.2 key)
    (high : ∀ entry ∈ back, NameBefore key entry.2) :
    ((front ++ (slot, key) :: back).map Prod.snd).Pairwise NameBefore := by
  rw [List.map_append, List.pairwise_append] at ordered
  rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons]
  refine ⟨ordered.1, ⟨?_, ordered.2.1⟩, ?_⟩
  · intro memberKey inside
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    exact high entry member
  · intro memberKey inside later inTail
    rcases List.mem_cons.mp inTail with rfl | inBack
    · obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
      exact low entry member
    · exact ordered.2.2 memberKey inside later inBack

/-- Both parser modes choose a predecessor consistent with the scalar order.
In canonical mode a successful insertion always appends. -/
theorem child_predecessor_split {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {parent : Node} {memberName : Span}
    {bodyStart previous : Usize} {mode : Spelling}
    (object : parent.kind = .Object)
    (chain : MemberChain input index parent.first members)
    (lastSlot : parent.last = lastMemberSlot NO_NODE members)
    (ordered : (members.map Prod.snd).Pairwise NameBefore)
    (advance : memberName.start + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key)
    (found : parse.child_predecessor input index parent memberName mode = ok (.Ok previous)) :
    Nonempty (PredecessorSplit key previous mode members) := by
  cases lastEntry : members.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp lastEntry
    have absent : parent.last = NO_NODE := by simpa [lastMemberSlot, lastEntry] using lastSlot
    rw [child_predecessor_empty input index parent memberName mode absent] at found
    have same := core.result.Result.Ok.inj (ok_injective found)
    exact ⟨{
      front := []
      back := []
      split := empty
      chosen := same.symm
      low := by simp
      high := by simp
      canonical_append := fun _ => rfl
    }⟩
  | some entry =>
    obtain ⟨last, lastKey⟩ := entry
    obtain ⟨prior, lastSplit⟩ := List.getLast?_eq_some_iff.mp lastEntry
    have lastMember : (last, lastKey) ∈ members := by simp [lastSplit]
    have parentLast : parent.last = last := by simpa [lastMemberSlot, lastEntry] using lastSlot
    obtain ⟨lk⟩ := chain.lookup lastMember
    have compared := compare_strings_eq lk.node.name.start memberName.start
      lk.bodyStart bodyStart lk.advance advance lk.decoded candidate
    cases order : scalarNameOrder lastKey key with
    | Before =>
      rw [order] at compared
      rw [child_predecessor_object_eq input index parent lk.node memberName mode object
        (parentLast ▸ lk.present) (parentLast ▸ lk.read) compared] at found
      have same : parent.last = previous := core.result.Result.Ok.inj (ok_injective found)
      refine ⟨{
        front := members
        back := []
        split := by simp
        chosen := same.symm.trans lastSlot
        low := ?_
        high := by simp
        canonical_append := fun _ => rfl
      }⟩
      intro earlier inside
      have low := (scalarNameOrder_before lastKey key).mp order
      rw [lastSplit] at inside ordered
      rcases List.mem_append.mp inside with inFront | atLast
      · rw [List.map_append] at ordered
        exact nameBefore_trans ((List.pairwise_append.mp ordered).2.2 _
          (List.mem_map_of_mem inFront) lastKey (by simp)) low
      · have equal : earlier = (last, lastKey) := by simpa using atLast
        simpa [equal] using low
    | Equal =>
      rw [order] at compared
      rw [child_predecessor_object_eq input index parent lk.node memberName mode object
        (parentLast ▸ lk.present) (parentLast ▸ lk.read) compared] at found
      exact (by cases ok_injective found : False).elim
    | After =>
      rw [order] at compared
      rw [child_predecessor_object_eq input index parent lk.node memberName mode object
        (parentLast ▸ lk.present) (parentLast ▸ lk.read) compared] at found
      cases mode with
      | Canonical => exact (by cases ok_injective found : False).elim
      | Alternate =>
        rw [insert_before_refines chain memberName.start bodyStart advance candidate] at found
        obtain ⟨ms⟩ := memberSearch_split ordered (ok_injective found)
        exact ⟨{
          front := ms.front
          back := ms.back
          split := ms.split
          chosen := ms.chosen
          low := ms.low
          high := ms.high
          canonical_append := fun impossible => by cases impossible
        }⟩

/-- A successful object prefix records the quoted name, colon and both
whitespace intervals at the positions read by the translated parser. -/
theorem child_prefix_stages {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (object : parent.kind = .Object)
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    Nonempty (ChildPrefixObjectOk input parent position start limits mode span) :=
  child_prefix_object_ok object accepted

/-- A successful object prefix supplies the name derivation used by member
comparison. Its span records the opening and closing quote boundaries. -/
theorem child_prefix_read {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (object : parent.kind = .Object)
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    span.start = position ∧ parse.string input position limits mode = ok (.Ok span.end) ∧
      parent.members ≠ limits.object_members_max ∧ span.end.val < start.val := by
  obtain ⟨st⟩ := child_prefix_stages object accepted
  have before := skip_progress (string_progress st.quoted).2.1 st.beforeColon
  have inside := byte_in_bounds st.colon (by decide)
  have afterVal := st.afterColon_val
  have later := skip_progress (by omega : st.afterColon.val ≤ input.length) st.afterName
  exact ⟨st.span_start, st.quoted, st.not_full, by omega⟩

theorem child_prefix_name {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (object : parent.kind = .Object)
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    span.start = position ∧ parse.string input position limits mode = ok (.Ok span.end) ∧
      parent.members ≠ limits.object_members_max := by
  obtain ⟨st⟩ := child_prefix_stages object accepted
  exact ⟨st.span_start, st.quoted, st.not_full⟩

end JsonProtoSpec.Runtime
