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

/-- In a successful search, the chosen predecessor is the end of a prefix
whose keys precede the candidate. The candidate precedes the entire suffix. -/
theorem memberSearch_split (ordered : (members.map Prod.snd).Pairwise NameBefore)
    (found : memberSearch key previous members = .Ok selected) :
    ∃ front back, members = front ++ back ∧ selected = lastMemberSlot previous front ∧
      (∀ entry ∈ front, NameBefore entry.2 key) ∧ (∀ entry ∈ back, NameBefore key entry.2) := by
  induction members generalizing previous with
  | nil =>
    simp only [memberSearch, core.result.Result.Ok.injEq] at found
    exact ⟨[], [], rfl, found.symm, by simp, by simp⟩
  | cons head tail ih =>
    obtain ⟨slot, memberKey⟩ := head
    rw [memberSearch] at found
    simp only [List.map_cons, List.pairwise_cons] at ordered
    cases order : scalarNameOrder memberKey key <;> rw [order] at found
    · obtain ⟨front, back, split, chosen, low, high⟩ := ih ordered.2 found
      refine ⟨(slot, memberKey) :: front, back, by simp [split],
        by rw [lastMemberSlot_cons]; exact chosen, ?_, high⟩
      intro entry inside
      rcases List.mem_cons.mp inside with rfl | inFront
      · exact (scalarNameOrder_before memberKey key).mp order
      · exact low entry inFront
    · cases found
    · have precedes := (scalarNameOrder_after memberKey key).mp order
      simp only [core.result.Result.Ok.injEq] at found
      refine ⟨[], (slot, memberKey) :: tail, rfl, found.symm, by simp, ?_⟩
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
    ∃ front back, members = front ++ back ∧ previous = lastMemberSlot NO_NODE front ∧
      (∀ entry ∈ front, NameBefore entry.2 key) ∧ (∀ entry ∈ back, NameBefore key entry.2) ∧
      (mode = .Canonical → back = []) := by
  cases lastEntry : members.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp lastEntry
    have absent : parent.last = NO_NODE := by simpa [lastMemberSlot, lastEntry] using lastSlot
    have same : NO_NODE = previous := by simpa [parse.child_predecessor, absent] using found
    exact ⟨[], [], empty, same.symm, by simp, by simp, fun _ => rfl⟩
  | some entry =>
    obtain ⟨last, lastKey⟩ := entry
    obtain ⟨prior, lastSplit⟩ := List.getLast?_eq_some_iff.mp lastEntry
    have lastMember : (last, lastKey) ∈ members := by simp [lastSplit]
    have parentLast : parent.last = last := by simpa [lastMemberSlot, lastEntry] using lastSlot
    obtain ⟨present, node, nodeBody, read, nodeAdvance, nodeName⟩ := chain.lookup lastMember
    have compared : lex.compare_strings input node.name.start memberName.start =
        ok (.Ok (scalarNameOrder lastKey key)) := by
      simp [lex.compare_strings, nodeAdvance, advance, compareNames nodeName candidate]
    simp only [parse.child_predecessor, parentLast, present, ↓reduceIte, object, bind_ok,
      read, compared, core.result.Result.Insts.CoreOpsTry.branch] at found
    cases order : scalarNameOrder lastKey key <;> rw [order] at found
    · have same : last = previous := core.result.Result.Ok.inj (ok_injective found)
      refine ⟨members, [], by simp, same.symm.trans (parentLast.symm.trans lastSlot), ?_,
        by simp, fun _ => rfl⟩
      intro earlier inside
      have low := (scalarNameOrder_before lastKey key).mp order
      rw [lastSplit] at inside ordered
      rcases List.mem_append.mp inside with inFront | atLast
      · rw [List.map_append] at ordered
        exact nameBefore_trans ((List.pairwise_append.mp ordered).2.2 _
          (List.mem_map_of_mem inFront) lastKey (by simp)) low
      · have equal : earlier = (last, lastKey) := by simpa using atLast
        simpa [equal] using low
    · exact (by cases ok_injective found : False).elim
    · cases mode with
      | Canonical => exact (by cases ok_injective found : False).elim
      | Alternate =>
        change parse.insert_before_loop input index memberName.start NO_NODE parent.first = _ at found
        rw [insert_before_loop_refines chain NO_NODE memberName.start bodyStart advance candidate] at found
        obtain ⟨front, back, split, selected, low, high⟩ := memberSearch_split ordered (ok_injective found)
        exact ⟨front, back, split, selected, low, high, fun impossible => by cases impossible⟩

/-- A successful object prefix records the quoted name, colon and both
whitespace intervals at the positions read by the translated parser. -/
theorem child_prefix_stages {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (object : parent.kind = .Object)
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    span.start = position ∧ parse.string input position limits mode = ok (.Ok span.end) ∧
      parent.members ≠ limits.object_members_max ∧
      ∃ separator afterColon, parse.skip input span.end mode = ok (.Ok separator) ∧
        parse.byte input separator = ok 58#u8 ∧ afterColon.val = separator.val + 1 ∧
        parse.skip input afterColon mode = ok (.Ok start) := by
  simp only [parse.child_prefix, object, bind_ok, ↓reduceIte] at accepted
  split at accepted
  · simp at accepted
  rename_i notFull
  obtain ⟨quoted, read, tail⟩ := (bind_returns _ _ _).mp accepted
  cases quoted with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tail
  | Ok ending =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at tail
    obtain ⟨skipped, beforeColon, tail⟩ := (bind_returns _ _ _).mp tail
    cases skipped with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tail
    | Ok separator =>
      simp only [bind_ok] at tail
      obtain ⟨token, byte, tail⟩ := (bind_returns _ _ _).mp tail
      split at tail
      · simp at tail
      rename_i valid
      have colon : token = 58#u8 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using valid)
      obtain ⟨after, advanced, tail⟩ := (bind_returns _ _ _).mp tail
      obtain ⟨skipped, afterColon, tail⟩ := (bind_returns _ _ _).mp tail
      cases skipped with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tail
      | Ok following =>
        simp only [bind_ok] at tail
        have same := core.result.Result.Ok.inj (ok_injective tail)
        cases same
        exact ⟨rfl, read, notFull, separator, after, beforeColon, colon ▸ byte, advance_value advanced, afterColon⟩

/-- A successful object prefix supplies the name derivation used by member
comparison. Its span records the opening and closing quote boundaries. -/
theorem child_prefix_read {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (object : parent.kind = .Object)
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    span.start = position ∧ parse.string input position limits mode = ok (.Ok span.end) ∧
      parent.members ≠ limits.object_members_max ∧ span.end.val < start.val := by
  obtain ⟨whereAt, nameRead, room, separator, after, beforeColon, colon, advance, afterColon⟩ :=
    child_prefix_stages object accepted
  have before := skip_progress (string_progress nameRead).2.1 beforeColon
  have inside := byte_in_bounds colon (by decide)
  have later := skip_progress (by omega : after.val ≤ input.length) afterColon
  exact ⟨whereAt, nameRead, room, by omega⟩

theorem child_prefix_name {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (object : parent.kind = .Object)
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    span.start = position ∧ parse.string input position limits mode = ok (.Ok span.end) ∧
      parent.members ≠ limits.object_members_max :=
  let read := child_prefix_read object accepted
  ⟨read.1, read.2.1, read.2.2.1⟩

end JsonProtoSpec.Runtime
