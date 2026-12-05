module

public import JsonProofs.Lemmas.ParserMembers

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

def predecessorOutcome (key : List Char) (mode : Spelling) (members : List (Usize × List Char)) :
    core.result.Result Usize fictionet_proto_json.Error :=
  match members.getLast? with
  | none => .Ok NO_NODE
  | some (slot, last) =>
    match scalarNameOrder last key with
    | .Before => .Ok slot
    | .Equal => .Err .DuplicateName
    | .After => match mode with
      | .Canonical => .Err .NonCanonical
      | .Alternate => memberSearch key NO_NODE members

/-- Count comparison rounds at the last child and, when the general-mode
search restarts at the first child, along the traversed sibling prefix. -/
def predecessorRounds (key : List Char) (mode : Spelling) (members : List (Usize × List Char)) : Nat :=
  match members.getLast? with
  | none => 0
  | some (_, last) => nameComparisonRounds last key +
    match mode, scalarNameOrder last key with
    | .Alternate, .After => memberSearchRounds key members
    | _, _ => 0

theorem predecessorRounds_bound (key : List Char) (mode : Spelling) (members : List (Usize × List Char)) :
    predecessorRounds key mode members ≤ (members.length + 1) * (key.length + 1) := by
  cases lastEntry : members.getLast? with
  | none => simp [predecessorRounds, lastEntry]
  | some entry =>
    obtain ⟨_, last⟩ := entry
    simp only [predecessorRounds, lastEntry, Nat.succ_mul]
    have one := nameComparisonRounds_bound last key
    have scan := memberSearchRounds_bound key members
    split <;> omega

/-- The translated predecessor selection always returns on an ordered
occupied object chain and follows the specified comparison branches. -/
theorem child_predecessor_eval {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {parent : Node} {nameSpan : Span} {owner bodyStart : Usize}
    {members : List (Usize × List Char)} {key : List Char}
    (isObject : parent.kind = .Object) (object : ObjectMembers input index owner parent members)
    (advance : nameSpan.start + 1#usize = ok bodyStart) (decoded : NameScalars input bodyStart key)
    (mode : Spelling) :
    parse.child_predecessor input index parent nameSpan mode = ok (predecessorOutcome key mode members) := by
  unfold predecessorOutcome
  cases lastEntry : members.getLast? with
  | none =>
    have sentinel : parent.last = NO_NODE := by simpa [lastMemberSlot, lastEntry] using object.last
    exact child_predecessor_empty input index parent nameSpan mode sentinel
  | some entry =>
    obtain ⟨slot, last⟩ := entry
    obtain ⟨prior, split⟩ := List.getLast?_eq_some_iff.mp lastEntry
    have present : (slot, last) ∈ members := by simp [split]
    have parentLast : parent.last = slot := by simpa [lastMemberSlot, lastEntry] using object.last
    obtain ⟨lk⟩ := object.chain.lookup present
    have comparison := compare_strings_eq lk.node.name.start nameSpan.start lk.bodyStart bodyStart
      lk.advance advance lk.decoded decoded
    cases order : scalarNameOrder last key with
    | Before =>
      rw [order] at comparison
      rw [child_predecessor_object_eq input index parent lk.node nameSpan mode isObject
        (parentLast.symm ▸ lk.present) (parentLast.symm ▸ lk.read) comparison]
      simp [order, parentLast]
    | Equal =>
      rw [order] at comparison
      rw [child_predecessor_object_eq input index parent lk.node nameSpan mode isObject
        (parentLast.symm ▸ lk.present) (parentLast.symm ▸ lk.read) comparison]
      simp [order]
    | After =>
      rw [order] at comparison
      rw [child_predecessor_object_eq input index parent lk.node nameSpan mode isObject
        (parentLast.symm ▸ lk.present) (parentLast.symm ▸ lk.read) comparison]
      simp only [order]
      cases mode with
      | Canonical => rfl
      | Alternate => exact insert_before_refines object.chain nameSpan.start bodyStart advance decoded

private theorem member_search_ready (key : List Char) (previous : Usize)
    (absent : ∀ entry ∈ members, entry.2 ≠ key) :
    ∃ slot, memberSearch key previous members = .Ok slot := by
  induction members generalizing previous with
  | nil => exact ⟨previous, rfl⟩
  | cons entry remaining ih =>
    obtain ⟨slot, storedName⟩ := entry
    simp only [memberSearch]
    cases comparison : scalarNameOrder storedName key with
    | Before => exact ih slot (fun entry contained => absent entry (List.mem_cons_of_mem _ contained))
    | Equal => exact (absent (slot, storedName) (by simp) ((scalarNameOrder_equal _ _).mp comparison)).elim
    | After => exact ⟨previous, rfl⟩

/-- A fresh decoded name selects an insertion point. Canonical acceptance
also requires the candidate to follow the names already present. -/
theorem child_predecessor_ready {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {parent : Node} {nameSpan : Span} {owner bodyStart : Usize}
    {members : List (Usize × List Char)} {key : List Char} {mode : Spelling}
    (isObject : parent.kind = .Object) (object : ObjectMembers input index owner parent members)
    (advance : nameSpan.start + 1#usize = ok bodyStart) (decoded : NameScalars input bodyStart key)
    (absent : ∀ entry ∈ members, entry.2 ≠ key)
    (ordered : mode = .Canonical → ∀ entry ∈ members, NameBefore entry.2 key) :
    ∃ previous, parse.child_predecessor input index parent nameSpan mode = ok (.Ok previous) := by
  rw [child_predecessor_eval isObject object advance decoded mode]
  unfold predecessorOutcome
  cases ending : members.getLast? with
  | none => exact ⟨NO_NODE, rfl⟩
  | some entry =>
    obtain ⟨slot, storedName⟩ := entry
    obtain ⟨earlier, split⟩ := List.getLast?_eq_some_iff.mp ending
    have present : (slot, storedName) ∈ members := by simp [split]
    cases comparison : scalarNameOrder storedName key with
    | Before => exact ⟨slot, by simp [comparison]⟩
    | Equal => exact (absent _ present ((scalarNameOrder_equal _ _).mp comparison)).elim
    | After =>
      cases mode with
      | Canonical =>
        have follows := (scalarNameOrder_before _ _).mpr (ordered rfl _ present)
        rw [follows] at comparison
        cases comparison
      | Alternate =>
        obtain ⟨previous, result⟩ := member_search_ready key NO_NODE absent
        exact ⟨previous, by simp [comparison, result]⟩

/-- A newly scanned name on such a chain has a finite predecessor lookup.
The worst general-mode lookup includes the last member and a full scan. -/
theorem child_predecessor_cost {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {parent : Node} {nameSpan : Span} {owner : Usize}
    {members : List (Usize × List Char)} {limit : Usize} {mode actual : Spelling}
    (isObject : parent.kind = .Object) (object : ObjectMembers input index owner parent members)
    (scanned : QuotedBody input nameSpan.start nameSpan.end limit actual) :
    ∃ key, parse.child_predecessor input index parent nameSpan mode = ok (predecessorOutcome key mode members) ∧
      predecessorRounds key mode members ≤ (capacity.val + 1) * (limit.val + 1) := by
  obtain ⟨nb⟩ := scanned.name_budget
  exact ⟨nb.chars, child_predecessor_eval isObject object nb.advance nb.names mode,
    (predecessorRounds_bound nb.chars mode members).trans (Nat.mul_le_mul
      (Nat.add_le_add_right object.chain.capacity_bound 1) (Nat.add_le_add_right nb.bounded 1))⟩

end JsonProtoSpec.Runtime
