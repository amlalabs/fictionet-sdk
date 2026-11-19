module

public import JsonProtoSpec.ParserMembers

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
    simp [parse.child_predecessor, sentinel]
  | some entry =>
    obtain ⟨slot, last⟩ := entry
    obtain ⟨prior, split⟩ := List.getLast?_eq_some_iff.mp lastEntry
    have present : (slot, last) ∈ members := by simp [split]
    have parentLast : parent.last = slot := by simpa [lastMemberSlot, lastEntry] using object.last
    obtain ⟨notSentinel, lastNode, lastBody, read, lastAdvance, lastName⟩ := object.chain.lookup present
    have comparison : lex.compare_strings input lastNode.name.start nameSpan.start =
        ok (.Ok (scalarNameOrder last key)) := by
      simp [lex.compare_strings, lastAdvance, advance, compareNames lastName decoded]
    simp only [parse.child_predecessor, parentLast, notSentinel, ↓reduceIte, isObject, bind_ok,
      read, comparison, core.result.Result.Insts.CoreOpsTry.branch]
    cases scalarNameOrder last key
    case After =>
      cases mode with
      | Canonical => rfl
      | Alternate => exact insert_before_loop_refines object.chain NO_NODE nameSpan.start bodyStart advance decoded
    all_goals rfl

/-- A newly scanned name on such a chain has a finite predecessor lookup.
The worst general-mode lookup includes the last member and a full scan. -/
theorem child_predecessor_cost {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {parent : Node} {nameSpan : Span} {owner : Usize}
    {members : List (Usize × List Char)} {limit : Usize} {mode actual : Spelling}
    (isObject : parent.kind = .Object) (object : ObjectMembers input index owner parent members)
    (scanned : QuotedBody input nameSpan.start nameSpan.end limit actual) :
    ∃ key, parse.child_predecessor input index parent nameSpan mode = ok (predecessorOutcome key mode members) ∧
      predecessorRounds key mode members ≤ (capacity.val + 1) * (limit.val + 1) := by
  obtain ⟨bodyStart, key, advance, decoded, bounded⟩ := scanned.name_budget
  exact ⟨key, child_predecessor_eval isObject object advance decoded mode,
    (predecessorRounds_bound key mode members).trans (Nat.mul_le_mul
      (Nat.add_le_add_right object.chain.capacity_bound 1) (Nat.add_le_add_right bounded 1))⟩

end JsonProtoSpec.Runtime
