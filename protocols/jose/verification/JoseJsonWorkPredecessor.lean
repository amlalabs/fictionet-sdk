module

public import JsonProtoSpec.ParserChildTotal

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Count entries into the translated fallback search, including its
final sentinel check or its stopping comparison. -/
inductive InsertBeforeEntries {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (nameStart : Usize) : Usize → Usize → Nat → Prop where
  | sentinel : InsertBeforeEntries input index nameStart previous NO_NODE 1
  | stopping (present : child ≠ NO_NODE) (read : readNode index child = ok node)
      (compared : lex.compare_strings input node.name.start nameStart = ok (.Ok order))
      (stops : order ≠ .Before) : InsertBeforeEntries input index nameStart previous child 1
  | advancing (present : child ≠ NO_NODE) (read : readNode index child = ok node)
      (compared : lex.compare_strings input node.name.start nameStart = ok (.Ok .Before))
      (rest : InsertBeforeEntries input index nameStart child node.next entries) :
      InsertBeforeEntries input index nameStart previous child (entries + 1)

private theorem insert_before_entries {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {first nameStart bodyStart : Usize} {key : List Char}
    {members : List (Usize × List Char)} (chain : MemberChain input index first members)
    (advance : nameStart + 1#usize = ok bodyStart) (decoded : NameScalars input bodyStart key)
    (previous : Usize) :
    ∃ entries, InsertBeforeEntries input index nameStart previous first entries ∧ entries ≤ members.length + 1 := by
  induction chain generalizing previous with
  | empty => exact ⟨1, .sentinel, by decide⟩
  | @child child node start storedKey members present read nextName decodedName tail ih =>
    have compared : lex.compare_strings input node.name.start nameStart = ok (.Ok (scalarNameOrder storedKey key)) := by
      simp [lex.compare_strings, nextName, advance, compareNames decodedName decoded]
    by_cases earlier : scalarNameOrder storedKey key = .Before
    · obtain ⟨entries, trace, bound⟩ := ih child
      exact ⟨entries + 1, .advancing present read (earlier ▸ compared) trace, by simpa using bound⟩
    · exact ⟨1, .stopping present read compared earlier, by simp⟩

/-- The fallback is entered only when the last named child sorts after the
candidate and the general spelling mode permits an out-of-order insertion. -/
def PredecessorFallback {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (parent : Node) (nameSpan : Span) (mode : Spelling) (key : List Char)
    (members : List (Usize × List Char)) (entries : Nat) : Prop :=
  match mode, members.getLast? with
  | .Alternate, some (_, last) =>
    match scalarNameOrder last key with
    | .After => InsertBeforeEntries input index nameSpan.start NO_NODE parent.first entries
    | _ => entries = 0
  | _, _ => entries = 0

private theorem predecessor_fallback {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {parent : Node} {nameSpan : Span} {bodyStart : Usize} {key : List Char} {members : List (Usize × List Char)}
    (chain : MemberChain input index parent.first members) (advance : nameSpan.start + 1#usize = ok bodyStart)
    (decoded : NameScalars input bodyStart key) (mode : Spelling) :
    ∃ entries, PredecessorFallback input index parent nameSpan mode key members entries ∧ entries ≤ members.length + 1 := by
  cases mode with
  | Canonical => exact ⟨0, rfl, Nat.zero_le _⟩
  | Alternate =>
    cases last : members.getLast? with
    | none => exact ⟨0, by simp [PredecessorFallback, last], Nat.zero_le _⟩
    | some entry =>
      obtain ⟨_, storedKey⟩ := entry
      cases order : scalarNameOrder storedKey key with
      | After => simpa [PredecessorFallback, last, order] using insert_before_entries chain advance decoded NO_NODE
      | Before | Equal => exact ⟨0, by simp [PredecessorFallback, last, order], Nat.zero_le _⟩

/-- The translated search's comparison rounds and fallback loop entries.
The recorded outcome includes refusal of duplicate or out-of-order names. -/
inductive PredecessorWork {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (owner : Usize) (parent : Node) (nameSpan : Span) (mode : Spelling) :
    core.result.Result Usize fictionet_proto_json.Error → Nat → Prop where
  | nonobject (kind : parent.kind ≠ .Object) :
      PredecessorWork input index owner parent nameSpan mode (.Ok parent.last) 0
  | object (kind : parent.kind = .Object) (object : ObjectMembers input index owner parent members)
      (advance : nameSpan.start + 1#usize = ok bodyStart) (decoded : NameScalars input bodyStart key)
      (fallback : PredecessorFallback input index parent nameSpan mode key members entries) :
      PredecessorWork input index owner parent nameSpan mode (predecessorOutcome key mode members)
        (predecessorRounds key mode members + entries)

def predecessorBudget (capacity : Usize) (limits : fictionet_proto_json.Limits) : Nat :=
  let memberChecks := min capacity.val limits.object_members_max.val + 1
  memberChecks * (limits.string_bytes_max.val + 1) + memberChecks

/-- Each predecessor search reached after scanning a child prefix and
reserving its slot has bounded work, for acceptance and refusal alike. -/
theorem predecessor_work_after_push {capacity : Usize} {input : Slice U8}
    {index intermediate : parse.Index capacity} {owner slot position start : Usize}
    {parent member : Node} {nameSpan : Span} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (occupied : owner.val < index.len.val) (parentRead : readNode index owner = ok parent)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (pushed : parse.Index.push index member = ok (.Ok slot, intermediate)) :
    ∃ result work, parse.child_predecessor input intermediate parent nameSpan mode = ok result ∧
      PredecessorWork input intermediate owner parent nameSpan mode result work ∧
      work ≤ predecessorBudget capacity limits := by
  by_cases isObject : parent.kind = .Object
  · have prior := (before.2 owner parent occupied parentRead).2.2
    simp only [ContainerMembers, isObject] at prior
    obtain ⟨members, object, countBound⟩ := prior
    obtain ⟨_, length, _, _, previousReads⟩ := push_reads pushed
    have staged : ObjectMembers input intermediate owner parent members := by
      refine ⟨object.chain.after_push (fun entry listed => (object.owned entry listed).2.1) pushed,
        object.last, object.count, object.ordered, ?_⟩
      intro entry listed
      obtain ⟨after, used, node, read, parentEq⟩ := object.owned entry listed
      exact ⟨after, by omega, node, previousReads entry.1 node used read, parentEq⟩
    obtain ⟨nameStart, nameRead, _⟩ := child_prefix_name isObject prefixRead
    obtain ⟨_, quoted, _⟩ := (string_progress nameRead).2.2
    obtain ⟨bodyStart, key, advance, decoded, keyBound⟩ := quoted.name_budget
    rw [← nameStart] at advance
    obtain ⟨entries, fallback, entryBound⟩ := predecessor_fallback staged.chain advance decoded mode
    have chainBound := Nat.add_le_add_right (Nat.le_min.mpr ⟨staged.chain.capacity_bound, countBound⟩) 1
    have roundsBound := (predecessorRounds_bound key mode members).trans
      (Nat.mul_le_mul chainBound (Nat.add_le_add_right keyBound 1))
    exact ⟨_, _, child_predecessor_eval isObject staged advance decoded mode,
      .object isObject staged advance decoded fallback, Nat.add_le_add roundsBound (entryBound.trans chainBound)⟩
  · exact ⟨_, 0, nonobject_predecessor_eval input intermediate parent nameSpan mode isObject,
      .nonobject isObject, Nat.zero_le _⟩

end JsonProtoSpec.Runtime
