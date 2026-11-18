module

public import JsonProtoSpec.NameComparison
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

end JsonProtoSpec.Runtime
