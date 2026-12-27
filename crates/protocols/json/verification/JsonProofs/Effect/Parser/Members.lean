module

public import FictionetProtoJson.Groups.parse_insert_before_loop
public import FictionetProtoJson.Groups.parse_NO_NAME
public import JsonProofs.Effect.Lib.Constants
public import JsonProofs.Effect.Lex.CompareStrings
public import JsonProofs.Effect.Parser.Whitespace
public import JsonProofs.Effect.Parser.String
public import JsonProofs.Record.Common
public import FictionetProtoJson.Groups.parse_child_predecessor
public import FictionetProtoJson.Groups.parse_child_prefix
import all FictionetProtoJson.Groups.parse_child_predecessor
import all FictionetProtoJson.Groups.parse_child_prefix
import all FictionetProtoJson.Groups.parse_insert_before_loop

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-! ### `parse.insert_before_loop` and `parse.insert_before` -/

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
    parse.insert_before_loop input index nameStart previous first =
      ok (memberSearch key previous members) := by
  induction chain generalizing previous with
  | empty => rw [parse.insert_before_loop]; simp [memberSearch]
  | child present lookup nextName decoded tail ih =>
    have comparison := compare_strings_eq _ nameStart _ bodyStart nextName advance decoded candidate
    rw [parse.insert_before_loop]
    simp only [present, ↓reduceIte, lookup, bind_ok, comparison,
      core.result.Result.Insts.CoreOpsTry.branch, memberSearch]
    split <;> simp_all

/-- Wrapper effect lemma for `parse.insert_before`. -/
theorem insert_before_refines {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} (chain : MemberChain input index first members)
    (nameStart bodyStart : Usize) (advance : nameStart + 1#usize = ok bodyStart)
    (candidate : NameScalars input bodyStart key) :
    parse.insert_before input index first nameStart = ok (memberSearch key NO_NODE members) :=
  insert_before_loop_refines chain NO_NODE nameStart bodyStart advance candidate

/-! ### `parse.child_predecessor` -/

theorem child_predecessor_empty {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (parent : Node) (nameSpan : Span) (mode : Spelling)
    (empty : parent.last = NO_NODE) :
    parse.child_predecessor input index parent nameSpan mode = ok (.Ok NO_NODE) := by
  simp [parse.child_predecessor, empty]

theorem child_predecessor_non_object {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (parent : Node) (nameSpan : Span) (mode : Spelling)
    (different : parent.kind ≠ .Object) :
    parse.child_predecessor input index parent nameSpan mode = ok (.Ok parent.last) := by
  cases kind : parent.kind <;> try contradiction
  all_goals by_cases noTail : parent.last = NO_NODE <;> simp [parse.child_predecessor, kind, noTail]

theorem child_predecessor_object_eq {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (parent lastNode : Node) (nameSpan : Span) (mode : Spelling)
    (isObject : parent.kind = .Object) (hasLast : parent.last ≠ NO_NODE)
    (lookup : Aeneas.Std.Array.index_usize index.nodes parent.last = ok lastNode)
    {ord : lex.NameOrder}
    (compared : lex.compare_strings input lastNode.name.start nameSpan.start = ok (.Ok ord)) :
    parse.child_predecessor input index parent nameSpan mode =
      match ord with
      | .Before => ok (.Ok parent.last)
      | .Equal => ok (.Err .DuplicateName)
      | .After =>
        match mode with
        | .Canonical => ok (.Err .NonCanonical)
        | .Alternate => parse.insert_before input index parent.first nameSpan.start := by
  simp only [parse.child_predecessor, hasLast, ↓reduceIte, isObject, bind_ok, lookup, compared,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases ord <;> rfl

theorem child_predecessor_congr {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (left right : Node) (memberName : Span) (mode : Spelling)
    (hKind : left.kind = right.kind) (hFirst : left.first = right.first)
    (hLast : left.last = right.last) :
    parse.child_predecessor input index left memberName mode =
      parse.child_predecessor input index right memberName mode := by
  simp only [parse.child_predecessor, hKind, hFirst, hLast]

/-! ### `parse.child_prefix` -/

theorem child_prefix_non_object (input : Slice U8) (parent : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (different : parent.kind ≠ .Object) :
    parse.child_prefix input parent position limits mode = ok (.Ok (position, parse.NO_NAME)) := by
  cases kind : parent.kind <;> try contradiction
  all_goals simp [parse.child_prefix, kind]

theorem child_prefix_member_limit (input : Slice U8) (parent : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (isObject : parent.kind = .Object) (atLimit : parent.members = limits.object_members_max) :
    parse.child_prefix input parent position limits mode = ok (.Err .MemberLimit) := by
  simp [parse.child_prefix, isObject, atLimit]

/-- Decomposed stages of a successful `parse.child_prefix` call on an object parent. -/
structure ChildPrefixObjectOk (input : Slice U8) (parent : Node) (position start : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (span : Span) where
  span_start : span.start = position
  quoted : parse.string input position limits mode = ok (.Ok span.end)
  not_full : parent.members ≠ limits.object_members_max
  separator : Usize
  afterColon : Usize
  beforeColon : parse.skip input span.end mode = ok (.Ok separator)
  colon : parse.byte input separator = ok 58#u8
  colon_advance : separator + 1#usize = ok afterColon
  afterColon_val : afterColon.val = separator.val + 1
  afterName : parse.skip input afterColon mode = ok (.Ok start)

theorem child_prefix_object_ok {input : Slice U8} {parent : Node} {position start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {span : Span}
    (isObject : parent.kind = .Object)
    (accepted : parse.child_prefix input parent position limits mode = ok (.Ok (start, span))) :
    Nonempty (ChildPrefixObjectOk input parent position start limits mode span) := by
  simp only [parse.child_prefix, isObject, bind_ok, ↓reduceIte] at accepted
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
      obtain ⟨byte, byteRead, tail⟩ := (bind_returns _ _ _).mp tail
      by_cases isColon : byte = 58#u8
      · subst byte
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at tail
        obtain ⟨afterColon, colonAdvance, tail⟩ := (bind_returns _ _ _).mp tail
        obtain ⟨afterResult, afterSkip, tail⟩ := (bind_returns _ _ _).mp tail
        cases afterResult with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tail
        | Ok valueStart =>
          simp only [bind_ok] at tail
          have eqPair := core.result.Result.Ok.inj (ok_injective tail)
          have startEq : valueStart = start := congrArg Prod.fst eqPair
          have spanEq : Span.mk position ending = span := congrArg Prod.snd eqPair
          subst startEq
          have spanStart : span.start = position := by rw [← spanEq]
          have spanEnd : span.end = ending := by rw [← spanEq]
          exact
            ⟨{ span_start := spanStart
               quoted := spanEnd ▸ read
               not_full := notFull
               separator := separator
               afterColon := afterColon
               beforeColon := spanEnd ▸ beforeColon
               colon := byteRead
               colon_advance := colonAdvance
               afterColon_val := advance_value colonAdvance
               afterName := afterSkip }⟩
      · have neq : (byte != 58#u8) = true := by simp [isColon]
        simp [neq] at tail

theorem child_prefix_object_ready {input : Slice U8} {parent : Node} {position nameEnd separator afterColon start : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (isObject : parent.kind = .Object) (notFull : parent.members ≠ limits.object_members_max)
    (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
    (beforeColon : parse.skip input nameEnd mode = ok (.Ok separator))
    (colon : parse.byte input separator = ok 58#u8)
    (colonAdvance : separator + 1#usize = ok afterColon)
    (afterName : parse.skip input afterColon mode = ok (.Ok start)) :
    parse.child_prefix input parent position limits mode =
      ok (.Ok (start, Span.mk position nameEnd)) := by
  simp [parse.child_prefix, isObject, notFull, quoted, beforeColon, colon, colonAdvance, afterName,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem child_prefix_congr {input : Slice U8} (left right : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling)
    (hKind : left.kind = right.kind) (hMembers : left.members = right.members) :
    parse.child_prefix input left position limits mode =
      parse.child_prefix input right position limits mode := by
  simp only [parse.child_prefix, hKind, hMembers]

/-- Refusal branches of `parse.child_prefix` on an object parent. -/
inductive ChildPrefixErr (input : Slice U8) (parent : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (err : fictionet_proto_json.Error) : Prop where
  | full (isObject : parent.kind = .Object) (atLimit : parent.members = limits.object_members_max)
      (err_eq : err = .MemberLimit)
  | name (isObject : parent.kind = .Object) (quoted : parse.string input position limits mode = ok (.Err err))
  | before_colon (isObject : parent.kind = .Object) (nameEnd : Usize)
      (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
      (skip : parse.skip input nameEnd mode = ok (.Err err))
  | colon (isObject : parent.kind = .Object) (nameEnd separator : Usize) (token : U8)
      (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
      (skip : parse.skip input nameEnd mode = ok (.Ok separator))
      (byte : parse.byte input separator = ok token) (wrong : token ≠ 58#u8)
      (err_eq : err = .Syntax)
  | after_colon (isObject : parent.kind = .Object) (nameEnd separator afterColon : Usize)
      (quoted : parse.string input position limits mode = ok (.Ok nameEnd))
      (before : parse.skip input nameEnd mode = ok (.Ok separator))
      (byte : parse.byte input separator = ok 58#u8)
      (advanced : separator + 1#usize = ok afterColon)
      (after : parse.skip input afterColon mode = ok (.Err err))

theorem child_prefix_err_of_eval {input : Slice U8} {parent : Node} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.child_prefix input parent position limits mode = ok (.Err err)) :
    ChildPrefixErr input parent position limits mode err := by
  by_cases isObject : parent.kind = .Object
  · simp only [parse.child_prefix, isObject, bind_ok, ↓reduceIte] at refused
    split at refused
    · rename_i full
      exact .full isObject full (core.result.Result.Err.inj (ok_injective refused)).symm
    · obtain ⟨quoted, nameRead, refused⟩ := (bind_returns _ _ _).mp refused
      cases quoted with
      | Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at refused
        exact .name isObject (refused ▸ nameRead)
      | Ok nameEnd =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at refused
        obtain ⟨skipped, before, refused⟩ := (bind_returns _ _ _).mp refused
        cases skipped with
        | Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at refused
          exact .before_colon isObject nameEnd nameRead (refused ▸ before)
        | Ok separator =>
          simp only [bind_ok] at refused
          obtain ⟨token, byte, refused⟩ := (bind_returns _ _ _).mp refused
          by_cases colon : token = 58#u8
          · subst colon
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at refused
            obtain ⟨afterColon, advanced, refused⟩ := (bind_returns _ _ _).mp refused
            obtain ⟨afterRes, afterSkip, refused⟩ := (bind_returns _ _ _).mp refused
            cases afterRes with
            | Ok _ => simp at refused
            | Err reason =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at refused
              exact .after_colon isObject nameEnd separator afterColon nameRead before byte advanced
                (refused ▸ afterSkip)
          · have neq : (token != 58#u8) = true := by simp [colon]
            simp only [neq, ↓reduceIte, ok.injEq, core.result.Result.Err.injEq] at refused
            exact .colon isObject nameEnd separator token nameRead before byte colon refused.symm
  · rw [child_prefix_non_object input parent position limits mode isObject] at refused
    cases ok_injective refused

theorem child_prefix_total (input : Slice U8) (parent : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    WP.spec (parse.child_prefix input parent position limits mode) (fun _ => True) := by
  unfold parse.child_prefix
  cases parent.kind
  case Object =>
    simp only [bind_ok, ↓reduceIte]
    split
    · simp
    · apply WP.spec_bind (parse_string_total input position limits mode)
      intro result _
      cases result with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok ending =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply WP.spec_bind (skip_spec input ending mode)
        intro skipped _
        cases skipped with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok separator =>
          simp only [bind_ok]
          apply WP.spec_bind (parser_byte_spec input separator)
          intro byte hRead
          by_cases isColon : byte = 58#u8
          · subst isColon
            split
            · simp
            · have inside : separator.val < input.length := by
                by_contra! outside
                rw [List.getElem?_eq_none outside] at hRead
                exact absurd hRead (by decide)
              have bound := input.length_ineq
              apply WP.spec_bind (Usize.add_spec (x := separator) (y := 1#usize) (by scalar_tac))
              intro next _
              apply WP.spec_bind (skip_spec input next mode)
              intro after _
              cases after with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              | Ok _ => simp
          · have neq : (byte != 58#u8) = true := by simp [isColon]
            simp [neq]
  all_goals simp

end JsonProtoSpec.Runtime
