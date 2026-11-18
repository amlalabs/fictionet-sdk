module

public import FictionetProtoJson.Groups.parse_finish
import all Init.Internal.Order.Basic

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_proto_json

/-- A total result specification gives an explicit return and its postcondition. -/
theorem ok_value {α : Type} {call : Result α} {p : α → Prop}
    (spec : WP.spec call p) : ∃ value, call = ok value ∧ p value := by
  cases call <;> simp_all

/-- Opening a value with no available node leaves the index exactly as it was. -/
theorem push_full
    {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (full : capacity.val ≤ index.len.val) :
    parse.Index.push index node = ok (.Err .ValueLimit, index) := by
  have h : capacity ≤ index.len := by scalar_tac
  simp [parse.Index.push, h]

/-- A successful append occupies exactly one previously unused node slot. -/
theorem push_room
    {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (room : index.len.val < capacity.val) :
    ∃ next, parse.Index.push index node = ok (.Ok index.len, next) ∧
      next.nodes = Aeneas.Std.Array.set index.nodes index.len node ∧
      next.len.val = index.len.val + 1 ∧ next.len.val ≤ capacity.val := by
  have notFull : ¬ capacity ≤ index.len := by scalar_tac
  have arrayRoom : index.len.val < index.nodes.length := by simpa using room
  have nextFits : index.len.val + 1 ≤ Usize.max := by scalar_tac
  obtain ⟨nodes, update, nodesEq⟩ :=
    ok_value (Aeneas.Std.Array.update_spec index.nodes index.len node arrayRoom)
  obtain ⟨len, increment, lenEq⟩ := ok_value
    (Usize.add_spec (x := index.len) (y := 1#usize) (by simpa using nextFits))
  refine ⟨{nodes, len}, ?_, nodesEq, ?_, ?_⟩
  · simp [parse.Index.push, notFull, update, increment]
  · simpa using lenEq
  · have : len.val = index.len.val + 1 := by simpa using lenEq
    change len.val ≤ capacity.val
    omega

theorem bind_returns {α β : Type} (call : Result α) (rest : α → Result β)
    (value : β) : (do let arg ← call; rest arg) = ok value ↔
      ∃ arg, call = ok arg ∧ rest arg = ok value := by
  change Std.bind call rest = ok value ↔ _
  cases call with
  | ret arg =>
    change Std.bind (ok arg) rest = _ ↔ ∃ x, ok arg = ok x ∧ _
    rw [bind_ok]
    constructor
    · exact fun h => ⟨arg, rfl, h⟩
    · rintro ⟨x, same, h⟩
      rw [ok_injective same]
      exact h
  | vis instruction continuation => simp
  | div => simp

@[local simp] private theorem failed_not_success
    {α : Type} {error : fictionet_proto_json.Error} {a : α} :
    ok (.Err error) ≠ ok (core.result.Result.Ok a) :=
  fun same => by
    have different : core.result.Result.Err error = core.result.Result.Ok a := ok_injective same
    cases different

@[local simp] private theorem failed_pair_not_success {α β : Type} {error : fictionet_proto_json.Error}
    {a : α} {b c : β} : ok (.Err error, b) ≠ ok (core.result.Result.Ok a, c) :=
  fun same => by
    have different : core.result.Result.Err error = core.result.Result.Ok a :=
      congrArg Prod.fst (ok_injective same)
    cases different

theorem advance_value {position ending : Usize}
    (advance : position + 1#usize = ok ending) : ending.val = position.val + 1 := by
  have arithmetic := UScalar.add_equiv position 1#usize
  rw [advance] at arithmetic
  exact arithmetic.2.1

private theorem pushed_node_bound {capacity : Usize} {index next : parse.Index capacity}
    {node : Node} {slot : Usize}
    (pushed : parse.Index.push index node = ok (.Ok slot, next)) :
    next.len.val = index.len.val + 1 ∧ next.len.val ≤ capacity.val := by
  by_cases room : index.len.val < capacity.val
  · obtain ⟨expected, result, _, count, bounded⟩ := push_room index node room
    rw [result] at pushed
    have same : expected = next := congrArg Prod.snd (ok_injective pushed)
    rw [← same]
    exact ⟨count, bounded⟩
  · rw [push_full index node (by omega)] at pushed
    exact (failed_pair_not_success pushed).elim

/-- Linking a child changes node fields while preserving the number of occupied slots. -/
theorem link_preserves_length {capacity : Usize} {index next : parse.Index capacity}
    {parent child previous : Usize}
    (linked : parse.Index.link index parent child previous = ok next) :
    next.len = index.len := by
  unfold parse.Index.link at linked
  obtain ⟨⟨_, _⟩, _, rest⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨⟨_, _⟩, _, rest⟩ := (bind_returns _ _ _).mp rest
  obtain ⟨_, _, rest⟩ := (bind_returns _ _ _).mp rest
  obtain ⟨_, _, rest⟩ := (bind_returns _ _ _).mp rest
  obtain ⟨_, _, rest⟩ := (bind_returns _ _ _).mp rest
  obtain ⟨⟨_, _⟩, _, equality⟩ := (bind_returns _ _ _).mp rest
  have count := congrArg (fun value : parse.Index capacity => value.len) (ok_injective equality)
  exact count.symm

/-- On successful close the translated cursor consumes the closing delimiter
and preserves the number of occupied slots. -/
theorem close_progress {capacity : Usize} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize}
    (closed : parse.Index.close index cursor position = ok (.Ok following, next)) :
    next.len = index.len ∧ following.position.val = position.val + 1 := by
  unfold parse.Index.close at closed
  cases phase : cursor.phase <;>
    simp only [phase, bind_ok, Bool.false_eq_true, ↓reduceIte] at closed
  case Next => exact (failed_pair_not_success closed).elim
  all_goals
    obtain ⟨ending, advance, rest⟩ := (bind_returns _ _ _).mp closed
    obtain ⟨⟨_, _⟩, _, rest⟩ := (bind_returns _ _ _).mp rest
    obtain ⟨_, _, rest⟩ := (bind_returns _ _ _).mp rest
    obtain ⟨_, _, equality⟩ := (bind_returns _ _ _).mp rest
    have pair := ok_injective equality
    have followingEq := core.result.Result.Ok.inj (congrArg Prod.fst pair)
    have count : index.len = next.len := congrArg (fun result => result.2.len) pair
    rw [← followingEq]
    exact ⟨count.symm, advance_value advance⟩

/-- At the configured member limit an object refuses another member before
reading its name. -/
theorem child_prefix_at_member_limit (input : Slice U8) (parent : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (spelling : Spelling)
    (object : parent.kind = .Object) (full : parent.members = limits.object_members_max) :
    parse.child_prefix input parent position limits spelling = ok (.Err .MemberLimit) := by
  simp [parse.child_prefix, object, full]

/-- Opening either container at the configured depth limit is refused. -/
theorem container_at_depth_limit (input : Slice U8) (position depth : Usize) (kind : Kind)
    (limits : fictionet_proto_json.Limits) (spelling : Spelling)
    (container : kind = .Object ∨ kind = .Array) (full : depth = limits.depth_max) :
    parse.value_end input position kind depth limits spelling = ok (.Err .DepthLimit) := by
  rcases container with rfl | rfl <;> simp [parse.value_end, full]

private theorem push_parts_matches {capacity : Usize} (index : parse.Index capacity)
    (kind : Kind) (span memberName : Span) (parent : Usize) :
    parse.Index.push_parts index kind span memberName parent =
      parse.Index.push index { Node.EMPTY with kind, span, «name» := memberName, parent } := by
  simp only [parse.Index.push_parts, parse.Index.push, Node.EMPTY]

private theorem predecessor_snapshot {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (parent : Node) (memberName : Span) (spelling : Spelling) :
    parse.child_predecessor input index
        { Node.EMPTY with kind := parent.kind, first := parent.first, last := parent.last }
        memberName spelling = parse.child_predecessor input index parent memberName spelling := by
  simp only [parse.child_predecessor]

/-- A successful child step reads the prefix and value, reserves a slot,
finds the predecessor, links the node, and enters the new value. -/
theorem child_stages {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (inserted : parse.Index.child index input cursor position limits spelling =
      ok (.Ok following, next)) :
    ∃ parent start memberName node slot intermediate previous,
      Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent ∧
      parse.child_prefix input parent position limits spelling = ok (.Ok (start, memberName)) ∧
      parse.value input start cursor.depth limits spelling = ok (.Ok node) ∧
      parse.Index.push index {node with «name» := memberName, parent := cursor.parent} =
        ok (.Ok slot, intermediate) ∧
      parse.child_predecessor input intermediate parent memberName spelling = ok (.Ok previous) ∧
      parse.Index.link intermediate cursor.parent slot previous = ok next ∧
      parse.enter slot {node with «name» := memberName, parent := cursor.parent} cursor.depth =
        ok following := by
  unfold parse.Index.child at inserted
  obtain ⟨parent, parentRead, parsed⟩ := (bind_returns _ _ _).mp inserted
  obtain ⟨childStart, prefixRead, parsed⟩ := (bind_returns _ _ _).mp parsed
  cases childStart with
  | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at parsed
  | Ok childStart =>
    obtain ⟨start, memberName⟩ := childStart
    dsimp only [uncurry] at parsed
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at parsed
    obtain ⟨parts, partsRead, rest⟩ := (bind_returns _ _ _).mp parsed
    cases parts with
    | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    | Ok parts =>
      obtain ⟨kind, span⟩ := parts
      let node : Node := { Node.EMPTY with kind, span }
      have valueRead : parse.value input start cursor.depth limits spelling = ok (.Ok node) := by
        simp only [parse.value, partsRead, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, node]
        rfl
      simp only [bind_ok] at rest
      obtain ⟨⟨pushed, intermediate⟩, push, rest⟩ := (bind_returns _ _ _).mp rest
      rw [push_parts_matches] at push
      dsimp only [uncurry] at rest
      cases pushed with
      | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      | Ok child =>
        simp only [bind_ok] at rest
        obtain ⟨predecessor, found, rest⟩ := (bind_returns _ _ _).mp rest
        rw [predecessor_snapshot] at found
        cases predecessor with
        | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
        | Ok previous =>
          simp only [bind_ok] at rest
          obtain ⟨linked, link, rest⟩ := (bind_returns _ _ _).mp rest
          obtain ⟨entered, enter, returned⟩ := (bind_returns _ _ _).mp rest
          have pair := ok_injective returned
          have sameIndex : linked = next := congrArg Prod.snd pair
          have sameCursor : entered = following :=
            core.result.Result.Ok.inj (congrArg Prod.fst pair)
          have enterValue :
              parse.enter child { node with «name» := memberName, parent := cursor.parent }
                cursor.depth = ok entered := by
            rw [parse.enter]
            exact enter
          exact ⟨parent, start, memberName, node, child, intermediate, previous, parentRead,
            prefixRead, valueRead, push, found, sameIndex ▸ link, sameCursor ▸ enterValue⟩

/-- Each successful child insertion occupies one previously unused slot. -/
theorem child_progress {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (inserted : parse.Index.child index input cursor position limits spelling =
      ok (.Ok following, next)) :
    next.len.val = index.len.val + 1 ∧ next.len.val ≤ capacity.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pushed, _, linked, _⟩ := child_stages inserted
  rw [link_preserves_length linked]
  exact pushed_node_bound pushed

/-- A successful structural step either preserves the node count or adds one
node within capacity. -/
theorem step_node_progress {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (stepped : parse.Index.step index input cursor limits spelling = ok (.Ok following, next)) :
    next.len = index.len ∨ (next.len.val = index.len.val + 1 ∧ next.len.val ≤ capacity.val) := by
  unfold parse.Index.step at stepped
  obtain ⟨skipped, _, rest⟩ := (bind_returns _ _ _).mp stepped
  cases skipped with
  | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
    obtain ⟨parent, _, rest⟩ := (bind_returns _ _ _).mp rest
    obtain ⟨delimiter, _, rest⟩ := (bind_returns _ _ _).mp rest
    obtain ⟨token, _, rest⟩ := (bind_returns _ _ _).mp rest
    split at rest
    · exact Or.inl (close_progress rest).1
    · cases phase : cursor.phase <;> rw [phase] at rest
      · exact Or.inr (child_progress rest)
      · exact Or.inr (child_progress rest)
      · dsimp only at rest
        by_cases comma : (token != 44#u8) = true
        · rw [ite_eq_left comma] at rest
          exact (failed_pair_not_success rest).elim
        · rw [ite_eq_right comma] at rest
          obtain ⟨_, _, returned⟩ := (bind_returns _ _ _).mp rest
          have indexEq := congrArg Prod.snd (ok_injective returned)
          exact Or.inl (congrArg parse.Index.len indexEq.symm)

section

unseal Result

private theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (ITree.csup_ret_mem (c := chain) (value := value) isChain returns) rfl

end

theorem finish_preserves_index {capacity : Usize} {index final : parse.Index capacity}
    {input : Slice U8} {position : Usize} {spelling : Spelling}
    (finished : parse.finish input index position spelling = ok (.Ok final)) : final = index := by
  unfold parse.finish at finished
  obtain ⟨skipped, _, finished⟩ := (bind_returns _ _ _).mp finished
  cases skipped with
  | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finished
  | Ok stop =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at finished
      split at finished
      · exact (core.result.Result.Ok.inj (ok_injective finished)).symm
      · exact (failed_not_success finished).elim

/-- Every successful run of the translated loop keeps the occupied slot count
between the initial count and the configured capacity. -/
theorem decode_loop_node_bound {capacity : Usize} (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (spelling : Spelling)
    (index : parse.Index capacity) (cursor : parse.Cursor) (final : parse.Index capacity)
    (bounded : index.len.val ≤ capacity.val)
    (decoded : parse.decode_loop input limits.input_bytes_max limits.depth_max
      limits.object_members_max limits.string_bytes_max spelling index cursor = ok (.Ok final)) :
    index.len.val ≤ final.len.val ∧ final.len.val ≤ capacity.val := by
  revert index cursor final bounded decoded
  apply parse.decode_loop.fixpoint_induct
    (motive := fun run => ∀ index cursor final, index.len.val ≤ capacity.val →
      run index cursor = ok (.Ok final) →
      index.len.val ≤ final.len.val ∧ final.len.val ≤ capacity.val)
  · repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i index cursor final bounded
    apply Lean.Order.admissible_apply (x := index)
      (P := fun _ (loop : parse.Cursor → Result (core.result.Result (parse.Index capacity)
        fictionet_proto_json.Error)) => loop cursor = ok (.Ok final) →
        index.len.val ≤ final.len.val ∧ final.len.val ≤ capacity.val)
    apply Lean.Order.admissible_apply (x := cursor)
      (P := fun _ (call : Result (core.result.Result (parse.Index capacity)
        fictionet_proto_json.Error)) => call = ok (.Ok final) →
        index.len.val ≤ final.len.val ∧ final.len.val ≤ capacity.val)
    apply returns_admissible
  · intro recur ih index cursor final bounded decoded
    dsimp only at decoded
    split at decoded
    · rw [finish_preserves_index decoded]
      exact ⟨Nat.le_refl _, bounded⟩
    · obtain ⟨⟨stepped, next⟩, stepResult, rest⟩ := (bind_returns _ _ _).mp decoded
      dsimp only [uncurry] at rest
      cases stepped with
      | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      | Ok following =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
        have ⟨monotone, within⟩ : index.len.val ≤ next.len.val ∧ next.len.val ≤ capacity.val := by
          rcases step_node_progress stepResult with same | ⟨advanced, within⟩
          · simp [same, bounded]
          · exact ⟨by omega, within⟩
        obtain ⟨remaining, within⟩ := ih next following final within rest
        exact ⟨Nat.le_trans monotone remaining, within⟩

/-- The decoder skips the leading whitespace, reads the root, installs it in
an empty index and enters it before running the outer loop. -/
theorem decode_initial_stages {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling} {final : parse.Index capacity}
    (decoded : parse.decode capacity input limits spelling = ok (.Ok final)) :
    ∃ start root slot index cursor,
      parse.skip input 0#usize spelling = ok (.Ok start) ∧
      parse.value input start 0#usize limits spelling = ok (.Ok root) ∧
      parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
        ok (.Ok slot, index) ∧
      parse.enter 0#usize root 0#usize = ok cursor ∧
      parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
        limits.string_bytes_max spelling index cursor = ok (.Ok final) := by
  unfold parse.decode at decoded
  dsimp only at decoded
  split at decoded
  · exact (failed_not_success decoded).elim
  · obtain ⟨skipped, skippedRead, decoded⟩ := (bind_returns _ _ _).mp decoded
    cases skipped with
    | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
    | Ok start =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
      obtain ⟨parsed, valueRead, decoded⟩ := (bind_returns _ _ _).mp decoded
      cases parsed with
      | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
      | Ok root =>
        simp only [bind_ok] at decoded
        obtain ⟨⟨pushed, index⟩, push, decoded⟩ := (bind_returns _ _ _).mp decoded
        dsimp only [uncurry] at decoded
        cases pushed with
        | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
        | Ok slot =>
          simp only [bind_ok] at decoded
          obtain ⟨cursor, enter, loop⟩ := (bind_returns _ _ _).mp decoded
          exact ⟨start, root, slot, index, cursor, skippedRead, valueRead, push, enter, loop⟩

/-- A successful parse contains a root and stays within the fixed node capacity
in either spelling mode. -/
theorem decode_node_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling} {final : parse.Index capacity}
    (decoded : parse.decode capacity input limits spelling = ok (.Ok final)) :
    1 ≤ final.len.val ∧ final.len.val ≤ capacity.val := by
  obtain ⟨_, _, _, index, cursor, _, _, pushed, _, loop⟩ := decode_initial_stages decoded
  obtain ⟨count, within⟩ := pushed_node_bound pushed
  have result := decode_loop_node_bound input limits spelling index cursor final within loop
  simpa [count] using result

/-- A public decode uses the same source, limits and index as the internal
parse represented by its returned document. -/
theorem document_parse_result {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits spelling = ok (.Ok document)) :
    document.input = input ∧ document.limits = limits ∧
      parse.decode capacity input limits spelling = ok (.Ok document.index) := by
  unfold decode_with at decoded
  obtain ⟨parsed, parseResult, decoded⟩ := (bind_returns _ _ _).mp decoded
  cases parsed with
  | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
  | Ok final =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
      rw [← core.result.Result.Ok.inj (ok_injective decoded)]
      exact ⟨rfl, rfl, parseResult⟩

/-- Either public decoding mode produces an index with an occupied root and
at most the configured number of occupied slots. -/
theorem document_node_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits spelling = ok (.Ok document)) :
    1 ≤ document.index.len.val ∧ document.index.len.val ≤ capacity.val :=
  decode_node_bound (document_parse_result decoded).2.2

end JsonProtoSpec.Runtime
