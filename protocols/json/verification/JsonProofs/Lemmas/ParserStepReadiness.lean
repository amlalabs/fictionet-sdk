module

public import JsonProofs.Lemmas.ParserSourceReadiness
public import JsonProofs.Lemmas.ParserChildTotal
public import JsonProofs.Lemmas.Runtime

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

theorem object_prefix_ready {input : Slice U8} {mode : Spelling} {limits : fictionet_proto_json.Limits}
    {parent : Node} {position quoted separator afterColon start : Usize}
    (object : parent.kind = .Object) (room : parent.members.val < limits.object_members_max.val)
    (quotedName : parse.string input position limits mode = ok (.Ok quoted))
    (beforeColon : parse.skip input quoted mode = ok (.Ok separator))
    (colon : parse.byte input separator = ok 58#u8) (advanced : separator + 1#usize = ok afterColon)
    (afterName : parse.skip input afterColon mode = ok (.Ok start)) :
    parse.child_prefix input parent position limits mode = ok (.Ok (start, ⟨position, quoted⟩)) := by
  have notFull : parent.members ≠ limits.object_members_max := fun same => by
    rw [same] at room
    exact (Nat.lt_irrefl _ room)
  simp [parse.child_prefix, object, notFull, quotedName, beforeColon, colon, advanced, afterName,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem array_prefix_ready {input : Slice U8} {mode : Spelling} {limits : fictionet_proto_json.Limits}
    {parent : Node} {position : Usize} (array : parent.kind = .Array) :
    parse.child_prefix input parent position limits mode = ok (.Ok (position, parse.NO_NAME)) := by
  simp [parse.child_prefix, array]

theorem step_child_ready {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {cursor following : parse.Cursor}
    {position : Usize} {parent : Node} {kind : ContainerKind} {byte : U8}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : readNode index cursor.parent = ok parent) (container : parent.kind = kind.parserKind)
    (read : parse.byte input position = ok byte) (childStarts : byte ≠ kind.closeByte)
    (phase : cursor.phase ≠ .After)
    (child : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
    parse.Index.step index input cursor limits mode = ok (.Ok following, next) := by
  change Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent at parentRead
  cases kind <;>
    simp only [ContainerKind.parserKind, ContainerKind.closeByte] at container childStarts <;>
    simp only [parse.Index.step, skipped, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parentRead,
      container, read, ite_eq_right childStarts] <;>
    cases current : cursor.phase <;> first | exact child | exact (phase current).elim

theorem step_comma_ready {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {cursor : parse.Cursor}
    {position next : Usize} {parent : Node} {kind : ContainerKind}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : readNode index cursor.parent = ok parent) (container : parent.kind = kind.parserKind)
    (read : parse.byte input position = ok 44#u8) (phase : cursor.phase = .After)
    (advanced : position + 1#usize = ok next) :
    parse.Index.step index input cursor limits mode =
      ok (.Ok {cursor with position := next, phase := .Next}, index) := by
  change Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent at parentRead
  cases kind <;>
    simp only [ContainerKind.parserKind] at container <;>
    simp [parse.Index.step, skipped, parentRead, container, read, phase, advanced,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem step_close_ready {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {cursor : parse.Cursor}
    {position next : Usize} {parent : Node} {kind : ContainerKind}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : readNode index cursor.parent = ok parent) (container : parent.kind = kind.parserKind)
    (read : parse.byte input position = ok kind.closeByte) (phase : cursor.phase ≠ .Next)
    (advanced : position + 1#usize = ok next) (positive : 0 < cursor.depth.val) :
    ∃ following closed, parse.Index.step index input cursor limits mode = ok (.Ok following, closed) ∧
      following.position = next ∧ following.parent = parent.parent ∧ following.phase = .After ∧
      following.depth.val + 1 = cursor.depth.val ∧ closed.len = index.len ∧
      parse.Index.close index cursor position = ok (.Ok following, closed) := by
  change Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent at parentRead
  obtain ⟨depth, decreased, depthVal, _⟩ := ok_value
    (Usize.sub_spec (x := cursor.depth) (y := 1#usize) (by scalar_tac))
  let updated := {parent with span := {parent.span with «end» := next}}
  let closed := {index with nodes := Aeneas.Std.Array.set index.nodes cursor.parent updated}
  let following : parse.Cursor := ⟨parent.parent, next, depth, .After⟩
  have closing : parse.Index.close index cursor position = ok (.Ok following, closed) := by
    unfold parse.Index.close
    cases current : cursor.phase <;>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
      try exact (phase current).elim
    all_goals
      rw [advanced, bind_ok, mutable_lookup index.nodes cursor.parent parent parentRead, bind_ok]
      dsimp only [uncurry]
      rw [show Aeneas.Std.Array.index_usize closed.nodes cursor.parent = ok updated from
        lookup_set_same parentRead updated, bind_ok, decreased, bind_ok]
  refine ⟨following, closed, ?_, rfl, rfl, rfl, ?_, rfl, closing⟩
  · cases kind <;>
      simp only [ContainerKind.parserKind, ContainerKind.closeByte] at container read <;>
      simp [parse.Index.step, skipped, parentRead, container, read, closing,
        core.result.Result.Insts.CoreOpsTry.branch]
  · change depth.val + 1 = cursor.depth.val
    change depth.val = cursor.depth.val - 1 at depthVal
    omega

theorem ParserSteps.append {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {first middle final : parse.Index capacity} {start saved ending : parse.Cursor}
    (before : ParserSteps input limits mode first start firstSteps middle saved)
    (after : ParserSteps input limits mode middle saved laterSteps final ending) :
    ParserSteps input limits mode first start (firstSteps + laterSteps) final ending := by
  induction before with
  | stopped => simpa only [Nat.zero_add] using after
  | continued active stepped _ ih =>
    simpa only [Nat.add_right_comm] using ParserSteps.continued active stepped (ih after)

/-- A finite machine trace with a complete finish is sufficient for the
translated decode loop to return the trace's final index. -/
theorem ParserSteps.decode_loop_ready {capacity : Usize} {input : Slice U8} {index final : parse.Index capacity}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {cursor ending : parse.Cursor}
    (trace : ParserSteps input limits mode index cursor count final ending)
    (completed : ending.parent = NO_NODE)
    (skipped : parse.skip input ending.position mode = ok (.Ok (Slice.len input))) :
    parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max limits.string_bytes_max
      mode index cursor = ok (.Ok final) := by
  induction trace with
  | stopped =>
    rw [parse.decode_loop, ite_eq_left completed, finish_requires_end _ _ _ _ _ skipped, ite_eq_left rfl]
  | continued running stepped _ ih =>
    rw [parse.decode_loop, ite_eq_right running, stepped, bind_ok]
    dsimp only [uncurry]
    simpa [core.result.Result.Insts.CoreOpsTry.branch] using ih completed skipped

/-- Install the parsed root, execute a finite successful trace, and return
the decoded index with the original source and configuration. -/
theorem decode_trace_ready {capacity : Usize} {input : Slice U8}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {start : Usize} {root : Node}
    {initial final : parse.Index capacity} {cursor ending : parse.Cursor}
    (inputRoom : input.length ≤ limits.input_bytes_max.val)
    (leading : parse.skip input 0#usize mode = ok (.Ok start))
    (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
    (reserved : parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
      ok (.Ok 0#usize, initial))
    (entered : parse.enter 0#usize root 0#usize = ok cursor)
    (trace : ParserSteps input limits mode initial cursor count final ending)
    (completed : ending.parent = NO_NODE)
    (trailing : parse.skip input ending.position mode = ok (.Ok (Slice.len input))) :
    decode_with capacity input limits mode = ok (.Ok ⟨input, final, limits⟩) := by
  have within : ¬ Slice.len input > limits.input_bytes_max := by
    simpa only [UScalar.lt_equiv, Slice.len_val, not_lt] using inputRoom
  have loop := trace.decode_loop_ready completed trailing
  have decoded : parse.decode capacity input limits mode = ok (.Ok final) := by
    unfold parse.decode
    simp [within, leading, parsed, reserved, uncurry, entered, loop, core.result.Result.Insts.CoreOpsTry.branch]
  simp [decode_with, decoded, core.result.Result.Insts.CoreOpsTry.branch]

end JsonProtoSpec.Runtime
