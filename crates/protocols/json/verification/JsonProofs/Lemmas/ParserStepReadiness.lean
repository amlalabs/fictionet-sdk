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
    parse.child_prefix input parent position limits mode = ok (.Ok (start, Span.mk position quoted)) := by
  have notFull : parent.members ≠ limits.object_members_max := fun same => by
    rw [same] at room
    exact (Nat.lt_irrefl _ room)
  exact child_prefix_object_ready object notFull quotedName beforeColon colon advanced afterName

theorem array_prefix_ready {input : Slice U8} {mode : Spelling} {limits : fictionet_proto_json.Limits}
    {parent : Node} {position : Usize} (array : parent.kind = .Array) :
    parse.child_prefix input parent position limits mode = ok (.Ok (position, parse.NO_NAME)) :=
  child_prefix_non_object input parent position limits mode (by simp [array])

private theorem closeDelimiter_of_parserKind {parent : Node} {kind : ContainerKind}
    (container : parent.kind = kind.parserKind) :
    closeDelimiter parent.kind = kind.closeByte := by
  cases kind <;> simp [ContainerKind.parserKind, ContainerKind.closeByte, closeDelimiter, container]

theorem step_child_ready {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {cursor following : parse.Cursor}
    {position : Usize} {parent : Node} {kind : ContainerKind} {byte : U8}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : readNode index cursor.parent = ok parent) (container : parent.kind = kind.parserKind)
    (read : parse.byte input position = ok byte) (childStarts : byte ≠ kind.closeByte)
    (phase : cursor.phase ≠ .After)
    (child : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
    parse.Index.step index input cursor limits mode = ok (.Ok following, next) := by
  have phaseOk : cursor.phase = .First ∨ cursor.phase = .Next := by
    cases h : cursor.phase with
    | First => exact Or.inl rfl
    | Next => exact Or.inr rfl
    | After => exact (phase h).elim
  rw [step_child_eq skipped parentRead read ((closeDelimiter_of_parserKind container).symm ▸ childStarts) phaseOk]
  exact child

theorem step_comma_ready {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {cursor : parse.Cursor}
    {position next : Usize} {parent : Node} {kind : ContainerKind}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : readNode index cursor.parent = ok parent) (_container : parent.kind = kind.parserKind)
    (read : parse.byte input position = ok 44#u8) (phase : cursor.phase = .After)
    (advanced : position + 1#usize = ok next) :
    parse.Index.step index input cursor limits mode =
      ok (.Ok {cursor with position := next, phase := .Next}, index) :=
  step_comma_eq skipped parentRead read phase advanced

/-- Result of a ready container close step. -/
structure StepCloseReady {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (mode : Spelling) (limits : fictionet_proto_json.Limits) (cursor : parse.Cursor)
    (position next : Usize) (parent : Node) where
  following : parse.Cursor
  closed : parse.Index capacity
  stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, closed)
  position_eq : following.position = next
  parent_eq : following.parent = parent.parent
  phase_eq : following.phase = .After
  depth_eq : following.depth.val + 1 = cursor.depth.val
  len_eq : closed.len = index.len
  close_eval : parse.Index.close index cursor position = ok (.Ok following, closed)

theorem step_close_ready {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {cursor : parse.Cursor}
    {position next : Usize} {parent : Node} {kind : ContainerKind}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : readNode index cursor.parent = ok parent) (container : parent.kind = kind.parserKind)
    (read : parse.byte input position = ok kind.closeByte) (phase : cursor.phase ≠ .Next)
    (advanced : position + 1#usize = ok next) (positive : 0 < cursor.depth.val) :
    Nonempty (StepCloseReady input index mode limits cursor position next parent) := by
  obtain ⟨depth, decreased, depthVal, _⟩ := ok_value
    (Usize.sub_spec (x := cursor.depth) (y := 1#usize) (by scalar_tac))
  let updated := {parent with span := {parent.span with «end» := next}}
  let closed := {index with nodes := Aeneas.Std.Array.set index.nodes cursor.parent updated}
  let following : parse.Cursor := parse.Cursor.mk parent.parent next depth .After
  have closing : parse.Index.close index cursor position = ok (.Ok following, closed) :=
    close_eq_of_ready phase advanced parentRead decreased
  have stepped : parse.Index.step index input cursor limits mode = ok (.Ok following, closed) := by
    rw [step_close_eq skipped parentRead read (closeDelimiter_of_parserKind container).symm]
    exact closing
  exact ⟨{
    following := following
    closed := closed
    stepped := stepped
    position_eq := rfl
    parent_eq := rfl
    phase_eq := rfl
    depth_eq := by
      change depth.val + 1 = cursor.depth.val
      change depth.val = cursor.depth.val - 1 at depthVal
      omega
    len_eq := rfl
    close_eval := closing
  }⟩

theorem ParserSteps.append {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {first middle final : parse.Index capacity} {start saved ending : parse.Cursor}
    (before : ParserSteps input limits mode first start firstSteps middle saved)
    (after : ParserSteps input limits mode middle saved laterSteps final ending) :
    ParserSteps input limits mode first start (firstSteps + laterSteps) final ending := by
  induction before with
  | stopped => simpa only [Nat.zero_add] using after
  | continued active stepped _ ih =>
    simpa only [Nat.add_right_comm] using ParserSteps.continued active stepped (ih after)

/-- A finite machine trace with a complete finish builds a `DecodeLoopTrace`
returning the trace's final index. -/
theorem ParserSteps.decode_loop_trace_ready {capacity : Usize} {input : Slice U8}
    {index final : parse.Index capacity} {mode : Spelling} {limits : fictionet_proto_json.Limits}
    {cursor ending : parse.Cursor}
    (trace : ParserSteps input limits mode index cursor count final ending)
    (completed : ending.parent = NO_NODE)
    (skipped : parse.skip input ending.position mode = ok (.Ok (Slice.len input))) :
    DecodeLoopTrace input limits mode index cursor (.Ok final) := by
  induction trace with
  | stopped =>
    exact .done completed ((finish_ok_iff input _ _ _ mode).mpr ⟨rfl, skipped⟩)
  | continued running stepped _ ih =>
    exact .step_ok running stepped (ih completed skipped)

/-- Install the parsed root, execute a finite successful trace, and return
the decoded index with the original source and configuration. -/
theorem decode_trace_ready {capacity : Usize} {input : Slice U8}
    {mode : Spelling} {limits : fictionet_proto_json.Limits} {start : Usize} {root : Node}
    {initial final : parse.Index capacity} {cursor ending : parse.Cursor}
    (inputRoom : input.length ≤ limits.input_bytes_max.val)
    (leading : parse.skip input 0#usize mode = ok (.Ok start))
    (parsed : parse.value input start 0#usize limits mode = ok (.Ok root))
    (reserved : parse.Index.push (emptyIndex capacity) root = ok (.Ok 0#usize, initial))
    (entered : parse.enter 0#usize root 0#usize = ok cursor)
    (trace : ParserSteps input limits mode initial cursor count final ending)
    (completed : ending.parent = NO_NODE)
    (trailing : parse.skip input ending.position mode = ok (.Ok (Slice.len input))) :
    decode_with capacity input limits mode = ok (.Ok (Document.mk input final limits)) := by
  have loopTrace := trace.decode_loop_trace_ready completed trailing
  have decoded : parse.decode capacity input limits mode = ok (.Ok final) :=
    decode_eq_of_root_trace inputRoom leading parsed reserved entered loopTrace
  exact (decode_with_ok_iff capacity input limits mode (Document.mk input final limits)).mpr
    ⟨final, decoded, rfl⟩

end JsonProtoSpec.Runtime
