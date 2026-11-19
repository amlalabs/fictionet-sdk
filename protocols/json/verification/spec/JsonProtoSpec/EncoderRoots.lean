module

public import JsonProtoSpec.EncoderOpening
public import JsonProtoSpec.EncoderNumberRender
public import JsonProtoSpec.EncoderStringSource
public import JsonProtoSpec.MemberInvariant
import all JsonProtoSpec.Render

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- Completing a scalar document finishes immediately after reserving its
root. The public document retains the freshly installed node at slot zero. -/
theorem decoded_scalar_root {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity} {start : Usize} {root : Node}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (skipped : parse.skip input 0#usize mode = ok (.Ok start))
    (read : parse.value input start 0#usize limits mode = ok (.Ok root))
    (noObject : root.kind ≠ .Object) (noArray : root.kind ≠ .Array) :
    document.input = input ∧ document.limits = limits ∧
    Std.Array.index_usize document.index.nodes 0#usize = ok root ∧
    root.first = NO_NODE ∧ root.next = NO_NODE ∧ root.parent = NO_NODE ∧
    root.name.end = root.name.start := by
  obtain ⟨sameInput, sameLimits, parsed⟩ := document_parse_result decoded
  obtain ⟨initial, node, slot, index, cursor, skip, parsedRoot, push, enter, loop⟩ :=
    decode_initial_stages parsed
  have startEq := core.result.Result.Ok.inj (Result.ok_injective (skip.symm.trans skipped))
  subst initial
  have rootEq := core.result.Result.Ok.inj (Result.ok_injective (parsedRoot.symm.trans read))
  subst node
  have fields := (value_progress read).1
  have links : root.first = NO_NODE ∧ root.next = NO_NODE ∧ root.parent = NO_NODE ∧
      root.name.end = root.name.start := by
    rw [fields]
    simp [Node.EMPTY]
  have parent : cursor.parent = NO_NODE := by
    cases kind : root.kind <;> try contradiction
    all_goals
      simp [parse.enter, kind] at enter
      subst cursor
      exact links.2.2.1
  rw [parse.decode_loop, ite_eq_left parent] at loop
  have final := finish_preserves_index loop
  obtain ⟨slotEq, _, _, located, _⟩ := push_reads push
  change slot = 0#usize at slotEq
  subst slot
  refine ⟨sameInput, sameLimits, ?_, links⟩
  rw [final]
  exact located

private theorem number_value_scan {input : Slice U8} {start ending depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (accepted : parse.value_end input start .Number depth limits mode = ok (.Ok ending)) :
    ∃ number, lex.scan_number input start = ok (.Ok number) ∧ number.end = ending := by
  unfold parse.value_end at accepted
  obtain ⟨scanned, read, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases scanned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok number =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    obtain ⟨spelling, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases mode <;> cases spelling <;>
      simp [parse.check_spelling,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    all_goals exact ⟨number, read, accepted⟩

/-- A decoded root number encodes to the independent serializer's bytes
for the exact decimal that was scanned, in either decoding mode. -/
theorem encode_decoded_number_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {start : Usize} {node : Node}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (skipped : parse.skip input 0#usize mode = ok (.Ok start))
    (read : parse.value input start 0#usize limits mode = ok (.Ok node))
    (kind : node.kind = .Number) :
    ∃ (decimal : Decimal) (payload : List U8), decimal.interoperable = true ∧
      payload.map (fun byte => UInt8.ofNat byte.val) =
        (renderValue (.number decimal)).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length → DocumentEmits document output payload := by
  obtain ⟨sameInput, sameLimits, lookup, childless, siblingless, parentless, nameless⟩ :=
    decoded_scalar_root decoded skipped read (by simp [kind]) (by simp [kind])
  have valueEnd := value_end_read read
  rw [kind] at valueEnd
  obtain ⟨number, scanned, _⟩ := number_value_scan valueEnd
  have sourceStart : node.span.start = start := congrArg (fun node => node.span.start) (value_progress read).1
  obtain ⟨decimal, payload, interoperable, emits, matchesRenderer⟩ := emit_scanned_decimal scanned
  refine ⟨decimal, payload, interoperable, by simpa [renderValue] using matchesRenderer, ?_⟩
  intro output limit room
  have opening : OpensWith document.input node payload := by
    rw [sameInput]
    have exactOpening := open_emission input (fun _ => []) (fun _ => payload) node
      (by simp [nameless]) (by simp [kind]) (fun _ => ⟨number, by simpa [sourceStart] using scanned, emits⟩)
      (by simp [kind])
    simpa [openingBytes, kind, nameless] using exactOpening
  have close : closeBytes node.kind = [] := by simp [kind, closeBytes]
  simpa [DocumentEmits, close] using document_encode_leaf document output node payload lookup childless
    siblingless parentless opening (by simpa [close, sameLimits] using limit) (by simpa [close] using room)

private theorem read_literal_span (input literal : Slice U8) (span : Span)
    (valid : span.start.val ≤ input.length)
    (read : parse.literal input span.start literal = ok (.Ok span.end)) :
    spanBytes input span = literal.val := by
  have checked := literal_spec input literal span.start valid
  rw [read, WP.spec_ok] at checked
  obtain ⟨ending, _, matched⟩ := checked
  have size : span.end.val - span.start.val = literal.length := by omega
  apply List.ext_getElem?
  intro offset
  rw [spanBytes, size]
  by_cases inside : offset < literal.length
  · rw [List.getElem?_take_of_lt inside, List.getElem?_drop]
    exact matched offset (Nat.zero_le _) inside
  · have afterTaken : ((input.val.drop span.start.val).take literal.length).length ≤ offset := by
      simp only [List.length_take]
      exact (Nat.min_le_left _ _).trans (Nat.le_of_not_gt inside)
    rw [List.getElem?_eq_none afterTaken, List.getElem?_eq_none (Nat.le_of_not_gt inside)]

/-- Decoded null and Boolean roots retain the exact independent literal
spelling, including the caller's suffix when re-encoded. -/
theorem encode_decoded_literal_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {start : Usize} {node : Node}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (skipped : parse.skip input 0#usize mode = ok (.Ok start))
    (read : parse.value input start 0#usize limits mode = ok (.Ok node))
    (literal : node.kind = .Null ∨ node.kind = .False ∨ node.kind = .True) :
    ∃ (value : Value) (payload : List U8),
      payload.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length → DocumentEmits document output payload := by
  have noObject : node.kind ≠ .Object := by rcases literal with kind | kind | kind <;> simp [kind]
  have noArray : node.kind ≠ .Array := by rcases literal with kind | kind | kind <;> simp [kind]
  obtain ⟨sameInput, sameLimits, lookup, childless, siblingless, parentless, nameless⟩ :=
    decoded_scalar_root decoded skipped read noObject noArray
  have ⟨fields, progress, bounded⟩ := value_progress read
  have sourceStart : node.span.start = start := congrArg (fun node => node.span.start) fields
  have valueEnd := value_end_read read
  rw [← sourceStart] at valueEnd progress
  have expected : ∃ (value : Value) (wire : Slice U8),
      parse.literal input node.span.start wire = ok (.Ok node.span.end) ∧
      wire.val.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar := by
    rcases literal with kind | kind | kind
    · refine ⟨.null, Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
        [110#u8, 117#u8, 108#u8, 108#u8]), ?_, by rw [renderValue]; rfl⟩
      simpa [parse.value_end, kind, lift] using valueEnd
    · refine ⟨.boolean false, Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 5#usize
        [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]), ?_, by rw [renderValue]; rfl⟩
      simpa [parse.value_end, kind, lift] using valueEnd
    · refine ⟨.boolean true, Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
        [116#u8, 114#u8, 117#u8, 101#u8]), ?_, by rw [renderValue]; rfl⟩
      simpa [parse.value_end, kind, lift] using valueEnd
  obtain ⟨value, wire, accepted, matchRenderer⟩ := expected
  have exactSpan := read_literal_span input wire node.span (by omega) accepted
  refine ⟨value, wire.val, matchRenderer, ?_⟩
  intro output limit room
  have opening : OpensWith document.input node wire.val := by
    rw [sameInput]
    have exactOpening := open_emission input (fun _ => []) (fun _ => []) node (by simp [nameless])
      (by rcases literal with kind | kind | kind <;> simp [kind])
      (by rcases literal with kind | kind | kind <;> simp [kind])
      (fun _ => ⟨Nat.le_of_lt progress, bounded⟩)
    rcases literal with kind | kind | kind <;>
      simpa [openingBytes, kind, nameless, exactSpan] using exactOpening
  have close : closeBytes node.kind = [] := by rcases literal with kind | kind | kind <;> simp [kind, closeBytes]
  simpa [DocumentEmits, close] using document_encode_leaf document output node wire.val lookup childless
    siblingless parentless opening (by simpa [close, sameLimits] using limit) (by simpa [close] using room)

/-- A decoded root string encodes to the independent rendering of its
decoded scalars. -/
theorem encode_decoded_string_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {start : Usize} {node : Node}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (skipped : parse.skip input 0#usize mode = ok (.Ok start))
    (read : parse.value input start 0#usize limits mode = ok (.Ok node))
    (kind : node.kind = .String) :
    ∃ (chars : List Char) (payload : List U8),
      payload.map (fun byte => UInt8.ofNat byte.val) =
        (renderValue (.string chars)).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length → DocumentEmits document output payload := by
  obtain ⟨sameInput, sameLimits, lookup, childless, siblingless, parentless, nameless⟩ :=
    decoded_scalar_root decoded skipped read (by simp [kind]) (by simp [kind])
  have valueEnd := value_end_read read
  have sourceStart : node.span.start = start := congrArg (fun node => node.span.start) (value_progress read).1
  rw [kind, ← sourceStart] at valueEnd
  have string : parse.string input node.span.start limits mode = ok (.Ok node.span.end) := valueEnd
  obtain ⟨_, _, spelling, quoted, _⟩ := string_progress string
  obtain ⟨first, codes, size, _, firstRead, body, _⟩ := quoted
  obtain ⟨chars, payload, _, emits, matchesRenderer⟩ := emit_scanned_string_render firstRead body
  refine ⟨chars, payload, by simpa [renderValue] using matchesRenderer, ?_⟩
  intro output limit room
  have opening : OpensWith document.input node payload := by
    rw [sameInput]
    have exactOpening := open_emission input (fun _ => payload) (fun _ => []) node
      (by simp [nameless]) (fun _ => emits) (by simp [kind]) (by simp [kind])
    simpa [openingBytes, kind, nameless] using exactOpening
  have close : closeBytes node.kind = [] := by simp [kind, closeBytes]
  simpa [DocumentEmits, close] using document_encode_leaf document output node payload lookup childless
    siblingless parentless opening (by simpa [close, sameLimits] using limit) (by simpa [close] using room)

/-- A childless array or object at the index root emits exactly the
independent empty-container spelling. -/
theorem encode_empty_container_root {capacity : Usize} (document : fictionet_proto_json.Document capacity)
    (node : Node) (lookup : Std.Array.index_usize document.index.nodes 0#usize = ok node)
    (childless : node.first = NO_NODE) (siblingless : node.next = NO_NODE)
    (parentless : node.parent = NO_NODE) (nameless : node.name.end = node.name.start)
    (container : node.kind = .Array ∨ node.kind = .Object) :
    ∃ (value : Value) (payload : List U8),
      payload.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, 2 ≤ document.limits.input_bytes_max.val →
        2 ≤ output.length → DocumentEmits document output payload := by
  have openNode := open_emission document.input (fun _ => []) (fun _ => []) node
    (by simp [nameless]) (by rcases container with kind | kind <;> simp [kind])
    (by rcases container with kind | kind <;> simp [kind])
    (by rcases container with kind | kind <;> simp [kind])
  rcases container with kind | kind
  · have opening : OpensWith document.input node [91#u8] := by
      simpa [openingBytes, kind, nameless] using openNode
    refine ⟨.array [], [91#u8, 93#u8], ?_, ?_⟩
    · simp [renderValue, renderItems, List.intercalate]
      rfl
    · intro output limit room
      simpa [DocumentEmits, closeBytes, kind] using document_encode_leaf document output node
        [91#u8] lookup childless siblingless parentless opening
        (by simpa [closeBytes, kind] using limit) (by simpa [closeBytes, kind] using room)
  · have opening : OpensWith document.input node [123#u8] := by
      simpa [openingBytes, kind, nameless] using openNode
    refine ⟨.object [], [123#u8, 125#u8], ?_, ?_⟩
    · simp [renderValue, renderMembers, List.intercalate]
      rfl
    · intro output limit room
      simpa [DocumentEmits, closeBytes, kind] using document_encode_leaf document output node
        [123#u8] lookup childless siblingless parentless opening
        (by simpa [closeBytes, kind] using limit) (by simpa [closeBytes, kind] using room)

end JsonProtoSpec.Runtime
