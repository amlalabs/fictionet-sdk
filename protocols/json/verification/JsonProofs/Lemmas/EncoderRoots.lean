module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.EncoderOpening
public import JsonProofs.Lemmas.EncoderNumberRender
public import JsonProofs.Lemmas.EncoderStringSource
public import JsonProofs.Lemmas.MemberInvariant
import all JsonProofs.Lemmas.Render

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- Root node properties guaranteed when a scalar document finishes decoding. -/
structure DecodedScalarRoot {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document capacity) (root : Node) : Prop where
  same_input : document.input = input
  same_limits : document.limits = limits
  lookup : Std.Array.index_usize document.index.nodes 0#usize = ok root
  childless : root.first = NO_NODE
  siblingless : root.next = NO_NODE
  parentless : root.parent = NO_NODE
  nameless : root.name.end = root.name.start

/-- Completing a scalar document finishes immediately after reserving its
root. The public document retains the freshly installed node at slot zero. -/
theorem decoded_scalar_root {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity} {start : Usize} {root : Node}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (skipped : parse.skip input 0#usize mode = ok (.Ok start))
    (read : parse.value input start 0#usize limits mode = ok (.Ok root))
    (noObject : root.kind ≠ .Object) (noArray : root.kind ≠ .Array) :
    DecodedScalarRoot input limits document root := by
  obtain ⟨sameInput, sameLimits, parsed⟩ := document_parse_result decoded
  obtain ⟨rootSt⟩ := decode_initial_stages parsed
  have startEq := core.result.Result.Ok.inj (Result.ok_injective (rootSt.skipped.symm.trans skipped))
  have rootEq := core.result.Result.Ok.inj (Result.ok_injective ((startEq ▸ rootSt.parsed).symm.trans read))
  have fields := (value_progress read).1
  have childless : root.first = NO_NODE := by rw [fields]; exact Node_EMPTY_first
  have siblingless : root.next = NO_NODE := by rw [fields]; exact Node_EMPTY_next
  have parentless : root.parent = NO_NODE := by rw [fields]; exact Node_EMPTY_parent
  have nameless : root.name.end = root.name.start := by
    rw [fields]
    exact Node_EMPTY_name_end.trans Node_EMPTY_name_start.symm
  have entered := rootEq ▸ rootSt.entered
  rw [enter_eq_enter_parts, enter_parts_scalar_eq noObject noArray] at entered
  have parent : rootSt.cursor.parent = NO_NODE :=
    (congrArg parse.Cursor.parent (ok_injective entered)).symm.trans parentless
  have final : document.index = rootSt.index := by
    cases rootSt.trace with
    | done _ finished => exact finish_preserves_index finished
    | step_ok running _ _ => exact (running parent).elim
  have pr := push_reads (rootEq ▸ rootSt.pushed)
  have slotEq : rootSt.slot = 0#usize := pr.slot_eq
  exact {
    same_input := sameInput
    same_limits := sameLimits
    lookup := by rw [final]; exact slotEq ▸ pr.read_new
    childless := childless
    siblingless := siblingless
    parentless := parentless
    nameless := nameless
  }

/-- Witness that a decoded root number renders to its interoperable decimal bytes. -/
structure DecodedNumberRootEmission {capacity : Usize}
    (limits : fictionet_proto_json.Limits) (document : fictionet_proto_json.Document capacity) where
  decimal : Decimal
  payload : List U8
  interoperable : decimal.interoperable = true
  rendered : payload.map (fun byte => UInt8.ofNat byte.val) =
    (renderValue (.number decimal)).flatMap String.utf8EncodeChar
  emits : ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
    payload.length ≤ output.length → DocumentEmits document output payload

/-- A decoded root number encodes to the independent serializer's bytes
for the exact decimal that was scanned, in either decoding mode. -/
theorem encode_decoded_number_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {start : Usize} {node : Node}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (skipped : parse.skip input 0#usize mode = ok (.Ok start))
    (read : parse.value input start 0#usize limits mode = ok (.Ok node))
    (kind : node.kind = .Number) :
    Nonempty (DecodedNumberRootEmission limits document) := by
  have sr := decoded_scalar_root decoded skipped read (by simp [kind]) (by simp [kind])
  have valueEnd := value_end_read read
  rw [kind] at valueEnd
  obtain ⟨number, scanned, _⟩ := number_value_scan valueEnd
  have sourceStart : node.span.start = start := congrArg (fun node => node.span.start) (value_progress read).1
  obtain ⟨decimal, payload, em⟩ := emit_scanned_decimal scanned
  refine ⟨{ decimal := decimal
            payload := payload
            interoperable := em.interoperable
            rendered := by simpa [renderValue] using em.rendered
            emits := ?_ }⟩
  intro output limit room
  have opening : OpensWith document.input node payload := by
    rw [sr.same_input]
    have exactOpening := open_emission input (fun _ => []) (fun _ => payload) node
      (by simp [sr.nameless]) (by simp [kind]) (fun _ => ⟨number, by simpa [sourceStart] using scanned, em.emits⟩)
      (by simp [kind])
    simpa [openingBytes, kind, sr.nameless] using exactOpening
  have close : closeBytes node.kind = [] := by simp [kind, closeBytes]
  simpa [DocumentEmits, close] using document_encode_leaf document output node payload sr.lookup sr.childless
    sr.siblingless sr.parentless opening (by simpa [close, sr.same_limits] using limit) (by simpa [close] using room)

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
  have sr := decoded_scalar_root decoded skipped read noObject noArray
  have ⟨fields, progress, bounded⟩ := value_progress read
  have sourceStart : node.span.start = start := congrArg (fun node => node.span.start) fields
  have valueEnd := value_end_read read
  rw [← sourceStart] at valueEnd progress
  have expected : ∃ (value : Value) (wire : Slice U8),
      parse.literal input node.span.start wire = ok (.Ok node.span.end) ∧
      wire.val.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar := by
    rcases literal with kind | kind | kind
    · refine ⟨.null, nullSlice, ?_, by rw [renderValue]; rfl⟩
      rw [kind, value_end_null_eq] at valueEnd
      exact valueEnd
    · refine ⟨.boolean false, falseSlice, ?_, by rw [renderValue]; rfl⟩
      rw [kind, value_end_false_eq] at valueEnd
      exact valueEnd
    · refine ⟨.boolean true, trueSlice, ?_, by rw [renderValue]; rfl⟩
      rw [kind, value_end_true_eq] at valueEnd
      exact valueEnd
  obtain ⟨value, wire, accepted, matchRenderer⟩ := expected
  have exactSpan := read_literal_span input wire node.span (by omega) accepted
  refine ⟨value, wire.val, matchRenderer, ?_⟩
  intro output limit room
  have opening : OpensWith document.input node wire.val := by
    rw [sr.same_input]
    have exactOpening := open_emission input (fun _ => []) (fun _ => []) node (by simp [sr.nameless])
      (by rcases literal with kind | kind | kind <;> simp [kind])
      (by rcases literal with kind | kind | kind <;> simp [kind])
      (fun _ => ⟨Nat.le_of_lt progress, bounded⟩)
    rcases literal with kind | kind | kind <;>
      simpa [openingBytes, kind, sr.nameless, exactSpan] using exactOpening
  have close : closeBytes node.kind = [] := by rcases literal with kind | kind | kind <;> simp [kind, closeBytes]
  simpa [DocumentEmits, close] using document_encode_leaf document output node wire.val sr.lookup sr.childless
    sr.siblingless sr.parentless opening (by simpa [close, sr.same_limits] using limit) (by simpa [close] using room)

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
  have sr := decoded_scalar_root decoded skipped read (by simp [kind]) (by simp [kind])
  have valueEnd := value_end_read read
  have sourceStart : node.span.start = start := congrArg (fun node => node.span.start) (value_progress read).1
  rw [kind, ← sourceStart, value_end_string_eq] at valueEnd
  obtain ⟨_, ⟨quoted⟩, _⟩ := (string_progress valueEnd).2.2
  obtain ⟨chars, payload, em⟩ := emit_scanned_string_render quoted.advance quoted.body
  refine ⟨chars, payload, by simpa [renderValue] using em.rendered, ?_⟩
  intro output limit room
  have opening : OpensWith document.input node payload := by
    rw [sr.same_input]
    have exactOpening := open_emission input (fun _ => payload) (fun _ => []) node
      (by simp [sr.nameless]) (fun _ => em.emits) (by simp [kind]) (by simp [kind])
    simpa [openingBytes, kind, sr.nameless] using exactOpening
  have close : closeBytes node.kind = [] := by simp [kind, closeBytes]
  simpa [DocumentEmits, close] using document_encode_leaf document output node payload sr.lookup sr.childless
    sr.siblingless sr.parentless opening (by simpa [close, sr.same_limits] using limit) (by simpa [close] using room)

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
