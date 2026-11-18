module

public import JsonProtoSpec.EncoderRoots
public import JsonProtoSpec.EncoderIndexedForest
public import JsonProtoSpec.ParserOrigins
public import JsonProtoSpec.ParserProgress
import all JsonProtoSpec.EncoderRoots
import all JsonProtoSpec.ParserProgress
import all JsonProtoSpec.Render

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- The semantic part emitted upon entry to a node. A container emits its
opening delimiter before the traversal visits its children. -/
inductive ValueOpening where
  | object | array | string (value : List Char) | number (value : Decimal)
  | null | boolean (value : Bool)

def ValueOpening.kind : ValueOpening → Kind
  | .object => .Object
  | .array => .Array
  | .string _ => .String
  | .number _ => .Number
  | .null => .Null
  | .boolean false => .False
  | .boolean true => .True

def ValueOpening.render : ValueOpening → List Char
  | .object => ['{']
  | .array => ['[']
  | .string value => renderString value
  | .number value => renderDecimal value
  | .null => renderValue .null
  | .boolean value => renderValue (.boolean value)

def renderMemberPrefix : Option (List Char) → List Char
  | none => []
  | some label => renderString label ++ [':']

/-- A node's kind and start offset come from its value read. A container's
end offset may change when it closes. Scalar spans stay intact. -/
structure OpeningSource (stored parsed : Node) : Prop where
  kind : stored.kind = parsed.kind
  start : stored.span.start = parsed.span.start
  scalarEnd : stored.kind ≠ .Object → stored.kind ≠ .Array → stored.span.end = parsed.span.end

/-- A name slot either belongs to the root or comes from parsing a child
prefix that ends at this node's value. -/
inductive OpeningPrefix (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (valueStart : Usize) : Span → Prop
  | root : OpeningPrefix input limits mode valueStart parse.NO_NAME
  | child (read : parse.child_prefix input parent position limits mode =
      ok (.Ok (valueStart, span))) : OpeningPrefix input limits mode valueStart span

private def octets (bytes : List U8) : List UInt8 := bytes.map (fun byte => UInt8.ofNat byte.val)

private theorem quoted_payload {input : Slice U8} {span : Span}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (read : parse.string input span.start limits mode = ok (.Ok span.end)) :
    ∃ (chars : List Char) (bytes : List U8) (first : Usize),
      span.start + 1#usize = ok first ∧ NameScalars input first chars ∧
      Emits (encode.string input span) bytes ∧ octets bytes = (renderString chars).flatMap String.utf8EncodeChar := by
  obtain ⟨_, _, _, quoted, _⟩ := string_progress read
  obtain ⟨first, _, _, _, entered, body, _⟩ := quoted
  obtain ⟨chars, bytes, decoded, emitted, rendered⟩ := emit_scanned_string_render entered body
  exact ⟨chars, bytes, first, entered, decoded, emitted, rendered⟩

private theorem prefix_name_source {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start : Usize} {span : Span} (parsedPrefix : OpeningPrefix input limits mode start span) :
    span.start = span.end ∨ (span.end.val < start.val ∧
      parse.string input span.start limits mode = ok (.Ok span.end)) := by
  cases parsedPrefix with
  | root => exact Or.inl (by rw [parse.NO_NAME])
  | @child parent position span read =>
    by_cases object : parent.kind = .Object
    · obtain ⟨positionEq, nameRead, _, separated⟩ := child_prefix_read object read
      exact Or.inr ⟨separated, positionEq.symm ▸ nameRead⟩
    · have nameless : span = parse.NO_NAME := by
        cases kind : parent.kind <;> simp [kind, parse.child_prefix] at read object
        all_goals exact read.2.symm
      exact Or.inl (by rw [nameless, parse.NO_NAME])

private theorem prefix_payload {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {start : Usize} {span : Span}
    (nameSource : span.start = span.end ∨ (span.end.val < start.val ∧
      parse.string input span.start limits mode = ok (.Ok span.end))) :
    ∃ (label : Option (List Char)) (bytes : List U8),
      (label = none ↔ span.end = span.start) ∧
      (∀ chars, label = some chars → ∃ first, span.start + 1#usize = ok first ∧ NameScalars input first chars) ∧
      (span.end ≠ span.start → span.start.val < start.val ∧ Emits (encode.string input span) bytes) ∧
      octets (if span.end = span.start then [] else bytes ++ [58#u8]) =
        (renderMemberPrefix label).flatMap String.utf8EncodeChar := by
  rcases nameSource with empty | ⟨before, nameRead⟩
  · refine ⟨none, [], ?_, by simp, ?_, ?_⟩ <;> simp [empty, octets, renderMemberPrefix]
  · have ⟨nonempty, _, _⟩ := string_progress nameRead
    have named : span.end ≠ span.start := fun same => by rw [same] at nonempty; omega
    obtain ⟨chars, bytes, first, entered, decoded, emitted, rendered⟩ := quoted_payload nameRead
    refine ⟨some chars, bytes, by simp [named], ?_, fun _ => ⟨by omega, emitted⟩, ?_⟩
    · intro other equal
      cases equal
      exact ⟨first, entered, decoded⟩
    · simp only [named, ite_false, renderMemberPrefix, List.flatMap_append, octets, List.map_append]
      simp only [octets] at rendered
      rw [rendered]
      rfl

private def valueOctets (input : Slice U8) (node : Node) (strings numbers : List U8) : List U8 :=
  match node.kind with
  | .Object => [123#u8]
  | .Array => [91#u8]
  | .String => strings
  | .Number => numbers
  | _ => spanBytes input node.span

private structure LocalValueEmission (input : Slice U8) (node : Node) (value : ValueOpening)
    (strings numbers : List U8) : Prop where
  kind : value.kind = node.kind
  stringWriter : node.kind = .String → Emits (encode.string input node.span) strings
  numberWriter : node.kind = .Number → ∃ number,
    lex.scan_number input node.span.start = ok (.Ok number) ∧ Emits (lex.emit_number number input) numbers
  literalBounds : node.kind = .Null ∨ node.kind = .False ∨ node.kind = .True →
    node.span.start.val ≤ node.span.end.val ∧ node.span.end.val ≤ input.length
  rendered : octets (valueOctets input node strings numbers) = value.render.flatMap String.utf8EncodeChar

private theorem value_payload {input : Slice U8} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {start depth : Usize} {parsed node : Node}
    (read : parse.value input start depth limits mode = ok (.Ok parsed))
    (source : OpeningSource node parsed) :
    ∃ value strings numbers, LocalValueEmission input node value strings numbers := by
  have ⟨fields, progress, bounded⟩ := value_progress read
  have storedStart : node.span.start = start := source.start.trans (congrArg (fun n => n.span.start) fields)
  have valueEnd := value_end_read read
  rw [← source.kind] at valueEnd
  rw [← storedStart] at valueEnd progress
  by_cases object : node.kind = .Object
  · refine ⟨.object, [], [], ?_⟩
    refine ⟨by simp [ValueOpening.kind, object], by simp [object], by simp [object], by simp [object], ?_⟩
    simp [valueOctets, object, ValueOpening.render]
    rfl
  by_cases array : node.kind = .Array
  · refine ⟨.array, [], [], ?_⟩
    refine ⟨by simp [ValueOpening.kind, array], by simp [array], by simp [array], by simp [array], ?_⟩
    simp [valueOctets, array, ValueOpening.render]
    rfl
  have ending := source.scalarEnd object array
  rw [← ending] at valueEnd progress bounded
  have span : node.span.start.val ≤ node.span.end.val ∧ node.span.end.val ≤ input.length := ⟨progress.le, bounded⟩
  cases kind : node.kind
  case Object | Array => contradiction
  case String =>
    have string : parse.string input node.span.start limits mode = ok (.Ok node.span.end) := by
      simpa [kind, parse.value_end] using valueEnd
    obtain ⟨chars, bytes, _, _, _, emitted, rendered⟩ := quoted_payload string
    exact ⟨.string chars, bytes, [], ⟨by simp [kind, ValueOpening.kind], fun _ => emitted,
      by simp [kind], fun _ => span, by simpa [kind, valueOctets, ValueOpening.render] using rendered⟩⟩
  case Number =>
    rw [kind] at valueEnd
    obtain ⟨number, scanned, _⟩ := number_value_scan valueEnd
    obtain ⟨decimal, bytes, _, emitted, rendered⟩ := emit_scanned_decimal scanned
    exact ⟨.number decimal, [], bytes, ⟨by simp [kind, ValueOpening.kind], by simp [kind],
      fun _ => ⟨number, scanned, emitted⟩, fun _ => span,
      by simpa [kind, valueOctets, ValueOpening.render, octets] using rendered⟩⟩
  all_goals
    have expected : ∃ (value : ValueOpening) (wire : Slice U8), value.kind = node.kind ∧
        parse.literal input node.span.start wire = ok (.Ok node.span.end) ∧
        octets wire.val = value.render.flatMap String.utf8EncodeChar := by
      first
      | refine ⟨.null, Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
          [110#u8, 117#u8, 108#u8, 108#u8]), by simp [kind, ValueOpening.kind], ?_, ?_⟩
        · simpa [parse.value_end, kind, lift] using valueEnd
        · simp only [ValueOpening.render, renderValue]
          rfl
      | refine ⟨.boolean false, Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 5#usize
          [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]), by simp [kind, ValueOpening.kind], ?_, ?_⟩
        · simpa [parse.value_end, kind, lift] using valueEnd
        · simp only [ValueOpening.render, renderValue]
          rfl
      | refine ⟨.boolean true, Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize
          [116#u8, 114#u8, 117#u8, 101#u8]), by simp [kind, ValueOpening.kind], ?_, ?_⟩
        · simpa [parse.value_end, kind, lift] using valueEnd
        · simp only [ValueOpening.render, renderValue]
          rfl
    obtain ⟨value, wire, matching, parsedLiteral, rendered⟩ := expected
    have exactSpan := read_literal_span input wire node.span (by omega) parsedLiteral
    exact ⟨value, [], [], ⟨matching, by simp [kind], by simp [kind], fun _ => span,
      by simpa [valueOctets, kind, exactSpan] using rendered⟩⟩

/-- The bytes written on node entry agree with the independent rendering
of the decoded name and the node's value prefix. -/
structure NodeOpening (input : Slice U8) (node : Node) (label : Option (List Char))
    (value : ValueOpening) (payload : List U8) : Prop where
  kind : value.kind = node.kind
  nameless : label = none ↔ node.name.end = node.name.start
  decodedName : ∀ chars, label = some chars →
    ∃ first, node.name.start + 1#usize = ok first ∧ NameScalars input first chars
  writes : OpensWith input node payload
  rendered : payload.map (fun byte => UInt8.ofNat byte.val) =
    (renderMemberPrefix label ++ value.render).flatMap String.utf8EncodeChar

/-- A value read and its optional parsed name determine the exact
bytes written when the translated encoder opens that node. The decoded
member name is rendered before a colon, and scalar values use the independent
serializer's spelling. -/
theorem open_value_source {input : Slice U8} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {start depth : Usize} {parsed node : Node}
    (read : parse.value input start depth limits mode = ok (.Ok parsed))
    (source : OpeningSource node parsed)
    (nameSource : node.name.start = node.name.end ∨ (node.name.end.val < start.val ∧
      parse.string input node.name.start limits mode = ok (.Ok node.name.end))) :
    ∃ label value payload, NodeOpening input node label value payload := by
  obtain ⟨label, namedBytes, present, decoded, named, namedRender⟩ := prefix_payload nameSource
  obtain ⟨value, valueString, valueNumber, meaning⟩ := value_payload read source
  have storedStart : node.span.start = start := source.start.trans
    (congrArg (fun n => n.span.start) (value_progress read).1)
  let strings := fun (span : Span) => if span.start = node.span.start then valueString else namedBytes
  let numbers := fun (_ : Span) => valueNumber
  have distinct (nameExists : node.name.end ≠ node.name.start) : node.name.start ≠ node.span.start := by
    have before := (named nameExists).1
    intro same
    rw [same, storedStart] at before
    omega
  have emitted := open_emission input strings numbers node
    (fun existsName => by simpa [strings, distinct existsName] using (named existsName).2)
    (fun kind => by simpa [strings] using meaning.stringWriter kind)
    meaning.numberWriter meaning.literalBounds
  refine ⟨label, value, _, ⟨meaning.kind, present, decoded, emitted, ?_⟩⟩
  have exactPayload : openingBytes input strings numbers node =
      (if node.name.end = node.name.start then [] else namedBytes ++ [58#u8]) ++
        valueOctets input node valueString valueNumber := by
    unfold openingBytes
    by_cases nameless : node.name.end = node.name.start <;>
      cases kind : node.kind <;> simp [nameless, valueOctets, kind, strings, numbers, distinct]
  rw [exactPayload, List.flatMap_append]
  change octets (_ ++ _) = _
  rw [show ∀ (left right : List U8), octets (left ++ right) = octets left ++ octets right by
    intro left right; exact List.map_append]
  rw [namedRender, meaning.rendered]

/-- The parser's child-prefix observation provides the optional name span. -/
theorem open_parsed_value {input : Slice U8} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {start depth : Usize} {parsed node : Node}
    (read : parse.value input start depth limits mode = ok (.Ok parsed))
    (source : OpeningSource node parsed)
    (parsedPrefix : OpeningPrefix input limits mode start node.name) :
    ∃ label value payload, NodeOpening input node label value payload :=
  open_value_source read source (prefix_name_source parsedPrefix)

/-- The stored origin of an occupied node gives its local canonical
opening, including any object-member label. -/
theorem open_value_origin {input : Slice U8} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {node : Node} (origin : OpeningOrigin input limits mode node) :
    ∃ label value payload, NodeOpening input node label value payload := by
  obtain ⟨depth, parsed, read, kind, ending⟩ := origin.value
  have start : parsed.span.start = node.span.start :=
    congrArg (fun row => row.span.start) (value_progress read).1
  exact open_value_source read ⟨kind.symm, start.symm, fun object array => (ending object array).symm⟩
    origin.nameSpan

/-- The independently rendered name and value prefix for an occupied node,
together with the corresponding writer payload. -/
structure OpeningDescription where
  label : Option (List Char)
  value : ValueOpening
  bytes : List U8

/-- The finite traversal uses independently rendered openings at every
occupied node, and the encoder writes the resulting payload when it fits. -/
def DocumentOpeningEmission {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document capacity) : Prop :=
    ∃ (opening : Node → OpeningDescription) (payload : List U8) (opened : List Usize),
      (∀ slot node, slot.val < document.index.len.val → readNode document.index slot = ok node →
        NodeOpening input node (opening node).label (opening node).value (opening node).bytes) ∧
      EncoderWalk document.index (fun node => (opening node).bytes) 0#usize .Open payload opened ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length → DocumentEmits document output payload

private theorem encode_document_with_origins {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (origins : IndexOrigins input document.index limits mode) :
    DocumentOpeningEmission input limits document := by
  classical
  let occupied := fun node => ∃ slot : Usize, slot.val < document.index.len.val ∧
    readNode document.index slot = ok node
  have describe (node : Node) (used : occupied node) :
      ∃ opening : OpeningDescription, NodeOpening input node opening.label opening.value opening.bytes := by
    obtain ⟨slot, used, read⟩ := used
    obtain ⟨label, value, bytes, exactOpening⟩ := open_value_origin (origins slot node used read)
    exact ⟨⟨label, value, bytes⟩, exactOpening⟩
  let opening (node : Node) : OpeningDescription :=
    if used : occupied node then Classical.choose (describe node used) else ⟨none, .null, []⟩
  have checked (slot : Usize) (node : Node) (used : slot.val < document.index.len.val)
      (read : readNode document.index slot = ok node) :
      NodeOpening input node (opening node).label (opening node).value (opening node).bytes := by
    have present : occupied node := ⟨slot, used, read⟩
    simpa only [opening, dite_eq_left present] using Classical.choose_spec (describe node present)
  obtain ⟨payload, opened, walk, emit⟩ := encode_decoded_document decoded (fun node => (opening node).bytes)
    (fun slot node used read => (checked slot node used read).writes)
  exact ⟨opening, payload, opened, checked, walk, emit⟩

/-- Both decoding modes produce all the node origins needed to derive and
emit the canonical opening payloads and structural punctuation. -/
theorem encode_decoded_document_openings {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    DocumentOpeningEmission input limits document :=
  encode_document_with_origins decoded (document_opening_origins decoded)

end JsonProtoSpec.Runtime
