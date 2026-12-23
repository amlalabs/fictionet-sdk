module

public import HttpsigProofs.Lemmas.NumericWrite
public import HttpsigProofs.Lemmas.WordWrite
public import HttpsigProofs.Lemmas.ByteSequenceEncode
public import HttpsigProofs.Lemmas.DisplayWrite
import all HttpsigProofs.Lemmas.Boolean

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- A serializer writes exactly the RFC characters, advances by the emitted
    length, and preserves every other output slot. -/
def Emits (writer : sf.payload.Writer) (out : Slice U8) (wire : List Char)
    (run : Result (core.result.Result Unit sf.Error × sf.payload.Writer × Slice U8)) : Prop :=
  ∃ stop encoded octets, run = .ok (.Ok (), stop, encoded) ∧
    stop.at.val = writer.at.val + octets.length ∧ octets.map charOf = wire ∧
    OutputAt out encoded writer.at.val octets

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem string_bare_emit (input out : Slice U8) (writer : sf.payload.Writer)
    (span : sf.Span) (value wire : List Char)
    (represented : BareRepresents input (.String span) (.string value))
    (serialized : StructuredFields.serializeBare (.string value) = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_bare input writer out (.String span)) := by
  obtain ⟨start, stop, valid⟩ := represented
  have bounds := span_bounds span input
  rw [ite_eq_left ⟨start, stop⟩] at bounds
  obtain ⟨source, spanRun, selected, _⟩ := bounds
  have read : StructuredFields.parseString ((source.val ++ [34#u8]).map charOf) = some (value, []) := by
    simpa only [List.map_append, List.map_cons, List.map_nil, show charOf 34#u8 = '"' by rfl, selected] using valid
  obtain ⟨decoded, trailing, form, chars, tail, visible⟩ := parse_string_canonical _ _ _ read
  have endOfBody : trailing = [] := by cases trailing <;> simp_all
  subst trailing
  have escaped : source.val = decoded.flatMap stringEscapeOctet := List.append_cancel_right form
  let octets := 34#u8 :: source.val ++ [34#u8]
  have writeChars : octets.map charOf = wire := by
    have wireEq := Option.some.inj (show some ('"' :: value.flatMap StructuredFields.stringEscape ++ ['"']) =
        some wire by simpa only [StructuredFields.serializeBare, ← chars, visible, ite_true] using serialized)
    simp only [octets, List.map_cons, List.map_append, List.map_nil, escaped, escape_body,
      chars, show charOf 34#u8 = '"' by rfl, wireEq]
  have sizeEq : octets.length = source.val.length + 2 := by simp [octets, List.length_cons]
  have size := congrArg List.length writeChars
  simp only [List.length_map] at size
  obtain ⟨next, encoded, emitted, cursor, layout⟩ :=
    emit_string_refines writer source out decoded visible escaped (by omega)
  refine ⟨next, encoded, octets, ?_, by omega, writeChars, layout⟩
  rw [emit_bare_string_ok input writer out span source spanRun]
  exact emitted

private theorem token_bare_emit (input out : Slice U8) (writer : sf.payload.Writer)
    (span : sf.Span) (value wire : List Char)
    (represented : BareRepresents input (.Token span) (.token value))
    (serialized : StructuredFields.serializeBare (.token value) = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_bare input writer out (.Token span)) := by
  obtain ⟨start, stop, chars⟩ := represented
  have bounds := span_bounds span input
  rw [ite_eq_left ⟨start, stop⟩] at bounds
  obtain ⟨source, spanRun, selected, _⟩ := bounds
  have sourceChars : source.val.map charOf = value := by rwa [selected]
  have same := token_canonical value wire serialized
  have canonical := sourceChars.trans same
  have size := congrArg List.length canonical
  simp only [List.length_map] at size
  have emits := token_writer_refines writer out source
  rw [sourceChars, serialized] at emits
  have copy := copy_capacity writer out source (by omega)
  rw [ite_eq_left (by omega)] at copy
  obtain ⟨next, encoded, run, cursor, _, len, written⟩ := copy
  refine ⟨next, encoded, source.val, ?_, cursor, canonical, len, written⟩
  rw [emit_bare_token_ok input writer out span source spanRun, emits]
  exact run

private theorem byte_bare_emit (input out : Slice U8) (writer : sf.payload.Writer)
    (span : sf.Span) (value : List UInt8) (wire : List Char)
    (represented : BareRepresents input (.Bytes span) (.bytes value))
    (serialized : StructuredFields.serializeBare (.bytes value) = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_bare input writer out (.Bytes span)) := by
  obtain ⟨start, stop, decoded⟩ := represented
  have bounds := span_bounds span input
  rw [ite_eq_left ⟨start, stop⟩] at bounds
  obtain ⟨source, spanRun, selected, _⟩ := bounds
  have read : StructuredFields.decode64 (source.val.map charOf) = some value := by rwa [selected]
  have size : wire.length = (StructuredFields.encode64 value).length + 2 := by
    have shape := Option.some.inj
      (show some (':' :: StructuredFields.encode64 value ++ [':']) = some wire from serialized)
    rw [← shape]
    simp [List.length_cons]
  obtain ⟨next, encoded, octets, run, cursor, layout, chars⟩ :=
    emit_base64_writes source out writer value read (by omega)
  refine ⟨next, encoded, octets, ?_, cursor, ?_, layout⟩
  · rw [emit_bare_bytes_ok input writer out span source spanRun]
    exact run
  · rw [chars]
    exact Option.some.inj serialized

private theorem boolean_bare_emit (input out : Slice U8) (writer : sf.payload.Writer)
    (truth : sf.Truth) (value : Bool) (wire : List Char)
    (represented : BareRepresents input (.Boolean truth) (.boolean value))
    (serialized : StructuredFields.serializeBare (.boolean value) = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_bare input writer out (.Boolean truth)) := by
  let octets := booleanOctets truth
  let source := booleanSlice truth
  have sourceBytes : source.val = octets := boolean_slice_bytes truth
  have emit : sf.serialize.emit_bare input writer out (.Boolean truth) = writer.copy out source :=
    emit_boolean input out writer truth
  have chars : octets.map charOf = wire := by
    have written : StructuredFields.serializeBare (.boolean value) = some (octets.map charOf) := by
      cases truth <;> cases value <;> first | rfl | exact False.elim represented
    exact Option.some.inj (written.symm.trans serialized)
  have length := congrArg List.length chars
  simp only [List.length_map] at length
  have copy := copy_capacity writer out source (by omega)
  rw [ite_eq_left (by rw [sourceBytes, length]; exact room)] at copy
  obtain ⟨next, encoded, run, cursor, _, len, layout⟩ := copy
  exact ⟨next, encoded, octets, emit.trans run, by simpa only [sourceBytes] using cursor,
    chars, len, by simpa only [sourceBytes] using layout⟩

/-- Each translated Bare Item emitter agrees with RFC 9651 at the caller's
    current output position, provided the source represents the RFC value
    and the canonical octets fit. -/
theorem emit_bare_refines (input out : Slice U8) (writer : sf.payload.Writer)
    (bare : sf.Bare) (value : StructuredFields.Bare) (wire : List Char)
    (represented : BareRepresents input bare value)
    (serialized : StructuredFields.serializeBare value = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_bare input writer out bare) := by
  cases bare <;> cases value <;> try exact False.elim represented
  case Integer.integer n value =>
    change n.val = value at represented
    subst value
    rw [emit_bare_integer]
    exact emit_integer_refines writer out n wire serialized room
  case Decimal.decimal n value =>
    change n.val = value at represented
    subst value
    rw [emit_bare_decimal]
    exact emit_decimal_refines writer out n wire serialized room
  case String.string span value => exact string_bare_emit input out writer span value wire represented serialized room
  case Token.token span value => exact token_bare_emit input out writer span value wire represented serialized room
  case Bytes.bytes span value => exact byte_bare_emit input out writer span value wire represented serialized room
  case Boolean.boolean truth value => exact boolean_bare_emit input out writer truth value wire represented serialized room
  case Date.date n value =>
    change n.val = value at represented
    subst value
    exact emit_date_refines input writer out n wire serialized room
  case Display.display span value =>
    obtain ⟨lo, hi, bytes, parsed, utf8⟩ := represented
    exact emit_display_refines input out writer span bytes value wire lo hi parsed utf8 serialized room
  all_goals
    rename_i truth value
    cases truth <;> exact False.elim represented

end HttpsigInterface
