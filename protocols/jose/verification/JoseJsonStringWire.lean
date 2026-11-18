module

public import JoseDecodedIndex
public import JsonProtoSpec.StringChunkReadiness
public import JsonProtoSpec.StringChunkSource
import all JsonProtoSpec.StringChunks
import all JsonProtoSpec.InterfaceLexical
import all JsonProtoSpec.Lexical

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open JsonProtoSpec (generalTokens NameScalars)
open JoseIndexedAgreement (nodeAt)

/-- The exact byte span ending at the translated scanner's returned offset
decodes to one independent JSON string token with the same unescaped text. -/
theorem translated_general_string_utf8 {input : Slice U8} {start ending : Usize}
    {limits : fictionet_proto_json.Limits}
    (accepted : parse.string input start limits .Alternate = ok (.Ok ending)) :
    ∃ (text : String) (chars : List Char) (first : Usize),
      String.fromUTF8? ((input.val.slice start.val ending.val).map
        (fun byte => UInt8.ofNat byte.val)).toByteArray = some text ∧
      generalTokens text.toList = some [.string chars] ∧
      start + 1#usize = ok first ∧ NameScalars input first chars := by
  obtain ⟨wire, chars, first, advance, names, _, source, _, tokenized⟩ :=
    JsonProtoSpec.parse_string_source_tokens (canonical := false) accepted
  obtain ⟨lower, upper, _⟩ := JsonProtoSpec.Runtime.string_progress accepted
  let raw := '"' :: wire ++ ['"']
  have length := congrArg List.length source
  simp only [List.length_map, List.length_drop, List.length_append] at length
  have count : (raw.flatMap String.utf8EncodeChar).length = ending.val - start.val := by
    change ending.val ≤ input.val.length at upper
    change input.val.length - start.val =
      (raw.flatMap String.utf8EncodeChar).length + (input.val.length - ending.val) at length
    omega
  refine ⟨String.ofList raw, chars, first, ?_, ?_, advance, names⟩
  · have bytes : ((input.val.slice start.val ending.val).map
        (fun byte => UInt8.ofNat byte.val)).toByteArray = (String.ofList raw).toByteArray := by
      rw [List.slice, List.map_take, source, List.take_left' count, String.toByteArray_ofList]
      rfl
    rw [bytes, String.fromUTF8?, dite_eq_left (String.ofList raw).isValidUTF8]
    exact congrArg some (String.toByteArray_inj.mp rfl)
  · have parsed := tokenized [] (wire.length + 1) (by omega)
    change JsonProtoSpec.quoted false (wire.length + 1) (wire ++ ['"']) = some (chars, []) at parsed
    simp only [String.toList_ofList]
    change JsonProtoSpec.lexWithFuel (·.dropWhile JsonProtoSpec.whitespace)
      (JsonProtoSpec.readToken (fun suffix => JsonProtoSpec.quoted false suffix.length suffix)
        JsonProtoSpec.generalNumber) _ raw = _
    simp [raw, JsonProtoSpec.lexWithFuel, JsonProtoSpec.whitespace, JsonProtoSpec.readToken, parsed]

/-- An independently read quoted prefix within the configured I-JSON string
profile is accepted by the translated reader. Its span projects to the
unescaped UTF-8, and its end leaves exactly the independent lexer remainder. -/
theorem translated_general_string_ready {input : Slice U8} {start : Usize}
    {limits : fictionet_proto_json.Limits} {fuel : Nat} {source chars rest : List Char}
    {extra : List U8}
    (tokenized : JsonProtoSpec.readStringBody false fuel source = some (chars, rest))
    (interop : ∀ c ∈ chars, JsonProtoSpec.Rfc.InteroperableScalar c)
    (wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      ('"' :: source).flatMap String.utf8EncodeChar ++ extra.map (fun byte => UInt8.ofNat byte.val))
    (room : JsonProtoSpec.stringBytes chars ≤ limits.string_bytes_max.val) :
    ∃ ending,
      parse.string input start limits .Alternate = ok (.Ok ending) ∧
      spanText input ⟨start, ending⟩ = JoseJsonNames.nameBytes chars ∧
      (input.val.drop ending.val).map (fun byte => UInt8.ofNat byte.val) =
        rest.flatMap String.utf8EncodeChar ++ extra.map (fun byte => UInt8.ofNat byte.val) := by
  obtain ⟨ending, first, accepted, advance, names, restWire⟩ :=
    JsonProtoSpec.parse_string_ready (canonical := false) tokenized interop wire room
  exact ⟨ending, accepted, span_text_of_scalars ⟨first, chars, advance, names, rfl⟩, restWire⟩

/-- Each String node in a successful JOSE object has a byte-exact span whose
independent JSON token gives the same decoded UTF-8 as the JOSE projection. -/
theorem snapshot_string_wire {capacity : Usize} {source : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    {i : Usize} {node : Node} (found : nodeAt doc i = some node) (kind : node.kind = .String) :
    ∃ (text : String) (chars : List Char),
      String.fromUTF8? ((source.val.slice node.span.start.val node.span.end.val).map
        (fun byte => UInt8.ofNat byte.val)).toByteArray = some text ∧
      generalTokens text.toList = some [.string chars] ∧
      spanText source node.span = JoseJsonNames.nameBytes chars := by
  have ⟨_, values, _⟩ := snapshot_lexemes parsed
  obtain ⟨text, chars, first, read, tokenized, advance, names⟩ :=
    translated_general_string_utf8 ((values i node found).1 kind)
  exact ⟨text, chars, read, tokenized, span_text_of_scalars ⟨first, chars, advance, names, rfl⟩⟩

/-- The raw quoted spelling of an indexed object name independently parses
to the same decoded UTF-8 used in protected-header, JWT and JWK lookup. -/
theorem snapshot_name_wire {capacity : Usize} {source : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    {i : Usize} {node parent : Node} (found : nodeAt doc i = some node) (nonroot : i.val ≠ 0)
    (parentFound : nodeAt doc node.parent = some parent) (kind : parent.kind = .Object) :
    ∃ (text : String) (chars : List Char),
      String.fromUTF8? ((source.val.slice node.name.start.val node.name.end.val).map
        (fun byte => UInt8.ofNat byte.val)).toByteArray = some text ∧
      generalTokens text.toList = some [.string chars] ∧
      spanText source node.name = JoseJsonNames.nameBytes chars := by
  have ⟨_, _, parents, _⟩ := snapshot_lexemes parsed
  obtain ⟨_, stored, saved, _, lexical⟩ := parents i node found nonroot
  cases Option.some.inj (saved.symm.trans parentFound)
  obtain ⟨text, chars, first, read, tokenized, advance, names⟩ :=
    translated_general_string_utf8 (lexical.1 kind)
  exact ⟨text, chars, read, tokenized, span_text_of_scalars ⟨first, chars, advance, names, rfl⟩⟩

end JoseCodec
