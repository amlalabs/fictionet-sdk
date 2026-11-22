module

public import JoseHeaderCodec
public import JoseIndexedAgreement

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec
open JoseAsciiAgreement (DecodedSpelling IsAscii)
open JoseIndexedAgreement
open fictionet_proto_json (Node)
open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

namespace JoseCodec

/-- The concrete adapter agrees on all ASCII queries, including when
the object contains names and string values outside ASCII. -/
structure AsciiJsonAgreement {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value) : Prop where
  unique : NamesUnique members
  member : ∀ fieldName : Slice U8, IsAscii fieldName.val → ∃ found : Option Usize,
    impl.member doc source fieldName = ok found ∧ found.map value = lookup fieldName.val members
  string : ∀ handle (query : Slice U8), IsAscii query.val →
    impl.string_eq doc source handle query = ok (decide (value handle = .text query.val))

theorem JsonAgreement.ascii {J : Type} {impl : json.JsonObject J} {doc : J}
    {source : Slice U8} {members : Object} {value : Usize → Value}
    (agrees : JsonAgreement impl doc source members value) : AsciiJsonAgreement impl doc source members value :=
  ⟨agrees.unique, fun fieldName _ => agrees.member fieldName, fun handle query _ => agrees.string handle query⟩

theorem AsciiJsonAgreement.member_eq {J : Type} {impl : json.JsonObject J} {doc : J}
    {source : Slice U8} {members : Object} {value : Usize → Value}
    (agrees : AsciiJsonAgreement impl doc source members value) (fieldName query : Slice U8)
    (asciiName : IsAscii fieldName.val) (asciiQuery : IsAscii query.val) :
    json.member_eq impl doc source fieldName query =
      ok (decide (lookup fieldName.val members = some (.text query.val))) := by
  obtain ⟨found, runs, meaning⟩ := agrees.member fieldName asciiName
  rw [← meaning]
  cases found with
  | none => simp [json.member_eq, runs]
  | some handle => simp [json.member_eq, runs, agrees.string handle query asciiQuery]

private theorem header_name_ascii {fieldName : Slice U8}
    (used : fieldName.val ∈ [utf8 "alg", utf8 "typ", utf8 "crit", utf8 "b64", utf8 "cty"]) :
    IsAscii fieldName.val := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with alg | typ | crit | b64 | cty <;>
    rw [‹fieldName.val = _›] <;> exact IsAscii.of_all (by decide)

/-- Each occupied string handle is related to its complete decoded text
and the original quoted span. Other handles have a non-string projection. -/
def IndexedStringValues {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (source : Slice U8) (value : Usize → Value) : Prop :=
  ∀ i, match nodeAt doc i with
  | some node =>
    match node.kind with
    | .String =>
      ∃ text, value i = .text text ∧ node.span.start.val + 2 ≤ node.span.end.val ∧
        node.span.end.val ≤ source.val.length ∧ DecodedSpelling (quotedInterior source node.span) text
    | _ => ∀ text, value i ≠ .text text
  | none => ∀ text, value i ≠ .text text

theorem translated_indexed_string_eq {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source query : Slice U8) (value : Usize → Value)
    (strings : IndexedStringValues doc source value) (ascii : IsAscii query.val) (i : Usize) :
    (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity).string_eq
      doc source i query = ok (decide (value i = .text query.val)) := by
  change string_eq doc source i query = _
  have witness := strings i
  cases found : nodeAt doc i with
  | none =>
    rw [found] at witness
    simp [string_eq, translated_node doc countFits, found, witness]
  | some node =>
    rw [found] at witness
    by_cases kind : node.kind = .String
    · simp only [kind] at witness
      obtain ⟨text, meaning, quoted, inSource, spelling⟩ := witness
      rw [meaning]
      simpa only [Value.text.injEq] using translated_string_eq doc countFits source query i
        found kind quoted inSource text
        (fun interior view => DecodedSpelling.compares (by simpa only [view] using spelling) ascii)
    · cases shape : node.kind <;> simp_all [string_eq, translated_node doc countFits, Node.impl.kind]

theorem indexed_ascii_agreement {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source : Slice U8)
    (decoded : fictionet_proto_json.Node → Bytes) (value : Usize → Value) {root cursor children}
    (found : nodeAt doc 0#usize = some root)
    (first : fictionet_proto_json.Node.first_child root = ok cursor)
    (chain : SiblingChain doc cursor children)
    (nameSpans : ∀ entry ∈ children,
      entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧ entry.2.name.end.val ≤ source.val.length)
    (nameSpellings : ∀ entry ∈ children, DecodedSpelling (quotedInterior source entry.2.name) (decoded entry.2))
    (unique : (children.map fun entry => decoded entry.2).Nodup)
    (strings : IndexedStringValues doc source value) :
    AsciiJsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc source
      (children.map fun entry => (decoded entry.2, value entry.1)) value := by
  constructor
  · simpa [NamesUnique, List.map_map, Function.comp_def] using unique
  · intro fieldName ascii
    exact member_lookup doc countFits source fieldName decoded value found first chain
      (MemberNames.of_decoded ascii nameSpans nameSpellings)
  · intro handle query ascii
    exact translated_indexed_string_eq doc countFits source query value strings ascii handle

/-- The actual indexed protected-header checker agrees with the JOSE
grammar for the ASCII names and type it queries. The shared decoder's
root chain and string meanings are the witnesses at this boundary. -/
theorem translated_indexed_header {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source expected : Slice U8)
    (decoded : fictionet_proto_json.Node → Bytes) (value : Usize → Value) {root cursor children}
    (found : nodeAt doc 0#usize = some root)
    (first : fictionet_proto_json.Node.first_child root = ok cursor)
    (chain : SiblingChain doc cursor children)
    (nameSpans : ∀ entry ∈ children,
      entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧ entry.2.name.end.val ≤ source.val.length)
    (nameSpellings : ∀ entry ∈ children, DecodedSpelling (quotedInterior source entry.2.name) (decoded entry.2))
    (unique : (children.map fun entry => decoded entry.2).Nodup)
    (strings : IndexedStringValues doc source value) (expectedAscii : IsAscii expected.val) :
    jwt.check_header (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source expected = ok (.Ok ()) ↔
      HeaderGrammar expected.val (children.map fun entry => (decoded entry.2, value entry.1)) := by
  have agrees := indexed_ascii_agreement doc countFits source decoded value found first chain
    nameSpans nameSpellings unique strings
  apply translated_check_header_of_queries _ doc source expected _ value agrees.unique
  · intro fieldName used
    exact agrees.member fieldName (header_name_ascii used)
  · intro handle query used
    apply agrees.string handle query
    rcases used with fixed | rfl
    · rw [fixed]
      exact IsAscii.of_all (by decide)
    · exact expectedAscii

end JoseCodec
