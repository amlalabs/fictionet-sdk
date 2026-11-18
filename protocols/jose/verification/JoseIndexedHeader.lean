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

private theorem ascii_of_all (bytes : Bytes)
    (all : bytes.all (fun byte => decide (byte ≤ 127#u8)) = true) : IsAscii bytes := by
  intro byte mem
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp all byte mem

private theorem header_name_ascii {fieldName : Slice U8}
    (used : fieldName.val ∈ [utf8 "alg", utf8 "typ", utf8 "crit", utf8 "b64"]) : IsAscii fieldName.val := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with alg | typ | crit | b64 <;>
    rw [‹fieldName.val = _›] <;> exact ascii_of_all _ (by decide)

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
  apply translated_check_header_of_queries
  · simpa [NamesUnique, List.map_map, Function.comp_def] using unique
  · intro fieldName used
    exact member_lookup doc countFits source fieldName decoded value found first chain
      (MemberNames.of_decoded (header_name_ascii used) nameSpans nameSpellings)
  · intro handle query used
    apply translated_indexed_string_eq doc countFits source query value strings _ handle
    rcases used with fixed | rfl
    · rw [fixed]
      exact ascii_of_all _ (by decide)
    · exact expectedAscii

end JoseCodec
