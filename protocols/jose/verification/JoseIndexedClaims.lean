module

public import JoseClaimProjection
public import JoseIndexedAgreement

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec
open fictionet_proto_json (Node)
open JoseAsciiAgreement (DecodedSpelling)
open JoseIndexedAgreement
open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

namespace JoseCodec

/-- Source ranges of the occupied values in the shared JSON index. -/
def indexedClaimRange {capacity : Usize} (doc : indexed.IndexedObject capacity) (i : Usize) : json.Span :=
  (nodeAt doc i).elim ⟨0#usize, 0#usize⟩ (fun node => ⟨node.span.start, node.span.end⟩)

/-- The semantic value projection has the indexed kind. For an array, its
complete child chain determines whether it projects to a string list. -/
structure IndexedClaimValues {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (value : Usize → Value) : Prop where
  kind : ∀ i, ClaimKind (value i) ((nodeAt doc i).elim .Other (joseKind ∘ Node.kind))
  array : ∀ i node, nodeAt doc i = some node → node.kind = .Array →
    ∃ cursor children, Node.first_child node = ok cursor ∧ SiblingChain doc cursor children ∧
      children.all (isString ∘ Prod.snd) = (match value i with | .texts _ => true | _ => false)

theorem indexed_claim_shapes {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (value : Usize → Value)
    (values : IndexedClaimValues doc value) :
    ClaimShapeAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc value (indexedClaimRange doc) := by
  refine ⟨fun i => ⟨_, translated_kind doc countFits i, values.kind i⟩, ?_,
    fun i => translated_span doc countFits i⟩
  intro i arrayKind
  change kind doc i = ok .Array at arrayKind
  rw [translated_kind doc countFits] at arrayKind
  cases found : nodeAt doc i with
  | none => simp [found] at arrayKind
  | some node =>
    have shape : node.kind = .Array := by
      cases h : node.kind <;> simp_all [joseKind]
    obtain ⟨cursor, children, first, chain, allStrings⟩ := values.array i node found shape
    exact ((translated_strings doc countFits i found first chain).1).trans (congrArg ok allStrings)

/-- The concrete indexed claim reader accepts exactly the registered claim
shapes for the unique decoded names and projected values in its root. -/
theorem translated_indexed_claims_result {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source : Slice U8)
    (decoded : Node → Bytes) (value : Usize → Value) {root cursor children}
    (found : nodeAt doc 0#usize = some root) (first : Node.first_child root = ok cursor)
    (chain : SiblingChain doc cursor children)
    (nameSpans : ∀ entry ∈ children,
      entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧ entry.2.name.end.val ≤ source.val.length)
    (nameSpellings : ∀ entry ∈ children, DecodedSpelling (quotedInterior source entry.2.name) (decoded entry.2))
    (unique : (children.map fun entry => decoded entry.2).Nodup)
    (values : IndexedClaimValues doc value) :
    (∃ outcome, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source = ok outcome) ∧
    ((∃ spans, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source = ok (.Ok spans)) ↔
      ∃ claims, ClaimsGrammar (children.map fun entry => (decoded entry.2, value entry.1)) claims) := by
  apply translated_parse_claims_result _ doc source _ value (indexedClaimRange doc)
  · simpa [NamesUnique, List.map_map, Function.comp_def] using unique
  · intro fieldName ascii
    exact member_lookup doc countFits source fieldName decoded value found first chain
      (MemberNames.of_decoded ascii nameSpans nameSpellings)
  · exact indexed_claim_shapes doc countFits value values

theorem translated_indexed_claims {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source : Slice U8)
    (decoded : Node → Bytes) (value : Usize → Value) {root cursor children}
    (found : nodeAt doc 0#usize = some root) (first : Node.first_child root = ok cursor)
    (chain : SiblingChain doc cursor children)
    (nameSpans : ∀ entry ∈ children,
      entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧ entry.2.name.end.val ≤ source.val.length)
    (nameSpellings : ∀ entry ∈ children, DecodedSpelling (quotedInterior source entry.2.name) (decoded entry.2))
    (unique : (children.map fun entry => decoded entry.2).Nodup)
    (values : IndexedClaimValues doc value) :
    (∃ spans, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source = ok (.Ok spans)) ↔
      ∃ claims, ClaimsGrammar (children.map fun entry => (decoded entry.2, value entry.1)) claims :=
  (translated_indexed_claims_result doc countFits source decoded value found first chain
    nameSpans nameSpellings unique values).2

end JoseCodec
