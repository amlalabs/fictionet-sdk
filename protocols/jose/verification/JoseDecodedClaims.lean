module

public import JoseNumericDate
public import JoseIndexedClaims

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open JoseIndexedAgreement (nodeAt isString joseKind SiblingChain)

namespace JoseCodec

/-- The children of each occupied array follow its actual first-child and
next-sibling links. -/
def ArrayChildren {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (children : Usize → List (Usize × Node)) : Prop :=
  ∀ i node, nodeAt doc i = some node → node.kind = .Array →
    ∃ cursor, Node.first_child node = ok cursor ∧ SiblingChain doc cursor (children i)

/-- The registered-claim value projection uses the original decoded text,
exact numeric date and array element order. -/
noncomputable def claimValue {capacity : Usize} (doc : indexed.IndexedObject capacity) (source : Slice U8)
    (arrayChildren : Usize → List (Usize × Node)) (i : Usize) : JoseProtoSpec.Value :=
  match nodeAt doc i with
  | none => .other
  | some node =>
    match node.kind with
    | .String => .text (spanText source node.span)
    | .Number => (dateAt source node.span.start.val).elim .other (fun parsed => .number parsed.2)
    | .Array => if (arrayChildren i).all (isString ∘ Prod.snd) then
        .texts ((arrayChildren i).map fun entry => spanText source entry.2.span)
      else .other
    | _ => .other

theorem snapshot_claim_values {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {arrayChildren : Usize → List (Usize × Node)}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) (arrays : ArrayChildren doc arrayChildren) :
    IndexedClaimValues doc (claimValue doc source arrayChildren) := by
  constructor
  · intro i
    cases found : nodeAt doc i with
    | none => simp [found, claimValue, ClaimKind]
    | some node =>
      cases kind : node.kind
      case Number =>
        obtain ⟨_, value, fromSource⟩ := snapshot_numeric_date parsed found kind
        simp [found, claimValue, kind, fromSource, ClaimKind, joseKind]
      case Array =>
        by_cases allStrings : (arrayChildren i).all (isString ∘ Prod.snd) = true <;>
          simp [found, claimValue, kind, allStrings, ClaimKind, joseKind]
      all_goals simp [found, claimValue, kind, ClaimKind, joseKind]
  · intro i node found kind
    obtain ⟨cursor, first, chain⟩ := arrays i node found kind
    refine ⟨cursor, arrayChildren i, first, chain, ?_⟩
    by_cases allStrings : (arrayChildren i).all (isString ∘ Prod.snd) = true <;>
      simp [claimValue, found, kind, allStrings]

/-- The translated registered-claims reader accepts exactly the RFC claim
shapes over values from the original payload when the supplied sibling
chains describe the occupied object and arrays. -/
theorem snapshot_claims_result {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {root cursor children}
    {arrayChildren : Usize → List (Usize × Node)}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (rootFound : nodeAt doc 0#usize = some root) (object : root.kind = .Object)
    (first : Node.first_child root = ok cursor) (chain : SiblingChain doc cursor children)
    (childrenAtRoot : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize)
    (unique : (children.map fun entry => spanText source entry.2.name).Nodup)
    (arrays : ArrayChildren doc arrayChildren) :
    (∃ outcome, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source = ok outcome) ∧
    ((∃ spans, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source = ok (.Ok spans)) ↔
      ∃ claims, JoseProtoSpec.ClaimsGrammar
        (children.map fun entry => (spanText source entry.2.name, claimValue doc source arrayChildren entry.1))
        claims) := by
  have names := snapshot_member_spans parsed rootFound object childrenAtRoot
  exact translated_indexed_claims_result doc (snapshot_lexemes parsed).1 source
    (fun node => spanText source node.name) (claimValue doc source arrayChildren) rootFound first chain
    (fun entry present => ⟨(names entry present).1, (names entry present).2.1⟩)
    (fun entry present => (names entry present).2.2) unique (snapshot_claim_values parsed arrays)

theorem snapshot_claims {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {root cursor children}
    {arrayChildren : Usize → List (Usize × Node)}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (rootFound : nodeAt doc 0#usize = some root) (object : root.kind = .Object)
    (first : Node.first_child root = ok cursor) (chain : SiblingChain doc cursor children)
    (childrenAtRoot : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize)
    (unique : (children.map fun entry => spanText source entry.2.name).Nodup)
    (arrays : ArrayChildren doc arrayChildren) :
    (∃ spans, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source = ok (.Ok spans)) ↔
      ∃ claims, JoseProtoSpec.ClaimsGrammar
        (children.map fun entry => (spanText source entry.2.name, claimValue doc source arrayChildren entry.1))
        claims :=
  (snapshot_claims_result parsed rootFound object first chain childrenAtRoot unique arrays).2

end JoseCodec
