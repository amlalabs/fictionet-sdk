module

public import JoseSnapshotChains
public import JoseProtoFacts
public import JoseNumericDateAgreement
public import JoseSharedBase64Encode
public import JoseThumbprintCodec
public import JsonProtoSpec.IndexedMeaning
public import JsonProtoSpec.IndexedFits
public import JsonProtoSpec.GeneralWireTrace
public import JsonProtoSpec.Meaning

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open JsonProtoSpec.Runtime
open JoseIndexedAgreement (nodeAt isString SiblingChain)
open Wire (Bytes)
open JoseProtoSpec (base64url)

/-- A successful JOSE object read yields the shared parser's complete
source-order token trace and an independent structural derivation. -/
theorem snapshot_document_token_grammar {capacity : Usize} {source : Slice U8}
    {limits : Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ (document : fictionet_proto_json.Document capacity), ∃ tokens value,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      DocumentTokens source limits .Alternate document.index tokens ∧ JsonProtoSpec.Document tokens value := by
  obtain ⟨document, _, decoded, _, _⟩ := (translated_object_acceptance capacity source limits).mp ⟨doc, parsed⟩
  obtain ⟨tokens, value, trace, grammar⟩ := document_token_grammar
    (show decode_with capacity source limits .Alternate = ok (.Ok document) from decoded)
  exact ⟨document, tokens, value, decoded, trace, grammar⟩

/-- The independent lexer accepts exactly the original UTF-8 source bytes
of a successful object read, and its structural grammar has one result. -/
theorem snapshot_document_wire_grammar {capacity : Usize} {source : Slice U8}
    {limits : Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ document : Document capacity, ∃ text tokens value,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      String.fromUTF8? (inputByteArray source) = some text ∧
      JsonProtoSpec.generalTokens text.toList = some tokens ∧
      DocumentTokens source limits .Alternate document.index tokens ∧
      JsonProtoSpec.Document tokens value ∧
      (∀ other, JsonProtoSpec.Document tokens other → value = other) := by
  obtain ⟨document, _, decoded, _, _⟩ := (translated_object_acceptance capacity source limits).mp ⟨doc, parsed⟩
  obtain ⟨text, tokens, value, utf8, lexed, grammar, trace⟩ := general_decode_wire_grammar decoded
  exact ⟨document, text, tokens, value, decoded, utf8, lexed, trace, grammar,
    fun _ other => JsonProtoSpec.document_unique grammar other⟩

/-- The bytes of every successful JOSE object read form an RFC 8259 JSON text. -/
theorem snapshot_rfc_json_text {capacity : Usize} {source : Slice U8}
    {limits : Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ value, JsonProtoSpec.Rfc.JsonText (inputByteArray source) value := by
  obtain ⟨_, _, decoded, _, _⟩ := (translated_object_acceptance capacity source limits).mp ⟨doc, parsed⟩
  exact general_decode_rfc_text decoded

/-- JOSE header and JWK checks distinguish string values from all other JSON values. -/
def headerJsonValue : JsonProtoSpec.Value → JoseProtoSpec.Value
  | .string chars => .text (JoseJsonNames.nameBytes chars)
  | .boolean value => .bool value
  | _ => .other

def projectJsonMembers (project : JsonProtoSpec.Value → JoseProtoSpec.Value)
    (members : List (List Char × JsonProtoSpec.Value)) : JoseProtoSpec.Object :=
  members.map fun (key, value) => (JoseJsonNames.nameBytes key, project value)

abbrev headerJsonMembers := projectJsonMembers headerJsonValue

private theorem equivalent_fields_project {project : JsonProtoSpec.Value → JoseProtoSpec.Value}
    (preserves : ∀ {value other}, JsonProtoSpec.Equivalent value other → project value = project other)
    {left right : List (List Char × JsonProtoSpec.Value)}
    (fields : JsonProtoSpec.EquivalentMembers left right) :
    projectJsonMembers project left = projectJsonMembers project right := by
  induction right generalizing left with
  | nil => cases fields; rfl
  | cons _ _ ih =>
    cases fields with
    | cons field tail =>
      have rest := ih tail
      simp only [projectJsonMembers, List.map_cons] at rest ⊢
      rw [preserves field, rest]

private theorem equivalent_object_projection {project : JsonProtoSpec.Value → JoseProtoSpec.Value}
    (preserves : ∀ {value other}, JsonProtoSpec.Equivalent value other → project value = project other)
    {left right : List (List Char × JsonProtoSpec.Value)}
    (same : JsonProtoSpec.Equivalent (.object left) (.object right)) :
    (projectJsonMembers project left).Perm (projectJsonMembers project right) := by
  cases same with
  | object perm fields =>
    exact (perm.map _).trans (List.Perm.of_eq (equivalent_fields_project preserves fields))

private theorem equivalent_header_value {value other : JsonProtoSpec.Value}
    (same : JsonProtoSpec.Equivalent value other) : headerJsonValue value = headerJsonValue other := by
  cases same <;> rfl

/-- Source-order and name-order JSON objects with equivalent meanings
project to the same JOSE fields up to permutation. -/
theorem header_json_members_equivalent {left right : List (List Char × JsonProtoSpec.Value)}
    (same : JsonProtoSpec.Equivalent (.object left) (.object right)) :
    (headerJsonMembers left).Perm (headerJsonMembers right) :=
  equivalent_object_projection equivalent_header_value same

private theorem lookup_some_iff_mem {members : JoseProtoSpec.Object} {key : Wire.Bytes}
    {value : JoseProtoSpec.Value} (unique : JoseProtoSpec.NamesUnique members) :
    JoseProtoSpec.lookup key members = some value ↔ (key, value) ∈ members := by
  unfold JoseProtoSpec.lookup
  generalize found : members.find? (fun member => member.1 == key) = result
  cases result with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro present
    exact (List.find?_eq_none.mp found (key, value) present) (by simp)
  | some pair =>
    obtain ⟨fieldName, stored⟩ := pair
    have equal : fieldName = key := by simpa using List.find?_some found
    subst fieldName
    have present := List.mem_of_find?_eq_some found
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun same => same ▸ present, fun other => JoseProtoSpec.lookup_unique unique present other⟩

private theorem permuted_unique_lookups {left right : JoseProtoSpec.Object}
    (order : left.Perm right) (unique : JoseProtoSpec.NamesUnique left) :
    JoseProtoSpec.NamesUnique right ∧
      ∀ key, JoseProtoSpec.lookup key left = JoseProtoSpec.lookup key right := by
  have uniqueRight : JoseProtoSpec.NamesUnique right := (order.map Prod.fst).nodup_iff.mp unique
  refine ⟨uniqueRight, fun key => Option.ext ?_⟩
  intro value
  rw [lookup_some_iff_mem unique, lookup_some_iff_mem uniqueRight]
  exact order.mem_iff

/-- Protected-header acceptance depends on the JSON object's meaning,
including the exact decoded names and strings, regardless of member order. -/
theorem header_json_grammar_equivalent {expected : Wire.Bytes}
    {left right : List (List Char × JsonProtoSpec.Value)}
    (same : JsonProtoSpec.Equivalent (.object left) (.object right)) :
    JoseProtoSpec.HeaderGrammar expected (headerJsonMembers left) ↔
      JoseProtoSpec.HeaderGrammar expected (headerJsonMembers right) := by
  have perm := header_json_members_equivalent same
  have preserves {a b : JoseProtoSpec.Object} (order : a.Perm b) :
      JoseProtoSpec.HeaderGrammar expected a → JoseProtoSpec.HeaderGrammar expected b := by
    rintro ⟨unique, typed, alg, typ, crit, b64⟩
    obtain ⟨uniqueB, lookup⟩ := permuted_unique_lookups order unique
    exact ⟨uniqueB, typed, (lookup _).symm.trans alg, (lookup _).symm.trans typ,
      (lookup _).symm.trans crit, (lookup _).symm.trans b64⟩
  exact ⟨preserves perm, preserves perm.symm⟩

/-- Equivalent JSON objects obey the same typed JWK grammar, with the
same key bytes and the same optional private seed. -/
theorem jwk_json_grammar_equivalent {raw : Bytes} {seed : Option Bytes}
    {left right : List (List Char × JsonProtoSpec.Value)}
    (same : JsonProtoSpec.Equivalent (.object left) (.object right)) :
    JoseProtoSpec.JwkGrammar base64url (headerJsonMembers left) raw seed ↔
      JoseProtoSpec.JwkGrammar base64url (headerJsonMembers right) raw seed := by
  have perm := header_json_members_equivalent same
  have preserves {a b : JoseProtoSpec.Object} (order : a.Perm b) :
      JoseProtoSpec.JwkGrammar base64url a raw seed → JoseProtoSpec.JwkGrammar base64url b raw seed := by
    rintro ⟨unique, keyType, curve, algorithm, length, key, single, privateMember⟩
    obtain ⟨uniqueB, lookup⟩ := permuted_unique_lookups order unique
    refine ⟨uniqueB, (lookup _).symm.trans keyType, (lookup _).symm.trans curve,
      (lookup _).symm.trans algorithm, length, (lookup _).symm.trans key,
      single.imp (fun absent => (lookup _).symm.trans absent) (fun absent => (lookup _).symm.trans absent), ?_⟩
    cases seed <;> simpa only [lookup] using privateMember
  exact ⟨preserves perm, preserves perm.symm⟩

/-- A successful JOSE object parse on arbitrary input has one shared JSON
semantic object. The index orders object members by decoded name and retains
array order. -/
theorem snapshot_json_meaning {capacity : Usize} {source : Slice U8} {limits : Limits}
    {snapshot : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok snapshot)) :
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      (∀ other, IndexedValue source document.index 0#usize other → .object members = other) ∧
      (members.map Prod.fst).Nodup ∧
      (∀ i : Usize, nodeAt snapshot i =
        if i.val < document.index.len.val then document.index.nodes.val[i.val]? else none) := by
  obtain ⟨document, root, decoded, rootRead, object⟩ :=
    (translated_object_acceptance capacity source limits).mp ⟨snapshot, parsed⟩
  obtain ⟨occupied, _, found, accessor, stored⟩ := translated_json_root decoded
  have sameRoot := Option.some.inj (ok_injective (accessor.symm.trans rootRead))
  subst found
  obtain ⟨copiedSnapshot, evaluated, _, _, _, _, copied⟩ :=
    translated_object_snapshot decoded stored object
  have sameSnapshot := core.result.Result.Ok.inj (ok_injective (evaluated.symm.trans parsed))
  subst copiedSnapshot
  have inRoot : (0#usize).val < document.index.len.val := by
    change 0 < document.index.len.val
    omega
  have read : readNode document.index 0#usize = ok root := by
    change Array.index_usize document.index.nodes 0#usize = ok root
    simp [Array.index_usize, Array.getElem?_Usize_eq, stored]
  have general : decode_with capacity source limits .Alternate = ok (.Ok document) := decoded
  obtain ⟨value, meaning⟩ := IndexedValue.exists_of_origins
    (document_members general) (document_opening_origins general) 0#usize inRoot read
  obtain ⟨keys, ordered, distinct, _, _⟩ := document_object_names_distinct general inRoot read object
  have kindOf {node : Node} (lookedUp : readNode document.index 0#usize = ok node) :
      node.kind = .Object := (ok_injective (read.symm.trans lookedUp)) ▸ object
  cases meaning with
  | scalar lookedUp scalar =>
    have kind := kindOf lookedUp
    cases scalar <;> simp_all
  | array lookedUp kind _ _ _ =>
    have impossible : Kind.Array = Kind.Object := kind.symm.trans (kindOf lookedUp)
    cases impossible
  | object lookedUp kind chain owned names values =>
    have sameNode := ok_injective (read.symm.trans lookedUp)
    subst_vars
    have sameKeys := chain.unique ordered
    refine ⟨document, _, decoded, .object read object chain owned names values, ?_, ?_, copied⟩
    · exact fun _ other => (IndexedValue.object read object chain owned names values).unique other
    · simpa only [names, sameKeys] using distinct

/-- The unique indexed meaning of a successful JOSE object read stays
within the shared depth, string, object-member and node limits recursively. -/
theorem snapshot_indexed_profile {capacity : Usize} {source : Slice U8}
    {limits : Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      JsonProtoSpec.Within (profileLimits limits capacity) false (.object members) := by
  obtain ⟨document, members, decoded, meaning, _, _, _⟩ := snapshot_json_meaning parsed
  have general : decode_with capacity source limits .Alternate = ok (.Ok document) := decoded
  exact ⟨document, members, decoded, meaning, indexed_root_within general meaning false⟩

private theorem indexed_header_value {capacity : Usize} {source : Slice U8} {index : parse.Index capacity}
    {doc : indexed.IndexedObject capacity} {slot : Usize} {node : Node} {value : JsonProtoSpec.Value}
    (meaning : IndexedValue source index slot value) (read : readNode index slot = ok node)
    (found : nodeAt doc slot = some node) :
    headerValue doc source slot = headerJsonValue value := by
  cases meaning with
  | scalar lookedUp scalar =>
    have same := ok_injective (read.symm.trans lookedUp)
    subst_vars
    cases scalar with
    | string kind advance decoded =>
      simp only [headerValue, found, kind, headerJsonValue]
      rw [span_text_of_scalars ⟨_, _, advance, decoded, rfl⟩]
    | null kind => simp [headerValue, found, kind, headerJsonValue]
    | false kind => simp [headerValue, found, kind, headerJsonValue]
    | true kind => simp [headerValue, found, kind, headerJsonValue]
    | number kind _ => simp [headerValue, found, kind, headerJsonValue]
  | array lookedUp kind _ _ _ =>
    have same := ok_injective (read.symm.trans lookedUp)
    subst_vars
    simp [headerValue, found, kind, headerJsonValue]
  | object lookedUp kind _ _ _ _ =>
    have same := ok_injective (read.symm.trans lookedUp)
    subst_vars
    simp [headerValue, found, kind, headerJsonValue]

private theorem indexed_object_members {capacity : Usize} {source : Slice U8} {index : parse.Index capacity}
    {doc : indexed.IndexedObject capacity} {members : List (List Char × JsonProtoSpec.Value)}
    {indexed : Usize → JoseProtoSpec.Value} {semantic : JsonProtoSpec.Value → JoseProtoSpec.Value}
    (copied : ∀ i : Usize, nodeAt doc i =
      if i.val < index.len.val then index.nodes.val[i.val]? else none)
    (project : ∀ {slot node value}, IndexedValue source index slot value → readNode index slot = ok node →
      nodeAt doc slot = some node → indexed slot = semantic value)
    (chain : MemberChain source index first keys)
    (occupied : ∀ child ∈ keys, child.1.val < index.len.val)
    (names : members.map Prod.fst = keys.map Prod.snd)
    (values : List.Forall₂ (IndexedValue source index) (keys.map Prod.fst) (members.map Prod.snd)) :
    ∃ children, SiblingChain doc (if first = NO_NODE then none else some first) children ∧
      (children.map fun entry => (spanText source entry.2.name, indexed entry.1)) =
        projectJsonMembers semantic members := by
  induction chain generalizing members with
  | empty =>
    cases members with
    | nil => exact ⟨[], by simpa using (SiblingChain.nil (doc := doc)), rfl⟩
    | cons _ _ => simp at names
  | @child slot node start key tail present read advance decoded rest ih =>
    cases members with
    | nil => simp at names
    | cons member members =>
      simp only [List.map_cons, List.cons.injEq] at names
      have tailOccupied item listed := occupied item (List.mem_cons_of_mem _ listed)
      simp only [List.map_cons] at values
      cases values with
      | cons value tailValues =>
        obtain ⟨children, follows, projected⟩ := ih tailOccupied names.2 tailValues
        have inUse := occupied (slot, key) (by simp)
        have found : nodeAt doc slot = some node := by
          rw [copied, ite_eq_left inUse, index_lookup_value read]
        have next : Node.next_sibling node = ok (if node.next = NO_NODE then none else some node.next) := by
          by_cases absent : node.next = NO_NODE <;> simp [Node.next_sibling, absent]
        refine ⟨(slot, node) :: children, ?_, ?_⟩
        · rw [ite_eq_right present]
          exact .cons found next follows
        · have spelling : spanText source node.name = JoseJsonNames.nameBytes key :=
            span_text_of_scalars ⟨_, _, advance, decoded, rfl⟩
          simp only [List.map_cons, projectJsonMembers] at projected ⊢
          rw [spelling, project value read found, names.1, projected]

private theorem snapshot_project_json {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {document : Document capacity} {members children}
    {indexed : Usize → JoseProtoSpec.Value} {semantic : JsonProtoSpec.Value → JoseProtoSpec.Value}
    (decoded : fictionet_proto_json.decode capacity source limits = ok (.Ok document))
    (meaning : IndexedValue source document.index 0#usize (.object members))
    (copied : ∀ i : Usize, nodeAt doc i =
      if i.val < document.index.len.val then document.index.nodes.val[i.val]? else none)
    (project : ∀ {slot node value}, IndexedValue source document.index slot value → readNode document.index slot =
      ok node → nodeAt doc slot = some node → indexed slot = semantic value)
    (rootChildren : SnapshotRootChildren doc source children) :
    (children.map fun entry => (spanText source entry.2.name, indexed entry.1)) =
      projectJsonMembers semantic members := by
  obtain ⟨root, cursor, snapshotRoot, _, snapshotFirst, chain, _, _⟩ := rootChildren
  cases meaning with
  | scalar _ scalar => cases scalar
  | object read _ memberChain owned names values =>
    obtain ⟨sharedChildren, siblings, projected⟩ :=
      indexed_object_members copied project memberChain (fun child listed => (owned child listed).2.1) names values
    have inRoot : (0#usize).val < document.index.len.val := (document_node_bound
      (show decode_with capacity source limits .Alternate = ok (.Ok document) from decoded)).1
    rw [copied, ite_eq_left inRoot, index_lookup_value read] at snapshotRoot
    cases Option.some.inj snapshotRoot
    have first : Node.first_child root = ok (if root.first = NO_NODE then none else some root.first) := by
      by_cases absent : root.first = NO_NODE <;> simp [Node.first_child, absent]
    cases ok_injective (snapshotFirst.symm.trans first)
    rw [chain.unique siblings, projected]

/-- The translated protected-header checker tests the JOSE grammar of the
unique shared semantic object returned by the general JSON parser. -/
theorem snapshot_json_header {capacity : Usize} {source expected : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (expectedAscii : JoseAsciiAgreement.IsAscii expected.val) :
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      (jwt.check_header (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source expected = ok (.Ok ()) ↔
        JoseProtoSpec.HeaderGrammar expected.val (headerJsonMembers members)) := by
  obtain ⟨document, members, decoded, meaning, _, _, copied⟩ := snapshot_json_meaning parsed
  obtain ⟨_, rootChildren, grammar⟩ := snapshot_header_complete parsed expectedAscii
  rw [snapshot_project_json decoded meaning copied indexed_header_value rootChildren] at grammar
  exact ⟨document, members, decoded, meaning, grammar⟩

/-- After object parsing, translated JWK acceptance is exactly the JWK
grammar over the shared semantic object and the requested key bytes. -/
theorem snapshot_json_jwk {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (raw : Wire.Bytes) (seed : Option Wire.Bytes) :
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      ((∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
          key.d.map Array.val = seed) ↔
        JoseProtoSpec.JwkGrammar JoseProtoSpec.base64url (headerJsonMembers members) raw seed) := by
  obtain ⟨document, members, decoded, meaning, _, _, copied⟩ := snapshot_json_meaning parsed
  obtain ⟨_, rootChildren, grammar⟩ := snapshot_jwk_acceptance_complete parsed raw seed
  rw [snapshot_project_json decoded meaning copied indexed_header_value rootChildren] at grammar
  exact ⟨document, members, decoded, meaning, grammar⟩

/-- A successful JSON object read fixes the index and its full semantic
member list, including exact decimals and ordered arrays. -/
theorem decoded_object_members_unique {capacity : Usize} {source : Slice U8} {limits : Limits}
    {first second : Document capacity} {left right}
    (firstRead : fictionet_proto_json.decode capacity source limits = ok (.Ok first))
    (secondRead : fictionet_proto_json.decode capacity source limits = ok (.Ok second))
    (leftValue : IndexedValue source first.index 0#usize (.object left))
    (rightValue : IndexedValue source second.index 0#usize (.object right)) : left = right := by
  have same := core.result.Result.Ok.inj (ok_injective (firstRead.symm.trans secondRead))
  subst second
  cases leftValue.unique rightValue
  rfl

/-- The indexed meaning of a decoded object supplies the translated JOSE snapshot. -/
theorem translated_object_of_meaning {capacity : Usize} {source : Slice U8} {limits : Limits}
    {document : Document capacity} {members}
    (decoded : fictionet_proto_json.decode capacity source limits = ok (.Ok document))
    (meaning : IndexedValue source document.index 0#usize (.object members)) :
    ∃ doc, indexed.object capacity source limits = ok (.Ok doc) := by
  obtain ⟨_, _, root, read, stored⟩ := translated_json_root decoded
  cases meaning with
  | scalar _ scalar => cases scalar
  | object found kind _ _ _ _ =>
    have same : root = _ := Option.some.inj (stored.symm.trans (index_lookup_value found))
    exact (translated_object_acceptance capacity source limits).mpr ⟨document, root, decoded, read, same ▸ kind⟩

/-- The translated JWK decoder accepts exactly a shared JSON object with
the typed OKP fields and returns its specified public key and optional seed. -/
theorem shared_typed_jwk_acceptance {capacity : Usize} {source : Slice U8} {limits : Limits}
    {raw : Bytes} {seed : Option Bytes} :
    (∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
      key.d.map Array.val = seed) ↔
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      JoseProtoSpec.JwkGrammar base64url (headerJsonMembers members) raw seed := by
  constructor
  · rintro ⟨key, decoded, exactKey, exactSeed⟩
    have ⟨result, parsed, followed⟩ := (bind_returns _ _ _).mp
      (show jwk.decode_jwk capacity source limits = ok (.Ok key) by exact decoded)
    cases result with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at followed
    | Ok doc =>
      obtain ⟨document, members, read, meaning, grammar⟩ := snapshot_json_jwk parsed raw seed
      exact ⟨document, members, read, meaning, grammar.mp ⟨key, decoded, exactKey, exactSeed⟩⟩
  · rintro ⟨document, members, decoded, meaning, grammar⟩
    obtain ⟨doc, parsed⟩ := translated_object_of_meaning decoded meaning
    obtain ⟨document', members', decoded', meaning', agreement⟩ := snapshot_json_jwk parsed raw seed
    have sameMembers := decoded_object_members_unique decoded' decoded meaning' meaning
    subst members'
    exact agreement.mpr grammar

/-- A JWK decoded by the Rust entry point has the public members required
by RFC 7638. The Rust thumbprint hashes exactly their canonical UTF-8 and
writes the unpadded base64url SHA-256 digest. The optional seed is irrelevant
to both the hash input and the digest. -/
theorem shared_decoded_jwk_thumbprint {H : Type} (hash : jwk.Sha256 H)
    (hashes : Sha256Agreement hash) {capacity : Usize} {source : Slice U8}
    {limits : Limits} {key : jwk.Jwk} (decoded : jwk.decode_jwk capacity source limits = ok (.Ok key))
    (output : Array U8 43#usize) :
    ∃ document : Document capacity, ∃ members, ∃ input : Array U8 79#usize, ∃ digest final,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      jwk.thumbprint_input sharedBase64 key.public (Array.repeat 79#usize 0#u8) = ok (.Ok (), input) ∧
      JoseProtoSpec.thumbprintInputFromMembers (headerJsonMembers members) = some input.val ∧
      hash.digest (Array.to_slice input) = ok digest ∧
      digest.val = CryptoSpec.sha256Digest input.val ∧
      jwk.thumbprint sharedBase64 hash key.public output = ok (.Ok (), final) ∧
      JoseProtoSpec.thumbprintFromMembers base64url (headerJsonMembers members) = some final.val := by
  obtain ⟨document, members, read, meaning, grammar⟩ :=
    shared_typed_jwk_acceptance.mp ⟨key, decoded, rfl, rfl⟩
  obtain ⟨input, digest, final, canonicalizes, canonical, hashesInput, digestMeaning, writes, written⟩ :=
    translated_thumbprint sharedBase64 hash json_base64_encodes hashes key.public output
  exact ⟨document, members, input, digest, final, read, meaning, canonicalizes,
    canonical ▸ JoseProtoSpec.thumbprint_input_uses_public_members _ _ _ _ grammar,
    hashesInput, digestMeaning, writes,
    written ▸ JoseProtoSpec.thumbprint_uses_public_members _ _ _ _ grammar⟩

private theorem public_jwk_agrees (capacity : Usize) (source : Slice U8) (limits : Limits) (raw : Bytes) :
    (∃ key, jwk.decode_public_jwk capacity source limits = ok (.Ok key) ∧ key.x.val = raw) ↔
    ∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
      key.d.map Array.val = none := by
  constructor
  · rintro ⟨key, decoded, rawKey⟩
    unfold jwk.decode_public_jwk at decoded
    obtain ⟨object, parsed, decoded⟩ := (bind_returns _ _ _).mp decoded
    cases object with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
    | Ok doc =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at decoded
      obtain ⟨seed, seedRead, decoded⟩ := (bind_returns _ _ _).mp decoded
      cases seed with
      | some handle => cases ok_injective decoded
      | none =>
        refine ⟨⟨key, none⟩, ?_, rawKey, rfl⟩
        simp [jwk.decode_jwk, parsed, decoded, seedRead, lift,
          core.result.Result.Insts.CoreOpsTry.branch]
  · rintro ⟨key, decoded, rawKey, absent⟩
    unfold jwk.decode_jwk at decoded
    obtain ⟨object, parsed, decoded⟩ := (bind_returns _ _ _).mp decoded
    cases object with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
    | Ok doc =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decoded
      obtain ⟨publicResult, publicRead, decoded⟩ := (bind_returns _ _ _).mp decoded
      cases publicResult with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
      | Ok publicKey =>
        simp only [bind_ok, lift] at decoded
        obtain ⟨seed, seedRead, decoded⟩ := (bind_returns _ _ _).mp decoded
        cases seed with
        | none =>
          have exactKey := core.result.Result.Ok.inj (ok_injective decoded)
          subst key
          exact ⟨publicKey, by simp [jwk.decode_public_jwk, parsed, publicRead, seedRead, lift,
            core.result.Result.Insts.CoreOpsTry.branch], rawKey⟩
        | some handle =>
          obtain ⟨seedResult, _, decoded⟩ := (bind_returns _ _ _).mp decoded
          cases seedResult with
          | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at decoded
          | Ok seed =>
            simp only [bind_ok] at decoded
            have exactKey := core.result.Result.Ok.inj (ok_injective decoded)
            subst key
            cases absent

/-- The public-only translated decoder accepts the same grammar with an
absent private member and returns the exact public key bytes. -/
theorem shared_typed_public_jwk_acceptance {capacity : Usize} {source : Slice U8} {limits : Limits}
    {raw : Bytes} :
    (∃ key, jwk.decode_public_jwk capacity source limits = ok (.Ok key) ∧ key.x.val = raw) ↔
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      JoseProtoSpec.JwkGrammar base64url (headerJsonMembers members) raw none :=
  (public_jwk_agrees capacity source limits raw).trans shared_typed_jwk_acceptance

/-- JWS acceptance uses the shared semantic header and the verifier's
verdict on the received signing prefix. -/
theorem snapshot_json_verify_jws {V : Type} (impl : jwt.VerifyEd25519 V) (equation : JoseProtoSpec.Equation)
    (verifier : VerifierAgreement impl equation) {capacity : Usize} {wire expected header : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {decoded : compact.DecodedJws}
    {outHeader outPayload : Slice U8} {doc : indexed.IndexedObject capacity}
    (accepted : compact.decode_jws sharedBase64 wire workspace.header workspace.payload =
      ok (.Ok decoded, outHeader, outPayload))
    (prefixRead : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨decoded.header_bytes⟩ outHeader = ok header)
    (parsed : indexed.object capacity header workspace.json_limits = ok (.Ok doc))
    (expectedAscii : JoseAsciiAgreement.IsAscii expected.val) :
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity header workspace.json_limits = ok (.Ok document) ∧
      IndexedValue header document.index 0#usize (.object members) ∧
      ((∃ final back, jwt.verify_jws capacity impl wire expected key workspace =
          ok (.Ok decoded.payload_bytes, final, back)) ↔
        JoseProtoSpec.HeaderGrammar expected.val (headerJsonMembers members) ∧
        CryptoSpec.ed25519Verify equation.usesCofactor key.val
          (wire.val.take decoded.signing_end.val) decoded.signature.val = true) := by
  obtain ⟨document, members, decodedHeader, meaning, _, _, copied⟩ := snapshot_json_meaning parsed
  obtain ⟨_, rootChildren, grammar⟩ :=
    snapshot_verify_jws impl equation verifier accepted prefixRead parsed expectedAscii
  rw [snapshot_project_json decodedHeader meaning copied indexed_header_value rootChildren] at grammar
  exact ⟨document, members, decodedHeader, meaning, grammar⟩

/-- The audience accepts string arrays with their original element order. -/
def jsonStringItems : List JsonProtoSpec.Value → Option (List Wire.Bytes)
  | [] => some []
  | item :: tail => do
    let text ← JoseProtoSpec.TextValue (headerJsonValue item)
    let rest ← jsonStringItems tail
    return text :: rest

/-- The registered claim types use decoded text, exact rationals, and
ordered arrays of strings. A mixed array has no registered claim shape. -/
def claimJsonValue : JsonProtoSpec.Value → JoseProtoSpec.Value
  | .number decimal => .number (decimalDate decimal)
  | .array items => (jsonStringItems items).elim .other .texts
  | value => headerJsonValue value

abbrev claimJsonMembers := projectJsonMembers claimJsonValue

private theorem equivalent_string_items {left right : List JsonProtoSpec.Value}
    (same : JsonProtoSpec.EquivalentItems left right) : jsonStringItems left = jsonStringItems right := by
  induction left generalizing right with
  | nil => cases same; rfl
  | cons _ _ ih =>
    cases same with
    | cons item tail =>
      simp only [jsonStringItems, equivalent_header_value item, ih tail]

/-- Equivalent JSON values project to identical registered claim values,
including ordered string audiences and exact normalized numbers. -/
theorem claim_json_value_equivalent {value other : JsonProtoSpec.Value}
    (same : JsonProtoSpec.Equivalent value other) : claimJsonValue value = claimJsonValue other := by
  cases same <;> try rfl
  case array items => simp only [claimJsonValue, equivalent_string_items items]

/-- Equivalent objects admit the same claims, with the same projected
values for every registered field. -/
theorem claims_json_grammar_equivalent {claims : JoseProtoSpec.Claims}
    {left right : List (List Char × JsonProtoSpec.Value)}
    (same : JsonProtoSpec.Equivalent (.object left) (.object right)) :
    JoseProtoSpec.ClaimsGrammar (claimJsonMembers left) claims ↔
      JoseProtoSpec.ClaimsGrammar (claimJsonMembers right) claims := by
  have perm := equivalent_object_projection claim_json_value_equivalent same
  have preserves {a b : JoseProtoSpec.Object} (order : a.Perm b) :
      JoseProtoSpec.ClaimsGrammar a claims → JoseProtoSpec.ClaimsGrammar b claims := by
    intro checked
    obtain ⟨unique, lookups⟩ := permuted_unique_lookups order checked.1
    simpa only [JoseProtoSpec.ClaimsGrammar, lookups, checked.1, unique, true_and] using checked
  exact ⟨preserves perm, preserves perm.symm⟩

/-- Member reordering and recursive JSON equivalence preserve both
refusal and the exact result of reading registered claims. -/
theorem read_claims_json_equivalent {left right : List (List Char × JsonProtoSpec.Value)}
    (same : JsonProtoSpec.Equivalent (.object left) (.object right)) :
    JoseProtoSpec.readClaims (claimJsonMembers left) = JoseProtoSpec.readClaims (claimJsonMembers right) := by
  apply Option.ext
  intro claims
  rw [JoseProtoSpec.readClaims_iff, JoseProtoSpec.readClaims_iff]
  exact claims_json_grammar_equivalent same

private theorem indexed_array_strings {capacity : Usize} {source : Slice U8} {index : parse.Index capacity}
    {doc : indexed.IndexedObject capacity}
    (copied : ∀ i : Usize, nodeAt doc i =
      if i.val < index.len.val then index.nodes.val[i.val]? else none)
    (chain : JsonProtoSpec.Runtime.SiblingChain index first slots)
    (occupied : ∀ slot ∈ slots, slot.val < index.len.val)
    (decoded : List.Forall₂ (IndexedValue source index) slots items) :
    ∃ children, SiblingChain doc (if first = NO_NODE then none else some first) children ∧
      (if children.all (isString ∘ Prod.snd) then
        some (children.map fun entry => spanText source entry.2.span) else none) = jsonStringItems items := by
  induction chain generalizing items with
  | empty =>
    cases decoded
    exact ⟨[], by simpa using (SiblingChain.nil (doc := doc)), rfl⟩
  | @child slot node tail present read rest ih =>
    cases decoded with
    | cons item following =>
      rename_i headValue remainingValues
      obtain ⟨children, follows, projected⟩ := ih
        (fun child listed => occupied child (List.mem_cons_of_mem _ listed)) following
      have inside := occupied slot (by simp)
      have found : nodeAt doc slot = some node := by
        rw [copied, ite_eq_left inside, index_lookup_value read]
      have next : Node.next_sibling node = ok (if node.next = NO_NODE then none else some node.next) := by
        by_cases missing : node.next = NO_NODE <;> simp [Node.next_sibling, missing]
      refine ⟨(slot, node) :: children, ?_, ?_⟩
      · rw [ite_eq_right present]
        exact .cons found next follows
      · have headProjected :
          (if isString node then some (spanText source node.span) else none) =
            JoseProtoSpec.TextValue (headerJsonValue headValue) := by
          rw [← indexed_header_value item read found]
          cases kind : node.kind <;> simp [isString, headerValue, found, kind, JoseProtoSpec.TextValue]
        simp only [List.all_cons, List.map_cons, Function.comp_apply, jsonStringItems]
        rw [← headProjected, ← projected]
        cases isString node <;> cases children.all (isString ∘ Prod.snd) <;> rfl

private theorem indexed_claim_value {capacity : Usize} {source : Slice U8} {limits : Limits}
    {index : parse.Index capacity} {doc : indexed.IndexedObject capacity} {arrays : Usize → List (Usize × Node)}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (copied : ∀ i : Usize, nodeAt doc i =
      if i.val < index.len.val then index.nodes.val[i.val]? else none)
    (arrayChildren : ArrayChildren doc arrays)
    {slot : Usize} {node : Node} {value : JsonProtoSpec.Value}
    (meaning : IndexedValue source index slot value) (read : readNode index slot = ok node)
    (found : nodeAt doc slot = some node) :
    claimValue doc source arrays slot = claimJsonValue value := by
  cases meaning with
  | scalar lookedUp scalar =>
    have same := ok_injective (read.symm.trans lookedUp)
    subst_vars
    cases scalar with
    | string kind advance decoded =>
      simp only [claimValue, found, kind, claimJsonValue, headerJsonValue]
      rw [span_text_of_scalars ⟨_, _, advance, decoded, rfl⟩]
    | null kind => simp [claimValue, found, kind, claimJsonValue, headerJsonValue]
    | false kind => simp [claimValue, found, kind, claimJsonValue, headerJsonValue]
    | true kind => simp [claimValue, found, kind, claimJsonValue, headerJsonValue]
    | number kind decimal =>
      obtain ⟨_, normalized, rational⟩ := snapshot_numeric_date_agreement parsed found kind
      rw [decimal] at normalized
      simp [claimValue, found, kind, rational, claimJsonValue, Option.some.inj normalized]
  | object lookedUp kind _ _ _ _ =>
    have same := ok_injective (read.symm.trans lookedUp)
    subst_vars
    simp [claimValue, found, kind, claimJsonValue, headerJsonValue]
  | array lookedUp kind chain owned values =>
    rename_i arrayNode slots items
    have same := ok_injective (read.symm.trans lookedUp)
    subst arrayNode
    obtain ⟨children, shared, projected⟩ := indexed_array_strings copied chain
      (fun child listed => (owned child listed).2.1) values
    obtain ⟨cursor, first, siblings⟩ := arrayChildren slot _ found kind
    have firstShared : Node.first_child node = ok (if node.first = NO_NODE then none else some node.first) := by
      by_cases missing : node.first = NO_NODE <;> simp [Node.first_child, missing]
    cases ok_injective (first.symm.trans firstShared)
    simp only [claimValue, found, kind, claimJsonValue, ← projected]
    rw [siblings.unique shared]
    split <;> rfl

/-- The translated claim parser checks the RFC shapes over the shared
semantic object, including exact NumericDates and ordered string audiences. -/
theorem snapshot_json_claims {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object members) ∧
      ((∃ spans, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source = ok (.Ok spans)) ↔
        ∃ claims, JoseProtoSpec.ClaimsGrammar (claimJsonMembers members) claims) := by
  obtain ⟨document, members, decoded, meaning, _, _, copied⟩ := snapshot_json_meaning parsed
  obtain ⟨_, _, rootChildren, arrays, grammar⟩ := snapshot_claims_complete parsed
  rw [snapshot_project_json decoded meaning copied (indexed_claim_value parsed copied arrays) rootChildren] at grammar
  exact ⟨document, members, decoded, meaning, grammar⟩

/-- After signature verification and payload parsing, JWT acceptance checks
the registered claim shapes of the shared semantic payload. -/
theorem snapshot_json_verify_jwt {V : Type} (verifier : jwt.VerifyEd25519 V)
    {capacity : Usize} {wire expected payload : Slice U8} {key : Array U8 32#usize}
    {workspace returned : jwt.Workspace} {restore : jwt.Workspace → jwt.Workspace}
    {payloadBytes : Usize} {doc : indexed.IndexedObject capacity}
    (verified : jwt.verify_jws capacity verifier wire expected key workspace =
      ok (.Ok payloadBytes, returned, restore))
    (prefixRead : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨payloadBytes⟩ returned.payload = ok payload)
    (parsed : indexed.object capacity payload returned.json_limits = ok (.Ok doc)) :
    ∃ document : Document capacity, ∃ members,
      fictionet_proto_json.decode capacity payload returned.json_limits = ok (.Ok document) ∧
      IndexedValue payload document.index 0#usize (.object members) ∧
      ((∃ claims final back, jwt.verify_jwt capacity verifier wire expected key workspace =
          ok (.Ok ⟨payloadBytes, claims⟩, final, back)) ↔
        ∃ claims, JoseProtoSpec.ClaimsGrammar (claimJsonMembers members) claims) := by
  obtain ⟨document, members, decoded, meaning, _, _, copied⟩ := snapshot_json_meaning parsed
  obtain ⟨_, _, rootChildren, arrays, grammar⟩ := snapshot_verify_jwt_claims verifier verified prefixRead parsed
  rw [snapshot_project_json decoded meaning copied (indexed_claim_value parsed copied arrays) rootChildren] at grammar
  exact ⟨document, members, decoded, meaning, grammar⟩

end JoseCodec
