module

public import JoseJsonChains
public import JoseDecodedClaims
public import JoseJwkSound
public import JoseVerifyCodec
public import JoseConcreteCompact

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open JoseIndexedAgreement (nodeAt SiblingChain MemberChecks isString stringsChecks)
open JoseAsciiAgreement (IsAscii)
open JoseProtoSpec
open JsonProtoSpec.Runtime (index_lookup_value)
open JsonChains (Chain decoded_complete decoded_object_order)
open Wire (Bytes)

/-- The root's occupied children in sibling order, with their decoded names distinct. -/
def SnapshotRootChildren {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (source : Slice U8) (children : List (Usize × Node)) : Prop :=
  ∃ root cursor, nodeAt doc 0#usize = some root ∧ root.kind = .Object ∧
    Node.first_child root = ok cursor ∧ SiblingChain doc cursor children ∧
    (∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize) ∧
    (children.map fun entry => spanText source entry.2.name).Nodup

private theorem first_child_cursor (node : Node) :
    Node.first_child node = ok (if node.first = NO_NODE then none else some node.first) := by
  by_cases absent : node.first = NO_NODE <;> simp [Node.first_child, absent]

private theorem chain_snapshot {capacity : Usize} {index : parse.Index capacity}
    {doc : indexed.IndexedObject capacity}
    (copied : ∀ i, i.val < index.len.val → nodeAt doc i = index.nodes.val[i.val]?)
    (chain : Chain index index.len parent cursor slots) :
    ∃ children, SiblingChain doc (if cursor = NO_NODE then none else some cursor) children := by
  induction chain with
  | nil => exact ⟨[], by simpa using (SiblingChain.nil (doc := doc))⟩
  | @cons i node tail present inside _ read _ rest ih =>
    obtain ⟨children, copiedTail⟩ := ih
    rw [ite_eq_right present]
    exact ⟨(i, node) :: children, .cons ((copied i inside).trans (index_lookup_value read))
      (by by_cases absent : node.next = NO_NODE <;> simp [Node.next_sibling, absent]) copiedTail⟩

private theorem sibling_lookup {capacity : Usize} {doc : indexed.IndexedObject capacity}
    (chain : SiblingChain doc cursor children) (member : entry ∈ children) :
    nodeAt doc entry.1 = some entry.2 := by
  induction chain with
  | nil => simp at member
  | cons head _ _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact head
    · exact ih later

private theorem aligned_slots {children : List (Usize × Node)} {members : List (Usize × List Char)}
    {relation : Usize × Node → Usize × List Char → Prop}
    (aligned : List.Forall₂ (fun child member => child.1 = member.1 ∧ relation child member)
      children members) : children.map Prod.fst = members.map Prod.fst := by
  induction aligned with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons, head.1, ih]

/-- Every successful object snapshot supplies a complete root chain and all
array chains, with the root's names distinct after UTF-8 projection. -/
theorem snapshot_chains {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ children arrays, SnapshotRootChildren doc source children ∧ ArrayChildren doc arrays := by
  classical
  obtain ⟨document, root, decoded, rootRead, object⟩ :=
    (translated_object_acceptance capacity source limits).mp ⟨doc, parsed⟩
  obtain ⟨occupied, fits, found, accessor, stored⟩ := translated_json_root decoded
  have sameRoot : found = root := Option.some.inj (ok_injective (accessor.symm.trans rootRead))
  subst found
  obtain ⟨snapshot, evaluated, _, _, _, _, copied⟩ := translated_object_snapshot decoded stored object
  have same := core.result.Result.Ok.inj (ok_injective (evaluated.symm.trans parsed))
  subst snapshot
  have copiedSlot (i : Usize) (inside : i.val < document.index.len.val) :
      nodeAt doc i = document.index.nodes.val[i.val]? := by rw [copied, ite_eq_left inside]
  have readSlot {i : Usize} {node : Node} (stored : document.index.nodes.val[i.val]? = some node) :
      Array.index_usize document.index.nodes i = ok node := by
    simp [Array.index_usize, Array.getElem?_Usize_eq, stored]
  have inRoot : (0#usize).val < document.index.len.val := by
    change 0 < document.index.len.val
    omega
  have complete := decoded_complete decoded
  have rootReadSlot := readSlot (i := 0#usize) stored
  obtain ⟨rootSlots, rootChain⟩ := complete 0#usize root inRoot rootReadSlot
  obtain ⟨members, memberSlots, memberChain, ordered⟩ :=
    decoded_object_order decoded rootReadSlot inRoot object rootChain
  have inUse (entry : Usize × List Char) (member : entry ∈ members) :
      entry.1.val < document.index.len.val := by
    have mapped : entry.1 ∈ members.map Prod.fst := List.mem_map_of_mem member
    rw [memberSlots] at mapped
    exact (rootChain.chain.member mapped).2.1
  obtain ⟨children, follows, aligns⟩ := snapshot_member_chain doc fits copiedSlot memberChain inUse
  have childSlots : children.map Prod.fst = rootSlots := (aligned_slots aligns).trans memberSlots
  have correctParent (entry : Usize × Node) (member : entry ∈ children) :
      entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧ entry.2.parent = 0#usize := by
    have mapped : entry.1 ∈ children.map Prod.fst := List.mem_map_of_mem member
    rw [childSlots] at mapped
    obtain ⟨_, inside, nonroot, original, lookup, belongs⟩ := rootChain.chain.member mapped
    have found := sibling_lookup follows member
    have originalFound := (copiedSlot entry.1 inside).trans (index_lookup_value lookup)
    have sameNode := Option.some.inj (originalFound.symm.trans found)
    refine ⟨?_, found, sameNode ▸ belongs⟩
    exact fun zero => nonroot (UScalar.eq_of_val_eq (by simpa using zero))
  have arrayChain (i : Usize) (node : Node) (found : nodeAt doc i = some node) :
      ∃ children cursor, Node.first_child node = ok cursor ∧ SiblingChain doc cursor children := by
    rw [copied] at found
    split at found
    · obtain ⟨_, chain⟩ := complete i node (by assumption) (readSlot found)
      obtain ⟨children, walk⟩ := chain_snapshot copiedSlot chain.chain
      exact ⟨children, _, first_child_cursor node, walk⟩
    · simp at found
  have arrayExists (i : Usize) : ∃ children,
      ∀ node, nodeAt doc i = some node → node.kind = .Array →
        ∃ cursor, Node.first_child node = ok cursor ∧ SiblingChain doc cursor children := by
    cases found : nodeAt doc i with
    | none => exact ⟨[], by simp⟩
    | some node =>
      obtain ⟨children, cursor, first, chain⟩ := arrayChain i node found
      refine ⟨children, ?_⟩
      intro other read _
      cases Option.some.inj read
      exact ⟨cursor, first, chain⟩
  refine ⟨children, (fun i => Classical.choose (arrayExists i)), ?_, ?_⟩
  · exact ⟨root, _, (copiedSlot 0#usize inRoot).trans stored, object, first_child_cursor root,
      follows, correctParent, snapshot_ordered_names aligns ordered⟩
  · exact fun i => Classical.choose_spec (arrayExists i)

/-- The occupied root determines one decoded header or claims object. -/
theorem SnapshotRootChildren.unique {capacity : Usize} {source : Slice U8}
    {doc : indexed.IndexedObject capacity} {left right : List (Usize × Node)}
    (a : SnapshotRootChildren doc source left) (b : SnapshotRootChildren doc source right) :
    left = right := by
  obtain ⟨_, _, foundA, _, firstA, chainA, _⟩ := a
  obtain ⟨_, _, foundB, _, firstB, chainB, _⟩ := b
  cases Option.some.inj (foundA.symm.trans foundB)
  cases ok_injective (firstA.symm.trans firstB)
  exact chainA.unique chainB

private theorem claim_value_unique {capacity : Usize} {source : Slice U8}
    {doc : indexed.IndexedObject capacity} {left right : Usize → List (Usize × Node)}
    (a : ArrayChildren doc left) (b : ArrayChildren doc right) (i : Usize) :
    claimValue doc source left i = claimValue doc source right i := by
  unfold claimValue
  cases found : nodeAt doc i with
  | none => rfl
  | some node =>
    cases kind : node.kind <;> simp only [kind]
    case Array =>
      obtain ⟨_, firstA, chainA⟩ := a i node found kind
      obtain ⟨_, firstB, chainB⟩ := b i node found kind
      cases ok_injective (firstA.symm.trans firstB)
      rw [chainA.unique chainB]

/-- The translated snapshot's root, exact scalar values and occupied arrays
determine a single registered claim value for each claim. -/
theorem snapshot_claims_unambiguous {capacity : Usize} {source : Slice U8}
    {doc : indexed.IndexedObject capacity} {left right : List (Usize × Node)}
    {arraysA arraysB : Usize → List (Usize × Node)} {claimsA claimsB : Claims}
    (a : SnapshotRootChildren doc source left) (b : SnapshotRootChildren doc source right)
    (childrenA : ArrayChildren doc arraysA) (childrenB : ArrayChildren doc arraysB)
    (meaningA : ClaimsGrammar
      (left.map fun entry => (spanText source entry.2.name, claimValue doc source arraysA entry.1)) claimsA)
    (meaningB : ClaimsGrammar
      (right.map fun entry => (spanText source entry.2.name, claimValue doc source arraysB entry.1)) claimsB) :
    claimsA = claimsB := by
  have same := a.unique b
  subst right
  have values : claimValue doc source arraysA = claimValue doc source arraysB :=
    funext (claim_value_unique childrenA childrenB)
  rw [← values] at meaningB
  exact claims_unambiguous meaningA meaningB

/-- Root member lookup after a successful snapshot costs at most one
member or comparator check per source byte and one final check. -/
theorem snapshot_root_lookup_work {capacity : Usize} {source query : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ root cursor result checks, nodeAt doc 0#usize = some root ∧ Node.first_child root = ok cursor ∧
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member_loop cursor doc source query = ok result ∧
      MemberChecks doc source query cursor result checks ∧ checks ≤ source.val.length + 1 := by
  obtain ⟨_, _, ⟨root, cursor, found, object, first, chain, parents, _⟩, _⟩ := snapshot_chains parsed
  obtain ⟨result, checks, run, counted, bound⟩ := snapshot_member_loop_work parsed found object chain parents
  exact ⟨root, cursor, result, checks, found, first, run, counted, bound⟩

/-- An occupied array's string test follows its decoded element order and
uses at most one check per element plus its final check. -/
theorem snapshot_array_strings_work {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} {index : Usize} {node : Node}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (found : nodeAt doc index = some node) (array : node.kind = .Array) :
    ∃ cursor children, Node.first_child node = ok cursor ∧ SiblingChain doc cursor children ∧
      indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.strings doc index =
        ok (children.all (isString ∘ Prod.snd)) ∧
      stringsChecks children ≤ children.length + 1 ∧
      children.length + 1 ≤ doc.count.val + 1 ∧ doc.count.val + 1 ≤ capacity.val + 1 := by
  obtain ⟨_, arrays, _, arrayChildren⟩ := snapshot_chains parsed
  obtain ⟨cursor, first, chain⟩ := arrayChildren index node found array
  have fits := (snapshot_lexemes parsed).1
  obtain ⟨run, work⟩ := JoseIndexedAgreement.translated_strings doc fits index found first chain
  exact ⟨cursor, arrays index, first, chain, run, work,
    Nat.add_le_add_right chain.length_le_count 1, Nat.add_le_add_right fits 1⟩

/-- Protected-header acceptance over the decoded members of the successful root snapshot. -/
theorem snapshot_header_complete {capacity : Usize} {source expected : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (expectedAscii : IsAscii expected.val) :
    ∃ children, SnapshotRootChildren doc source children ∧
      (jwt.check_header (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source expected = ok (.Ok ()) ↔ HeaderGrammar expected.val
          (children.map fun entry => (spanText source entry.2.name, headerValue doc source entry.1))) := by
  obtain ⟨children, _, rootChildren, _⟩ := snapshot_chains parsed
  obtain ⟨_, _, root, object, first, chain, parents, unique⟩ := id rootChildren
  exact ⟨children, rootChildren, snapshot_header parsed root object first chain parents unique expectedAscii⟩

/-- Registered claims are checked over the decoded root members and array elements. -/
theorem snapshot_claims_complete {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ children arrays, SnapshotRootChildren doc source children ∧ ArrayChildren doc arrays ∧
      ((∃ spans, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
          doc source = ok (.Ok spans)) ↔ ∃ claims, ClaimsGrammar
        (children.map fun entry => (spanText source entry.2.name, claimValue doc source arrays entry.1)) claims) := by
  obtain ⟨children, arrays, rootChildren, arrayChildren⟩ := snapshot_chains parsed
  obtain ⟨_, _, root, object, first, chain, parents, unique⟩ := id rootChildren
  exact ⟨children, arrays, rootChildren, arrayChildren,
    snapshot_claims parsed root object first chain parents unique arrayChildren⟩

/-- JWK acceptance and key bytes over the decoded members of the successful root snapshot. -/
theorem snapshot_jwk_acceptance_complete {capacity : Usize} {source : Slice U8} {limits : Limits}
    {doc : indexed.IndexedObject capacity} (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (raw : Bytes) (seed : Option Bytes) :
    ∃ children, SnapshotRootChildren doc source children ∧
      ((∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
          key.d.map Array.val = seed) ↔ JwkGrammar base64url (children.map fun entry =>
          (spanText source entry.2.name, headerValue doc source entry.1)) raw seed) := by
  obtain ⟨children, _, rootChildren, _⟩ := snapshot_chains parsed
  obtain ⟨_, _, root, object, first, chain, parents, unique⟩ := id rootChildren
  exact ⟨children, rootChildren, snapshot_jwk_acceptance parsed root object first chain parents unique raw seed⟩

/-- After compact decoding and object parsing, JWS acceptance depends on the
decoded header grammar and the verifier's verdict on the received prefix. -/
theorem snapshot_verify_jws {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) {capacity : Usize} {wire expected header : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {decoded : compact.DecodedJws}
    {outHeader outPayload : Slice U8} {doc : indexed.IndexedObject capacity}
    (accepted : compact.decode_jws sharedBase64 wire workspace.header workspace.payload =
      ok (.Ok decoded, outHeader, outPayload))
    (prefixRead : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨decoded.header_bytes⟩ outHeader = ok header)
    (parsed : indexed.object capacity header workspace.json_limits = ok (.Ok doc))
    (expectedAscii : IsAscii expected.val) :
    ∃ children, SnapshotRootChildren doc header children ∧
      ((∃ final back, jwt.verify_jws capacity impl wire expected key workspace =
          ok (.Ok decoded.payload_bytes, final, back)) ↔
        HeaderGrammar expected.val
          (children.map fun entry => (spanText header entry.2.name, headerValue doc header entry.1)) ∧
        CryptoSpec.ed25519Verify equation.usesCofactor key.val
          (wire.val.take decoded.signing_end.val) decoded.signature.val = true) := by
  obtain ⟨children, rootChildren, headerGrammar⟩ := snapshot_header_complete parsed expectedAscii
  refine ⟨children, rootChildren, ?_⟩
  obtain ⟨rawHeader, rawPayload, signature, onWire, _, headerFits, _, payloadFits, _, signatureSize, _, _⟩ :=
    translated_decode_sound sharedBase64 base64url shared_decodesOnly64 wire workspace.header workspace.payload
      decoded outHeader outPayload accepted
  obtain ⟨again, _, _, decodedRun, _, _, _, signed, _, _, _, _⟩ :=
    translated_decode_compact sharedBase64 base64url shared_decodes64 base64url_no_dot
      rawHeader rawPayload signature wire workspace.header workspace.payload onWire signatureSize headerFits payloadFits
  have same := congrArg Prod.fst (ok_injective (decodedRun.symm.trans accepted))
  have sameDecoded : again = decoded := core.result.Result.Ok.inj same
  subst again
  have signingFits : decoded.signing_end.val ≤ wire.val.length := by
    have smaller : (signingInput base64url rawHeader rawPayload).length < wire.val.length := by
      rw [onWire]
      simp [JoseProtoSpec.compact]
    by_contra outside
    have wholeWire : wire.val.length ≤ decoded.signing_end.val := by omega
    rw [List.take_of_length_le wholeWire] at signed
    have equalLength := congrArg List.length signed
    omega
  obtain ⟨signing, signingRead, signingView, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨decoded.signing_end⟩ wire signingFits)
  have signingMeaning : signing.val = wire.val.take decoded.signing_end.val := by
    change signing.val = wire.val.slice 0 decoded.signing_end.val at signingView
    simpa [List.slice] using signingView
  obtain ⟨verify, coreAgreement, invoke⟩ := verifier
  have verdict := invoke key signing decoded.signature
  rw [signingMeaning, coreAgreement _ _ _] at verdict
  rw [← headerGrammar]
  simp only [jwt.verify_jws, accepted, bind_ok, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, Slice.index_SliceIndexRangeToUsizeSliceInst, prefixRead, parsed]
  generalize jwt.check_header
    (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc header expected = check
  cases check with
  | div => simp
  | vis => simp
  | ret result =>
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok acceptedHeader =>
      cases acceptedHeader
      by_cases valid : CryptoSpec.ed25519Verify equation.usesCofactor key.val
          (wire.val.take decoded.signing_end.val) decoded.signature.val = true <;>
        simp [signingRead, verdict, valid]

/-- A verified JWT with a successfully parsed payload accepts exactly the
registered claim shapes of the decoded payload, including array elements. -/
theorem snapshot_verify_jwt_claims {V : Type} (verifier : jwt.VerifyEd25519 V)
    {capacity : Usize} {wire expected payload : Slice U8} {key : Array U8 32#usize}
    {workspace decoded : jwt.Workspace} {restore : jwt.Workspace → jwt.Workspace}
    {payloadBytes : Usize} {doc : indexed.IndexedObject capacity}
    (verified : jwt.verify_jws capacity verifier wire expected key workspace =
      ok (.Ok payloadBytes, decoded, restore))
    (prefixRead : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨payloadBytes⟩ decoded.payload = ok payload)
    (parsed : indexed.object capacity payload decoded.json_limits = ok (.Ok doc)) :
    ∃ children arrays, SnapshotRootChildren doc payload children ∧ ArrayChildren doc arrays ∧
      ((∃ claims final back, jwt.verify_jwt capacity verifier wire expected key workspace =
          ok (.Ok ⟨payloadBytes, claims⟩, final, back)) ↔
        ∃ claims, ClaimsGrammar
          (children.map fun entry => (spanText payload entry.2.name, claimValue doc payload arrays entry.1)) claims) := by
  obtain ⟨children, arrays, rootChildren, arrayChildren, projection⟩ := snapshot_claims_complete parsed
  exact ⟨children, arrays, rootChildren, arrayChildren,
    translated_verify_jwt_claims_of_projection verifier capacity wire expected key workspace decoded restore
      payloadBytes payload doc _ verified prefixRead parsed projection⟩

end JoseCodec
