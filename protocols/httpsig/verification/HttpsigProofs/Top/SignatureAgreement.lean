module

public import HttpsigProofs.Lemmas.SignatureRefinement

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem ascii_octets (chars : List Char) (ascii : ∀ c ∈ chars, c.toNat < 128) :
    ∃ octets : List U8, octets.map charOf = chars := by
  induction chars with
  | nil => exact ⟨[], rfl⟩
  | cons c chars ih =>
    obtain ⟨octets, wire⟩ := ih fun d hd => ascii d (List.mem_cons_of_mem _ hd)
    let octet : U8 := U8.ofNatCore c.toNat (by change c.toNat < 256; exact Nat.lt_trans (ascii c (by simp)) (by decide))
    have same : charOf octet = c := by
      change Char.ofNat c.toNat = c
      simp
    exact ⟨octet :: octets, by simp [same, wire]⟩

private theorem projected_cons
    (run : (component :: components).mapM (SignatureBase.resolve fields context) = .ok values) :
    ∃ value rest, values = value :: rest ∧ SignatureBase.resolve fields context component = .ok value ∧
      components.mapM (SignatureBase.resolve fields context) = .ok rest := by
  rw [List.mapM_cons] at run
  cases head : SignatureBase.resolve fields context component with
  | error err => rw [head] at run; contradiction
  | ok value =>
    cases tail : components.mapM (SignatureBase.resolve fields context) with
    | error err => rw [head, tail] at run; contradiction
    | ok rest =>
      rw [head, tail] at run
      change Except.ok (value :: rest) = .ok values at run
      exact ⟨value, rest, (Except.ok.inj run).symm, rfl, rfl⟩

private def identifierValueLines (components : List SignatureBase.Component) (values : List String) :=
  components.zipWith (fun c v => (SignatureBase.renderComponent c ++ ": " ++ v).toList) values

private theorem canonical_lines_ascii
    (projected : SignatureBase.project fields context input = .ok values)
    (resolved : SignatureBase.signatureBase fields context input = .ok base) :
    ∀ line ∈ SignatureBase.lines input values, ∀ c ∈ line, c.toNat < 128 := by
  unfold SignatureBase.signatureBase at resolved
  rw [projected] at resolved
  cases valid : SignatureBase.validateInput input with
  | error e => rw [valid] at resolved; contradiction
  | ok _ =>
    rw [valid] at resolved
    change (if (SignatureBase.lines input values).all (fun line =>
        line.all (fun c => c.toNat < 128 && c != Char.ofNat 10)) then
      Except.ok (String.ofList ([Char.ofNat 10].intercalate (SignatureBase.lines input values)))
      else Except.error SignatureBase.Error.invalidValue) = .ok base at resolved
    split at resolved
    · rename_i ascii
      intro line present c contained
      have ok := List.all_eq_true.mp (List.all_eq_true.mp ascii line present) c contained
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.1
    · contradiction

/-- The HTTP context supplies one successful resolution witness per represented
    component. Its identifier remains the Structured Fields Item in the arena. -/
def SignatureComponentResolution (input : signature.SignatureInput) (context : signature.Context)
    (capacity : SignatureScratchCapacity) (specFields : SignatureBase.StructuredFields)
    (specContext : SignatureBase.Context) (components : List SignatureBase.Component) : Prop :=
  ∀ index node used item component value, component ∈ components →
    input.nodes.val[index.val]? = some node →
    ItemNodeRepresents input.input used input.nodes index node item →
    StructuredFields.serializeItem item = some (SignatureBase.renderComponent component).toList →
    SignatureBase.resolve specFields specContext component = .ok value →
    ∃ (decoded : signature.Component) (octets : List U8),
      signature.parse_component input.input input.nodes index = .ok (.Ok decoded) ∧
      SignatureValueWrites input.input decoded context capacity octets ∧ octets.map charOf = value.toList

private theorem prepend_signature_line {input : signature.SignatureInput}
    (index : Usize) (node : sf.Node) (used : Usize) (item : StructuredFields.Item)
    (component : SignatureBase.Component) (value : String)
    (live : index ≠ sf.NONE) (read : input.nodes.val[index.val]? = some node)
    (represented : ItemNodeRepresents input.input used input.nodes index node item)
    (encoded : StructuredFields.serializeItem item = some (SignatureBase.renderComponent component).toList)
    (ascii : ∀ c ∈ (SignatureBase.renderComponent component ++ ": " ++ value).toList, c.toNat < 128)
    (resolution : ∃ (decoded : signature.Component) (octets : List U8),
      signature.parse_component input.input input.nodes index = .ok (.Ok decoded) ∧
      SignatureValueWrites input.input decoded context capacity octets ∧ octets.map charOf = value.toList)
    (tailWrite : SignatureLineWrites input.input input.nodes context capacity node.next lines)
    (tailMatch : lines.map (fun (id, value) => (id.map charOf, value.map charOf)) =
      components.zipWith (fun c v => ((SignatureBase.renderComponent c).toList, v.toList)) values) :
    ∃ allLines, SignatureLineWrites input.input input.nodes context capacity index allLines ∧
      allLines.map (fun (id, value) => (id.map charOf, value.map charOf)) =
        (component :: components).zipWith
          (fun c v => ((SignatureBase.renderComponent c).toList, v.toList)) (value :: values) := by
  obtain ⟨id, idWire⟩ := ascii_octets (SignatureBase.renderComponent component).toList fun c present =>
    ascii c (by simp [String.toList_append, present])
  obtain ⟨decoded, valueWire, decodedRun, valueWrite, valueMatch⟩ := resolution
  have readRun : Slice.index_usize input.nodes index = .ok node := by
    simp [Slice.index_usize, read]
  have idWrite := signature_node_serializes_member input.input input.nodes used index index node
    (.item item) id read represented (by simpa only [StructuredFields.serializeMember, idWire] using encoded)
  exact ⟨_, .line index node decoded id valueWire lines live readRun decodedRun idWrite valueWrite tailWrite,
    by simp [idWire, valueMatch, tailMatch]⟩

private theorem represented_signature_lines
    (input : signature.SignatureInput) (context : signature.Context) (capacity : SignatureScratchCapacity)
    (specFields : SignatureBase.StructuredFields) (specContext : SignatureBase.Context)
    (chain : ItemChain input.input input.nodes used floor first last items)
    (identifiers : items.map StructuredFields.serializeItem =
      components.map (fun c => some (SignatureBase.renderComponent c).toList))
    (projected : components.mapM (SignatureBase.resolve specFields specContext) = .ok values)
    (ascii : ∀ line ∈ identifierValueLines components values, ∀ c ∈ line, c.toNat < 128)
    (resolve : SignatureComponentResolution input context capacity specFields specContext components) :
    ∃ lines, SignatureLineWrites input.input input.nodes context capacity first lines ∧
      lines.map (fun (id, value) => (id.map charOf, value.map charOf)) =
        components.zipWith (fun c v => ((SignatureBase.renderComponent c).toList, v.toList)) values := by
  unfold SignatureComponentResolution at resolve
  induction chain generalizing components values with
  | empty floor =>
    cases components with
    | nil => exact ⟨[], .done, rfl⟩
    | cons _ _ => simp at identifiers
  | single floor index finish node item _ _ live read endLink represented =>
    cases components with
    | nil => simp at identifiers
    | cons component components =>
      cases components with
      | cons _ _ => simp at identifiers
      | nil =>
        have encoded : StructuredFields.serializeItem item =
            some (SignatureBase.renderComponent component).toList := by simpa using identifiers
        obtain ⟨value, tail, rfl, resolved, tailProjected⟩ := projected_cons projected
        have empty : tail = [] := (Except.ok.inj tailProjected).symm
        subst tail
        exact prepend_signature_line index node finish item component value live read represented encoded
          (ascii _ (by simp [identifierValueLines])) (resolve _ _ _ _ _ _ (by simp) read represented encoded resolved)
          (by rw [endLink]; exact .done) rfl
  | cons floor index finish last node item nextItem rest _ _ live read represented tail ih =>
    cases components with
    | nil => simp at identifiers
    | cons component components =>
      simp only [List.map_cons, List.cons.injEq] at identifiers
      obtain ⟨encoded, tailEncoded⟩ := identifiers
      obtain ⟨value, remaining, rfl, resolved, tailProjection⟩ := projected_cons projected
      obtain ⟨lines, tailWrite, tailMatches⟩ := ih tailEncoded tailProjection
        (fun line present => ascii line (by simp [identifierValueLines] at present ⊢; exact .inr present))
        (fun index node used item component value present =>
          resolve index node used item component value (List.mem_cons_of_mem _ present))
      exact prepend_signature_line index node finish item component value live read represented encoded
        (ascii _ (by simp [identifierValueLines]))
        (resolve _ _ _ _ _ _ (by simp) read represented encoded resolved) tailWrite tailMatches

private theorem serialize_identifiers (items : List StructuredFields.Item) (identifiers : List String)
    (aligned : items.map StructuredFields.serializeItem = identifiers.map (fun id => some id.toList)) :
    items.mapM StructuredFields.serializeItem = some (identifiers.map String.toList) := by
  induction items generalizing identifiers with
  | nil =>
    cases identifiers with
    | nil => rfl
    | cons _ _ => simp at aligned
  | cons item items ih =>
    cases identifiers with
    | nil => simp at aligned
    | cons id identifiers =>
      simp only [List.map_cons, List.cons.injEq] at aligned
      obtain ⟨head, tail⟩ := aligned
      rw [List.mapM_cons, head, ih _ tail]
      rfl

private theorem erase_duplicate_metadata_keys (keys : List String) :
    List.Sublist keys.eraseDups keys ∧ keys.eraseDups.Nodup := by
  cases keys with
  | nil => simp
  | cons key rest =>
    rw [List.eraseDups_cons]
    let tail := rest.filter (fun k => !(k == key))
    obtain ⟨sub, distinct⟩ := erase_duplicate_metadata_keys tail
    refine ⟨.cons_cons _ (sub.trans List.filter_sublist), List.nodup_cons.mpr ⟨?_, distinct⟩⟩
    intro repeated
    have retained := (List.mem_filter.mp (List.mem_eraseDups.mp repeated)).2
    simp at retained
termination_by keys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem serializable_parameter (key : String) (value : StructuredFields.Bare)
    (goodKey : SignatureBase.sfKey key) (goodValue : SignatureBase.metadataValueValid key value) :
    (StructuredFields.serializeParameter (key.toList, value)).isSome := by
  unfold SignatureBase.sfKey at goodKey
  unfold SignatureBase.metadataValueValid at goodValue
  simp only [Bool.and_eq_true] at goodValue
  obtain ⟨keyWire, keyEncoded⟩ := Option.isSome_iff_exists.mp goodKey
  obtain ⟨valueWire, valueEncoded⟩ := Option.isSome_iff_exists.mp goodValue.2
  cases value <;> simp [StructuredFields.serializeParameter, keyEncoded, valueEncoded]
  case boolean value =>
    cases value <;> simp [valueEncoded]

private theorem serializable_parameters (entries : StructuredFields.Parameters)
    (each : ∀ entry ∈ entries, (StructuredFields.serializeParameter entry).isSome) :
    (entries.mapM StructuredFields.serializeParameter).isSome := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨wire, encodes⟩ := Option.isSome_iff_exists.mp (each head (by simp))
    obtain ⟨wires, tailEncodes⟩ := Option.isSome_iff_exists.mp
      (ih fun entry member => each entry (List.mem_cons_of_mem _ member))
    rw [List.mapM_cons, encodes, tailEncodes]
    rfl

private theorem validated_metadata_encodes (input : SignatureBase.Input)
    (valid : SignatureBase.validateInput input = .ok ()) :
    (StructuredFields.serializeParameters
      (input.metadata.map (fun (key, value) => (key.toList, value)))).isSome := by
  let keys := input.metadata.map Prod.fst
  let encoded := input.metadata.all (fun (k, v) => SignatureBase.sfKey k && SignatureBase.metadataValueValid k v)
  have good : (keys.eraseDups.length != keys.length || !encoded) = false := by
    cases bad : (keys.eraseDups.length != keys.length || !encoded) with
    | false => rfl
    | true =>
      change ((input.metadata.map Prod.fst).eraseDups.length != (input.metadata.map Prod.fst).length ||
        !input.metadata.all (fun p => SignatureBase.sfKey p.1 && SignatureBase.metadataValueValid p.1 p.2)) = true at bad
      cases all : input.components.all SignatureBase.validateComponent <;>
        cases unique : SignatureBase.uniqueComponents input.components <;>
        simp [SignatureBase.validateInput, all, unique, Bind.bind, Except.bind, throw] at valid
      rw [ite_eq_left bad] at valid
      contradiction
  have checks : keys.eraseDups.length = keys.length ∧ encoded = true := by simpa using good
  obtain ⟨sub, distinct⟩ := erase_duplicate_metadata_keys keys
  have noDuplicateKeys : keys.Nodup := sub.eq_of_length checks.1 ▸ distinct
  let entries := input.metadata.map (fun (key, value) => (key.toList, value))
  have noDups : (entries.map Prod.fst).Nodup := by
    simpa only [entries, keys, List.map_map, Function.comp_def] using noDuplicateKeys.map (f := String.toList) (fun _ _ equal => String.toList_injective equal)
  have each : ∀ entry ∈ entries, (StructuredFields.serializeParameter entry).isSome := by
    intro entry present
    obtain ⟨⟨key, value⟩, listed, rfl⟩ := List.mem_map.mp present
    have goodEntry := List.all_eq_true.mp checks.2 (key, value) listed
    simp only [Bool.and_eq_true] at goodEntry
    exact serializable_parameter key value goodEntry.1 goodEntry.2
  obtain ⟨wires, wiresEncoded⟩ := Option.isSome_iff_exists.mp (serializable_parameters entries each)
  change (StructuredFields.serializeParameters entries).isSome
  simp [StructuredFields.serializeParameters, StructuredFields.uniqueKeys, noDups, wiresEncoded]

private theorem serialize_signature_parameters (items : List StructuredFields.Item)
    (input : SignatureBase.Input) (params : StructuredFields.Parameters) (wire : List Char)
    (identifiers : items.map StructuredFields.serializeItem =
      input.components.map (fun c => some (SignatureBase.renderComponent c).toList))
    (metadata : StructuredFields.serializeParameters params = some wire)
    (specMetadata : params = input.metadata.map (fun (key, value) => (key.toList, value))) :
    StructuredFields.serializeMember (.inner items params) = some (SignatureBase.parameterLineValue input).toList := by
  have encoded := serialize_identifiers items (input.components.map SignatureBase.renderComponent)
    (by simpa only [List.map_map, Function.comp_def] using identifiers)
  simp [StructuredFields.serializeMember, SignatureBase.parameterLineValue, SignatureBase.joinWith,
    encoded, ← specMetadata, metadata, String.toList_append, List.append_assoc]

/-- The represented selected Signature-Input supplies the complete ordered
    identifier and signature-parameters writers. Per-component HTTP resolution
    witnesses supply the values in the order of the successful RFC projection. -/
theorem represented_signature_writes (input : signature.SignatureInput) (root : sf.Node)
    (context : signature.Context) (capacity : SignatureScratchCapacity)
    (specFields : SignatureBase.StructuredFields) (specContext : SignatureBase.Context)
    (specInput : SignatureBase.Input) (used : Usize) (items : List StructuredFields.Item)
    (params : StructuredFields.Parameters) (values : List String) (base : String)
    (read : input.nodes.val[input.index.val]? = some root)
    (represented : InnerNodeRepresents input.input used input.nodes input.index root items params)
    (identifiers : items.map StructuredFields.serializeItem =
      specInput.components.map (fun c => some (SignatureBase.renderComponent c).toList))
    (specMetadata : params = specInput.metadata.map (fun (key, value) => (key.toList, value)))
    (projected : SignatureBase.project specFields specContext specInput = .ok values)
    (resolved : SignatureBase.signatureBase specFields specContext specInput = .ok base)
    (resolve : SignatureComponentResolution input context capacity specFields specContext specInput.components) :
    ∃ writes : CanonicalSignatureWrites input root context specInput values, writes.capacity = capacity := by
  have ascii := canonical_lines_ascii projected resolved
  obtain ⟨parameters, parameterMatch⟩ := ascii_octets (SignatureBase.parameterLineValue specInput).toList
    fun c present => ascii ("\"@signature-params\": " ++ SignatureBase.parameterLineValue specInput).toList
      (by simp [SignatureBase.lines]) c (by simp [String.toList_append, present])
  have validated : SignatureBase.validateInput specInput = .ok () := by
    cases checked : SignatureBase.validateInput specInput with
    | error _ => simp [SignatureBase.signatureBase, checked] at resolved
    | ok accepted => cases accepted; rfl
  have metadataEncodes : (StructuredFields.serializeParameters params).isSome := by
    rw [specMetadata]
    exact validated_metadata_encodes specInput validated
  obtain ⟨wire, metadata⟩ := Option.isSome_iff_exists.mp metadataEncodes
  have rootSerialization := serialize_signature_parameters items specInput params wire identifiers metadata specMetadata
  have parameterWrite := signature_node_serializes_member input.input input.nodes used input.index input.index root
    (.inner items params) parameters read represented (by simpa only [parameterMatch] using rootSerialization)
  obtain ⟨_, _, _, _, _, chain, _, _⟩ := represented
  obtain ⟨lines, writes, lineMatch⟩ := represented_signature_lines input context capacity specFields specContext
    chain identifiers projected
    (fun line present => ascii line (List.mem_append_left _ present)) resolve
  exact ⟨⟨capacity, parameters, lines, parameterWrite, writes, parameterMatch, lineMatch⟩, rfl⟩

/-- A represented RFC input and its covered resolution witnesses determine
    the output bytes of the translated public signature-base writer. -/
theorem represented_signature_base_write (input : signature.SignatureInput) (root : sf.Node)
    (context : signature.Context) (capacity : SignatureScratchCapacity)
    (specFields : SignatureBase.StructuredFields) (specContext : SignatureBase.Context)
    (specInput : SignatureBase.Input) (used : Usize) (items : List StructuredFields.Item)
    (params : StructuredFields.Parameters) (values : List String) (base : String)
    (read : input.nodes.val[input.index.val]? = some root)
    (represented : InnerNodeRepresents input.input used input.nodes input.index root items params)
    (identifiers : items.map StructuredFields.serializeItem =
      specInput.components.map (fun c => some (SignatureBase.renderComponent c).toList))
    (specMetadata : params = specInput.metadata.map (fun (key, value) => (key.toList, value)))
    (projected : SignatureBase.project specFields specContext specInput = .ok values)
    (resolved : SignatureBase.signatureBase specFields specContext specInput = .ok base)
    (resolve : SignatureComponentResolution input context capacity specFields specContext specInput.components)
    (scratch : Slice U8) (scratchNodes : Slice sf.Node) (out : Slice U8)
    (supplied : capacity.fits ⟨scratch, scratchNodes⟩)
    (room : base.toList.length ≤ out.val.length) :
    ∃ written bytes nodes final,
      signature.SignatureInput.write_base input context scratch scratchNodes out =
        .ok (.Ok written, bytes, nodes, final) ∧
      (final.val.take written.val).map charOf = base.toList := by
  obtain ⟨writes, capacityEq⟩ := represented_signature_writes input root context capacity specFields specContext
    specInput used items params values base read represented identifiers specMetadata
    projected resolved resolve
  have readRun : Slice.index_usize input.nodes input.index = .ok root := by
    simp [Slice.index_usize, read]
  exact signature_input_canonical_write input root readRun context specFields specContext specInput
    values base projected resolved writes scratch scratchNodes out (by simpa only [capacityEq] using supplied) room

/-- For one represented Signature-Input, successful public writes have equal
    byte prefixes exactly when the ordered RFC component values agree. -/
theorem represented_signature_bases_eq_iff (input : signature.SignatureInput) (root : sf.Node)
    (specFields : SignatureBase.StructuredFields) (specInput : SignatureBase.Input)
    (used : Usize) (items : List StructuredFields.Item) (params : StructuredFields.Parameters)
    (read : input.nodes.val[input.index.val]? = some root)
    (represented : InnerNodeRepresents input.input used input.nodes input.index root items params)
    (identifiers : items.map StructuredFields.serializeItem =
      specInput.components.map (fun c => some (SignatureBase.renderComponent c).toList))
    (specMetadata : params = specInput.metadata.map (fun (key, value) => (key.toList, value)))
    (left right : signature.Context) (specLeft specRight : SignatureBase.Context)
    (leftValues rightValues : List String) (leftBase rightBase : String)
    (leftProjected : SignatureBase.project specFields specLeft specInput = .ok leftValues)
    (rightProjected : SignatureBase.project specFields specRight specInput = .ok rightValues)
    (leftResolved : SignatureBase.signatureBase specFields specLeft specInput = .ok leftBase)
    (rightResolved : SignatureBase.signatureBase specFields specRight specInput = .ok rightBase)
    (leftCapacity rightCapacity : SignatureScratchCapacity)
    (leftResolve : SignatureComponentResolution input left leftCapacity specFields specLeft specInput.components)
    (rightResolve : SignatureComponentResolution input right rightCapacity specFields specRight specInput.components)
    (leftScratch rightScratch : Slice U8) (leftNodes rightNodes : Slice sf.Node) (leftOut rightOut : Slice U8)
    (leftSupplied : leftCapacity.fits ⟨leftScratch, leftNodes⟩)
    (rightSupplied : rightCapacity.fits ⟨rightScratch, rightNodes⟩)
    (leftRoom : leftBase.toList.length ≤ leftOut.val.length)
    (rightRoom : rightBase.toList.length ≤ rightOut.val.length) :
    ∃ leftSize leftWork leftWorkNodes leftFinal rightSize rightWork rightWorkNodes rightFinal,
      signature.SignatureInput.write_base input left leftScratch leftNodes leftOut =
        .ok (.Ok leftSize, leftWork, leftWorkNodes, leftFinal) ∧
      signature.SignatureInput.write_base input right rightScratch rightNodes rightOut =
        .ok (.Ok rightSize, rightWork, rightWorkNodes, rightFinal) ∧
      (leftFinal.val.take leftSize.val = rightFinal.val.take rightSize.val ↔ leftValues = rightValues) := by
  obtain ⟨leftSize, leftWork, leftWorkNodes, leftFinal, leftRun, leftChars⟩ :=
    represented_signature_base_write input root left leftCapacity specFields specLeft specInput used items params
      leftValues leftBase read represented identifiers specMetadata leftProjected leftResolved leftResolve
      leftScratch leftNodes leftOut leftSupplied leftRoom
  obtain ⟨rightSize, rightWork, rightWorkNodes, rightFinal, rightRun, rightChars⟩ :=
    represented_signature_base_write input root right rightCapacity specFields specRight specInput used items params
      rightValues rightBase read represented identifiers specMetadata rightProjected rightResolved rightResolve
      rightScratch rightNodes rightOut rightSupplied rightRoom
  refine ⟨leftSize, leftWork, leftWorkNodes, leftFinal, rightSize, rightWork, rightWorkNodes, rightFinal,
    leftRun, rightRun, ?_⟩
  rw [← SignatureBase.successful_base_eq_iff specFields specLeft specRight specInput leftValues rightValues
    leftBase rightBase leftProjected rightProjected leftResolved rightResolved]
  constructor
  · intro same
    exact String.toList_injective (by rw [← leftChars, ← rightChars, same])
  · intro same
    exact (List.map_injective_iff.mpr byte_char_injective) (by rw [leftChars, rightChars, same])

end HttpsigInterface
