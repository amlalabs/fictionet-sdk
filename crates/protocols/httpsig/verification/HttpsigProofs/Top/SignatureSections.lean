module

public import HttpsigProofs.Lemmas.Coverage
public import HttpsigProofs.Lemmas.SignatureChain
public import HttpsigProofs.Lemmas.FieldCombination
public import HttpsigProofs.Lemmas.SignatureEquality
public import FictionetProtoHttpsig.Groups.signature_sections_reject_repeated_labels_loop
public import FictionetProtoHttpsig.Groups.signature_sections_require_labels_in_loop
public import FictionetProtoHttpsig.Groups.signature_sections_MessageSignatures_parse
public import FictionetProtoHttpsig.Groups.signature_sections_Sections_reject_repeated_labels
public import FictionetProtoHttpsig.Groups.signature_sections_validate_pairs
public import FictionetProtoHttpsig.Groups.signature_sections_Dictionary_require_labels_in
public import FictionetProtoHttpsig.Groups.signature_sections_Sections_require_labels_in
import all FictionetProtoHttpsig.Groups.signature_sections_Dictionary_require_labels_in
import all FictionetProtoHttpsig.Groups.signature_sections_MessageSignatures_parse
import all FictionetProtoHttpsig.Groups.signature_sections_Sections_reject_repeated_labels
import all FictionetProtoHttpsig.Groups.signature_sections_Sections_require_labels_in
import all FictionetProtoHttpsig.Groups.signature_sections_first_label
import all FictionetProtoHttpsig.Groups.signature_sections_lookup_label
import all FictionetProtoHttpsig.Groups.signature_sections_reject_repeated_labels_loop
import all FictionetProtoHttpsig.Groups.signature_sections_require_label_in
import all FictionetProtoHttpsig.Groups.signature_sections_require_labels_in_loop
import all FictionetProtoHttpsig.Groups.signature_sections_validate_pairs

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- Header or trailer Dictionary entries in arena order, with their wire labels. -/
inductive SignatureLabelChain (bytes : Slice U8) (nodes : Slice sf.Node) :
    Usize → List (Usize × List U8) → Prop where
  | empty : SignatureLabelChain bytes nodes sf.NONE []
  | entry (index : Usize) (node : sf.Node) (label : Slice U8) (rest : List (Usize × List U8))
      (live : index ≠ sf.NONE) (read : Slice.index_usize nodes index = .ok node)
      (spelling : signature.span bytes node.key = .ok label)
      (tail : SignatureLabelChain bytes nodes node.next rest) :
      SignatureLabelChain bytes nodes index ((index, label.val) :: rest)

inductive SignatureLabels (dict : signature.sections.Dictionary) : List (Usize × List U8) → Prop where
  | absent (empty : dict.nodes.val = []) : SignatureLabels dict []
  | present (root : sf.Node) (rows : List (Usize × List U8))
      (read : Slice.index_usize dict.nodes 0#usize = .ok root) (nonempty : rows ≠ [])
      (chain : SignatureLabelChain dict.bytes dict.nodes root.children rows) : SignatureLabels dict rows

private theorem component_chain_of_labels {bytes : Slice U8} {nodes : Slice sf.Node} {first rows}
    (chain : SignatureLabelChain bytes nodes first rows) : ComponentChain nodes first (rows.map Prod.fst) := by
  induction chain with
  | empty => exact .endOfChain
  | entry index node label rest live read spelling tail ih => exact .component index node _ live read ih

/-- Each finite label traversal visits at most the number of arena slots. -/
theorem signature_label_chain_bound {bytes : Slice U8} {nodes : Slice sf.Node} {first rows}
    (chain : SignatureLabelChain bytes nodes first rows) : rows.length ≤ nodes.val.length := by
  simpa using component_chain_bound (component_chain_of_labels chain)

def signatureLabelResult : Option (Usize × List U8) → core.result.Result Usize signature.Error
  | some (index, _) => .Ok index
  | none => .Err .Missing

private theorem lookup_loop_refines {bytes : Slice U8} {nodes : Slice sf.Node} {first rows}
    (chain : SignatureLabelChain bytes nodes first rows) (label : Slice U8) :
    signature.lookup_loop bytes nodes label first =
      .ok (signatureLabelResult (rows.find? fun row => row.2 == label.val)) := by
  induction chain with
  | empty => exact lookup_loop_none bytes nodes label
  | entry index node key rest live read spelling tail ih =>
    by_cases equal : key.val = label.val
    · have heq : signature.equal key label = .ok true := by simp [signature_equal_refines, equal]
      rw [lookup_loop_step_match bytes nodes label key index node live read spelling heq]
      simp [equal, signatureLabelResult]
    · have hne : signature.equal key label = .ok false := by simp [signature_equal_refines, equal]
      rw [lookup_loop_step_skip bytes nodes label key index node live read spelling hne, ih]
      simp [equal]

private theorem nonempty_root {dict : signature.sections.Dictionary} {root : sf.Node}
    (read : Slice.index_usize dict.nodes 0#usize = .ok root) : dict.nodes.val ≠ [] := by
  intro empty
  simp [Slice.index_usize, empty] at read

/-- A section lookup is the first exact label match, or Missing. -/
theorem signature_section_lookup {dict : signature.sections.Dictionary} {rows}
    (represented : SignatureLabels dict rows) (label : Slice U8) :
    signature.sections.lookup_label dict.bytes dict.nodes label =
      .ok (signatureLabelResult (rows.find? fun row => row.2 == label.val)) := by
  cases represented with
  | absent empty => simp [signature.sections.lookup_label, empty, signatureLabelResult]
  | present root rows read nonempty chain =>
    have someNodes := nonempty_root read
    simp [signature.sections.lookup_label, someNodes, lookup_eq _ _ _ root read,
      lookup_loop_refines chain]

private theorem first_label_refines {dict : signature.sections.Dictionary} {rows}
    (represented : SignatureLabels dict rows) :
    ∃ first, signature.sections.first_label dict.nodes = .ok first ∧
      SignatureLabelChain dict.bytes dict.nodes first rows := by
  cases represented with
  | absent empty =>
    exact ⟨sf.NONE, by simp [signature.sections.first_label, empty], .empty⟩
  | present root rows read nonempty chain =>
    have someNodes := nonempty_root read
    exact ⟨root.children, by simp [signature.sections.first_label, someNodes, read], chain⟩

def signatureLabelPresent (rows : List (Usize × List U8)) (label : List U8) : Bool :=
  (rows.find? fun row => row.2 == label).isSome

private theorem lookup_is_ok {dict : signature.sections.Dictionary} {rows}
    (represented : SignatureLabels dict rows) (label : Slice U8) :
    Aeneas.Std.bind (signature.sections.lookup_label dict.bytes dict.nodes label)
      core.result.Result.is_ok = .ok (signatureLabelPresent rows label.val) := by
  rw [signature_section_lookup represented]
  simp only [bind_ok, signatureLabelPresent]
  cases rows.find? (fun row => row.2 == label.val) with
  | none => rfl
  | some row => cases row; rfl

private theorem reject_loop_refines {header trailer : signature.sections.Dictionary} {first rows trailing}
    (chain : SignatureLabelChain header.bytes header.nodes first rows)
    (represented : SignatureLabels trailer trailing) :
    signature.sections.reject_repeated_labels_loop header.bytes header.nodes trailer.bytes trailer.nodes first =
      .ok (if rows.any (fun row => signatureLabelPresent trailing row.2) then .Err .Duplicate else .Ok ()) := by
  induction chain with
  | empty => rw [signature.sections.reject_repeated_labels_loop.eq_1]; simp
  | entry index node key rest live read spelling tail ih =>
    rw [signature.sections.reject_repeated_labels_loop.eq_1]
    rw [ite_eq_left (bne_iff_ne.mpr live)]
    simp only [read, bind_ok, spelling]
    rw [← Aeneas.Std.bind_assoc, lookup_is_ok represented]
    change _ = Result.ok (α := core.result.Result Unit signature.Error)
      (if signatureLabelPresent trailing key.val ||
        rest.any (fun row => signatureLabelPresent trailing row.2) then .Err .Duplicate else .Ok ())
    cases signatureLabelPresent trailing key.val with
    | false => simp [ih]; rfl
    | true => simp

/-- The translated cross-section duplicate check rejects exactly overlapping labels. -/
theorem signature_sections_reject_duplicates {sections : signature.sections.Sections} {header trailer}
    (heads : SignatureLabels sections.header header) (tails : SignatureLabels sections.trailer trailer) :
    signature.sections.Sections.reject_repeated_labels sections =
      .ok (if header.any (fun row => signatureLabelPresent trailer row.2) then .Err .Duplicate else .Ok ()) := by
  obtain ⟨first, starts, chain⟩ := first_label_refines heads
  simp [signature.sections.Sections.reject_repeated_labels, signature.sections.reject_repeated_labels,
    starts, reject_loop_refines chain tails]

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem try_err {α ε : Type} (err : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err err) = .ok (.Break (.Err err)) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) err)
  exact run

private theorem residual_err {α : Type} (err : signature.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame signature.Error) (.Err err) = .ok (.Err err) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame signature.Error) err err rfl)
  exact run

private theorem require_label_refines {header trailer : signature.sections.Dictionary} {heads tails}
    (headLabels : SignatureLabels header heads) (tailLabels : SignatureLabels trailer tails)
    (label : Slice U8) :
    signature.sections.require_label_in label header.bytes header.nodes trailer.bytes trailer.nodes =
      .ok (if signatureLabelPresent (heads ++ tails) label.val then .Ok () else .Err .Missing) := by
  rw [signature.sections.require_label_in, signature_section_lookup headLabels,
    signature_section_lookup tailLabels]
  simp only [bind_ok, signatureLabelPresent, List.find?_append]
  cases heads.find? (fun row => row.2 == label.val) with
  | some row => cases row; simp [signatureLabelResult, core.result.Result.is_ok]
  | none =>
    cases tails.find? (fun row => row.2 == label.val) with
    | some row => cases row; simp [signatureLabelResult, core.result.Result.is_ok, try_ok]
    | none => simp [signatureLabelResult, core.result.Result.is_ok, try_err, residual_err]

private theorem require_loop_refines {dict header trailer : signature.sections.Dictionary} {first rows heads tails}
    (chain : SignatureLabelChain dict.bytes dict.nodes first rows)
    (headLabels : SignatureLabels header heads) (tailLabels : SignatureLabels trailer tails) :
    signature.sections.require_labels_in_loop dict.bytes dict.nodes header.bytes header.nodes
      trailer.bytes trailer.nodes first =
      .ok (if rows.all (fun row => signatureLabelPresent (heads ++ tails) row.2) then .Ok () else .Err .Missing) := by
  induction chain with
  | empty => rw [signature.sections.require_labels_in_loop.eq_1]; simp
  | entry index node key rest live read spelling tail ih =>
    rw [signature.sections.require_labels_in_loop.eq_1]
    rw [ite_eq_left (bne_iff_ne.mpr live)]
    simp only [read, bind_ok, spelling, require_label_refines headLabels tailLabels]
    change _ = Result.ok (α := core.result.Result Unit signature.Error)
      (if signatureLabelPresent (heads ++ tails) key.val &&
        rest.all (fun row => signatureLabelPresent (heads ++ tails) row.2) then .Ok () else .Err .Missing)
    cases signatureLabelPresent (heads ++ tails) key.val with
    | false => simp [try_err, residual_err]
    | true => simp [ih, try_ok]; rfl

private theorem dictionary_requires {dict : signature.sections.Dictionary}
    {other : signature.sections.Sections} {rows heads tails}
    (labels : SignatureLabels dict rows) (headsModel : SignatureLabels other.header heads)
    (tailsModel : SignatureLabels other.trailer tails) :
    signature.sections.Dictionary.require_labels_in dict other =
      .ok (if rows.all (fun row => signatureLabelPresent (heads ++ tails) row.2) then .Ok () else .Err .Missing) := by
  obtain ⟨first, starts, chain⟩ := first_label_refines labels
  simp [signature.sections.Dictionary.require_labels_in, signature.sections.require_labels_in,
    starts, require_loop_refines chain headsModel tailsModel]

/-- The translated inclusion check requires every label to occur in either other section. -/
theorem signature_sections_require_inclusion {sections other : signature.sections.Sections}
    {header trailer otherHeader otherTrailer}
    (headers : SignatureLabels sections.header header) (trailers : SignatureLabels sections.trailer trailer)
    (otherHeaders : SignatureLabels other.header otherHeader)
    (otherTrailers : SignatureLabels other.trailer otherTrailer) :
    signature.sections.Sections.require_labels_in sections other =
      .ok (if (header ++ trailer).all (fun row => signatureLabelPresent (otherHeader ++ otherTrailer) row.2)
        then .Ok () else .Err .Missing) := by
  rw [signature.sections.Sections.require_labels_in, dictionary_requires headers otherHeaders otherTrailers]
  simp only [List.all_append, bind_ok]
  cases header.all (fun row => signatureLabelPresent (otherHeader ++ otherTrailer) row.2) with
  | false => simp [try_err, residual_err]
  | true => simp [try_ok, dictionary_requires trailers otherHeaders otherTrailers]; rfl

private theorem label_storage_empty {dict : signature.sections.Dictionary} {rows}
    (labels : SignatureLabels dict rows) : (dict.nodes.val = []) ↔ rows = [] := by
  cases labels with
  | absent empty => simp [empty]
  | present root rows read nonempty chain => simp [nonempty_root read, nonempty]

/-- Check overlap within each field and equality of the message-wide label sets. -/
def validateSignatureLabelSets (inputHeaders inputTrailers signatureHeaders signatureTrailers :
    List (Usize × List U8)) : core.result.Result Unit signature.Error :=
  if inputHeaders.any (fun row => signatureLabelPresent inputTrailers row.2) then .Err .Duplicate
  else if signatureHeaders.any (fun row => signatureLabelPresent signatureTrailers row.2) then .Err .Duplicate
  else if !(inputHeaders ++ inputTrailers).all
      (fun row => signatureLabelPresent (signatureHeaders ++ signatureTrailers) row.2) then .Err .Missing
  else if !(signatureHeaders ++ signatureTrailers).all
      (fun row => signatureLabelPresent (inputHeaders ++ inputTrailers) row.2) then .Err .Missing
  else if inputHeaders.isEmpty && inputTrailers.isEmpty then .Err .Missing
  else .Ok ()

/-- The translated message validator checks precisely cross-section overlap,
    label pairing in both directions, and presence of a signature. -/
theorem signature_section_label_validation {inputs signatures : signature.sections.Sections}
    {inputHeaders inputTrailers signatureHeaders signatureTrailers}
    (ih : SignatureLabels inputs.header inputHeaders) (it : SignatureLabels inputs.trailer inputTrailers)
    (sh : SignatureLabels signatures.header signatureHeaders)
    (st : SignatureLabels signatures.trailer signatureTrailers) :
    signature.sections.validate_pairs inputs signatures =
      .ok (validateSignatureLabelSets inputHeaders inputTrailers signatureHeaders signatureTrailers) := by
  unfold signature.sections.validate_pairs validateSignatureLabelSets
  rw [signature_sections_reject_duplicates ih it, signature_sections_reject_duplicates sh st,
    signature_sections_require_inclusion ih it sh st, signature_sections_require_inclusion sh st ih it]
  cases inputHeaders.any (fun row => signatureLabelPresent inputTrailers row.2) with
  | true => simp [try_err, residual_err]
  | false =>
    cases signatureHeaders.any (fun row => signatureLabelPresent signatureTrailers row.2) with
    | true => simp [try_ok, try_err, residual_err]
    | false =>
      cases (inputHeaders ++ inputTrailers).all
        (fun row => signatureLabelPresent (signatureHeaders ++ signatureTrailers) row.2) with
      | false => simp [try_ok, try_err, residual_err]
      | true =>
        cases (signatureHeaders ++ signatureTrailers).all
          (fun row => signatureLabelPresent (inputHeaders ++ inputTrailers) row.2) with
        | false => simp [try_ok, try_err, residual_err]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, bind_ok, try_ok]
          simp [label_storage_empty ih, label_storage_empty it, Bool.and_eq_true]
          by_cases empty : inputHeaders = []
          · by_cases trailersEmpty : inputTrailers = [] <;> simp [empty, trailersEmpty]
          · simp [empty]

/-- The section parser's combiner writes the exact normalized values with
    comma-space separators into its caller-provided buffer. -/
theorem combine_signature_lines_refines (identifier bytes : Slice U8) (fields : Slice signature.Field)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier bytes fields.val values)
    (out : Slice U8) (room : (combinedNormalizedFieldSuffix .Absent values).length ≤ out.val.length) :
    ∃ result encoded, signature.value.combine_signature_lines identifier fields bytes out = .ok (result, encoded) ∧
      OutputAt out encoded 0 (combinedNormalizedFieldSuffix .Absent values) ∧
      (match result with
       | .Ok written => values ≠ [] ∧ written.val = (combinedNormalizedFieldSuffix .Absent values).length
       | .Err error => error = .Missing ∧ values = []) := by
  obtain ⟨result, encoded, run, layout, represented⟩ :=
    combine_normalized_fields_refines identifier bytes fields values model out room
  cases values with
  | nil =>
    have absent : result = .Err .Missing := represented
    subst result
    exact ⟨.Err .Missing, encoded,
      combine_signature_lines_err identifier bytes out encoded fields .Missing run, layout, rfl, rfl⟩
  | cons value rest =>
    obtain ⟨value, registered⟩ := value
    obtain ⟨written, rfl, count⟩ := represented
    exact ⟨.Ok written, encoded,
      combine_signature_lines_ok identifier bytes out encoded fields written registered run,
      layout, by simp, count⟩

/-- With successful per-section decoding and matching labels, the translated
    public parser retains both Dictionaries of both sections in the paired view. -/
theorem signature_message_parse_validates (context : signature.Context)
    (headers trailers : signature.sections.SignatureSectionStorage)
    (selectedHeaders selectedTrailers : Slice signature.Field)
    (inputs signatures : signature.sections.Sections)
    (afterHeaders afterTrailers : signature.sections.SignatureSectionStorage)
    (selectHeaders : signature.value.selected_fields context.fields
      (match context.message with
       | .Request request => request.fields.headers
       | .Response response => response.fields.headers) = .ok (.Ok selectedHeaders))
    (selectTrailers : signature.value.selected_fields context.fields
      (match context.message with
       | .Request request => request.fields.trailers
       | .Response response => response.fields.trailers) = .ok (.Ok selectedTrailers))
    (decodeHeaderInputs : signature.sections.parse_field .Input selectedHeaders context.bytes headers.inputs =
      .ok (.Ok inputs.header, afterHeaders.inputs))
    (decodeHeaderSignatures : signature.sections.parse_field .Signature selectedHeaders context.bytes headers.signatures =
      .ok (.Ok signatures.header, afterHeaders.signatures))
    (decodeTrailerInputs : signature.sections.parse_field .Input selectedTrailers context.bytes trailers.inputs =
      .ok (.Ok inputs.trailer, afterTrailers.inputs))
    (decodeTrailerSignatures : signature.sections.parse_field .Signature selectedTrailers context.bytes trailers.signatures =
      .ok (.Ok signatures.trailer, afterTrailers.signatures))
    (matchLabels : signature.sections.validate_pairs inputs signatures = .ok (.Ok ())) :
    signature.sections.MessageSignatures.parse context headers trailers =
      .ok (.Ok ⟨inputs, signatures⟩, (afterHeaders, afterTrailers)) := by
  cases target : context.message <;> simp [target] at selectHeaders selectTrailers
  all_goals
    simp [target, signature.sections.MessageSignatures.parse, selectHeaders, selectTrailers,
      decodeHeaderInputs, decodeHeaderSignatures, decodeTrailerInputs, decodeTrailerSignatures, matchLabels, try_ok]

end HttpsigInterface
