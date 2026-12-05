module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.IndexedWireAgreement
public import JsonProofs.Lemmas.IndexedFits
public import JsonProofs.Lemmas.ParserSourceReadiness
import JsonProofs.Lemmas.Runtime
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.CanonicalWireTrace

@[expose] public section

namespace JsonProtoSpec

private theorem FitsMembers.of_perm {left right : List (List Char × Value)}
    (permutation : left.Perm right) (fits : FitsMembers limits canonical depth right count) :
    FitsMembers limits canonical depth left count := by
  induction permutation generalizing count with
  | nil => exact fits
  | cons entry _ ih =>
    obtain ⟨_, _⟩ := entry
    cases fits with
    | cons nameFit valueFit rest => exact .cons nameFit valueFit (ih rest)
  | swap first second _ =>
    obtain ⟨_, _⟩ := first
    obtain ⟨_, _⟩ := second
    cases fits with
    | cons firstName firstValue later =>
      cases later with
      | cons secondName secondValue rest =>
        rw [Nat.add_left_comm]
        exact .cons secondName secondValue (.cons firstName firstValue rest)
  | trans _ _ first second => exact first (second fits)

/-- The general profile's recursive limits and post-unescape distinctness
are invariant under object permutations at every level. -/
theorem Equivalent.fits_general {wire indexed : Value} (agreement : Equivalent wire indexed) :
    ∀ depth count, Fits limits false depth indexed count → Fits limits false depth wire count := by
  induction agreement using Equivalent.rec
    (motive_2 := fun wire indexed _ => ∀ depth count,
      FitsItems limits false depth indexed count → FitsItems limits false depth wire count)
    (motive_3 := fun wire indexed _ => ∀ depth count,
      FitsMembers limits false depth indexed count → FitsMembers limits false depth wire count)
  case null | boolean | number | string =>
    exact fun _ _ fits => fits
  case array _ ih =>
    intro _ _ fits
    cases fits with
    | array room elements => exact .array room (ih _ _ elements)
  case object permutation matching ih =>
    intro _ _ fits
    cases fits with
    | object room localLimit distinct _ members =>
      have names := equivalent_object_names (Equivalent.object permutation matching)
      have length := names.length_eq
      simp only [List.length_map] at length
      exact .object room (by omega) (names.nodup_iff.mpr distinct)
        (fun impossible => by cases impossible) ((ih _ _ members).of_perm permutation)
  · assumption
  · cases_type FitsItems
    constructor <;> solve_by_elim
  · assumption
  · intro fits
    cases fits
    constructor <;> solve_by_elim

end JsonProtoSpec

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem decode_wire_size {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    (inputByteArray input).size ≤ (profileLimits limits capacity).inputBytesMax := by
  have parsed := (document_parse_result decoded).2.2
  have bounded : input.val.length ≤ limits.input_bytes_max.val := by
    by_contra! oversize
    rw [decode_input_limit capacity input limits mode oversize] at parsed
    cases ok_injective parsed
  simpa [inputByteArray, sourceSuffix, profileLimits] using bounded

theorem canonical_decode_accepts {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ value, Canonical (profileLimits limits capacity) (inputByteArray input) value ∧
      IndexedValue input document.index 0#usize value := by
  obtain ⟨text, tokens, value, utf8, lexed, grammar, indexed⟩ := canonical_decode_index_agreement decoded
  exact ⟨value, ⟨decode_wire_size decoded, text, tokens, utf8, lexed, grammar,
    indexed_root_within decoded indexed true⟩, indexed⟩

theorem general_decode_accepts {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {document : fictionet_proto_json.Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ∃ wire indexed, General (profileLimits limits capacity) (inputByteArray input) wire ∧
      IndexedValue input document.index 0#usize indexed ∧ Equivalent wire indexed := by
  obtain ⟨text, tokens, wire, indexed, utf8, lexed, grammar, found, agreement⟩ := general_decode_index_agreement decoded
  obtain ⟨count, bounded, fits⟩ := indexed_root_within decoded found false
  exact ⟨wire, indexed, ⟨decode_wire_size decoded, text, tokens, utf8, lexed, grammar,
    count, bounded, agreement.fits_general 0 count fits⟩, found, agreement⟩

/-- Successful public decoding in either mode satisfies the mandatory
I-JSON requirements on the original bytes, including decoded-name uniqueness. -/
theorem decode_refines_ijson {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ rfc, Rfc.IJsonText (inputByteArray input) rfc := by
  cases mode with
  | Canonical =>
    obtain ⟨_, accepted, _⟩ := canonical_decode_accepts decoded
    obtain ⟨rfc, text, _⟩ := accepts_refines_ijson accepted
    exact ⟨rfc, text⟩
  | Alternate =>
    obtain ⟨_, _, accepted, _, _⟩ := general_decode_accepts decoded
    obtain ⟨rfc, text, _⟩ := accepts_refines_ijson accepted
    exact ⟨rfc, text⟩

/-- Recover the independently accepted source tokens and recursive budgets
in the form needed to construct a translated parser run. -/
theorem acceptance_source {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {value : Value}
    (accepted : Accepts (profileLimits limits capacity) canonical (inputByteArray input) value) :
    input.length ≤ limits.input_bytes_max.val ∧
      ∃ chars tokens count, sourceSuffix input 0#usize = wireBytes chars ∧ LexedSource canonical chars tokens ∧
        JsonProtoSpec.Document tokens value ∧ count ≤ capacity.val ∧
        Fits (profileLimits limits capacity) canonical 0 value count := by
  obtain ⟨room, text, tokens, decoded, lexed, grammar, count, bounded, fits⟩ := accepted
  have ready : LexedSource canonical text.toList tokens := by
    cases canonical
    · exact general_tokens_source lexed
    · exact canonical_tokens_source lexed
  refine ⟨?_, text.toList, tokens, count, utf8_source decoded, ready, grammar, bounded, fits⟩
  simpa [inputByteArray, sourceSuffix, profileLimits] using room

/-- Any independent acceptance of the canonical bytes determines the same
value as every valid reading of the translated decoder's returned index. -/
theorem canonical_acceptance_unambiguous {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document))
    (independent : Canonical (profileLimits limits capacity) (inputByteArray input) wire)
    (indexed : IndexedValue input document.index 0#usize value) : wire = value := by
  obtain ⟨witness, grammar, found⟩ := canonical_decode_accepts decoded
  exact (JsonProtoSpec.canonical_unique independent grammar).trans (found.unique indexed)

end JsonProtoSpec.Runtime
