module

public import HttpsigProofs.Lemmas.CollectionWrite
public import HttpsigProofs.Lemmas.ItemEntrypoint
public import StructuredFields.ParsedValues

@[expose] public section

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

def FieldRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) : StructuredFields.Field → Prop
  | .item item => ItemRepresents input used nodes index item
  | .list values => ListRepresents input used nodes index values
  | .dictionary entries => DictionaryRepresents input used nodes index entries

def translatedKind : StructuredFields.Kind → sf.FieldKind
  | .item => .Item
  | .list => .List
  | .dictionary => .Dictionary

def fieldKind : StructuredFields.Field → sf.FieldKind
  | .item _ => .Item
  | .list _ => .List
  | .dictionary _ => .Dictionary

private theorem field_kind_eq (value : StructuredFields.Field) :
    fieldKind value = translatedKind (StructuredFields.Kind.ofField value) := by
  cases value <;> rfl

/-- With room for one node per input octet, the translated parser can also
    allocate the collection root. One spare slot rules out Capacity at any
    attempted allocation, even on inputs with duplicate keys or parameters. -/
theorem parse_field_complete (input : Slice U8) (nodes : Slice sf.Node)
    (value : StructuredFields.Field)
    (grammar : StructuredFields.parse (StructuredFields.Kind.ofField value) (input.val.map charOf) =
      some value)
    (room : input.val.length + 1 < nodes.val.length) :
    ∃ used out, sf.parse input (fieldKind value) nodes = .ok (.Ok used, out) ∧
      out.val.length = nodes.val.length ∧ used.val ≤ out.val.length ∧ used.val ≤ input.val.length + 1 ∧
      FieldRepresents input used out 0#usize value := by
  cases value with
  | item item =>
    obtain ⟨_, out, run, size, _, agrees⟩ := parse_item_refines input nodes
    simp only [StructuredFields.Kind.ofField] at grammar
    rw [grammar] at agrees
    rcases agrees with ⟨_, exhausted⟩ | ⟨used, rfl, bound, budget, model⟩
    · omega
    · exact ⟨used, out, run, size, bound, by omega, model⟩
  | list values =>
    obtain ⟨_, out, run, size, _, agrees⟩ := parse_list_refines input nodes
    simp only [StructuredFields.Kind.ofField] at grammar
    rw [grammar] at agrees
    rcases agrees with ⟨_, exhausted⟩ | ⟨used, rfl, bound, budget, model⟩
    · omega
    · exact ⟨used, out, run, size, bound, by omega, model⟩
  | dictionary entries =>
    obtain ⟨_, out, run, size, _, agrees⟩ := parse_dictionary_refines input nodes
    simp only [StructuredFields.Kind.ofField] at grammar
    rw [grammar] at agrees
    rcases agrees with ⟨_, exhausted⟩ | ⟨used, rfl, bound, budget, model⟩
    · omega
    · exact ⟨used, out, run, size, bound, by omega, model⟩

/-- With sufficient caller storage, the translated public parser rejects
    exactly the inputs rejected by the selected RFC grammar. On success its
    arena represents the exact parsed value. -/
theorem translated_field_grammar (input : Slice U8) (nodes : Slice sf.Node)
    (kind : StructuredFields.Kind) (room : input.val.length + 1 < nodes.val.length) :
    ∃ out, out.val.length = nodes.val.length ∧
      match StructuredFields.parse kind (input.val.map charOf) with
      | none => sf.parse input (translatedKind kind) nodes = .ok (.Err .Syntax, out)
      | some value =>
        ∃ used, sf.parse input (translatedKind kind) nodes = .ok (.Ok used, out) ∧
          used.val ≤ out.val.length ∧ used.val ≤ input.val.length + 1 ∧
          FieldRepresents input used out 0#usize value := by
  cases grammar : StructuredFields.parse kind (input.val.map charOf) with
  | none =>
    cases kind <;>
      first
      | obtain ⟨result, out, run, size, _, agrees⟩ := parse_item_refines input nodes
        rw [grammar] at agrees
        rcases agrees with ⟨_, full⟩ | rfl
        · omega
        · exact ⟨out, size, run⟩
      | obtain ⟨result, out, run, size, _, agrees⟩ := parse_list_refines input nodes
        rw [grammar] at agrees
        rcases agrees with ⟨_, full⟩ | rfl
        · omega
        · exact ⟨out, size, run⟩
      | obtain ⟨result, out, run, size, _, agrees⟩ := parse_dictionary_refines input nodes
        rw [grammar] at agrees
        rcases agrees with ⟨_, full⟩ | rfl
        · omega
        · exact ⟨out, size, run⟩
  | some value =>
    obtain ⟨sameKind, _⟩ := StructuredFields.parsed_field_serializes kind _ value grammar
    obtain ⟨used, out, run, size, bound, budget, valueModel⟩ :=
      parse_field_complete input nodes value (sameKind.symm ▸ grammar) room
    exact ⟨out, size, used, by simpa only [field_kind_eq, sameKind] using run, bound, budget, valueModel⟩

/-- For each Item, List, or Dictionary read, the Parameters and Dictionary
    searches together charge at most `5 * slots + 2` units per input octet.
    The refinement proofs build the trace before classifying the outcome, so
    the bound includes reads that stop on Syntax or Capacity. -/
theorem parse_search_work_bound (input : Slice U8) (nodes : Slice sf.Node)
    (kind : StructuredFields.Kind) :
    ∃ result out parameters dictionary,
      sf.parse input (translatedKind kind) nodes = .ok (result, out) ∧
      ReaderSearchRun input nodes.val.length 0 input.val.length parameters dictionary ∧
      parameters + dictionary ≤ input.val.length * (5 * nodes.val.length + 2) := by
  have execution : ∃ result out, sf.parse input (translatedKind kind) nodes = .ok (result, out) ∧
      HasReaderSearchWork input nodes.val.length 0 input.val.length := by
    cases kind with
    | item =>
      obtain ⟨result, out, run, _, work, _⟩ := parse_item_refines input nodes
      exact ⟨result, out, run, work⟩
    | list =>
      obtain ⟨result, out, run, _, work, _⟩ := parse_list_refines input nodes
      exact ⟨result, out, run, work⟩
    | dictionary =>
      obtain ⟨result, out, run, _, work, _⟩ := parse_dictionary_refines input nodes
      exact ⟨result, out, run, work⟩
  obtain ⟨result, out, run, parameters, dictionary, trace⟩ := execution
  obtain ⟨_, paramBound, dictBound⟩ := reader_search_run_bound trace
  refine ⟨result, out, parameters, dictionary, run, trace, ?_⟩
  calc
    _ ≤ input.val.length * (2 * (nodes.val.length + 1)) + input.val.length * (3 * nodes.val.length) :=
      Nat.add_le_add paramBound dictBound
    _ = input.val.length * (5 * nodes.val.length + 2) := by ring

/-- Scanner and framing visits for the selected public field reader. -/
def FieldScanRun (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind)
    (result : core.result.Result Usize sf.Error) (out : Slice sf.Node) (scans : Nat) : Prop :=
  match kind with
  | .item => ItemFieldScanRun input nodes result out scans
  | .list => CollectionFieldScanRun input .List nodes result out scans
  | .dictionary => CollectionFieldScanRun input .Dictionary nodes result out scans

theorem field_scan_run_erases (trace : FieldScanRun input nodes kind result out scans) :
    sf.parse input (translatedKind kind) nodes = .ok (result, out) := by
  cases kind with
  | item => exact item_field_scan_run_erases trace
  | list => exact collection_field_scan_run_erases trace
  | dictionary => exact collection_field_scan_run_erases trace

/-- All lexical, payload, and framing scans in the public translated field
    parser have a linear bound, including Syntax and Capacity exits. -/
theorem parse_scan_work_bound (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind) :
    ∃ result out scans, FieldScanRun input nodes kind result out scans ∧ scans ≤ 32 * input.val.length + 16 := by
  cases kind with
  | item =>
    obtain ⟨result, out, _, _, _, ⟨scans, run⟩, _⟩ := parse_item_refines_with_scans input nodes
    exact ⟨result, out, scans, run, item_field_scan_run_bound run⟩
  | list =>
    obtain ⟨result, out, _, _, _, ⟨scans, run⟩, _⟩ := parse_list_refines_with_scans input nodes
    exact ⟨result, out, scans, run, collection_field_scan_run_bound run⟩
  | dictionary =>
    obtain ⟨result, out, _, _, _, ⟨scans, run⟩, _⟩ := parse_dictionary_refines_with_scans input nodes
    exact ⟨result, out, scans, run, collection_field_scan_run_bound run⟩

/-- Combined budget for scanner visits and ordered-map work on the same
    public parse result. Each Parameters continuation guard is charged by
    both meters, so this sum is conservative. -/
theorem parse_work_bound (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind) :
    ∃ result out scans parameters dictionary,
      sf.parse input (translatedKind kind) nodes = .ok (result, out) ∧
      FieldScanRun input nodes kind result out scans ∧
      ReaderSearchRun input nodes.val.length 0 input.val.length parameters dictionary ∧
      scans + parameters + dictionary ≤ input.val.length * (5 * nodes.val.length + 34) + 16 := by
  obtain ⟨result, out, scans, visits, scanBound⟩ := parse_scan_work_bound input nodes kind
  obtain ⟨searchResult, searchOut, parameters, dictionary, run, search, searchBound⟩ :=
    parse_search_work_bound input nodes kind
  have exec := field_scan_run_erases visits
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans exec))
  refine ⟨_, _, scans, parameters, dictionary, exec, visits, search, ?_⟩
  have total : 32 * input.val.length + 16 + input.val.length * (5 * nodes.val.length + 2) =
      input.val.length * (5 * nodes.val.length + 34) + 16 := by ring
  omega

theorem write_represented_field (input out : Slice U8) (used index : Usize) (nodes : Slice sf.Node)
    (value : StructuredFields.Field) (wire : List Char)
    (model : FieldRepresents input used nodes index value)
    (serialized : StructuredFields.serialize value = some wire) (room : wire.length ≤ out.val.length) :
    FieldWritten input nodes index out wire := by
  cases value with
  | item item => exact write_item_refines input out used nodes index item wire model serialized room
  | list values => exact write_list_refines input out used nodes index values wire model serialized room
  | dictionary entries => exact write_dictionary_refines input out used nodes index entries wire model serialized room

private theorem octet_encoding (octet : U8) :
    Char.ofNat (UInt8.ofNat (charOf octet).toNat).toNat = charOf octet := by
  have byte : octet.val < 256 := by scalar_tac
  have valid : octet.val.isValidChar := Or.inl (by omega)
  have value : (charOf octet).toNat = octet.val := by
    simp [charOf, Char.ofNat, valid, Char.ofNatAux, Char.toNat]
  rw [value, UInt8.toNat_ofNat_of_lt' byte]
  rfl

/-- The public translated Structured Fields codec round-trips each represented
    RFC field. The reader consumes only the prefix produced by the writer and
    reconstructs the same RFC value in a fresh caller-supplied arena. -/
theorem field_codec_roundTrip (input out : Slice U8) (used : Usize) (nodes fresh : Slice sf.Node)
    (index : Usize) (value : StructuredFields.Field) (wire : List Char)
    (represented : FieldRepresents input used nodes index value)
    (serialized : StructuredFields.serialize value = some wire)
    (outputRoom : wire.length ≤ out.val.length)
    (arenaRoom : wire.length + 1 < fresh.val.length) :
    ∃ (written : Usize) (encoded body : Slice U8) (newUsed : Usize) (decoded : Slice sf.Node),
      sf.serialize.write_node input nodes index out = .ok (.Ok written, encoded) ∧
      written.val = wire.length ∧ encoded.val.length = out.val.length ∧
      body.val = encoded.val.take written.val ∧ body.val.map charOf = wire ∧
      encoded.val.drop written.val = out.val.drop written.val ∧
      sf.parse body (fieldKind value) fresh = .ok (.Ok newUsed, decoded) ∧
      decoded.val.length = fresh.val.length ∧ newUsed.val ≤ decoded.val.length ∧ newUsed.val ≤ written.val + 1 ∧
      FieldRepresents body newUsed decoded 0#usize value := by
  have write := write_represented_field input out used index nodes value wire represented serialized outputRoom
  obtain ⟨written, encoded, octets, run, count, chars, layout⟩ := write
  have length : octets.length = wire.length := by simpa only [List.length_map] using congrArg List.length chars
  let body := Slice.from octets (by scalar_tac)
  have encodedBytes : StructuredFields.serializeBytes value =
      some (wire.map (fun c => UInt8.ofNat c.toNat)) := by
    simp [StructuredFields.serializeBytes, serialized]
  have grammar := StructuredFields.field_roundTrip value _ encodedBytes
  unfold StructuredFields.parseBytes at grammar
  rw [← chars, List.map_map, List.map_map] at grammar
  have bodyOctets : body.val = octets := by simp [body]
  have agreement : (octets.map (((fun b : UInt8 => Char.ofNat b.toNat) ∘
      fun c : Char => UInt8.ofNat c.toNat) ∘ charOf)) =
      body.val.map charOf := by
    rw [bodyOctets]
    exact List.map_congr_left (fun c _ => octet_encoding c)
  rw [agreement] at grammar
  obtain ⟨newUsed, decoded, read, size, bound, budget, model⟩ :=
    parse_field_complete body fresh value grammar (by simpa [body, length] using arenaRoom)
  refine ⟨written, encoded, body, newUsed, decoded, run, count, ?_, ?_, ?_, ?_, read, size, bound, ?_, model⟩
  · rw [layout, List.length_append, List.length_drop, length]
    omega
  · rw [bodyOctets, layout, count, ← length, List.take_left]
  · rwa [bodyOctets]
  · rw [layout, count, ← length, List.drop_left]
  · simpa only [bodyOctets, length, count] using budget

/-- Every accepted wire field can be parsed, serialized canonically, and parsed
    again through the translated codec when the three caller buffers have room. -/
theorem accepted_field_codec_roundTrip (input out : Slice U8) (nodes fresh : Slice sf.Node)
    (kind : StructuredFields.Kind) (value : StructuredFields.Field)
    (accepted : StructuredFields.parse kind (input.val.map charOf) = some value)
    (inputRoom : input.val.length + 1 < nodes.val.length)
    (outputRoom : ((StructuredFields.serialize value).getD []).length ≤ out.val.length)
    (reparseRoom : ((StructuredFields.serialize value).getD []).length + 1 < fresh.val.length) :
    ∃ (stored : Slice sf.Node) (used written : Usize) (encoded body : Slice U8)
      (decoded : Slice sf.Node) (newUsed : Usize) (wire : List Char),
      sf.parse input (translatedKind kind) nodes = .ok (.Ok used, stored) ∧
      sf.serialize.write_node input stored 0#usize out = .ok (.Ok written, encoded) ∧
      StructuredFields.serialize value = some wire ∧
      written.val = wire.length ∧ body.val = encoded.val.take written.val ∧ body.val.map charOf = wire ∧
      encoded.val.length = out.val.length ∧ encoded.val.drop written.val = out.val.drop written.val ∧
      sf.parse body (translatedKind kind) fresh = .ok (.Ok newUsed, decoded) ∧
      FieldRepresents body newUsed decoded 0#usize value := by
  obtain ⟨sameKind, wire, canonical⟩ := StructuredFields.parsed_field_serializes kind _ value accepted
  obtain ⟨stored, _, agrees⟩ := translated_field_grammar input nodes kind inputRoom
  rw [accepted] at agrees
  obtain ⟨used, read, _, _, represented⟩ := agrees
  simp only [canonical, Option.getD_some] at outputRoom reparseRoom
  obtain ⟨written, encoded, body, newUsed, decoded, write, count, size, writtenPrefix, same, suffix,
    reread, _, _, _, valueModel⟩ :=
    field_codec_roundTrip input out used stored fresh 0#usize value wire
      represented canonical outputRoom reparseRoom
  rw [field_kind_eq, sameKind] at reread
  exact ⟨stored, used, written, encoded, body, decoded, newUsed, wire,
    read, write, canonical, count, writtenPrefix, same, size, suffix, reread, valueModel⟩

end HttpsigInterface
