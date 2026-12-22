module

public import HttpsigProofs.Lemmas.FieldNormalization
public import HttpsigProofs.Lemmas.SignatureEquality
import all FictionetProtoHttpsig.Groups.signature_value_Combined
import all FictionetProtoHttpsig.Groups.signature_value_FieldOccurrences
import all FictionetProtoHttpsig.Groups.signature_value_write_field

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- Select the matching HTTP field occurrences in wire order. Each matching
    name must have a valid value span. Unselected value spans are irrelevant. -/
inductive UnfoldedFieldValues (mode : signature.value.ByteMode) (identifier bytes : Slice U8) :
    List signature.Field → List (Slice U8 × Option sf.FieldKind) → Prop where
  | empty : UnfoldedFieldValues mode identifier bytes [] []
  | skip (field : signature.Field) (spelling : Slice U8)
      (readName : sf.Span.of field.name bytes = .ok (.Ok spelling))
      (otherName : spelling.val.map lowercaseOctet ≠ identifier.val)
      (tail : UnfoldedFieldValues mode identifier bytes fields values) :
      UnfoldedFieldValues mode identifier bytes (field :: fields) values
  | select (field : signature.Field) (spelling value : Slice U8)
      (readName : sf.Span.of field.name bytes = .ok (.Ok spelling))
      (nameMatches : spelling.val.map lowercaseOctet = identifier.val)
      (readValue : sf.Span.of field.value bytes = .ok (.Ok value))
      (allowed : ∀ byte ∈ trimmedFieldValue value.val, AllowedUnfoldedOctet mode byte)
      (tail : UnfoldedFieldValues mode identifier bytes fields values) :
      UnfoldedFieldValues mode identifier bytes (field :: fields) ((value, field.structured) :: values)

/-- Select the matching field occurrences in wire order and relate each
    value span to its trimmed and unfolded octets. An HTTP/1.1 adapter may
    supply internal obsolete folding. -/
inductive NormalizedFieldValues (mode : signature.value.ByteMode) (identifier bytes : Slice U8) :
    List signature.Field → List (List U8 × Option sf.FieldKind) → Prop where
  | empty : NormalizedFieldValues mode identifier bytes [] []
  | skip (field : signature.Field) (spelling : Slice U8)
      (readName : sf.Span.of field.name bytes = .ok (.Ok spelling))
      (otherName : spelling.val.map lowercaseOctet ≠ identifier.val)
      (tail : NormalizedFieldValues mode identifier bytes fields values) :
      NormalizedFieldValues mode identifier bytes (field :: fields) values
  | select (field : signature.Field) (spelling value : Slice U8)
      (readName : sf.Span.of field.name bytes = .ok (.Ok spelling))
      (nameMatches : spelling.val.map lowercaseOctet = identifier.val)
      (readValue : sf.Span.of field.value bytes = .ok (.Ok value))
      (unfolding : FieldUnfolding mode (trimmedFieldValue value.val) normalized)
      (tail : NormalizedFieldValues mode identifier bytes fields values) :
      NormalizedFieldValues mode identifier bytes (field :: fields) ((normalized, field.structured) :: values)

def unfoldedFieldOctets (values : List (Slice U8 × Option sf.FieldKind)) :
    List (List U8 × Option sf.FieldKind) :=
  values.map fun entry => (trimmedFieldValue entry.1.val, entry.2)

@[simp] theorem unfoldedFieldOctets_headKind (values : List (Slice U8 × Option sf.FieldKind)) :
    (unfoldedFieldOctets values).head?.bind Prod.snd = values.head?.bind Prod.snd := by
  cases values <;> rfl

theorem UnfoldedFieldValues.normalized (model : UnfoldedFieldValues mode identifier bytes fields values) :
    NormalizedFieldValues mode identifier bytes fields (unfoldedFieldOctets values) := by
  induction model with
  | empty => exact .empty
  | skip field spelling readName otherName _ ih =>
    exact .skip field spelling readName otherName ih
  | select field spelling value readName nameMatches readValue allowed _ ih =>
    exact .select field spelling value readName nameMatches readValue
      (FieldUnfolding.alreadyUnfolded mode _ allowed) ih

def fieldSeparator : Slice U8 := Array.to_slice (Array.make 2#usize [44#u8, 32#u8])

def combinedNormalizedFieldSuffix :
    signature.value.FieldOccurrences → List (List U8 × Option sf.FieldKind) → List U8
  | _, [] => []
  | .Absent, (value, _) :: rest => value ++ combinedNormalizedFieldSuffix .Present rest
  | .Present, (value, _) :: rest =>
    fieldSeparator.val ++ (value ++ combinedNormalizedFieldSuffix .Present rest)

def combinedFieldSuffix (occurrences : signature.value.FieldOccurrences)
    (values : List (Slice U8 × Option sf.FieldKind)) : List U8 :=
  combinedNormalizedFieldSuffix occurrences (unfoldedFieldOctets values)

def CombinedMatches {α : Type} (occurrences : signature.value.FieldOccurrences) (kind : Option sf.FieldKind)
    (values : List (α × Option sf.FieldKind)) (length : Nat)
    (result : core.result.Result signature.value.Combined signature.Error) : Prop :=
  match occurrences, values with
  | .Absent, [] => result = .Err .Missing
  | .Absent, (_, registered) :: _ =>
    ∃ written, result = .Ok ⟨written, registered⟩ ∧ written.val = length
  | .Present, _ => ∃ written, result = .Ok ⟨written, kind⟩ ∧ written.val = length

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem read_field (fields : Slice signature.Field) (index : Usize)
    (field : signature.Field) (rest : List signature.Field)
    (atField : fields.val.drop index.val = field :: rest) :
    ∃ next, Slice.index_usize fields index = .ok field ∧
      (index + 1#usize) = Result.ok next ∧ next.val ≤ fields.val.length ∧ fields.val.drop next.val = rest ∧
      index ≠ Slice.len fields := by
  have found : fields.val[index.val]? = some field := by
    have head := congrArg List.head? atField
    simpa [List.head?_eq_getElem?, List.getElem?_drop] using head
  have indexBound := (List.getElem?_eq_some_iff.mp found).choose
  have max := Slice.length_ineq fields
  obtain ⟨next, add, advance⟩ := returns
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  have step : next.val = index.val + 1 := advance
  refine ⟨next, by simp [Slice.index_usize, found], add, by omega, ?_, ?_⟩
  · rw [step, ← List.drop_drop, atField]
    rfl
  · intro ended
    rw [ended] at indexBound
    simp at indexBound

private theorem place_field (value out : Slice U8) (pos : Usize)
    (unfolding : FieldUnfolding .Ascii (trimmedFieldValue value.val) normalized)
    (room : pos.val + normalized.length ≤ out.val.length) :
    ∃ suffix back size encoded stop,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨pos⟩ out = .ok (suffix, back) ∧
      signature.value.write_normalized value .Ascii suffix = .ok (.Ok size, encoded) ∧
      (pos + size) = Result.ok stop ∧ stop.val = pos.val + normalized.length ∧
      OutputAt out (back encoded) pos.val normalized := by
  obtain ⟨⟨suffix, back⟩, opened, suffixBytes, _, restore⟩ := returns
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨pos⟩ out (by simp; omega))
  change suffix.val = out.val.drop pos.val at suffixBytes
  obtain ⟨size, encoded, write, count, _, _, layout⟩ :=
    write_normalized_field_refines value suffix .Ascii unfolding (by rw [suffixBytes, List.length_drop]; omega)
  have max := Slice.length_ineq out
  obtain ⟨stop, advance, value⟩ :=
    returns (Usize.add_spec (x := pos) (y := size) (by scalar_tac))
  exact ⟨suffix, back, size, encoded, stop, opened, write, advance, by omega,
    signature_suffix_output out suffix encoded pos back _ suffixBytes restore room layout⟩

private theorem field_combination_loop
    (identifier bytes : Slice U8) (fields : Slice signature.Field)
    (pending : List signature.Field) (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier bytes pending values) :
    ∀ (out : Slice U8) (index pos : Usize) (occurrences : signature.value.FieldOccurrences)
      (kind : Option sf.FieldKind),
      index.val ≤ fields.val.length → fields.val.drop index.val = pending →
      pos.val + (combinedNormalizedFieldSuffix occurrences values).length ≤ out.val.length →
      ∃ result encoded,
        signature.value.combine_fields_loop identifier fields bytes out index occurrences pos kind =
          .ok (result, encoded) ∧ OutputAt out encoded pos.val (combinedNormalizedFieldSuffix occurrences values) ∧
        CombinedMatches occurrences kind values (pos.val + (combinedNormalizedFieldSuffix occurrences values).length) result := by
  induction model with
  | empty =>
    intro out index pos occurrences kind bounded tail room
    have size := congrArg List.length tail
    simp only [List.length_drop, List.length_nil] at size
    have atEnd : index = Slice.len fields := by
      apply UScalar.eq_imp
      simpa using (show index.val = fields.val.length by omega)
    cases occurrences with
    | Absent =>
      exact ⟨.Err .Missing, out, by rw [signature.value.combine_fields_loop.eq_1]; simp [atEnd, signature.value.FieldOccurrences.is_absent],
        outputAt_empty _ _, rfl⟩
    | Present =>
      exact ⟨.Ok ⟨pos, kind⟩, out, by rw [signature.value.combine_fields_loop.eq_1]; simp [atEnd, signature.value.FieldOccurrences.is_absent],
        outputAt_empty _ _, ⟨pos, rfl, by simp [combinedNormalizedFieldSuffix]⟩⟩
  | skip field spelling readName otherName previous ih =>
    intro out index pos occurrences kind bounded tail room
    obtain ⟨next, read, advance, bound, rest, more⟩ := read_field fields index field _ tail
    obtain ⟨result, encoded, loop, layout, combined⟩ := ih out next pos occurrences kind bound rest room
    have notSelected : signature.value.equal_ci spelling identifier = .ok false := by
      simp [equal_ci_refines, otherName]
    refine ⟨result, encoded, ?_, layout, combined⟩
    rw [signature.value.combine_fields_loop.eq_1]
    simp [more, read, readName, try_ok, notSelected, advance, loop]
  | select field spelling value readName nameMatches readValue unfolding previous ih =>
    intro out index pos occurrences kind bounded tail room
    obtain ⟨next, read, advance, bound, rest, more⟩ := read_field fields index field _ tail
    have selected : signature.value.equal_ci spelling identifier = .ok true := by
      simp [equal_ci_refines, nameMatches]
    cases occurrences with
    | Absent =>
      simp only [combinedNormalizedFieldSuffix, List.length_append] at room
      obtain ⟨_, back, _, written, stop, opened, write, increment, position, layout⟩ :=
        place_field value out pos unfolding (by omega)
      obtain ⟨result, encoded, loop, tailLayout, combined⟩ :=
        ih (back written) next stop .Present field.structured bound rest (by rw [layout.1]; omega)
      refine ⟨result, encoded, ?_, ?_, ?_⟩
      · rw [signature.value.combine_fields_loop.eq_1]
        simp [more, read, readName, try_ok, selected, signature.value.FieldOccurrences.is_absent,
          readValue, opened, write, increment, advance, loop]
      · exact outputAt_append layout (position ▸ tailLayout)
      · simp only [CombinedMatches, combinedNormalizedFieldSuffix, List.length_append] at combined ⊢
        obtain ⟨n, rfl, count⟩ := combined
        exact ⟨n, rfl, by omega⟩
    | Present =>
      simp only [combinedNormalizedFieldSuffix, List.length_append] at room
      obtain ⟨separated, afterSep, separatorRun, separatorPos, separation⟩ :=
        signature_append_refines out fieldSeparator pos (by omega)
      obtain ⟨_, back, _, written, stop, opened, write, increment, position, layout⟩ :=
        place_field value separated afterSep unfolding (by rw [separation.1]; omega)
      obtain ⟨result, encoded, loop, tailLayout, combined⟩ :=
        ih (back written) next stop .Present kind bound rest (by rw [layout.1, separation.1]; omega)
      refine ⟨result, encoded, ?_, ?_, ?_⟩
      · rw [signature.value.combine_fields_loop.eq_1]
        simp only [fieldSeparator] at separatorRun
        simp [more, read, readName, try_ok, selected, signature.value.FieldOccurrences.is_absent,
          lift, separatorRun, readValue, opened, write, increment, advance, loop]
      · exact outputAt_append separation (separatorPos ▸ outputAt_append layout (position ▸ tailLayout))
      · simp only [CombinedMatches, combinedNormalizedFieldSuffix, List.length_append] at combined ⊢
        obtain ⟨n, rfl, count⟩ := combined
        exact ⟨n, rfl, by omega⟩

/-- Translated field combination selects occurrences in wire order, trims
    and unfolds each value, and inserts comma-space separators. An empty
    occurrence is retained and differs from an absent field. -/
theorem combine_normalized_fields_refines (identifier bytes : Slice U8) (fields : Slice signature.Field)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Ascii identifier bytes fields.val values)
    (out : Slice U8) (room : (combinedNormalizedFieldSuffix .Absent values).length ≤ out.val.length) :
    ∃ result encoded, signature.value.combine_fields identifier fields bytes out = .ok (result, encoded) ∧
      OutputAt out encoded 0 (combinedNormalizedFieldSuffix .Absent values) ∧
      CombinedMatches .Absent none values (combinedNormalizedFieldSuffix .Absent values).length result := by
  obtain ⟨result, encoded, run, layout, combined⟩ :=
    field_combination_loop identifier bytes fields fields.val values model
      out 0#usize 0#usize .Absent none (by simp) (by simp) (by simpa)
  exact ⟨result, encoded, run, by simpa using layout, by simpa using combined⟩

/-- The translated writer for an ordinary header or trailer emits the joined
    field value and preserves all scratch storage. -/
theorem write_normalized_plain_field_refines (identifier key : Slice U8) (flags : U8)
    (fields : signature.Fields) (context : signature.Context) (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if flags &&& signature.TR = 0#u8 then fields.headers else fields.trailers) = .ok (.Ok selected))
    (plain : flags &&& (signature.KEY ||| signature.SF) = 0#u8)
    (noBinary : flags &&& signature.BS = 0#u8)
    (values : List (List U8 × Option sf.FieldKind)) (present : values ≠ [])
    (model : NormalizedFieldValues .Ascii identifier context.bytes selected.val values)
    (scratch : signature.Scratch) (out : Slice U8)
    (room : (combinedNormalizedFieldSuffix .Absent values).length ≤ out.val.length) :
    ∃ written encoded,
      signature.value.write_field identifier key flags fields context scratch out =
        .ok (.Ok written, scratch, (fun s => s), encoded) ∧
      written.val = (combinedNormalizedFieldSuffix .Absent values).length ∧
      OutputAt out encoded 0 (combinedNormalizedFieldSuffix .Absent values) := by
  obtain ⟨result, encoded, finish, layout, combined⟩ :=
    combine_normalized_fields_refines identifier context.bytes selected values model out room
  cases values with
  | nil => exact (present rfl).elim
  | cons value rest =>
    obtain ⟨value, registered⟩ := value
    obtain ⟨written, rfl, count⟩ := combined
    refine ⟨written, encoded, ?_, count, layout⟩
    unfold signature.value.write_field
    by_cases trailers : flags &&& signature.TR = 0#u8
    · rw [ite_eq_left trailers] at read
      simp [lift, trailers, read, try_ok, plain, noBinary, finish]
    · rw [ite_eq_right trailers] at read
      simp [lift, trailers, read, try_ok, plain, noBinary, finish]

/-- A selected message's ordinary field component uses only its header
    or trailer occurrences, in order. -/
theorem normalized_plain_field_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier key : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok key)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (plain : component.flags &&& (signature.KEY ||| signature.SF) = 0#u8)
    (noBinary : component.flags &&& signature.BS = 0#u8)
    (values : List (List U8 × Option sf.FieldKind)) (present : values ≠ [])
    (model : NormalizedFieldValues .Ascii identifier context.bytes selected.val values)
    (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity (combinedNormalizedFieldSuffix .Absent values) := by
  intro scratch out supplied room
  obtain ⟨written, encoded, finish, count, layout⟩ :=
    write_normalized_plain_field_refines identifier key component.flags fields context selected read
      plain noBinary values present model scratch out room
  exact ⟨written, scratch, (fun s => s), encoded, by
    rw [component_writes_from_fields input component context fields identifier key target readId readArgument scratch out]
    exact finish, count, layout, supplied⟩

theorem combine_unfolded_fields_refines (identifier bytes : Slice U8) (fields : Slice signature.Field)
    (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Ascii identifier bytes fields.val values)
    (out : Slice U8) (room : (combinedFieldSuffix .Absent values).length ≤ out.val.length) :
    ∃ result encoded, signature.value.combine_fields identifier fields bytes out = .ok (result, encoded) ∧
      OutputAt out encoded 0 (combinedFieldSuffix .Absent values) ∧
      CombinedMatches .Absent none values (combinedFieldSuffix .Absent values).length result := by
  obtain ⟨result, encoded, run, layout, combined⟩ :=
    combine_normalized_fields_refines identifier bytes fields _ model.normalized out room
  refine ⟨result, encoded, run, layout, ?_⟩
  cases values <;> exact combined

theorem write_plain_field_refines (identifier key : Slice U8) (flags : U8)
    (fields : signature.Fields) (context : signature.Context) (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if flags &&& signature.TR = 0#u8 then fields.headers else fields.trailers) = .ok (.Ok selected))
    (plain : flags &&& (signature.KEY ||| signature.SF) = 0#u8)
    (noBinary : flags &&& signature.BS = 0#u8)
    (values : List (Slice U8 × Option sf.FieldKind)) (present : values ≠ [])
    (model : UnfoldedFieldValues .Ascii identifier context.bytes selected.val values)
    (scratch : signature.Scratch) (out : Slice U8)
    (room : (combinedFieldSuffix .Absent values).length ≤ out.val.length) :
    ∃ written encoded,
      signature.value.write_field identifier key flags fields context scratch out =
        .ok (.Ok written, scratch, (fun s => s), encoded) ∧
      written.val = (combinedFieldSuffix .Absent values).length ∧
      OutputAt out encoded 0 (combinedFieldSuffix .Absent values) :=
  write_normalized_plain_field_refines identifier key flags fields context selected read plain noBinary
    _ (by simpa [unfoldedFieldOctets] using present) model.normalized scratch out room

theorem plain_field_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier key : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok key)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (plain : component.flags &&& (signature.KEY ||| signature.SF) = 0#u8)
    (noBinary : component.flags &&& signature.BS = 0#u8)
    (values : List (Slice U8 × Option sf.FieldKind)) (present : values ≠ [])
    (model : UnfoldedFieldValues .Ascii identifier context.bytes selected.val values)
    (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity (combinedFieldSuffix .Absent values) :=
  normalized_plain_field_value_writes input component context fields identifier key target
    readId readArgument selected read plain noBinary _ (by simpa [unfoldedFieldOctets] using present)
    model.normalized capacity

end HttpsigInterface
