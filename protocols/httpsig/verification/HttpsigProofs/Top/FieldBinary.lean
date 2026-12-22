module

public import HttpsigProofs.Lemmas.FieldCombination
public import HttpsigProofs.Lemmas.RawBase64
import all HttpsigProofs.Lemmas.FieldCombination
import HttpsigProofs.Lemmas.ParameterArena
import all FictionetProtoHttpsig.Groups.signature_value_write_binary_field_loop
import all FictionetProtoHttpsig.Groups.signature_value_write_field

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def binaryNormalizedFieldValue (value : List U8) : List Char :=
  ':' :: StructuredFields.encode64 (value.map (fun b => UInt8.ofNat b.val)) ++ [':']

def binaryNormalizedFieldSuffix : signature.value.FieldOccurrences → List (List U8 × Option sf.FieldKind) → List Char
  | _, [] => []
  | .Absent, (value, _) :: rest => binaryNormalizedFieldValue value ++ binaryNormalizedFieldSuffix .Present rest
  | .Present, (value, _) :: rest => [',', ' '] ++ (binaryNormalizedFieldValue value ++ binaryNormalizedFieldSuffix .Present rest)

def binaryFieldValue (value : Slice U8) : List Char :=
  binaryNormalizedFieldValue (trimmedFieldValue value.val)

def binaryFieldSuffix (occurrences : signature.value.FieldOccurrences)
    (values : List (Slice U8 × Option sf.FieldKind)) : List Char :=
  binaryNormalizedFieldSuffix occurrences (unfoldedFieldOctets values)

private theorem unfolded_octets_fit (values : List (Slice U8 × Option sf.FieldKind)) (capacity : Nat)
    (fits : ∀ entry ∈ values, (trimmedFieldValue entry.1.val).length ≤ capacity) :
    ∀ entry ∈ unfoldedFieldOctets values, entry.1.length ≤ capacity := by
  intro entry member
  obtain ⟨value, selected, rfl⟩ := List.mem_map.mp member
  exact fits value selected

private def occurrencesAt (pos : Usize) : signature.value.FieldOccurrences :=
  if pos.val = 0 then .Absent else .Present

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem place_binary_value (value scratch out : Slice U8) (pos : Usize)
    (unfolding : FieldUnfolding .Binary (trimmedFieldValue value.val) normalized)
    (scratchRoom : normalized.length ≤ scratch.val.length)
    (room : pos.val + (binaryNormalizedFieldValue normalized).length ≤ out.val.length) :
    ∃ length prepared input suffix restore written encoded stop octets,
      signature.value.write_normalized value .Binary scratch = .ok (.Ok length, prepared) ∧
      prepared.val.length = scratch.val.length ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨length⟩ prepared = .ok input ∧
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨pos⟩ out = .ok (suffix, restore) ∧
      sf.payload.write_bytes input suffix = .ok (.Ok written, encoded) ∧ (pos + written) = Result.ok stop ∧
      stop.val = pos.val + (binaryNormalizedFieldValue normalized).length ∧
      octets.map charOf = binaryNormalizedFieldValue normalized ∧ OutputAt out (restore encoded) pos.val octets := by
  obtain ⟨length, prepared, normalize, valueSize, _, _, valueLayout⟩ :=
    write_normalized_field_refines value scratch .Binary unfolding scratchRoom
  obtain ⟨input, clip, inputBytes, _⟩ := returns
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨length⟩ prepared
      (by change length.val ≤ prepared.val.length; rw [valueLayout.1, valueSize]; exact scratchRoom))
  have inputPrefix : input.val = prepared.val.take length.val := by simpa using inputBytes
  have exactOctets : input.val = normalized := by
    rw [inputPrefix, outputAt_zero _ _ _ valueLayout, valueSize, List.take_left]
  obtain ⟨⟨suffix, restore⟩, opened, suffixBytes, _, restored⟩ := returns
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨pos⟩ out (by simp; omega))
  change suffix.val = out.val.drop pos.val at suffixBytes
  obtain ⟨written, encoded, octets, encodedRun, size, layout, chars⟩ :=
    write_raw_byte_sequence_refines input suffix (by
      rw [exactOctets, suffixBytes, List.length_drop]
      simp [binaryNormalizedFieldValue] at room
      omega)
  have rendered : octets.map charOf = binaryNormalizedFieldValue normalized := by
    simpa only [exactOctets, binaryNormalizedFieldValue] using chars
  have wireLength : octets.length = (binaryNormalizedFieldValue normalized).length := by
    simpa only [List.length_map] using congrArg List.length rendered
  have max := Slice.length_ineq out
  obtain ⟨stop, advance, count⟩ :=
    returns (Usize.add_spec (x := pos) (y := written) (by omega))
  exact ⟨length, prepared, input, suffix, restore, written, encoded, stop, octets, normalize,
    valueLayout.1, clip, opened, encodedRun, advance, by omega, rendered,
    signature_suffix_output out suffix encoded pos restore octets suffixBytes restored (by omega) layout⟩

private theorem binary_combination_loop
    (identifier bytes : Slice U8) (fields : Slice signature.Field)
    (pending : List signature.Field) (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Binary identifier bytes pending values) :
    ∀ (scratch out : Slice U8) (index pos : Usize),
      index.val ≤ fields.val.length → fields.val.drop index.val = pending →
      (pos.val ≠ 0 ∨ values ≠ []) →
      (∀ entry ∈ values, entry.1.length ≤ scratch.val.length) →
      pos.val + (binaryNormalizedFieldSuffix (occurrencesAt pos) values).length ≤ out.val.length →
      ∃ written after encoded octets,
        signature.value.write_binary_field_loop identifier fields bytes scratch out index pos =
          .ok (.Ok written, after, encoded) ∧
        after.val.length = scratch.val.length ∧ written.val = pos.val + octets.length ∧
        octets.map charOf = binaryNormalizedFieldSuffix (occurrencesAt pos) values ∧
        OutputAt out encoded pos.val octets := by
  induction model with
  | empty =>
    intro scratch out index pos bounded tail present fits room
    have size := congrArg List.length tail
    simp only [List.length_drop, List.length_nil] at size
    have atEnd : index = Slice.len fields := by
      apply UScalar.eq_imp
      simpa using (show index.val = fields.val.length by omega)
    have notZero : pos.val ≠ 0 := present.resolve_right (by simp)
    refine ⟨pos, scratch, out, [], ?_, rfl, by simp, ?_, outputAt_empty _ _⟩
    · rw [signature.value.write_binary_field_loop.eq_1]
      simp [atEnd, notZero]
    · cases h : occurrencesAt pos <;> rfl
  | skip field spelling readName otherName previous ih =>
    intro scratch out index pos bounded tail present fits room
    obtain ⟨next, read, advance, bound, rest, more⟩ := read_field fields index field _ tail
    obtain ⟨written, after, encoded, octets, run, scratchSize, count, chars, layout⟩ :=
      ih scratch out next pos bound rest present fits room
    have notSelected : signature.value.equal_ci spelling identifier = .ok false := by
      simp [equal_ci_refines, otherName]
    refine ⟨written, after, encoded, octets, ?_, scratchSize, count, chars, layout⟩
    rw [signature.value.write_binary_field_loop.eq_1]
    simp [more, read, readName, try_ok, notSelected, advance, run]
  | @select normalized _ _ field spelling value readName nameMatches readValue unfolding previous ih =>
    intro scratch out index pos bounded tail present fits room
    obtain ⟨next, read, advance, bound, rest, more⟩ := read_field fields index field _ tail
    have selected : signature.value.equal_ci spelling identifier = .ok true := by
      simp [equal_ci_refines, nameMatches]
    have fitsHere := fits (normalized, field.structured) (by simp)
    have positive : 0 < (binaryNormalizedFieldValue normalized).length := by simp [binaryNormalizedFieldValue]
    by_cases first : pos.val = 0
    · simp only [occurrencesAt, first, ite_true, binaryNormalizedFieldSuffix, List.length_append] at room
      obtain ⟨_, prepared, _, _, restore, _, valueOut, stop, wire, normalize, scratchSize,
        readValueBytes, opened, writeValue, increment, position, chars, layout⟩ :=
        place_binary_value value scratch out pos unfolding fitsHere (by omega)
      have continued : stop.val ≠ 0 := by omega
      have seen : occurrencesAt stop = .Present := by simp [occurrencesAt, continued]
      obtain ⟨written, after, encoded, octets, run, afterSize, count, tailChars, tailLayout⟩ :=
        ih prepared (restore valueOut) next stop bound rest (.inl continued)
          (by rw [scratchSize]; intro item member; exact fits item (by simp [member]))
          (by rw [layout.1, seen]; omega)
      have size : wire.length = (binaryNormalizedFieldValue normalized).length := by
        simpa only [List.length_map] using congrArg List.length chars
      refine ⟨written, after, encoded, wire ++ octets, ?_, afterSize.trans scratchSize, ?_, ?_, ?_⟩
      · rw [signature.value.write_binary_field_loop.eq_1]
        simp [more, read, readName, try_ok, selected, first, readValue, normalize, readValueBytes,
          opened, writeValue, increment, advance, run]
      · simp only [List.length_append]
        omega
      · rw [seen] at tailChars
        simp [occurrencesAt, first, binaryNormalizedFieldSuffix, List.map_append, chars, tailChars]
      · have atTail : stop.val = pos.val + wire.length := by rwa [size]
        exact outputAt_append layout (atTail ▸ tailLayout)
    · simp only [occurrencesAt, first, ite_false, binaryNormalizedFieldSuffix, List.length_append, List.length_cons,
        List.length_nil] at room
      have sepLength : fieldSeparator.val.length = 2 := by decide
      obtain ⟨separated, afterSep, separatorRun, separatorPos, separation⟩ :=
        signature_append_refines out fieldSeparator pos (by omega)
      obtain ⟨_, prepared, _, _, restore, _, valueOut, stop, wire, normalize, scratchSize,
        readValueBytes, opened, writeValue, increment, position, chars, layout⟩ :=
        place_binary_value value scratch separated afterSep unfolding fitsHere (by rw [separation.1]; omega)
      have continued : stop.val ≠ 0 := by omega
      have seen : occurrencesAt stop = .Present := by simp [occurrencesAt, continued]
      obtain ⟨written, after, encoded, octets, run, afterSize, count, tailChars, tailLayout⟩ :=
        ih prepared (restore valueOut) next stop bound rest (.inl continued)
          (by rw [scratchSize]; intro item member; exact fits item (by simp [member]))
          (by rw [layout.1, separation.1, seen]; omega)
      have size : wire.length = (binaryNormalizedFieldValue normalized).length := by
        simpa only [List.length_map] using congrArg List.length chars
      refine ⟨written, after, encoded, fieldSeparator.val ++ (wire ++ octets),
        ?_, afterSize.trans scratchSize, ?_, ?_, ?_⟩
      · rw [signature.value.write_binary_field_loop.eq_1]
        simp only [fieldSeparator] at separatorRun
        simp [more, read, readName, try_ok, selected, first, lift, separatorRun, readValue, normalize,
          readValueBytes, opened, writeValue, increment, advance, run]
      · simp only [List.length_append]
        omega
      · have sepChars : fieldSeparator.val.map charOf = [',', ' '] := by decide
        rw [seen] at tailChars
        simp [occurrencesAt, first, binaryNormalizedFieldSuffix, List.map_append, sepChars, chars, tailChars]
      · have atTail : stop.val = afterSep.val + wire.length := by rwa [size]
        exact outputAt_append separation (separatorPos ▸ outputAt_append layout (atTail ▸ tailLayout))

/-- The translated binary field writer Base64-wraps each trimmed and
    unfolded occurrence separately and joins the wrapped values in wire order. -/
theorem write_normalized_binary_field_refines (identifier bytes : Slice U8) (fields : Slice signature.Field)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Binary identifier bytes fields.val values) (present : values ≠ [])
    (scratch out : Slice U8) (fits : ∀ entry ∈ values, entry.1.length ≤ scratch.val.length)
    (room : (binaryNormalizedFieldSuffix .Absent values).length ≤ out.val.length) :
    ∃ written after encoded octets,
      signature.value.write_binary_field identifier fields bytes scratch out = .ok (.Ok written, after, encoded) ∧
      after.val.length = scratch.val.length ∧ written.val = octets.length ∧
      octets.map charOf = binaryNormalizedFieldSuffix .Absent values ∧ OutputAt out encoded 0 octets := by
  obtain ⟨written, after, encoded, octets, run, size, count, chars, layout⟩ :=
    binary_combination_loop identifier bytes fields fields.val values model scratch out 0#usize 0#usize
      (by simp) (by simp) (.inr present) fits (by simpa [occurrencesAt] using room)
  exact ⟨written, after, encoded, octets, run, size, by simpa using count, by simpa [occurrencesAt] using chars,
    by simpa using layout⟩

/-- The `bs` component wraps each occurrence in the selected header or
    trailer block, including an originating request selected by `req`. -/
theorem normalized_binary_field_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier argument : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (binary : component.flags &&& signature.BS ≠ 0#u8)
    (values : List (List U8 × Option sf.FieldKind))
    (model : NormalizedFieldValues .Binary identifier context.bytes selected.val values) (present : values ≠ [])
    (wire : List U8) (canonical : wire.map charOf = binaryNormalizedFieldSuffix .Absent values)
    (capacity : SignatureScratchCapacity)
    (fits : ∀ entry ∈ values, entry.1.length ≤ capacity.bytes) :
    SignatureValueWrites input component context capacity wire := by
  intro scratch out supplied room
  have wireSize : wire.length = (binaryNormalizedFieldSuffix .Absent values).length := by
    simpa only [List.length_map] using congrArg List.length canonical
  obtain ⟨written, after, encoded, octets, write, scratchSize, count, chars, layout⟩ :=
    write_normalized_binary_field_refines identifier context.bytes selected values model present scratch.bytes out
      (fun entry member => (fits entry member).trans supplied.1) (by rwa [← wireSize])
  have same : octets = wire := (List.map_inj_right (fun _ _ eq => byte_char_injective eq)).mp (chars.trans canonical.symm)
  subst octets
  have active : component.flags.val &&& signature.BS.val ≠ 0 := by
    intro zero
    apply binary
    apply UScalar.eq_imp
    simpa using zero
  refine ⟨written, { scratch with bytes := after }, (fun s => s), encoded, ?_, count, layout,
    ⟨scratchSize ▸ supplied.1, supplied.2⟩⟩
  rw [component_writes_from_fields input component context fields identifier argument
    target readId readArgument scratch out]
  unfold signature.value.write_field
  by_cases trailers : component.flags &&& signature.TR = 0#u8
  · rw [ite_eq_left trailers] at read
    simp [lift, trailers, read, try_ok, active, write]
  · rw [ite_eq_right trailers] at read
    simp [lift, trailers, read, try_ok, active, write]

theorem write_binary_field_refines (identifier bytes : Slice U8) (fields : Slice signature.Field)
    (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Binary identifier bytes fields.val values) (present : values ≠ [])
    (scratch out : Slice U8) (fits : ∀ entry ∈ values, (trimmedFieldValue entry.1.val).length ≤ scratch.val.length)
    (room : (binaryFieldSuffix .Absent values).length ≤ out.val.length) :
    ∃ written after encoded octets,
      signature.value.write_binary_field identifier fields bytes scratch out = .ok (.Ok written, after, encoded) ∧
      after.val.length = scratch.val.length ∧ written.val = octets.length ∧
      octets.map charOf = binaryFieldSuffix .Absent values ∧ OutputAt out encoded 0 octets :=
  write_normalized_binary_field_refines identifier bytes fields _ model.normalized
    (by simpa [unfoldedFieldOctets] using present) scratch out (unfolded_octets_fit values _ fits) room

theorem binary_field_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields)
    (identifier argument : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (selected : Slice signature.Field)
    (read : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then fields.headers
        else fields.trailers) = .ok (.Ok selected))
    (binary : component.flags &&& signature.BS ≠ 0#u8)
    (values : List (Slice U8 × Option sf.FieldKind))
    (model : UnfoldedFieldValues .Binary identifier context.bytes selected.val values) (present : values ≠ [])
    (wire : List U8) (canonical : wire.map charOf = binaryFieldSuffix .Absent values)
    (capacity : SignatureScratchCapacity)
    (fits : ∀ entry ∈ values, (trimmedFieldValue entry.1.val).length ≤ capacity.bytes) :
    SignatureValueWrites input component context capacity wire :=
  normalized_binary_field_value_writes input component context fields identifier argument target
    readId readArgument selected read binary _ model.normalized
    (by simpa [unfoldedFieldOctets] using present) wire canonical capacity (unfolded_octets_fit values _ fits)

end HttpsigInterface
