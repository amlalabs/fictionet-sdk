module

public import HttpsigProofs.Lemmas.FieldCombination
public import HttpsigProofs.Lemmas.RawBase64
import all HttpsigProofs.Lemmas.FieldCombination
import HttpsigProofs.Lemmas.ParameterArena
import all FictionetProtoHttpsig.Groups.signature_value_write_binary_field_loop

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
  refine ⟨written, { scratch with bytes := after }, (fun s => s), encoded, ?_, count, layout,
    ⟨scratchSize ▸ supplied.1, supplied.2⟩⟩
  rw [component_writes_from_fields input component context fields identifier argument
    target readId readArgument scratch out]
  exact write_field_binary_ok identifier argument component.flags fields context selected scratch out
    after encoded written read binary write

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

private theorem bind_agrees_fb {α β : Type} (result : Result α) {f g : α → Result β}
    (next : ∀ x, result = .ok x → f x = g x) :
    (result >>= f) = (result >>= g) := by
  cases result with
  | ret value =>
    change Aeneas.Std.bind (.ok value) f = Aeneas.Std.bind (.ok value) g
    simpa only [bind_ok] using next value rfl
  | vis effect k =>
    cases effect with
    | fail error =>
      change Aeneas.Std.bind (.vis (.fail error) k) f = Aeneas.Std.bind (.vis (.fail error) k) g
      simp only [bind_vis]; congr 1; funext x; exact x.elim
  | div =>
    change Aeneas.Std.bind .div f = Aeneas.Std.bind .div g
    simp only [bind_div]

theorem write_binary_field_ext (fieldName : Slice U8) (fields : Slice signature.Field)
    (a b scratch out : Slice U8)
    (agree : ∀ (index : Usize) (field : signature.Field), Slice.index_usize fields index = .ok field →
      sf.Span.of field.name a = sf.Span.of field.name b ∧
      ∀ spelling, sf.Span.of field.name a = .ok (.Ok spelling) →
        signature.value.equal_ci spelling fieldName = .ok true →
        sf.Span.of field.value a = sf.Span.of field.value b) :
    signature.value.write_binary_field fieldName fields a scratch out =
      signature.value.write_binary_field fieldName fields b scratch out := by
  have loop : ∀ (remaining : Nat) (scratch out : Slice U8) (index pos : Usize),
      index.val + remaining = fields.val.length →
      signature.value.write_binary_field_loop fieldName fields a scratch out index pos =
        signature.value.write_binary_field_loop fieldName fields b scratch out index pos := by
    intro remaining
    induction remaining with
    | zero =>
      intro scratch out index pos position
      have last : index = Slice.len fields := UScalar.eq_imp _ _ (by simpa using position)
      conv_lhs => rw [signature.value.write_binary_field_loop.eq_1]
      conv_rhs => rw [signature.value.write_binary_field_loop.eq_1]
      simp only [last, ite_true]
    | succ remaining ih =>
      intro scratch out index pos position
      have inside : index.val < fields.val.length := by omega
      have notEnd : index ≠ Slice.len fields := fun eq => by
        have eqLength : index.val = fields.val.length := by simpa using congrArg UScalar.val eq
        omega
      have cap := Slice.length_ineq fields
      obtain ⟨next, advance, value⟩ := returns (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextPos : next.val = index.val + 1 := value
      have rest (scratch out : Slice U8) (pos : Usize) := ih scratch out next pos (by omega)
      conv_lhs => rw [signature.value.write_binary_field_loop.eq_1]
      conv_rhs => rw [signature.value.write_binary_field_loop.eq_1]
      simp only [ite_eq_right notEnd]
      apply bind_agrees_fb; intro field fieldRun
      obtain ⟨nameAgree, valueAgree⟩ := agree index field fieldRun
      rw [nameAgree]
      apply bind_agrees_fb; intro r nameRun
      apply bind_agrees_fb; intro cf control
      cases cf with
      | Break _ => rfl
      | Continue spelling =>
        have read : r = .Ok spelling := by
          cases r with
          | Ok value =>
            obtain ⟨_, run, rfl⟩ := returns
              (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) value)
            cases Result.ok_injective (control.symm.trans run); rfl
          | Err error =>
            obtain ⟨_, run, rfl⟩ := returns
              (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := Slice U8) error)
            cases Result.ok_injective (control.symm.trans run)
        have selected : sf.Span.of field.name a = .ok (.Ok spelling) := by rw [nameAgree, nameRun, read]
        apply bind_agrees_fb; intro matched sameName
        cases matched with
        | false => simp only [Bool.false_eq_true, ite_false, advance, bind_ok]; exact rest scratch out pos
        | true =>
          simp only [ite_true, valueAgree spelling selected sameName]
          by_cases first : pos = 0#usize
          on_goal 1 =>
            have opening : (pos != 0#usize) = false := by simp [first]
            simp only [opening, Bool.false_eq_true, ite_false]
          on_goal 2 =>
            have afterFirst : (pos != 0#usize) = true := bne_iff_ne.mpr first
            simp only [afterFirst, ite_true]
            apply bind_agrees_fb; intro separator _
            apply bind_agrees_fb; rintro ⟨placed, afterSep, nextPos⟩ _
            apply bind_agrees_fb; intro status _
            cases status
            case Break => rfl
          all_goals
            apply bind_agrees_fb; intro raw _
            apply bind_agrees_fb; intro fromSpan _
            cases fromSpan with
            | Break _ => rfl
            | Continue value =>
              apply bind_agrees_fb; rintro ⟨normalized, afterNormalize⟩ _
              apply bind_agrees_fb; intro checked _
              cases checked with
              | Break _ => rfl
              | Continue length =>
                apply bind_agrees_fb; intro bytes _
                apply bind_agrees_fb; rintro ⟨space, back⟩ _
                apply bind_agrees_fb; rintro ⟨written, observed⟩ _
                apply bind_agrees_fb; intro result _
                cases result with
                | Break _ => rfl
                | Continue len =>
                  apply bind_agrees_fb; intro offset _
                  simp only [advance, bind_ok]; exact rest afterNormalize (back observed) offset
  exact loop fields.val.length scratch out 0#usize 0#usize (by simp)

end HttpsigInterface
