module

public import HttpsigProofs.Lemmas.FieldCombination
public import HttpsigProofs.Top.FieldRfc
import all HttpsigProofs.Lemmas.FieldCombination
import all HttpsigProofs.Lemmas.FieldNormalization
import all FictionetProtoHttpsig.Groups.sf_Span_of
import all FictionetProtoHttpsig.Groups.signature_value_Combined
import all FictionetProtoHttpsig.Groups.signature_value_FieldOccurrences
import all FictionetProtoHttpsig.Groups.signature_value_combine_signature_lines
public import FictionetProtoHttpsig.Groups.signature_value_combine_signature_lines

/-! # Combining field lines against RFC 9110 §5.2, RFC 9651 §4.2 and RFC 9421 §2.1

`signature::value::combine_signature_lines` (the combination `MessageSignatures::parse`
and the field components use) selects the lines of one section whose name
case-insensitively matches, normalizes each value as RFC 9421 §2.1 steps 2
and 3 say, refuses a value that is not ASCII, and joins the values with a
comma and a space. `combine_rfc` states it against
`StructuredFields.fieldValues` and `StructuredFields.combine` over the
section's lines, each line's value being `SignatureBase.unfold
(SignatureBase.trimOWS value)`, and against `SignatureBase.asciiOctets`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem ok_branch {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem err_branch {α : Type} (e : signature.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = .ok (.Break (.Err e)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) e)
  exact run

private theorem err_residual (α : Type) (e : signature.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame signature.Error) (.Err e) = .ok (.Err e) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame signature.Error) e e rfl)
  exact run

/-- A span the adapter gives inside its byte array reads those octets. -/
private theorem span_reads (span : sf.Span) (bytes : Slice U8)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ bytes.val.length) :
    ∃ read, sf.Span.of span bytes = .ok (.Ok read) ∧
      read.val = bytes.val.slice span.start.val span.end.val := by
  obtain ⟨read, run, contents, _⟩ := returns
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨span.start, span.end⟩ bytes ordered inside)
  have notPast : ¬ span.end > Slice.len bytes := by simp; omega
  have notBack : ¬ span.start > span.end := by simp; omega
  exact ⟨read, by simp [sf.Span.of, notPast, notBack, run], contents⟩

private theorem charOf_injective : Function.Injective charOf := by
  intro a b same
  apply UScalar.eq_imp
  have := congrArg Char.toNat same
  rwa [charOf_toNat, charOf_toNat] at this

/-- The line of the specification an adapter field stands for, in section
    `location`: its name read as characters, its value normalized by RFC 9421
    §2.1 steps 2 and 3. -/
private def lineOf (location : StructuredFields.Section) (bytes : Slice U8) (f : signature.Field) :
    StructuredFields.FieldLine :=
  ⟨location, (bytes.val.slice f.name.start.val f.name.end.val).map charOf,
    SignatureBase.unfold (SignatureBase.trimOWS
      ((bytes.val.slice f.value.start.val f.value.end.val).map fieldOctet))⟩

/-- Whether the translated comparison selects a field for `name`. -/
private def selects (ident bytes : Slice U8) (f : signature.Field) : Bool :=
  decide ((bytes.val.slice f.name.start.val f.name.end.val).map lowercaseOctet = ident.val)

private def SpansInside (bytes : Slice U8) (f : signature.Field) : Prop :=
  f.name.start.val ≤ f.name.end.val ∧ f.name.end.val ≤ bytes.val.length ∧
    f.value.start.val ≤ f.value.end.val ∧ f.value.end.val ≤ bytes.val.length

private def weight (f : signature.Field) : Nat := f.value.end.val - f.value.start.val + 2

private theorem lowercase_fixed (b : U8) (lower : ¬ (65 ≤ b.val ∧ b.val ≤ 90)) :
    lowercaseOctet b = b := by
  simp [lowercaseOctet, lower]

/-- `fieldValues` over the adapter's lines selects what the translated
    comparison selects, given a lowercase component name. -/
private theorem field_values_selected (location : StructuredFields.Section) (ident bytes : Slice U8)
    (lowercaseName : ∀ b ∈ ident.val, ¬ (65 ≤ b.val ∧ b.val ≤ 90)) (pending : List signature.Field) :
    StructuredFields.fieldValues location (ident.val.map charOf) (pending.map (lineOf location bytes)) =
      (pending.filter (selects ident bytes)).map (fun f => (lineOf location bytes f).value) := by
  have keyLower : (ident.val.map charOf).map StructuredFields.lowerASCII = ident.val.map charOf := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b member
    simp only [Function.comp_apply, ← lower_octet_chars, lowercase_fixed b (lowercaseName b member)]
  unfold StructuredFields.fieldValues
  rw [List.filter_map, List.map_map]
  congr 2
  funext f
  simp only [Function.comp_apply, lineOf, selects, keyLower]
  have names : ((bytes.val.slice f.name.start.val f.name.end.val).map charOf).map
      StructuredFields.lowerASCII =
      ((bytes.val.slice f.name.start.val f.name.end.val).map lowercaseOctet).map charOf := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro b _
    simp [lower_octet_chars]
  rw [names]
  have injective := List.map_injective_iff.mpr charOf_injective
  by_cases same : (bytes.val.slice f.name.start.val f.name.end.val).map lowercaseOctet = ident.val
  · simp [same]
  · have differ : ((bytes.val.slice f.name.start.val f.name.end.val).map lowercaseOctet).map charOf ≠
        ident.val.map charOf := fun eq => same (injective eq)
    simp only [List.map_map] at differ
    simpa [same] using differ

/-- The octets of an ASCII value the writer emits for one field, its
    separator first when another value came before it. -/
private theorem suffix_octets (values : List (List U8 × Option sf.FieldKind)) :
    (∀ first : List UInt8,
      first ++ ((combinedNormalizedFieldSuffix .Present values).map fieldOctet) =
        List.intercalate [44, 32] (first :: values.map (fun v => v.1.map fieldOctet))) := by
  induction values with
  | nil => intro first; simp [combinedNormalizedFieldSuffix]
  | cons v rest ih =>
    intro first
    have separator : fieldSeparator.val.map fieldOctet = [44, 32] := by decide
    simp only [combinedNormalizedFieldSuffix, List.map_append, separator, List.map_cons,
      List.intercalate_cons_cons]
    rw [← ih (v.1.map fieldOctet)]
    simp

private theorem absent_suffix_octets (values : List (List U8 × Option sf.FieldKind)) :
    (combinedNormalizedFieldSuffix .Absent values).map fieldOctet =
      List.intercalate [44, 32] (values.map (fun v => v.1.map fieldOctet)) := by
  cases values with
  | nil => simp [combinedNormalizedFieldSuffix]
  | cons v rest =>
    simp only [combinedNormalizedFieldSuffix, List.map_append, List.map_cons]
    exact suffix_octets rest (v.1.map fieldOctet)

/-- No field of `pending` is selected: the loop runs to the end. -/
private theorem combination_missing (ident bytes : Slice U8) (fields : Slice signature.Field) :
    ∀ (pending : List signature.Field), (∀ f ∈ pending, SpansInside bytes f) →
      (∀ f ∈ pending, selects ident bytes f = false) →
      ∀ (out : Slice U8) (index pos : Usize) (kind : Option sf.FieldKind),
        index.val ≤ fields.val.length → fields.val.drop index.val = pending →
        signature.value.combine_fields_loop ident fields bytes out index .Absent pos kind =
          .ok (.Err .Missing, out) := by
  intro pending
  induction pending with
  | nil =>
    intro _ _ out index pos kind bounded tail
    have size := congrArg List.length tail
    simp only [List.length_drop, List.length_nil] at size
    have atEnd : index = Slice.len fields := by
      apply UScalar.eq_imp
      simpa using (show index.val = fields.val.length by omega)
    rw [signature.value.combine_fields_loop.eq_1]
    simp [atEnd, signature.value.FieldOccurrences.is_absent]
  | cons f rest ih =>
    intro spans skipped out index pos kind bounded tail
    obtain ⟨next, read, advance, bound, restDrop, more⟩ := read_field fields index f rest tail
    obtain ⟨n1, n2, _, _⟩ := spans f (by simp)
    obtain ⟨spelling, readName, spellingEq⟩ := span_reads f.name bytes n1 n2
    have notSelected : signature.value.equal_ci spelling ident = .ok false := by
      have other := skipped f (by simp)
      simp only [selects, decide_eq_false_iff_not] at other
      simp [equal_ci_refines, spellingEq, other]
    have loop := ih (fun g member => spans g (by simp [member]))
      (fun g member => skipped g (by simp [member])) out next pos kind bound restDrop
    rw [signature.value.combine_fields_loop.eq_1]
    simp [more, read, readName, ok_branch, notSelected, advance, loop]

/-- A selected field whose normalized value `asciiOctets` refuses: the loop
    refuses with `Invalid`, given room for every value before it. -/
private theorem combination_refuses (ident bytes : Slice U8) (fields : Slice signature.Field)
    (location : StructuredFields.Section) :
    ∀ (pending : List signature.Field), (∀ f ∈ pending, SpansInside bytes f) →
      (∃ f ∈ pending, selects ident bytes f = true ∧
        SignatureBase.asciiOctets (lineOf location bytes f).value = none) →
      ∀ (out : Slice U8) (index pos : Usize) (occurrences : signature.value.FieldOccurrences)
        (kind : Option sf.FieldKind),
        index.val ≤ fields.val.length → fields.val.drop index.val = pending →
        pos.val + (pending.map weight).sum ≤ out.val.length →
        ∃ encoded, signature.value.combine_fields_loop ident fields bytes out index occurrences pos kind =
          .ok (.Err .Invalid, encoded) := by
  intro pending
  induction pending with
  | nil => intro _ bad; simp at bad
  | cons f rest ih =>
    intro spans bad out index pos occurrences kind bounded tail room
    obtain ⟨next, read, advance, bound, restDrop, more⟩ := read_field fields index f rest tail
    obtain ⟨n1, n2, v1, v2⟩ := spans f (by simp)
    obtain ⟨spelling, readName, spellingEq⟩ := span_reads f.name bytes n1 n2
    obtain ⟨value, readValue, valueEq⟩ := span_reads f.value bytes v1 v2
    have restSpans : ∀ g ∈ rest, SpansInside bytes g := fun g member => spans g (by simp [member])
    simp only [List.map_cons, List.sum_cons, weight] at room
    have valueLen : value.val.length = f.value.end.val - f.value.start.val := by
      rw [valueEq, List.slice]; simp; omega
    have max := Slice.length_ineq out
    by_cases chosen : selects ident bytes f = true
    · have selected : signature.value.equal_ci spelling ident = .ok true := by
        simp only [selects, decide_eq_true_eq] at chosen
        simp [equal_ci_refines, spellingEq, chosen]
      have specValue : (lineOf location bytes f).value =
          SignatureBase.unfold (SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val)) := by
        simp only [lineOf, valueEq]; rfl
      have trimShort : (SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val)).length ≤
          value.val.length := by
        simp only [SignatureBase.trimOWS, List.length_reverse]
        exact (List.dropWhile_sublist _).length_le.trans
          (by simpa using (List.dropWhile_sublist (l := value.val.map fun b => UInt8.ofNat b.val) _).length_le)
      -- the value written from `start` in `buffer`, for a selected field
      have here : ∀ (buffer : Slice U8) (start : Usize), start.val + value.val.length ≤ buffer.val.length →
          SignatureBase.asciiOctets (lineOf location bytes f).value = none →
          ∃ suffix back encoded,
            core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨start⟩ buffer = .ok (suffix, back) ∧
            signature.value.write_normalized value .Ascii suffix = .ok (.Err .Invalid, encoded) := by
        intro buffer start fits refused
        obtain ⟨⟨suffix, back⟩, opened, suffixBytes, _, _⟩ := returns
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨start⟩ buffer (by simp; omega))
        change suffix.val = buffer.val.drop start.val at suffixBytes
        obtain ⟨encoded, write⟩ := (field_value_rfc value suffix).2 (specValue ▸ refused)
          (by rw [suffixBytes, List.length_drop]; omega)
        exact ⟨suffix, back, encoded, opened, write⟩
      by_cases refusedHere : SignatureBase.asciiOctets (lineOf location bytes f).value = none
      · cases occurrences with
        | Absent =>
          obtain ⟨_, back, encoded, opened, write⟩ := here out pos (by omega) refusedHere
          refine ⟨back encoded, ?_⟩
          rw [signature.value.combine_fields_loop.eq_1]
          simp [more, read, readName, ok_branch, selected, signature.value.FieldOccurrences.is_absent,
            readValue, opened, write, err_branch, err_residual]
        | Present =>
          obtain ⟨separated, afterSep, separatorRun, separatorPos, separation⟩ :=
            signature_append_refines out fieldSeparator pos (by simp [fieldSeparator]; omega)
          obtain ⟨_, back, encoded, opened, write⟩ := here separated afterSep
            (by rw [separation.1, separatorPos]; simp [fieldSeparator]; omega) refusedHere
          refine ⟨back encoded, ?_⟩
          rw [signature.value.combine_fields_loop.eq_1]
          simp only [fieldSeparator] at separatorRun
          simp [more, read, readName, ok_branch, selected, signature.value.FieldOccurrences.is_absent,
            lift, separatorRun, readValue, opened, write, err_branch, err_residual]
      · have later : ∃ g ∈ rest, selects ident bytes g = true ∧
            SignatureBase.asciiOctets (lineOf location bytes g).value = none := by
          obtain ⟨g, member, pick, refused⟩ := bad
          rcases List.mem_cons.mp member with same | inRest
          · subst same; exact absurd refused refusedHere
          · exact ⟨g, inRest, pick, refused⟩
        obtain ⟨s, accepted⟩ := Option.ne_none_iff_exists'.mp refusedHere
        obtain ⟨normalized, unfolding⟩ := (ascii_field_unfolding_iff value.val).mpr
          ⟨s, by rw [specValue] at accepted; exact accepted⟩
        have normalizedShort : normalized.length ≤ value.val.length := by
          have := FieldUnfolding.length_le unfolding
          have trimBound : (trimmedFieldValue value.val).length ≤ value.val.length := by
            have same := congrArg List.length (trimmed_field_value_spec value.val)
            simp only [List.length_map] at same
            rw [same]; exact trimShort
          omega
        cases occurrences with
        | Absent =>
          obtain ⟨_, back, _, written, stop, opened, write, increment, position, layout⟩ :=
            place_field value out pos unfolding (by omega)
          obtain ⟨encoded, loop⟩ := ih restSpans later (back written) next stop .Present f.structured
            bound restDrop (by rw [layout.1]; omega)
          refine ⟨encoded, ?_⟩
          rw [signature.value.combine_fields_loop.eq_1]
          simp [more, read, readName, ok_branch, selected, signature.value.FieldOccurrences.is_absent,
            readValue, opened, write, increment, advance, loop]
        | Present =>
          obtain ⟨separated, afterSep, separatorRun, separatorPos, separation⟩ :=
            signature_append_refines out fieldSeparator pos (by simp [fieldSeparator]; omega)
          obtain ⟨_, back, _, written, stop, opened, write, increment, position, layout⟩ :=
            place_field value separated afterSep unfolding
              (by rw [separation.1, separatorPos]; simp [fieldSeparator]; omega)
          obtain ⟨encoded, loop⟩ := ih restSpans later (back written) next stop .Present kind
            bound restDrop (by rw [layout.1, separation.1, position, separatorPos]; simp [fieldSeparator]; omega)
          refine ⟨encoded, ?_⟩
          rw [signature.value.combine_fields_loop.eq_1]
          simp only [fieldSeparator] at separatorRun
          simp [more, read, readName, ok_branch, selected, signature.value.FieldOccurrences.is_absent,
            lift, separatorRun, readValue, opened, write, increment, advance, loop]
    · have notSelected : signature.value.equal_ci spelling ident = .ok false := by
        simp only [selects, Bool.not_eq_true, decide_eq_false_iff_not] at chosen
        simp [equal_ci_refines, spellingEq, chosen]
      have later : ∃ g ∈ rest, selects ident bytes g = true ∧
          SignatureBase.asciiOctets (lineOf location bytes g).value = none := by
        obtain ⟨g, member, pick, refused⟩ := bad
        rcases List.mem_cons.mp member with same | inRest
        · subst same; exact absurd pick chosen
        · exact ⟨g, inRest, pick, refused⟩
      obtain ⟨encoded, loop⟩ := ih restSpans later out next pos occurrences kind bound restDrop (by omega)
      refine ⟨encoded, ?_⟩
      rw [signature.value.combine_fields_loop.eq_1]
      simp [more, read, readName, ok_branch, notSelected, advance, loop]

/-- Every selected value `asciiOctets` accepts: the scan of each gives the
    model the writer's proof uses, whose octets are the specification's. -/
private theorem combination_model (ident bytes : Slice U8) (location : StructuredFields.Section) :
    ∀ (pending : List signature.Field), (∀ f ∈ pending, SpansInside bytes f) →
      (∀ f ∈ pending, selects ident bytes f = true →
        ∃ s, SignatureBase.asciiOctets (lineOf location bytes f).value = some s) →
      ∃ values, NormalizedFieldValues .Ascii ident bytes pending values ∧
        values.map (fun v => v.1.map fieldOctet) =
          (pending.filter (selects ident bytes)).map (fun f => (lineOf location bytes f).value) ∧
        (values = [] ↔ pending.filter (selects ident bytes) = []) ∧
        ∀ occurrences, (combinedNormalizedFieldSuffix occurrences values).length ≤ (pending.map weight).sum := by
  intro pending
  induction pending with
  | nil =>
    intro _ _
    exact ⟨[], .empty, rfl, by simp, fun occurrences => by cases occurrences <;> simp [combinedNormalizedFieldSuffix]⟩
  | cons f rest ih =>
    intro spans good
    obtain ⟨values, model, octets, empty, bound⟩ :=
      ih (fun g member => spans g (by simp [member])) (fun g member => good g (by simp [member]))
    obtain ⟨n1, n2, v1, v2⟩ := spans f (by simp)
    obtain ⟨spelling, readName, spellingEq⟩ := span_reads f.name bytes n1 n2
    obtain ⟨value, readValue, valueEq⟩ := span_reads f.value bytes v1 v2
    have valueLen : value.val.length = f.value.end.val - f.value.start.val := by
      rw [valueEq, List.slice]; simp; omega
    by_cases chosen : selects ident bytes f = true
    · have nameMatches : spelling.val.map lowercaseOctet = ident.val := by
        simpa [selects, spellingEq] using chosen
      have specValue : (lineOf location bytes f).value =
          SignatureBase.unfold (SignatureBase.trimOWS (value.val.map fieldOctet)) := by
        simp only [lineOf, valueEq]
      obtain ⟨normalized, unfolding⟩ := (ascii_field_unfolding_iff value.val).mpr
        (by rw [← specValue]; exact good f (by simp) chosen)
      have normalizedEq : normalized.map fieldOctet = (lineOf location bytes f).value := by
        rw [specValue, ← normalized_field_line value.val unfolding]
      have normalizedShort : normalized.length ≤ value.val.length := by
        have := FieldUnfolding.length_le unfolding
        have trimBound : (trimmedFieldValue value.val).length ≤ value.val.length := by
          simp only [trimmedFieldValue, List.length_reverse]
          exact (List.dropWhile_sublist (l := (value.val.dropWhile fieldOws).reverse) fieldOws).length_le.trans
            (by simpa using (List.dropWhile_sublist (l := value.val) fieldOws).length_le)
        omega
      refine ⟨(normalized, f.structured) :: values,
        .select f spelling value readName nameMatches readValue unfolding model, ?_, ?_, ?_⟩
      · simp [chosen, octets, normalizedEq]
      · simp [chosen]
      · intro occurrences
        have restBound := bound .Present
        cases occurrences <;>
          simp only [combinedNormalizedFieldSuffix, List.length_append, List.map_cons, List.sum_cons,
            weight, fieldSeparator] at restBound ⊢ <;> simp <;> omega
    · have otherName : spelling.val.map lowercaseOctet ≠ ident.val := by
        simpa [selects, spellingEq] using chosen
      refine ⟨values, .skip f spelling readName otherName model, ?_, ?_, ?_⟩
      · simp [chosen, octets]
      · simp [chosen, empty]
      · intro occurrences
        have := bound occurrences
        simp only [List.map_cons, List.sum_cons]
        omega

/-- The combination itself (`combine_fields`, whose length `combine_signature_lines`
    returns): RFC 9110 §5.2 and RFC 9651 §4.2 (combine the lines of one section whose
    name case-insensitively matches, in order, separated by a comma and a
    space), over the values RFC 9421 §2.1 steps 2 and 3 give each line
    (`unfold (trimOWS value)`), with the ASCII rule of RFC 9421 §2.1 and §2.5
    step 4 (`asciiOctets`). For a lowercase name (RFC 9421 §2.1: component
    names of fields are lowercase), spans inside the adapter's bytes and an
    output with room for every value and separator, the translated
    combination refuses with `Missing` when `fieldValues` is empty, with
    `Invalid` when a selected value is refused by `asciiOctets`, and otherwise
    writes exactly `StructuredFields.combine` of the lines, leaving the rest of
    the output as it was. -/
theorem combine_fields_rfc (ident bytes out : Slice U8) (fields : Slice signature.Field)
    (location : StructuredFields.Section)
    (lowercaseName : ∀ b ∈ ident.val, ¬ (65 ≤ b.val ∧ b.val ≤ 90))
    (spans : ∀ f ∈ fields.val, f.name.start.val ≤ f.name.end.val ∧ f.name.end.val ≤ bytes.val.length ∧
      f.value.start.val ≤ f.value.end.val ∧ f.value.end.val ≤ bytes.val.length)
    (room : (fields.val.map fun f => f.value.end.val - f.value.start.val + 2).sum ≤ out.val.length) :
    let lines : List StructuredFields.FieldLine := fields.val.map fun f =>
      ⟨location, (bytes.val.slice f.name.start.val f.name.end.val).map (fun b => Char.ofNat b.val),
        SignatureBase.unfold (SignatureBase.trimOWS
          ((bytes.val.slice f.value.start.val f.value.end.val).map fun b => UInt8.ofNat b.val))⟩
    let key := ident.val.map (fun b => Char.ofNat b.val)
    (StructuredFields.fieldValues location key lines = [] →
      ∃ e, signature.value.combine_fields ident fields bytes out = .ok (.Err .Missing, e)) ∧
    ((∃ v ∈ StructuredFields.fieldValues location key lines, SignatureBase.asciiOctets v = none) →
      ∃ e, signature.value.combine_fields ident fields bytes out = .ok (.Err .Invalid, e)) ∧
    (StructuredFields.fieldValues location key lines ≠ [] →
      (∀ v ∈ StructuredFields.fieldValues location key lines, ∃ s, SignatureBase.asciiOctets v = some s) →
      ∃ written kind e, signature.value.combine_fields ident fields bytes out = .ok (.Ok ⟨written, kind⟩, e) ∧
        (e.val.take written.val).map (fun b => UInt8.ofNat b.val) =
          StructuredFields.combine location key lines ∧
        e.val.drop written.val = out.val.drop written.val) := by
  intro lines key
  have linesEq : lines = fields.val.map (lineOf location bytes) := rfl
  have keyEq : key = ident.val.map charOf := rfl
  have selected := field_values_selected location ident bytes lowercaseName fields.val
  rw [← linesEq, ← keyEq] at selected
  have inside : ∀ f ∈ fields.val, SpansInside bytes f := spans
  refine ⟨fun missing => ?_, fun bad => ?_, fun present good => ?_⟩
  · rw [selected, List.map_eq_nil_iff] at missing
    have skipped : ∀ f ∈ fields.val, selects ident bytes f = false := by
      intro f member
      cases pick : selects ident bytes f
      · rfl
      · exact absurd (List.filter_eq_nil_iff.mp missing f member) (by simp [pick])
    have loop := combination_missing ident bytes fields fields.val inside skipped out 0#usize 0#usize none
      (by simp) (by simp)
    exact ⟨out, by simp [signature.value.combine_fields, loop]⟩
  · rw [selected] at bad
    obtain ⟨v, member, refused⟩ := bad
    obtain ⟨f, inFilter, rfl⟩ := List.mem_map.mp member
    obtain ⟨inFields, pick⟩ := List.mem_filter.mp inFilter
    obtain ⟨encoded, loop⟩ := combination_refuses ident bytes fields location fields.val inside
      ⟨f, inFields, pick, refused⟩ out 0#usize 0#usize .Absent none (by simp) (by simp)
      (by rw [show (0#usize).val = 0 from rfl, Nat.zero_add]; exact room)
    exact ⟨encoded, by simp [signature.value.combine_fields, loop]⟩
  · rw [selected] at present good
    obtain ⟨values, model, octets, empty, bound⟩ := combination_model ident bytes location fields.val inside
      (fun f member pick => good _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨member, pick⟩, rfl⟩))
    have nonempty : values ≠ [] := fun nil => present (by rw [List.map_eq_nil_iff]; exact empty.mp nil)
    have fits : (combinedNormalizedFieldSuffix .Absent values).length ≤ out.val.length :=
      (bound .Absent).trans (by exact room)
    obtain ⟨result, encoded, run, layout, combined⟩ :=
      combine_normalized_fields_refines ident bytes fields values model out fits
    obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    obtain ⟨written, rfl, count⟩ := combined
    obtain ⟨front, back, _⟩ := outputAt_take_drop layout
    refine ⟨written, _, encoded, run, ?_, ?_⟩
    · rw [count, front]
      refine (absent_suffix_octets (v :: rest)).trans ?_
      rw [octets, ← selected]
      rfl
    · rw [count]; exact back

/-- RFC 9110 §5.2 and RFC 9651 §4.2 (combine the lines of one section whose
    name case-insensitively matches, in order, separated by a comma and a
    space), over the values RFC 9421 §2.1 steps 2 and 3 give each line
    (`unfold (trimOWS value)`), with the ASCII rule of RFC 9421 §2.1 and §2.5
    step 4 (`asciiOctets`). For a lowercase name (RFC 9421 §2.1: component
    names of fields are lowercase), spans inside the adapter's bytes and an
    output with room for every value and separator, the translated
    combination refuses with `Missing` when `fieldValues` is empty, with
    `Invalid` when a selected value is refused by `asciiOctets`, and otherwise
    writes exactly `StructuredFields.combine` of the lines, leaving the rest of
    the output as it was. -/
theorem combine_rfc (ident bytes out : Slice U8) (fields : Slice signature.Field)
    (location : StructuredFields.Section)
    (lowercaseName : ∀ b ∈ ident.val, ¬ (65 ≤ b.val ∧ b.val ≤ 90))
    (spans : ∀ f ∈ fields.val, f.name.start.val ≤ f.name.end.val ∧ f.name.end.val ≤ bytes.val.length ∧
      f.value.start.val ≤ f.value.end.val ∧ f.value.end.val ≤ bytes.val.length)
    (room : (fields.val.map fun f => f.value.end.val - f.value.start.val + 2).sum ≤ out.val.length) :
    let lines : List StructuredFields.FieldLine := fields.val.map fun f =>
      ⟨location, (bytes.val.slice f.name.start.val f.name.end.val).map (fun b => Char.ofNat b.val),
        SignatureBase.unfold (SignatureBase.trimOWS
          ((bytes.val.slice f.value.start.val f.value.end.val).map fun b => UInt8.ofNat b.val))⟩
    let key := ident.val.map (fun b => Char.ofNat b.val)
    (StructuredFields.fieldValues location key lines = [] →
      ∃ e, signature.value.combine_signature_lines ident fields bytes out = .ok (.Err .Missing, e)) ∧
    ((∃ v ∈ StructuredFields.fieldValues location key lines, SignatureBase.asciiOctets v = none) →
      ∃ e, signature.value.combine_signature_lines ident fields bytes out = .ok (.Err .Invalid, e)) ∧
    (StructuredFields.fieldValues location key lines ≠ [] →
      (∀ v ∈ StructuredFields.fieldValues location key lines, ∃ s, SignatureBase.asciiOctets v = some s) →
      ∃ written e, signature.value.combine_signature_lines ident fields bytes out = .ok (.Ok written, e) ∧
        (e.val.take written.val).map (fun b => UInt8.ofNat b.val) =
          StructuredFields.combine location key lines ∧
        e.val.drop written.val = out.val.drop written.val) := by
  intro lines key
  obtain ⟨missing, invalid, written⟩ :=
    combine_fields_rfc ident bytes out fields location lowercaseName spans room
  refine ⟨fun none => ?_, fun bad => ?_, fun present good => ?_⟩
  · obtain ⟨e, run⟩ := missing none
    exact ⟨e, by simp [signature.value.combine_signature_lines, run, err_branch, err_residual]⟩
  · obtain ⟨e, run⟩ := invalid bad
    exact ⟨e, by simp [signature.value.combine_signature_lines, run, err_branch, err_residual]⟩
  · obtain ⟨n, kind, e, run, front, back⟩ := written present good
    exact ⟨n, e, by simp [signature.value.combine_signature_lines, run, ok_branch], front, back⟩

end HttpsigInterface
