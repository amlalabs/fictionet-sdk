module

public import HttpsigProofs.Top.CombineRfc
public import HttpsigProofs.Lemmas.SignatureDerived
import all HttpsigProofs.Top.CombineRfc
import all HttpsigProofs.Lemmas.FieldNormalization
import all FictionetProtoHttpsig.Groups.signature_BS
import all FictionetProtoHttpsig.Groups.signature_Derived
import all FictionetProtoHttpsig.Groups.signature_Field
import all FictionetProtoHttpsig.Groups.signature_KEY
import all FictionetProtoHttpsig.Groups.signature_REQ
import all FictionetProtoHttpsig.Groups.signature_SF
import all FictionetProtoHttpsig.Groups.signature_TR
import all FictionetProtoHttpsig.Groups.signature_span
import all FictionetProtoHttpsig.Groups.signature_value_write_field

/-! # An HTTP field component against `SignatureBase.resolve` (RFC 9421 §2.1, §2.5)

For a component naming an HTTP field with no parameter, or with only `tr`,
`signature::value::write_component` does what `SignatureBase.resolve` does
for that component on the message the adapter describes: it fails exactly
where `resolve` fails (the field is absent, or a value is not ASCII), and
otherwise writes exactly the component value `resolve` gives. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem ok_branch' {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem err_branch' {α : Type} (e : signature.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = .ok (.Break (.Err e)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) e)
  exact run

private theorem err_residual' (α : Type) (e : signature.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame signature.Error) (.Err e) = .ok (.Err e) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame signature.Error) e e rfl)
  exact run

/-- A span inside the Signature-Input octets reads those octets. -/
private theorem signature_span_reads (input : Slice U8) (span : sf.Span)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length) :
    ∃ read, signature.span input span = .ok read ∧
      read.val = input.val.slice span.start.val span.end.val := by
  obtain ⟨read, run, contents, _⟩ := returns
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨span.start, span.end⟩ input ordered inside)
  exact ⟨read, by simp [signature.span, run], contents⟩

/-- The adapter's section range inside its field array selects those fields. -/
private theorem selected_reads (fields : Slice signature.Field) (range : sf.Span)
    (ordered : range.start.val ≤ range.end.val) (inside : range.end.val ≤ fields.val.length) :
    ∃ selected, signature.value.selected_fields fields range = .ok (.Ok selected) ∧
      selected.val = fields.val.slice range.start.val range.end.val := by
  obtain ⟨selected, run, contents, _⟩ := returns
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨range.start, range.end⟩ fields ordered inside)
  have notPast : ¬ range.end > Slice.len fields := by simp; omega
  have notBack : ¬ range.start > range.end := by simp; omega
  exact ⟨selected, by simp [signature.value.selected_fields, notPast, notBack, run], contents⟩

/-- A name whose first octet is not `@` names a field. -/
private theorem derived_field (identifier : Slice U8) (first : U8)
    (readFirst : identifier.val[0]? = some first) (ordinary : first ≠ 64#u8) :
    signature.derived identifier = .ok .Field := by
  have nonempty : identifier.val ≠ [] := by intro empty; simp [empty] at readFirst
  have notEmpty : ¬ (Slice.length identifier = 0) := by simpa using nonempty
  have bound : 0 < identifier.val.length := List.length_pos_iff.mpr nonempty
  obtain ⟨found, read, same⟩ := returns (Slice.index_usize_spec identifier 0#usize (by simpa using bound))
  have foundEq : found = first := by
    rw [List.getElem?_eq_getElem (by simpa using bound)] at readFirst
    simp only [Option.some.injEq] at readFirst
    rw [same]; simpa using readFirst
  have differs : ¬ found.val = 64 := by
    intro eq; apply ordinary; rw [← foundEq]; apply UScalar.eq_imp; exact eq
  simp [signature.derived, core.slice.Slice.is_empty, notEmpty, read, differs]

private theorem charOf_injective' : Function.Injective charOf := by
  intro a b same
  apply UScalar.eq_imp
  have := congrArg Char.toNat same
  rwa [charOf_toNat, charOf_toNat] at this

/-- `lowercase key == name` of `fieldLines` is the translated comparison, for a
    lowercase name. -/
private theorem field_name_matches (spelling ident : List U8) :
    (SignatureBase.lowercase (String.ofList (spelling.map charOf)) ==
        String.ofList (ident.map charOf)) =
      decide (spelling.map lowercaseOctet = ident) := by
  have lowered : (spelling.map charOf).map StructuredFields.lowerASCII =
      (spelling.map lowercaseOctet).map charOf := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro b _
    simp [lower_octet_chars]
  simp only [SignatureBase.lowercase, String.toList_ofList, lowered]
  have injective := List.map_injective_iff.mpr charOf_injective'
  by_cases same : spelling.map lowercaseOctet = ident
  · simp [same]
  · have differ : (spelling.map lowercaseOctet).map charOf ≠ ident.map charOf :=
      fun eq => same (injective eq)
    have differS : String.ofList ((spelling.map lowercaseOctet).map charOf) ≠
        String.ofList (ident.map charOf) := fun eq => differ (by
          have := congrArg String.toList eq
          simpa [String.toList_ofList] using this)
    simp only [List.map_map] at differS
    simpa [same] using differS

/-- The octets of a field value as `SignatureBase.Message` holds them. -/
private def specPair (bytes : Slice U8) (f : signature.Field) : String × List UInt8 :=
  (String.ofList ((bytes.val.slice f.name.start.val f.name.end.val).map charOf),
    (bytes.val.slice f.value.start.val f.value.end.val).map fieldOctet)

/-- `fieldLines` over the adapter's section is `fieldValues` over its lines. -/
private theorem field_lines_values (bytes ident : Slice U8) (location : StructuredFields.Section)
    (lowercaseName : ∀ b ∈ ident.val, ¬ (65 ≤ b.val ∧ b.val ≤ 90)) (selected : List signature.Field) :
    (selected.map (specPair bytes)).filterMap (fun (key, value) =>
        if SignatureBase.lowercase key == String.ofList (ident.val.map charOf) then
          some (SignatureBase.unfold (SignatureBase.trimOWS value)) else none) =
      StructuredFields.fieldValues location (ident.val.map charOf) (selected.map (lineOf location bytes)) := by
  rw [field_values_selected location ident bytes lowercaseName selected]
  induction selected with
  | nil => rfl
  | cons f rest ih =>
    have pairEq : specPair bytes f = (String.ofList ((bytes.val.slice f.name.start.val f.name.end.val).map charOf),
        (bytes.val.slice f.value.start.val f.value.end.val).map fieldOctet) := rfl
    rw [List.map_cons, List.filterMap_cons, List.filter_cons, pairEq]
    simp only [field_name_matches]
    by_cases pick : selects ident bytes f = true
    · have same : (bytes.val.slice f.name.start.val f.name.end.val).map lowercaseOctet = ident.val := by
        simpa [selects] using pick
      simp only [same, decide_true, ↓reduceIte, pick, List.map_cons, ih]
      rfl
    · have differ : ¬ (bytes.val.slice f.name.start.val f.name.end.val).map lowercaseOctet = ident.val := by
        simpa [selects] using pick
      simp only [differ, decide_false, Bool.false_eq_true, ↓reduceIte, pick, ih]

private theorem map_intercalate {α β : Type} (f : α → β) (sep : List α) :
    ∀ (ls : List (List α)), (List.intercalate sep ls).map f = List.intercalate (sep.map f) (ls.map (List.map f))
  | [] => rfl
  | [x] => by simp
  | x :: y :: rest => by
    rw [List.intercalate_cons_cons, List.map_cons, List.map_cons, List.intercalate_cons_cons,
      List.map_append, List.map_append, ← List.map_cons, map_intercalate f sep (y :: rest)]

/-- `joinWith ", "` of the ASCII values is `combine`, read as characters. -/
private theorem join_ascii (values : List (List UInt8)) (strings : List String)
    (ascii : values.mapM SignatureBase.asciiOctets = some strings) :
    (SignatureBase.joinWith ", " strings).toList =
      (List.intercalate [44, 32] values).map (fun b => Char.ofNat b.toNat) := by
  have each : strings.map String.toList = values.map (List.map fun b => Char.ofNat b.toNat) := by
    induction values generalizing strings with
    | nil => simp at ascii; subst ascii; rfl
    | cons v rest ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ascii
      obtain ⟨s, hs, ss, hss, rfl⟩ := ascii
      simp only [SignatureBase.asciiOctets] at hs
      split at hs
      · cases hs
        simp [ih ss hss, String.toList_ofList]
      · cases hs
  simp only [SignatureBase.joinWith, String.toList_ofList, each]
  rw [map_intercalate]
  rfl

/-- `mapM` of `asciiOctets` fails exactly when one value is refused. -/
private theorem ascii_mapM_none (values : List (List UInt8))
    (refused : values.mapM SignatureBase.asciiOctets = none) :
    ∃ v ∈ values, SignatureBase.asciiOctets v = none := by
  induction values with
  | nil => simp at refused
  | cons v rest ih =>
    cases hv : SignatureBase.asciiOctets v with
    | none => exact ⟨v, by simp, hv⟩
    | some s =>
      cases hr : rest.mapM SignatureBase.asciiOctets with
      | none =>
        obtain ⟨w, member, bad⟩ := ih hr
        exact ⟨w, List.mem_cons_of_mem _ member, bad⟩
      | some ss => simp [List.mapM_cons, hv, hr] at refused

private theorem ascii_mapM_some (values : List (List UInt8)) (strings : List String)
    (accepted : values.mapM SignatureBase.asciiOctets = some strings) :
    ∀ v ∈ values, ∃ s, SignatureBase.asciiOctets v = some s := by
  induction values generalizing strings with
  | nil => simp
  | cons v rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at accepted
    obtain ⟨s, hs, ss, hss, _⟩ := accepted
    intro w member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨s, hs⟩
    · exact ih ss hss w later

private theorem mem_intercalate_sep {b : UInt8} : ∀ (values : List (List UInt8)),
    b ∈ List.intercalate [44, 32] values → b = 44 ∨ b = 32 ∨ ∃ v ∈ values, b ∈ v
  | [], h => by simp at h
  | [v], h => Or.inr (Or.inr ⟨v, by simp, by simpa using h⟩)
  | v :: w :: rest, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append] at h
    rcases h with ((hv | hs) | hr)
    · exact Or.inr (Or.inr ⟨v, by simp, hv⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases mem_intercalate_sep (w :: rest) hr with h1 | h2 | ⟨u, hu, hb⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨u, List.mem_cons_of_mem _ hu, hb⟩)

private theorem char_of_octet (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have byte : b.toNat < 256 := b.toNat_lt
  have valid : b.toNat.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, valid, Char.ofNatAux, Char.toNat]

/-- The characters of joined ASCII values are tab or printable. -/
private theorem join_printable (values : List (List UInt8)) (strings : List String)
    (accepted : values.mapM SignatureBase.asciiOctets = some strings) :
    (SignatureBase.joinWith ", " strings).toList.all
      (fun c => c == '\t' || SignatureBase.printable c) = true := by
  rw [join_ascii values strings accepted, List.all_eq_true]
  intro c member
  obtain ⟨b, inside, rfl⟩ := List.mem_map.mp member
  have octet : b = 9 ∨ (32 ≤ b.toNat ∧ b.toNat ≤ 126) := by
    rcases mem_intercalate_sep values inside with rfl | rfl | ⟨v, inV, bInV⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · obtain ⟨_, ok⟩ := ascii_mapM_some values strings accepted v inV
      simp only [SignatureBase.asciiOctets] at ok
      split at ok
      · rename_i all
        have := List.all_eq_true.mp all b bInV
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
        rcases this with nine | ⟨low, high⟩
        · exact Or.inl nine
        · exact Or.inr ⟨UInt8.le_iff_toNat_le.mp low, UInt8.le_iff_toNat_le.mp high⟩
      · cases ok
  rcases octet with rfl | ⟨low, high⟩
  · decide
  · simp [SignatureBase.printable, char_of_octet, low, high]

/-- RFC 9421 §2.1 and §2.5 step 2.5 for a component naming an HTTP field,
    with no parameter or only `tr` (§2.1.4): on the message the adapter
    describes (the target message's headers and trailers are the adapter's
    field array, names and values read as octets), the translated component
    writer fails exactly where `SignatureBase.resolve` fails (with `Missing`
    or `Invalid`; `resolve` gives `unavailable`), and otherwise writes exactly
    the component value `resolve` gives, leaving the rest of the output as it
    was. The name is lowercase and does not start with `@` (RFC 9421 §2.1),
    the spans lie inside the adapter's storage, and the output has room for
    every selected value and separator. -/
theorem field_component_rfc (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (scratch : signature.Scratch) (out : Slice U8)
    (fieldSet : SignatureBase.StructuredFields) (control : SignatureBase.Control)
    (related : Option SignatureBase.Message) (trailer : Bool)
    (flags : component.flags = if trailer then 2#u8 else 0#u8)
    (nameSpan : component.name.start.val ≤ component.name.end.val ∧
      component.name.end.val ≤ input.val.length)
    (argumentSpan : component.argument.start.val ≤ component.argument.end.val ∧
      component.argument.end.val ≤ input.val.length)
    (ordinary : ∃ first, (input.val.slice component.name.start.val component.name.end.val)[0]? = some first ∧
      first ≠ 64#u8)
    (lowercaseName : ∀ b ∈ input.val.slice component.name.start.val component.name.end.val,
      ¬ (65 ≤ b.val ∧ b.val ≤ 90))
    (sections : ∀ range ∈ [(match context.message with
        | .Request r => r.fields | .Response r => r.fields).headers,
        (match context.message with | .Request r => r.fields | .Response r => r.fields).trailers],
      range.start.val ≤ range.end.val ∧ range.end.val ≤ context.fields.val.length)
    (spans : ∀ f ∈ context.fields.val, f.name.start.val ≤ f.name.end.val ∧
      f.name.end.val ≤ context.bytes.val.length ∧ f.value.start.val ≤ f.value.end.val ∧
      f.value.end.val ≤ context.bytes.val.length)
    (room : (context.fields.val.map fun f => f.value.end.val - f.value.start.val + 2).sum ≤ out.val.length) :
    let sectionOf := fun (range : sf.Span) =>
      (context.fields.val.slice range.start.val range.end.val).map fun f =>
        (String.ofList ((context.bytes.val.slice f.name.start.val f.name.end.val).map fun b => Char.ofNat b.val),
          (context.bytes.val.slice f.value.start.val f.value.end.val).map fun b => UInt8.ofNat b.val)
    let msgFields := match context.message with | .Request r => r.fields | .Response r => r.fields
    let message : SignatureBase.Message :=
      ⟨control, sectionOf msgFields.headers, sectionOf msgFields.trailers⟩
    let specComponent : SignatureBase.Component :=
      ⟨String.ofList ((input.val.slice component.name.start.val component.name.end.val).map
        fun b => Char.ofNat b.val), if trailer then [.tr] else []⟩
    (∀ e, SignatureBase.resolve fieldSet ⟨message, related⟩ specComponent = .error e →
      e = .unavailable ∧ ∃ code after back encoded,
        signature.value.write_component input component context scratch out =
          .ok (.Err code, after, back, encoded) ∧ (code = .Missing ∨ code = .Invalid)) ∧
    (∀ value, SignatureBase.resolve fieldSet ⟨message, related⟩ specComponent = .ok value →
      ∃ written after back encoded,
        signature.value.write_component input component context scratch out =
          .ok (.Ok written, after, back, encoded) ∧
        (encoded.val.take written.val).map (fun b => Char.ofNat b.val) = value.toList ∧
        encoded.val.drop written.val = out.val.drop written.val) := by
  intro sectionOf msgFields message specComponent
  obtain ⟨identifier, readId, identifierEq⟩ := signature_span_reads input component.name nameSpan.1 nameSpan.2
  obtain ⟨argument, readArgument, _⟩ :=
    signature_span_reads input component.argument argumentSpan.1 argumentSpan.2
  obtain ⟨first, readFirst, notAt⟩ := ordinary
  rw [← identifierEq] at readFirst lowercaseName
  -- the Rust routes the component to write_field over the message's fields
  have toField : signature.value.write_component input component context scratch out =
      signature.value.write_field identifier argument component.flags msgFields context scratch out := by
    have unqualified : component.flags &&& signature.REQ = 0#u8 := by
      rw [flags]; apply UScalar.eq_imp; rw [UScalar.val_and]
      cases trailer <;> simp [signature.REQ]
    cases hm : context.message with
    | Request r =>
      have target : FieldComponentTarget context component.flags identifier r.fields :=
        .request r (.target hm unqualified) (derived_field identifier first readFirst notAt)
      have same : msgFields = r.fields := by simp [msgFields, hm]
      rw [same]
      exact component_writes_from_fields input component context r.fields identifier argument target
        readId readArgument scratch out
    | Response r =>
      have bound : 0 < identifier.val.length := by
        cases h : identifier.val with
        | nil => simp [h] at readFirst
        | cons _ _ => simp
      obtain ⟨found, read, sameFound⟩ := returns (Slice.index_usize_spec identifier 0#usize (by simpa using bound))
      have foundEq : found = first := by
        rw [List.getElem?_eq_getElem (by simpa using bound)] at readFirst
        simp only [Option.some.injEq] at readFirst
        rw [sameFound]; simpa using readFirst
      have target : FieldComponentTarget context component.flags identifier r.fields :=
        .response r hm unqualified found read (by rw [foundEq]; exact notAt)
      have same : msgFields = r.fields := by simp [msgFields, hm]
      rw [same]
      exact component_writes_from_fields input component context r.fields identifier argument target
        readId readArgument scratch out
  -- the selected section
  let range := if trailer then msgFields.trailers else msgFields.headers
  have rangeOk : range.start.val ≤ range.end.val ∧ range.end.val ≤ context.fields.val.length := by
    cases trailer
    · exact sections _ (by simp [range, msgFields])
    · exact sections _ (by simp [range, msgFields])
  obtain ⟨selected, readSelected, selectedEq⟩ := selected_reads context.fields range rangeOk.1 rangeOk.2
  have selectedSpans : ∀ f ∈ selected.val, f.name.start.val ≤ f.name.end.val ∧
      f.name.end.val ≤ context.bytes.val.length ∧ f.value.start.val ≤ f.value.end.val ∧
      f.value.end.val ≤ context.bytes.val.length := by
    intro f member
    rw [selectedEq] at member
    simp only [List.slice] at member
    exact spans f (List.mem_of_mem_drop (List.mem_of_mem_take member))
  -- the Rust: write_field reads the section, then combines its lines
  have trBit : (component.flags &&& signature.TR = 0#u8) ↔ trailer = false := by
    rw [flags]
    cases trailer
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
      apply UScalar.eq_imp; rw [UScalar.val_and]; simp [signature.TR]
    · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
      intro zero
      have := congrArg UScalar.val zero
      rw [UScalar.val_and] at this
      simp [signature.TR] at this
  have bsBit : component.flags &&& signature.BS = 0#u8 := by
    rw [flags]; apply UScalar.eq_imp; rw [UScalar.val_and]
    cases trailer <;> simp [signature.BS]
  have plainBit : component.flags &&& (signature.KEY ||| signature.SF) = 0#u8 := by
    rw [flags]; apply UScalar.eq_imp; rw [UScalar.val_and, UScalar.val_or]
    cases trailer <;> simp [signature.KEY, signature.SF]
  have readRange : signature.value.selected_fields context.fields
      (if component.flags &&& signature.TR = 0#u8 then msgFields.headers else msgFields.trailers) =
        .ok (.Ok selected) := by
    cases trailer
    · simpa [trBit.mpr rfl, range] using readSelected
    · have : ¬ (component.flags &&& signature.TR = 0#u8) := fun z => by simpa using trBit.mp z
      simpa [this, range] using readSelected
  have writeField : ∀ result, signature.value.combine_fields identifier selected context.bytes out = .ok result →
      signature.value.write_field identifier argument component.flags msgFields context scratch out =
        match result with
        | (.Ok combined, encoded) => .ok (.Ok combined.len_bytes, scratch, fun s => s, encoded)
        | (.Err e, encoded) => .ok (.Err e, scratch, fun s => s, encoded) := by
    intro result run
    obtain ⟨r, encoded⟩ := result
    unfold signature.value.write_field
    by_cases trailers : component.flags &&& signature.TR = 0#u8
    · rw [ite_eq_left trailers] at readRange
      cases r <;> simp [lift, trailers, readRange, ok_branch', bsBit, plainBit, run, err_branch', err_residual']
    · rw [ite_eq_right trailers] at readRange
      cases r <;> simp [lift, trailers, readRange, ok_branch', bsBit, plainBit, run, err_branch', err_residual']
  -- the specification's values are the combination's
  have sectionEq : (if trailer then message.trailers else message.headers) =
      selected.val.map (specPair context.bytes) := by
    rw [selectedEq]
    cases trailer <;> rfl
  have combineSpec :
      (StructuredFields.fieldValues .header (identifier.val.map charOf)
          (selected.val.map (lineOf .header context.bytes)) = [] →
        ∃ e, signature.value.combine_fields identifier selected context.bytes out = .ok (.Err .Missing, e)) ∧
      ((∃ v ∈ StructuredFields.fieldValues .header (identifier.val.map charOf)
          (selected.val.map (lineOf .header context.bytes)), SignatureBase.asciiOctets v = none) →
        ∃ e, signature.value.combine_fields identifier selected context.bytes out = .ok (.Err .Invalid, e)) ∧
      (StructuredFields.fieldValues .header (identifier.val.map charOf)
          (selected.val.map (lineOf .header context.bytes)) ≠ [] →
        (∀ v ∈ StructuredFields.fieldValues .header (identifier.val.map charOf)
          (selected.val.map (lineOf .header context.bytes)), ∃ s, SignatureBase.asciiOctets v = some s) →
        ∃ written kind e, signature.value.combine_fields identifier selected context.bytes out =
            .ok (.Ok ⟨written, kind⟩, e) ∧
          (e.val.take written.val).map (fun b => UInt8.ofNat b.val) =
            List.intercalate [44, 32] (StructuredFields.fieldValues .header (identifier.val.map charOf)
              (selected.val.map (lineOf .header context.bytes))) ∧
          e.val.drop written.val = out.val.drop written.val) :=
    combine_fields_rfc identifier context.bytes out selected .header lowercaseName
      selectedSpans (le_trans (by
        rw [selectedEq]
        exact (((List.take_sublist _ _).trans (List.drop_sublist _ _)).map _).sum_le_sum
          (fun _ _ => Nat.zero_le _)) room)
  obtain ⟨missing, invalid, success⟩ := combineSpec
  have valuesEq : SignatureBase.fieldLines message specComponent.name (specComponent.params.contains .tr) =
      StructuredFields.fieldValues .header (identifier.val.map charOf)
        (selected.val.map (lineOf .header context.bytes)) := by
    have nameEq : specComponent.name = String.ofList (identifier.val.map charOf) := by
      simp only [specComponent, identifierEq]; rfl
    have trEq : specComponent.params.contains .tr = trailer := by cases trailer <;> rfl
    rw [nameEq, trEq]
    simp only [SignatureBase.fieldLines]
    rw [sectionEq]
    exact field_lines_values context.bytes identifier .header lowercaseName selected.val
  have notReq : specComponent.params.contains .req = false := by cases trailer <;> rfl
  have noKey : SignatureBase.dictionaryKey specComponent = none := by cases trailer <;> rfl
  have noSf : specComponent.params.contains .sf = false := by cases trailer <;> rfl
  have noBs : specComponent.params.contains .bs = false := by cases trailer <;> rfl
  have notDerived : SignatureBase.derivedName specComponent.name = false := by
    have head : specComponent.name.toList.head? = some (Char.ofNat first.val) := by
      simp only [specComponent, String.toList_ofList, ← identifierEq]
      rw [List.head?_map, List.head?_eq_getElem?, readFirst]; rfl
    have notAtChar : Char.ofNat first.val ≠ '@' := by
      intro same
      have := congrArg Char.toNat same
      rw [show (Char.ofNat first.val).toNat = first.val from charOf_toNat first] at this
      exact notAt (by apply UScalar.eq_imp; simpa using this)
    simp [SignatureBase.derivedName, head, notAtChar]
  have resolveIs : ∀ result, SignatureBase.fieldValue fieldSet message specComponent = result →
      SignatureBase.resolve fieldSet ⟨message, related⟩ specComponent =
        match result with
        | none => .error .unavailable
        | some v => if !(v.toList.all fun c => c == '\t' || SignatureBase.printable c)
            then .error .invalidValue else .ok v := by
    intro result field
    cases result <;>
      simp [SignatureBase.resolve, SignatureBase.selectMessage, notReq, notDerived, field] <;>
      (try split) <;> rfl
  have fieldIs : SignatureBase.fieldValue fieldSet message specComponent =
      if (StructuredFields.fieldValues .header (identifier.val.map charOf)
          (selected.val.map (lineOf .header context.bytes))).isEmpty then none
      else ((StructuredFields.fieldValues .header (identifier.val.map charOf)
          (selected.val.map (lineOf .header context.bytes))).mapM SignatureBase.asciiOctets).map
            (SignatureBase.joinWith ", ") := by
    simp only [SignatureBase.fieldValue, noKey, noSf, noBs, valuesEq]
    rfl
  generalize valuesDef : StructuredFields.fieldValues .header (identifier.val.map charOf)
    (selected.val.map (lineOf .header context.bytes)) = values at fieldIs missing invalid success
  by_cases empty : values = []
  · subst empty
    obtain ⟨e, run⟩ := missing rfl
    have rust := writeField _ run
    simp only at rust
    have spec := resolveIs none (by simpa using fieldIs)
    refine ⟨fun e' refused => ?_, fun v accepted => ?_⟩
    · rw [spec] at refused
      cases refused
      exact ⟨rfl, .Missing, scratch, fun s => s, e, by rw [toField, rust], Or.inl rfl⟩
    · rw [spec] at accepted; cases accepted
  · have notEmpty : values.isEmpty = false := by
      cases values with
      | nil => exact absurd rfl empty
      | cons _ _ => rfl
    cases ascii : values.mapM SignatureBase.asciiOctets with
    | none =>
      obtain ⟨e, run⟩ := invalid (ascii_mapM_none values ascii)
      have rust := writeField _ run
      simp only at rust
      have spec := resolveIs none (by simpa [notEmpty, ascii] using fieldIs)
      refine ⟨fun e' refused => ?_, fun v accepted => ?_⟩
      · rw [spec] at refused
        cases refused
        exact ⟨rfl, .Invalid, scratch, fun s => s, e, by rw [toField, rust], Or.inr rfl⟩
      · rw [spec] at accepted; cases accepted
    | some strings =>
      obtain ⟨n, kind, e, run, front, back⟩ := success empty (ascii_mapM_some values strings ascii)
      have rust := writeField _ run
      simp only at rust
      have spec := resolveIs (some (SignatureBase.joinWith ", " strings))
        (by simpa [notEmpty, ascii] using fieldIs)
      simp only [join_printable values strings ascii, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at spec
      refine ⟨fun e' refused => ?_, fun v accepted => ?_⟩
      · rw [spec] at refused; cases refused
      · rw [spec] at accepted
        cases accepted
        refine ⟨n, scratch, fun s => s, e, by rw [toField, rust], ?_, back⟩
        rw [join_ascii values strings ascii]
        rw [← front]
        exact (octets_chars (e.val.take n.val)).symm

end HttpsigInterface
