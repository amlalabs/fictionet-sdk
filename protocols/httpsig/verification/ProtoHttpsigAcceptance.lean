import RfcAcceptance
import HttpsigProofs.Top.FieldRfc
import HttpsigProofs.Top.StringWrite
import HttpsigProofs.Top.RoundDecimal
import HttpsigProofs.Top.SignatureFieldWrite
import HttpsigProofs.Top.DisplayWriteRfc
import HttpsigProofs.Top.StringDecode
import HttpsigProofs.Top.QueryRfc
import HttpsigProofs.Top.DisplayDecodeRfc
import HttpsigProofs.Top.LowercaseRfc
import HttpsigProofs.Top.SchemeRfc
import HttpsigProofs.Lemmas.FieldNormalization
import HttpsigProofs.Top.CombineRfc
import HttpsigProofs.Top.EmitRfc
import HttpsigProofs.Top.FieldResolveRfc
import StructuredFields
import StructuredFields.Ascii
import StructuredFields.Bare
import StructuredFields.Collections
import StructuredFields.Display
import StructuredFields.Emission
import StructuredFields.Examples
import StructuredFields.ItemRoundTrip
import StructuredFields.Minimums
import StructuredFields.Numeric
import StructuredFields.Parameters
import StructuredFields.ParsedValues
import StructuredFields.Progress
import StructuredFields.Properties
import SignatureBase
import SignatureBase.Crypto
import SignatureBase.Examples
import SignatureBase.Negotiation
import SignatureBase.Query
import SignatureBase.QueryUtf8
import SignatureBase.Satisfiable
import SignatureBase.Unfolding
import SignatureBase.Verification

/-! # HTTP Message Signatures and Structured Fields: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/httpsig` (`StructuredFields` for RFC 9651, `SignatureBase` for
RFC 9421), and the coverage of the spec's codec rules. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_httpsig

namespace HttpsigAcceptance

theorem fits {α : Type} (l : List α) (h : l.length ≤ 4294967295) : l.length ≤ Usize.max :=
  le_trans h (by scalar_tac)

/-- The Item `1`, RFC 9651 §3.3.1. -/
def one : Slice U8 := Slice.from [49#u8] (fits _ (by simp))

/-- A node of the arena, before the parser writes it. -/
def blank : sf.Node := ⟨.Item (.Boolean .True), ⟨0#usize, 0#usize⟩, 0#usize, 0#usize, 0#usize⟩

/-- An arena of three nodes. -/
def three : Slice sf.Node := Slice.from [blank, blank, blank] (fits _ (by simp))

/-- An empty slice. -/
def empty : Slice U8 := Slice.from [] (fits _ (by simp))

/-- Two octets of output. -/
def two : Slice U8 := Slice.from [0#u8, 0#u8] (fits _ (by simp))

theorem one_parses :
    StructuredFields.Parses .item (one.val.map fun b => UInt8.ofNat b.val) (.item ⟨.integer 1, []⟩) := by
  have h := StructuredFields.Properties.one_parses
  simpa [one] using h

#rfc_acceptance HttpsigInterface.field_rfc
  (witness := ⟨one, three, .item, by simp [one, three], trivial⟩)
  (mutant sf.parse := fun _ _ nodes => ok (.Err .Syntax, nodes))
  (refutes := fun claim => by
    obtain ⟨_, _, _, run, _⟩ := (claim one three .item (by simp [one, three])).2 _ one_parses
    simp at run)
  (pin := 10345865431518643100)

#rfc_acceptance HttpsigInterface.byte_sequence_write_rfc
  (witness := ⟨empty, two, [':', ':'], by simp [empty, StructuredFields.serializeBare,
    StructuredFields.encode64], by simp [two], trivial⟩)
  (mutant sf.payload.write_bytes := fun _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _, chars, _⟩ := claim empty two [':', ':']
      (by simp [empty, StructuredFields.serializeBare, StructuredFields.encode64]) (by simp [two])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    simp at chars)
  (pin := 4164041926528353013)

#rfc_acceptance HttpsigInterface.string_write_rfc
  (witness := ⟨empty, two, trivial⟩)
  (mutant sf.payload.write_string := fun _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _, chars, _⟩ := (claim empty two).2 ['"', '"']
      (by simp [empty, StructuredFields.serializeBare]) (by simp [two])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    simp at chars)
  (pin := 10239606594287600666)

theorem one_within : StructuredFields.FieldWithin StructuredFields.rfcMinimum (.item ⟨.integer 1, []⟩) := by
  simp [StructuredFields.FieldWithin, StructuredFields.ItemWithin, StructuredFields.BareWithin,
    StructuredFields.ParametersWithin]

#rfc_acceptance HttpsigInterface.minimum_rfc
  (witness := ⟨StructuredFields.rfcMinimum, StructuredFields.rfcMinimum_meets, one, three, .item,
    _, one_parses, one_within, by simp [one, three], trivial⟩)
  (mutant sf.parse := fun _ _ nodes => ok (.Err .Syntax, nodes))
  (refutes := fun claim => by
    obtain ⟨_, _, run⟩ := claim StructuredFields.rfcMinimum StructuredFields.rfcMinimum_meets one three
      .item _ one_parses one_within (by simp [one, three])
    simp at run)
  (pin := 10010099763807916914)

#rfc_acceptance HttpsigInterface.round_decimal_rfc
  (witness := ⟨1#i64, 0#u32, trivial⟩)
  (mutant sf.serialize.round_decimal := fun _ _ => ok (.Err .Syntax))
  (refutes := fun claim => by
    obtain ⟨_, run, _⟩ := (claim 1#i64 0#u32).1 (by
      simp [StructuredFields.roundDecimal, StructuredFields.maxDecimal])
    simp at run)
  (pin := 17808887787913583888)

/-- `AA==`, the base64 of one zero octet, as the content of `:AA==:`. -/
def zeroWire : Slice U8 := Slice.from [65#u8, 65#u8, 61#u8, 61#u8] (fits _ (by simp))

/-- The span of all of `zeroWire`. -/
def zeroSpan : sf.Span := ⟨0#usize, 4#usize⟩

/-- One octet of output. -/
def oneOut : Slice U8 := Slice.from [7#u8] (fits _ (by simp))

#rfc_acceptance HttpsigInterface.byte_sequence_decode_rfc
  (witness := ⟨zeroWire, oneOut, zeroSpan, by simp [zeroSpan], by simp [zeroSpan, zeroWire], trivial⟩)
  (mutant sf.payload.decode_payload := fun _ _ out => ok (.Err .Syntax, out))
  (refutes := fun claim => by
    have h := claim zeroWire oneOut zeroSpan (by simp [zeroSpan]) (by simp [zeroSpan, zeroWire])
    have decoded : StructuredFields.decode64 (((zeroWire.val.drop zeroSpan.start.val).take
        (zeroSpan.end.val - zeroSpan.start.val)).map fun b => Char.ofNat b.val) = some [0] := by
      simp [zeroWire, zeroSpan, StructuredFields.decode64, StructuredFields.sextet,
        StructuredFields.byte1]
    rw [decoded] at h
    obtain ⟨_, _, run, _, _, counted⟩ := h
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    simp [oneOut] at counted)
  (pin := 17768536723589324083)

/-- The label `a`. -/
def labelA : Slice U8 := Slice.from [97#u8] (fits _ (by simp))

/-- Four octets of output, room for `a=::`. -/
def four : Slice U8 := Slice.from [0#u8, 0#u8, 0#u8, 0#u8] (fits _ (by simp))

#rfc_acceptance HttpsigInterface.write_signature_rfc
  (witness := ⟨labelA, empty, four, trivial⟩)
  (mutant signature.write_signature := fun _ _ out => ok (.Err .Invalid, out))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _⟩ := (claim labelA empty four).2
      (by simp [labelA, SignatureBase.sfKey, StructuredFields.serializeKey,
        StructuredFields.keyStart, StructuredFields.lower])
      (by simp [labelA, empty, four, SignatureBase.renderSignature, SignatureBase.joinWith,
        SignatureBase.byteSequence, StructuredFields.encode64])
    simp at run)
  (pin := 9240898682385511031)

theorem empty_utf8 :
    String.fromUTF8? (empty.val.map fun b => UInt8.ofNat b.val).toByteArray = some "" := by
  simp only [empty, Slice.from]
  decide +kernel

#rfc_acceptance HttpsigInterface.display_write_rfc
  (witness := ⟨empty, four, trivial⟩)
  (mutant sf.payload.write_display := fun _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _, chars, _⟩ := (claim empty four).2 "" ['%', '"', '"'] empty_utf8
      (by simp [StructuredFields.serializeBare]) (by simp [four])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    simp at chars)
  (pin := 3159703607240926687)

/-- The span of the one octet `a`. -/
def aSpan : sf.Span := ⟨0#usize, 1#usize⟩

#rfc_acceptance HttpsigInterface.string_decode_rfc
  (witness := ⟨labelA, oneOut, aSpan, by simp [aSpan], by simp [aSpan, labelA], by simp [aSpan, oneOut],
    trivial⟩)
  (mutant sf.payload.decode_payload := fun _ _ out => ok (.Err .Syntax, out))
  (refutes := fun claim => by
    have h := claim labelA oneOut aSpan (by simp [aSpan]) (by simp [aSpan, labelA])
      (by simp [aSpan, oneOut])
    have parsed : StructuredFields.parseString ((((labelA.val.drop aSpan.start.val).take
        (aSpan.end.val - aSpan.start.val)).map fun b => Char.ofNat b.val) ++ ['"']) = some (['a'], []) := by
      simp [labelA, aSpan, StructuredFields.parseString, StructuredFields.visible]
    rw [parsed] at h
    obtain ⟨_, _, run, _⟩ := h
    simp at run)
  (pin := 2846746976495674966)

theorem a_form : SignatureBase.decodeFormOctets (labelA.val.map fun b => UInt8.ofNat b.val) = [97] := by
  decide +kernel

theorem a_encoded : (SignatureBase.encodeFormText (SignatureBase.decodeUtf8
    (labelA.val.map fun b => UInt8.ofNat b.val) .initial)).toUTF8.toList = [97] := by
  rw [SignatureBase.encode_form_text_utf8]
  decide +kernel

#rfc_acceptance HttpsigInterface.form_decode_rfc
  (witness := ⟨labelA, oneOut, by rw [a_form]; simp [oneOut], trivial⟩)
  (mutant signature.query.decode_form := fun _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _, decoded, _⟩ := claim labelA oneOut (by rw [a_form]; simp [oneOut])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    rw [a_form] at decoded
    simp at decoded)
  (pin := 2129394947480253747)

#rfc_acceptance HttpsigInterface.form_encode_rfc
  (witness := ⟨labelA, oneOut, by rw [a_encoded]; simp [oneOut], trivial⟩)
  (mutant signature.query.write_encoded := fun _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _, encoded, _⟩ := claim labelA oneOut (by rw [a_encoded]; simp [oneOut])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    rw [a_encoded] at encoded
    simp at encoded)
  (pin := 12616252773885978298)

#rfc_acceptance HttpsigInterface.form_matches_rfc
  (witness := ⟨labelA, labelA, trivial⟩)
  (mutant signature.query.matches_encoded := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim labelA labelA
    rw [a_encoded] at h
    simp [labelA] at h)
  (pin := 4897538814964601511)

#rfc_acceptance HttpsigInterface.display_decode_rfc
  (witness := ⟨labelA, oneOut, aSpan, by simp [aSpan], by simp [aSpan, labelA], by simp [aSpan, oneOut],
    trivial⟩)
  (mutant sf.payload.decode_payload := fun _ _ out => ok (.Err .Syntax, out))
  (refutes := fun claim => by
    have h := claim labelA oneOut aSpan (by simp [aSpan]) (by simp [aSpan, labelA])
      (by simp [aSpan, oneOut])
    have parsed : StructuredFields.parseDisplay ((((labelA.val.drop aSpan.start.val).take
        (aSpan.end.val - aSpan.start.val)).map fun b => Char.ofNat b.val) ++ ['"']) = some ([97], []) := by
      decide +kernel
    have utf8 : String.fromUTF8? ([97] : List UInt8).toByteArray = some "a" := by decide +kernel
    rw [parsed] at h
    simp only [utf8] at h
    obtain ⟨_, _, run, _⟩ := h
    simp at run)
  (pin := 18117604581658949303)

/-- The value `A`. -/
def upperA : Slice U8 := Slice.from [65#u8] (fits _ (by simp))

#rfc_acceptance HttpsigInterface.lowercase_write_rfc
  (witness := ⟨upperA, oneOut, by simp [upperA], ⟨by simp [upperA], by simp [upperA], by simp [upperA],
    by simp [upperA, oneOut], trivial⟩⟩)
  (mutant signature.value.write_lowercase := fun value _ => ok (.Ok 1#usize, value))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _, chars, _⟩ := claim upperA oneOut (by simp [upperA]) (by simp [upperA])
      (by simp [upperA]) (by simp [upperA]) (by simp [upperA, oneOut])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    revert chars
    decide +kernel)
  (pin := 5730224651676349050)

/-- No octets: the adapter's span for a request with no scheme. -/
def noOctets : Slice U8 := Slice.from [] (fits _ (by simp))

#rfc_acceptance HttpsigInterface.scheme_value_rfc
  (witness := ⟨SignatureBase.noStructuredFields,
    { control := .request { method := "GET", scheme := some "A" } },
    { method := "GET", scheme := some "A" }, rfl, upperA, oneOut,
    by simp [upperA], trivial⟩)
  (mutant signature.value.write_lowercase := fun value _ => ok (.Ok 1#usize, value))
  (refutes := fun claim => by
    have resolved := HttpsigInterface.scheme_resolve SignatureBase.noStructuredFields
      { control := .request { method := "GET" } } { method := "GET" } rfl
    simp only at resolved
    have h := (claim SignatureBase.noStructuredFields { control := .request { method := "GET" } }
      { method := "GET" } rfl noOctets oneOut (by simp [noOctets])).1 .unavailable resolved
    simp at h)
  (pin := 5589203427088071373)

/-- The value `a`, and an output of one octet. -/
def lowerA : Slice U8 := Slice.from [97#u8] (fits _ (by simp))

#rfc_acceptance HttpsigInterface.field_value_rfc
  (witness := ⟨lowerA, lowerA, trivial⟩)
  (mutant signature.value.write_normalized := fun _ _ out => ok (.Err .Invalid, out))
  (refutes := fun claim => by
    obtain ⟨_, _, run, _⟩ := (claim lowerA lowerA).1 (Option.isSome_iff_exists.mp (by decide))
      (by decide)
    simp at run)
  (pin := 7538446556162842690)

/-- No fields. -/
def noFields : Slice signature.Field := Slice.from [] (fits _ (by simp))

#rfc_acceptance HttpsigInterface.combine_rfc
  (witness := ⟨lowerA, lowerA, lowerA, noFields, .header, by decide, by simp [noFields],
    by simp [noFields], trivial⟩)
  (mutant signature.value.combine_signature_lines := fun _ _ _ out => ok (.Err .Invalid, out))
  (refutes := fun claim => by
    obtain ⟨_, run⟩ := (claim lowerA lowerA lowerA noFields .header (by decide) (by simp [noFields])
      (by simp [noFields])).1 (by simp [noFields, StructuredFields.fieldValues])
    simp at run)
  (pin := 1457773605895909399)

#rfc_acceptance HttpsigInterface.emit_field_line_rfc
  (witness := ⟨one, three, .item, .header, [], by simp [one, three], _, one_parses, trivial⟩)
  (mutant sf.serialize.write_node := fun _ _ _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨_, _, _, writes⟩ := claim one three .item .header [] (by simp [one, three]) _ one_parses
    obtain ⟨_, _, run, omitted, _⟩ := writes two (fun wire encoded => by
      have known := StructuredFields.Properties.one_serializes
      unfold StructuredFields.Serializes at encoded known
      rw [known] at encoded
      cases Option.some.inj encoded
      simp [two])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    simp [StructuredFields.emitFieldLine] at omitted)
  (pin := 3658473830187392408)

/-- An empty span. -/
def noSpan : sf.Span := ⟨0#usize, 0#usize⟩

/-- A request whose fields are all empty ranges. -/
def bareRequest : signature.Request :=
  ⟨noSpan, noSpan, noSpan, noSpan, noSpan, noSpan, noSpan, ⟨noSpan, noSpan⟩⟩

/-- The field component `a` with no parameter, its name the first octet of `lowerA`. -/
def fieldA : signature.Component := ⟨⟨0#usize, 1#usize⟩, 0#u8, noSpan⟩

/-- A context with no fields. -/
def noFieldContext : signature.Context := ⟨lowerA, noFields, .Request bareRequest⟩

/-- Empty scratch storage. -/
def noScratch : signature.Scratch := ⟨empty, Slice.from [] (fits _ (by simp))⟩

#rfc_acceptance HttpsigInterface.field_component_rfc
  (witness := ⟨lowerA, fieldA, noFieldContext, noScratch, lowerA, SignatureBase.noStructuredFields,
    .request { method := "GET" }, none, false, rfl, by decide, by decide,
    ⟨97#u8, by decide, by decide⟩, by decide, by decide, by simp [noFieldContext, noFields],
    by simp [noFieldContext, noFields], trivial⟩)
  (mutant signature.value.write_component := fun _ _ _ scratch out => ok (.Ok 0#usize, scratch, fun s => s, out))
  (refutes := fun claim => by
    obtain ⟨_, _, _, _, _, run, _⟩ := (claim lowerA fieldA noFieldContext noScratch lowerA
      SignatureBase.noStructuredFields (.request { method := "GET" }) none false rfl (by decide) (by decide)
      ⟨97#u8, by decide, by decide⟩ (by decide) (by decide) (by simp [noFieldContext, noFields])
      (by simp [noFieldContext, noFields])).1 .unavailable (by decide)
    simp at run)
  (pin := 17453159321763950518)

#rfc_coverage (spec := StructuredFields, StructuredFields.Ascii, StructuredFields.Bare,
    StructuredFields.Collections, StructuredFields.Display, StructuredFields.Emission,
    StructuredFields.Examples, StructuredFields.ItemRoundTrip, StructuredFields.Minimums,
    StructuredFields.Numeric, StructuredFields.Parameters, StructuredFields.ParsedValues,
    StructuredFields.Progress, StructuredFields.Properties, SignatureBase, SignatureBase.Crypto,
    SignatureBase.Examples, SignatureBase.Negotiation, SignatureBase.Query, SignatureBase.QueryUtf8,
    SignatureBase.Satisfiable, SignatureBase.Unfolding, SignatureBase.Verification)
  StructuredFields.Parses => HttpsigInterface.field_rfc
  StructuredFields.Serializes => HttpsigInterface.field_rfc
  StructuredFields.encode64 => HttpsigInterface.byte_sequence_write_rfc
  StructuredFields.stringEscape => HttpsigInterface.string_write_rfc
  StructuredFields.roundDecimal => HttpsigInterface.round_decimal_rfc
  StructuredFields.displayEscape => HttpsigInterface.display_write_rfc
  StructuredFields.parseString => HttpsigInterface.string_decode_rfc
  StructuredFields.parseDisplay => HttpsigInterface.display_decode_rfc
  StructuredFields.decode64 => HttpsigInterface.byte_sequence_decode_rfc
  SignatureBase.renderSignature => HttpsigInterface.write_signature_rfc
  SignatureBase.byteSequence => HttpsigInterface.write_signature_rfc
  SignatureBase.sfKey => HttpsigInterface.write_signature_rfc
  StructuredFields.serializeKey => HttpsigInterface.write_signature_rfc
  SignatureBase.decodeFormOctets => HttpsigInterface.form_decode_rfc
  SignatureBase.encodeFormText => HttpsigInterface.form_encode_rfc
  SignatureBase.decodeUtf8 => HttpsigInterface.form_encode_rfc
  StructuredFields.MeetsMinimum => HttpsigInterface.minimum_rfc
  StructuredFields.FieldWithin => HttpsigInterface.minimum_rfc
  StructuredFields.MemberWithin => HttpsigInterface.minimum_rfc
  StructuredFields.ItemWithin => HttpsigInterface.minimum_rfc
  StructuredFields.ParametersWithin => HttpsigInterface.minimum_rfc
  StructuredFields.BareWithin => HttpsigInterface.minimum_rfc
  -- Combining field lines (RFC 9110 §5.2, RFC 9651 §4.2) over RFC 9421 §2.1 values.
  StructuredFields.combine => HttpsigInterface.combine_rfc
  -- Ignoring unknown Dictionary members: the crate has no code for it; callers pick members.
  StructuredFields.knownMembers => not covered
  -- Access by key: signature::lookup is proved only against the arena chain model.
  StructuredFields.byKey => not covered
  -- Field lines (RFC 9651 §4.1 step 1): write_node returns zero exactly for an omitted line.
  StructuredFields.emitFieldLine => HttpsigInterface.emit_field_line_rfc
  -- Signature-Input members (RFC 9421 §4.1): signature::parse_signature_input runs
  -- sf::parse_unique_dictionary and the metadata and component validators, none proved
  -- against decodeInput, decodeComponent or validateInput.
  SignatureBase.decodeInput => not covered
  SignatureBase.decodeComponent => not covered
  SignatureBase.validateInput => not covered
  -- Signature members (RFC 9421 §4.2) and the sections of a message: signature::parse_signature
  -- and sections::MessageSignatures::parse are not proved against these; the duplicate-label
  -- refusal of sf::parse_unique_dictionary has no proof.
  SignatureBase.decodeSignature => not covered
  SignatureBase.decodeFieldLine => not covered
  SignatureBase.decodeFieldSection => not covered
  SignatureBase.pairFields => not covered
  SignatureBase.parseSignatureSections => not covered
  -- The Signature-Input value and its parameters: SignatureInputs::write is write_node, covered
  -- for RFC 9651 by field_rfc, with no proof relating it to these renderings.
  SignatureBase.renderSignatureInput => not covered
  SignatureBase.parameterLineValue => not covered
  SignatureBase.renderComponent => not covered
  -- The signature base (RFC 9421 §2.5): SignatureInput::write_base is proved only under
  -- component-resolution hypotheses defined in this folder (SignatureRefinement.lean).
  SignatureBase.signatureBase => not covered
  SignatureBase.lines => not covered
  -- Field value normalization (RFC 9421 §2.1 steps 2 and 3, with the ASCII rule of §2.5).
  SignatureBase.unfold => HttpsigInterface.field_value_rfc
  SignatureBase.trimOWS => HttpsigInterface.field_value_rfc
  -- RFC 9421 §2.1: field names are lowercased when used as component names
  -- (fieldLines compares `lowercase key` with the component name).
  SignatureBase.lowercase => HttpsigInterface.field_component_rfc
  -- Accept-Signature (RFC 9421 §5): the crate has no code for it.
  SignatureBase.parseAcceptSignature => not covered
  SignatureBase.decodeRequest => not covered
  -- A proof helper of the spec (its comment: "States no RFC rule").
  StructuredFields.BareBoundary => not covered
  -- A proof helper of the spec (its comment: "States no RFC rule").
  StructuredFields.ParameterBoundary => not covered

end HttpsigAcceptance
