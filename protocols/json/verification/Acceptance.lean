import RfcAcceptance
import JsonProofs.Base64Rfc
import JsonProofs.JsonRfc

/-! # JSON and base64url: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/json` (`JsonProtoSpec`), and the coverage of the spec's codec
rules. See `core/verification/README.md`, "The RFC acceptance test".

Witnesses and refutations use RFC 4648 §10's vector "f" / "Zg", the empty
octet string, and the JSON texts `null` and `true`. The decoders' mutant
returns the document of `null` whatever the input; it fails on the input
`true`, whose value that document does not hold. -/

open Aeneas Aeneas.Std Result fictionet_proto_json JsonBase64Rfc JsonRfc

/-- "f". -/
def fOctets : Slice U8 := Slice.from [102#u8] (by simp; scalar_tac)

/-- "Zg". -/
def zgText : Slice U8 := Slice.from [90#u8, 103#u8] (by simp; scalar_tac)

/-- A one-byte buffer. -/
def oneByte : Slice U8 := Slice.from [0#u8] (by simp; scalar_tac)

/-- A two-byte buffer. -/
def twoBytes : Slice U8 := Slice.from [0#u8, 0#u8] (by simp; scalar_tac)

/-- An empty slice. -/
def none' : Slice U8 := Slice.from [] (by simp)

#rfc_acceptance encode_rfc
  (witness := ⟨fOctets, twoBytes, trivial⟩)
  (mutant base64.encode := fun _ output => ok (.Err .OutputTooSmall, output))
  (refutes := fun claim => by
    obtain ⟨status, result, run, holds⟩ := claim fOctets twoBytes
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have spelled : JsonProtoSpec.Base64.encode (fOctets.val.map UScalar.val) = [90, 103] :=
      encode_f
    rw [spelled] at holds
    exact absurd holds.1 (by decide))
  (pin := 10975693764923612554)

#rfc_acceptance decode_rfc
  (witness := ⟨zgText, oneByte, trivial⟩)
  (mutant base64.decode := fun _ output => ok (.Err .InvalidCharacter, output))
  (refutes := fun claim => by
    obtain ⟨status, result, run, holds⟩ := claim zgText oneByte
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have accepted : JsonProtoSpec.Base64.decodeWith .reject (zgText.val.map UScalar.val) =
        some [102] := decode_zg
    rw [accepted] at holds
    cases holds.1)
  (pin := 9508891399992766655)

#rfc_acceptance roundtrip_rfc
  (witness := ⟨none', none', none', by simp [none', encode_nil], by simp, trivial⟩)
  (mutant base64.decode := fun _ output => ok (.Err .InvalidLength, output))
  (refutes := fun claim => by
    obtain ⟨_, _, _, _, _, _, _, run, _⟩ :=
      claim none' none' none' (by simp [none', encode_nil]) (by simp)
    simp at run)
  (pin := 1008408656414913520)

#rfc_acceptance decode_ijson
  (witness := by
    obtain ⟨document, decoded⟩ := null_decode
    exact ⟨1#usize, nullText, nullLimits, document, decoded, trivial⟩)
  (mutant fictionet_proto_json.decode :=
    fun capacity _ limits => fictionet_proto_json.decode capacity nullText limits)
  (refutes := fun claim => by
    obtain ⟨document, decoded⟩ := null_decode
    exact null_document_not_true (decode_ijson 1#usize nullText nullLimits document decoded)
      (claim 1#usize trueText nullLimits document decoded))
  (pin := 7106183211328244541)

#rfc_acceptance decode_canonical_ijson
  (witness := by
    obtain ⟨document, decoded⟩ := null_decode_canonical
    exact ⟨1#usize, nullText, nullLimits, document, decoded, trivial⟩)
  (mutant decode_canonical :=
    fun capacity _ limits => decode_canonical capacity nullText limits)
  (refutes := fun claim => by
    obtain ⟨document, decoded⟩ := null_decode_canonical
    exact null_document_not_true
      (decode_canonical_ijson 1#usize nullText nullLimits document decoded)
      (claim 1#usize trueText nullLimits document decoded))
  (pin := 14729177113286833091)

/- Rules not covered, and why:
- `unpackIgnoring` is the decoder RFC 4648 §3.5 allows that ignores nonzero
  pad bits. The crate implements the other choice, `decodeWith .reject`.
- `ParserMust` (RFC 8259 §9) asks a parser `ByteArray → Option RfcValue` to
  accept every JSON text within its limits, duplicate object names
  included, and to return exactly the value it denotes. The crate is an
  I-JSON parser and refuses duplicate names, as RFC 7493 §2.3 has I-JSON do,
  so `ParserMust` does not hold of it. `decode_complete` states the I-JSON
  form: every I-JSON text within the decoder's limits (`WithinLimits`) is
  accepted, and the returned document holds the value the text denotes,
  with object members in the document's order (sorted by name; RFC 8259 §4
  gives member order no meaning) and strings compared after their escapes
  are resolved (RFC 8259 §8.3).
- `GeneratorMust` (RFC 8259 §10): the encoder writes into a caller's
  buffer and fails when it is short. The canonical bytes it writes for a
  decoded document are proved to decode back (`Runtime.encode_decode_roundtrip`),
  but no statement here gives its success condition in RFC terms.
- `Document` and `Reads` are `DocumentOf` and `ReadsOf` over decoded
  strings, which the proofs use; they state no RFC rule of their own, and
  `DocumentOf` and `ReadsOf` over the RFC's tokens are covered.
- `AfterIgnoringBom` is a receiver option (MAY) the crate does not take: it
  refuses a byte order mark.
- `RecommendedUniqueNames` and `RecommendedRoot` are recommendations
  (SHOULD) that the crate does not state as such; RFC 7493 §2.3's distinct
  names, which `IJsonText` requires, is stronger than the first. -/
#rfc_acceptance decode_complete
  (witness := ⟨4#usize, nullText, nullRoom, .null, null_ijson,
    null_within (fun n h => by simp [nullRoom] at h; omega), by decide, by decide, trivial⟩)
  (mutant fictionet_proto_json.decode := fun _ _ _ => ok (.Err .Syntax))
  (refutes := fun claim => by
    obtain ⟨_, run, _⟩ := claim 4#usize nullText nullRoom .null null_ijson
      (null_within (fun n h => by simp [nullRoom] at h; omega)) (by decide) (by decide)
    simp at run)
  (pin := 5844663036015036035)

#rfc_coverage (spec := JsonProtoSpec.Base64, JsonProtoSpec.Rfc, JsonProtoSpec.Lexical,
    JsonProtoSpec.Grammar)
  JsonProtoSpec.Base64.encode => encode_rfc
  JsonProtoSpec.Base64.decode => decode_rfc
  JsonProtoSpec.Base64.decodeWith => decode_rfc
  JsonProtoSpec.Base64.unpackIgnoring => not covered
  JsonProtoSpec.Rfc.JsonText => decode_ijson
  JsonProtoSpec.rfcTokens => decode_ijson
  JsonProtoSpec.rfcNumber => decode_ijson
  JsonProtoSpec.DocumentOf => decode_ijson
  JsonProtoSpec.ReadsOf => decode_ijson
  JsonProtoSpec.Document => not covered
  JsonProtoSpec.Reads => not covered
  JsonProtoSpec.Rfc.IJsonText => decode_ijson
  JsonProtoSpec.Rfc.IJsonValue => decode_ijson
  JsonProtoSpec.Rfc.IJsonItems => decode_ijson
  JsonProtoSpec.Rfc.IJsonMembers => decode_ijson
  JsonProtoSpec.Rfc.InteroperableText => decode_ijson
  JsonProtoSpec.Rfc.InteroperableScalar => decode_complete
  JsonProtoSpec.Rfc.ParserMust => not covered
  JsonProtoSpec.Rfc.WithinLimits => decode_complete
  JsonProtoSpec.Rfc.Every => decode_complete
  JsonProtoSpec.Rfc.Limits.number => decode_complete
  JsonProtoSpec.Rfc.Limits.string => decode_complete
  JsonProtoSpec.Rfc.GeneratorMust => not covered
  JsonProtoSpec.Rfc.AfterIgnoringBom => not covered
  JsonProtoSpec.Rfc.RecommendedUniqueNames => not covered
  JsonProtoSpec.Rfc.RecommendedRoot => not covered
