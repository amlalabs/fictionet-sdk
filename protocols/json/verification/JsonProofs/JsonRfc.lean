module

public import JsonProofs.IndexedAcceptance
public import JsonProofs.ScalarAcceptance
public import JsonProofs.RfcComplete
import all JsonProofs.Interface
import all JsonProofs.IndexedFits
import all JsonProofs.InterfaceLexical
import all JsonProofs.CanonicalWireTrace
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical

/-! # The translated JSON decoders accept only I-JSON texts

Each statement names only the translated decoders and `rfc/json`'s
`JsonProtoSpec.Rfc.IJsonText` (RFC 8259 §§2–8 with RFC 7493 §2). -/

public section

namespace JsonRfc

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec JsonProtoSpec.Runtime

private theorem input_wire (input : Slice U8) :
    JsonProtoSpec.Runtime.inputByteArray input =
      (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray := by
  simp [JsonProtoSpec.Runtime.inputByteArray, JsonProtoSpec.Runtime.sourceSuffix]

/-- RFC 8259 §§2–8 and RFC 7493 §2: every input the translated general
decoder accepts is an I-JSON text: UTF-8 without a byte order mark, one JSON
value under the RFC grammar, strings and names free of surrogates and
noncharacters after unescaping, and object names distinct after unescaping. -/
theorem decode_ijson (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document capacity)
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ∃ value, Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value := by
  rw [← input_wire]
  exact Runtime.decode_refines_ijson (mode := .Alternate) decoded

/-- The same for the translated canonical decoder. -/
theorem decode_canonical_ijson (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (document : fictionet_proto_json.Document capacity)
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ value, Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value := by
  rw [← input_wire]
  exact Runtime.decode_refines_ijson (mode := .Canonical) decoded


private theorem lex_length {Text Number : Type} {trim : List Char → List Char}
    {read : List Char → Option (TokenOf Text Number × List Char)} {fuel : Nat} {input : List Char}
    {tokens : List (TokenOf Text Number)}
    (lexed : lexWithFuel trim read fuel input = some tokens) : tokens.length ≤ fuel := by
  induction fuel generalizing input tokens with
  | zero =>
    simp only [lexWithFuel] at lexed
    split at lexed
    · simp at lexed
      subst tokens
      simp
    · contradiction
  | succ fuel ih =>
    simp only [lexWithFuel] at lexed
    split at lexed
    · simp at lexed
      subst tokens
      simp
    · cases head : read (trim input) with
      | none => simp [head] at lexed
      | some pair =>
        obtain ⟨token, rest⟩ := pair
        cases tail : lexWithFuel trim read fuel rest with
        | none => simp [head, tail] at lexed
        | some suffix =>
          simp [head, tail] at lexed
          subst tokens
          have := ih tail
          simp only [List.length_cons]
          omega

private theorem wire_length (chars : List Char) :
    chars.length ≤ (wireBytes chars).length := by
  induction chars with
  | nil => simp [wireBytes]
  | cons c chars ih =>
    have pos := Char.utf8Size_pos c
    simp only [wireBytes, List.flatMap_cons, List.length_append, String.length_utf8EncodeChar,
      List.length_cons] at ih ⊢
    omega

set_option exponentiation.threshold 1100 in
private theorem interoperable_of_within (number : Decimal)
    (within : match number with
      | .zero => True
      | .nonzero _ coefficient scale =>
          10 ^ (-scale).toNat ≤ coefficient * 10 ^ scale.toNat * 2 ^ 1074 ∧
          coefficient * 10 ^ scale.toNat ≤ 10 ^ (-scale).toNat * ((2 ^ 53 - 1) * 2 ^ 971)) :
    number.interoperable = true := by
  cases number with
  | zero => rfl
  | nonzero negative coefficient scale =>
    unfold Decimal.interoperable
    generalize (2 : Nat) ^ 1074 = least at within ⊢
    generalize ((2 : Nat) ^ 53 - 1) * 2 ^ 971 = greatest at within ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact within

/-- RFC 8259 §9, with RFC 7493's I-JSON: the translated general decoder
accepts every I-JSON text within the limits it sets. Its limits are the four
kinds §9 allows: the input size, the nesting depth, numbers (an exact
magnitude between the least positive binary64 subnormal and the greatest
finite binary64 value, RFC 7493 §2.2's interoperable range) and strings
(names and values that resolve to Unicode scalars, none a noncharacter, and
no longer in UTF-8 than the string limit). The input also has to fit the
decoder's value nodes and per-object member limit; these hypotheses bound
both by the input's length, which is more than enough. -/
theorem decode_complete (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (value : RfcValue)
    (text : Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value)
    (within : Rfc.WithinLimits
      { size := some limits.input_bytes_max.val
        depth := some limits.depth_max.val
        number := fun number => match number with
          | .zero => True
          | .nonzero _ coefficient scale =>
              10 ^ (-scale).toNat ≤ coefficient * 10 ^ scale.toNat * 2 ^ 1074 ∧
              coefficient * 10 ^ scale.toNat ≤ 10 ^ (-scale).toNat * ((2 ^ 53 - 1) * 2 ^ 971)
        string := fun atoms => ∃ scalars, Rfc.decodeAtoms atoms = some scalars ∧
          (∀ scalar ∈ scalars, Rfc.InteroperableScalar scalar) ∧
          (String.ofList scalars).utf8ByteSize ≤ limits.string_bytes_max.val }
      (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value)
    (nodes : input.val.length ≤ capacity.val)
    (members : input.val.length ≤ limits.object_members_max.val) :
    ∃ document, fictionet_proto_json.decode capacity input limits = ok (.Ok document) := by
  rw [← input_wire] at text within
  obtain ⟨⟨str, rfcs, utf8, lexed, work, read⟩, ijson⟩ := text
  obtain ⟨sizeOk, depthOk, every⟩ := within
  obtain ⟨consumed, same, tokensWithin⟩ := reads_tokens_within read every
  simp only [List.append_nil] at same
  subst same
  obtain ⟨tokens, aligned⟩ := rfcTokens_resolve
    (fun atoms h => by obtain ⟨scalars, decoded, _⟩ := h; exact ⟨scalars, decoded⟩) _ tokensWithin
  have general : generalTokens str.toList = some tokens :=
    generalTokens_complete lexed aligned (fun number member =>
      interoperable_of_within number (tokensWithin _ member))
  obtain ⟨decodedValue, rest, decodedRead, meaning, alignedRest⟩ := reads_complete read aligned
  cases alignedRest
  have chars : str.toList.length ≤ input.val.length := by
    have source := Runtime.utf8_source utf8
    have size := congrArg List.length source
    have full : (Runtime.sourceSuffix input 0#usize).length = input.val.length := by
      simp [Runtime.sourceSuffix]
    rw [full] at size
    have := wire_length str.toList
    omega
  have tokenCount : tokens.length ≤ input.val.length := by
    have := lex_length lexed
    have := aligned.length_eq
    omega
  obtain ⟨count, fits, used⟩ := reads_fit (limits := Runtime.profileLimits limits capacity)
    (bound := input.val.length)
    (by
      intro atoms scalars h decoded
      obtain ⟨scalars', decoded', interoperable, bytes⟩ := h
      rw [decoded] at decoded'
      cases decoded'
      exact ⟨bytes, interoperable⟩)
    members decodedRead value 0 .root meaning ijson every
    (by simpa [Runtime.profileLimits] using depthOk limits.depth_max.val rfl) tokenCount
  have accepted : General (Runtime.profileLimits limits capacity) (Runtime.inputByteArray input)
      decodedValue := by
    refine ⟨?_, str, tokens, utf8, general, ⟨work, decodedRead⟩, count, ?_, fits⟩
    · simpa [Runtime.profileLimits] using sizeOk limits.input_bytes_max.val rfl
    · simp only [Runtime.profileLimits, List.length_nil, Nat.add_zero] at used ⊢
      omega
  obtain ⟨document, _, decoded, _⟩ := Runtime.general_decode_complete accepted
  exact ⟨document, decoded⟩

/-- The four bytes `null`. -/
def nullText : Slice U8 := Slice.from [110#u8, 117#u8, 108#u8, 108#u8] (by simp; scalar_tac)

/-- Limits that admit `null`. -/
def nullLimits : fictionet_proto_json.Limits := ⟨4#usize, 0#usize, 0#usize, 0#usize⟩

/-- Both translated decoders accept `null` with one value node. -/
theorem null_decodes (canonical : Bool) :
    ∃ document, decode_with 1#usize nullText nullLimits
      (if canonical then .Canonical else .Alternate) = ok (.Ok document) := by
  have wire : sourceSuffix nullText 0#usize = wireBytes "null".toList := rfl
  have accepted : Accepts (profileLimits nullLimits 1#usize) canonical (inputByteArray nullText) .null := by
    cases canonical
    · exact ⟨by decide, String.ofList "null".toList, [.null], source_utf8 wire,
        rfl, ⟨1, .null⟩, 1, by decide, .null⟩
    · exact ⟨by decide, String.ofList "null".toList, [.null], source_utf8 wire,
        rfl, ⟨1, .null⟩, 1, by decide, .null⟩
  obtain ⟨document, decoded, _⟩ := Runtime.scalar_acceptance_complete accepted trivial
  exact ⟨document, decoded⟩

/-- The general decoder accepts `null`. -/
theorem null_decode : ∃ document, fictionet_proto_json.decode 1#usize nullText nullLimits = ok (.Ok document) := by
  obtain ⟨document, decoded⟩ := null_decodes false
  exact ⟨document, by simpa [fictionet_proto_json.decode] using decoded⟩

/-- The canonical decoder accepts `null`. -/
theorem null_decode_canonical :
    ∃ document, decode_canonical 1#usize nullText nullLimits = ok (.Ok document) := by
  obtain ⟨document, decoded⟩ := null_decodes true
  exact ⟨document, by simpa [decode_canonical] using decoded⟩

/-- Limits that admit `null` with four value nodes and four members. -/
def nullRoom : fictionet_proto_json.Limits := ⟨4#usize, 0#usize, 4#usize, 0#usize⟩

/-- `null` is an I-JSON text (RFC 8259 §3). -/
theorem null_ijson :
    Rfc.IJsonText (nullText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray .null := by
  have bytes : nullText.val.map (fun byte => UInt8.ofNat byte.val) = [110, 117, 108, 108] := rfl
  rw [bytes]
  refine ⟨⟨"null", [.null], by decide, by decide, 1, .null⟩, .null⟩

/-- `null` is within any limits whose size limit admits four bytes. -/
theorem null_within {limits : Rfc.Limits} (size : ∀ n, limits.size = some n → 4 ≤ n) :
    Rfc.WithinLimits limits (nullText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray .null := by
  have bytes : nullText.val.map (fun byte => UInt8.ofNat byte.val) = [110, 117, 108, 108] := rfl
  rw [bytes]
  refine ⟨fun n h => ?_, fun n _ => by simp [Rfc.depth], .null⟩
  have := size n h
  simpa using this

/-- The single byte `x`. -/
def xText : Slice U8 := Slice.from [120#u8] (by simp; scalar_tac)

/-- `x` is no JSON text: RFC 8259 §3 has no such token. -/
theorem x_not_json :
    ¬ ∃ value, Rfc.IJsonText (xText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value := by
  rintro ⟨value, ⟨text, tokens, utf8, lexed, _⟩, _⟩
  have bytes : xText.val.map (fun byte => UInt8.ofNat byte.val) = [120] := rfl
  rw [bytes] at utf8
  have same : text = "x" := by
    have known : String.fromUTF8? [(120 : UInt8)].toByteArray = some "x" := by
      decide
    exact Option.some.inj (utf8.symm.trans known)
  subst same
  have refused : rfcTokens "x".toList = none := by decide
  rw [refused] at lexed
  cases lexed

end JsonRfc
