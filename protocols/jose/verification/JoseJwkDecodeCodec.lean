module

public import FictionetProtoJose.Groups.jwk_decode_jwk
public import FictionetProtoJose.Groups.jwk_decode_public_jwk
public import JoseBase64
public import JoseCompactDecode
public import JoseIndexedHeader

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec
open JoseAsciiAgreement (IsAscii)
open JoseIndexedAgreement

namespace JoseCodec

/-- With sufficient capacity, JSON's string copier writes the complete
unescaped base64url key value and retains the unused output suffix. -/
def CopiesJwkStrings {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (value : Usize → Value) : Prop :=
  ∀ (handle : Usize) (raw : Bytes) (output : Slice U8),
    value handle = .text (base64url raw) → (base64url raw).length ≤ output.val.length →
    ∃ n final, impl.copy_string doc source handle output = ok (.Ok n, final) ∧
      n.val = (base64url raw).length ∧ final.val = base64url raw ++ output.val.drop n.val

/-- The concrete indexed adapter can copy any string witnessed to encode a
key. Canonical base64url contains only ASCII octets. -/
theorem translated_indexed_jwk_copies {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source : Slice U8) (value : Usize → Value)
    (strings : IndexedStringValues doc source value) :
    CopiesJwkStrings (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source value := by
  intro handle raw output field room
  have witness := strings handle
  cases found : nodeAt doc handle with
  | none =>
    rw [found] at witness
    exact (witness _ field).elim
  | some node =>
    rw [found] at witness
    by_cases kind : node.kind = .String
    · simp only [kind] at witness
      obtain ⟨text, meaning, quoted, inSource, spelling⟩ := witness
      have same : text = base64url raw := Value.text.inj (meaning.symm.trans field)
      subst text
      cases spelling with
      | ascii spelling =>
        exact translated_copy_string doc countFits source handle found kind
          quoted inSource (base64url raw) spelling output room
      | nonAscii _ nonAscii => exact (nonAscii (base64url_ascii raw)).elim
    · cases shape : node.kind <;> simp_all

/-- A 32-byte key in an unescaped JSON string decodes into the full
translated output array under the JSON and canonical base64url contracts. -/
theorem translated_decode_jwk_key {B J : Type} (decoder : compact.Base64Url B)
    (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8) (value : Usize → Value)
    (copies : CopiesJwkStrings jsonImpl doc source value) (reads : Decodes64 decoder base64url)
    (handle : Usize) (raw : Bytes) (size : raw.length = 32)
    (text : value handle = .text (base64url raw)) :
    ∃ key, jwk.decode_key decoder jsonImpl doc source handle = ok (.Ok key) ∧
      key.val = raw := by
  let textBuffer := Array.repeat 43#usize 0#u8
  let keyBuffer := Array.repeat 32#usize 0#u8
  have textSize := base64url_key_length raw size
  obtain ⟨n, copied, copyRun, nSize, copiedBytes⟩ :=
    copies handle raw (Array.to_slice textBuffer) text (by simp [Array.to_slice, textSize])
  have nEq : n = jwk.ENCODED_KEY_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [textSize, jwk.ENCODED_KEY_BYTES] using nSize
  have copiedExact : copied.val = base64url raw := by
    simp [copiedBytes, nSize, textSize, Array.to_slice]
  have copySize : copied.val.length = (43#usize : Usize).val := by
    simp [copiedExact, textSize]
  let encoded := Array.to_slice (Array.from_slice textBuffer copied)
  have encodedExact : encoded.val = base64url raw := by
    rw [show encoded.val = (Array.from_slice textBuffer copied).val from
      Array.val_to_slice _, Array.from_slice_val textBuffer copied copySize, copiedExact]
  obtain ⟨m, decoded, decodeRun, mSize, decodedBytes⟩ :=
    reads encoded raw (Array.to_slice keyBuffer) encodedExact (by simp [size, Array.to_slice])
  have mEq : m = jwk.PUBLIC_KEY_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [size, jwk.PUBLIC_KEY_BYTES] using mSize
  have decodedExact : decoded.val = raw := by
    simp [decodedBytes, mSize, size, Array.to_slice]
  have decodedSize : decoded.val.length = (32#usize : Usize).val := by
    simp [decodedExact, size]
  refine ⟨Array.from_slice keyBuffer decoded, ?_, ?_⟩
  · dsimp only [textBuffer] at copyRun
    dsimp only [encoded, textBuffer, keyBuffer] at decodeRun
    simp [jwk.decode_key, lift, Array.to_slice_mut, keyBuffer,
      copyRun, decodeRun, nEq, mEq, core.result.Result.Insts.CoreOpsTry.branch]
  · rw [Array.from_slice_val keyBuffer decoded decodedSize, decodedExact]

/-- The translated key-use check refuses exactly a key that has both
`use` and `key_ops` (RFC 7517 §4.3). -/
theorem translated_key_use {J : Type} (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (members : Object) (value : Usize → Value)
    (jsonAgrees : AsciiJsonAgreement jsonImpl doc source members value) :
    jwk.key_use jsonImpl doc source =
      ok (if lookup (utf8 "use") members = none ∨ lookup (utf8 "key_ops") members = none
        then .Ok () else .Err .Key) := by
  let useName := Array.to_slice (Array.make 3#usize [117#u8, 115#u8, 101#u8])
  let operationsName := Array.to_slice
    (Array.make 7#usize [107#u8, 101#u8, 121#u8, 95#u8, 111#u8, 112#u8, 115#u8])
  obtain ⟨foundUse, useRun, useMeaning⟩ := jsonAgrees.member useName (IsAscii.of_all (by decide))
  obtain ⟨foundOperations, operationsRun, operationsMeaning⟩ :=
    jsonAgrees.member operationsName (IsAscii.of_all (by decide))
  rw [show useName.val = utf8 "use" by decide] at useMeaning
  rw [show operationsName.val = utf8 "key_ops" by decide] at operationsMeaning
  dsimp only [useName, operationsName] at useRun operationsRun
  rw [← useMeaning, ← operationsMeaning]
  cases foundUse <;> cases foundOperations <;> simp [jwk.key_use, lift, useRun, operationsRun]

/-- The translated member reader recovers the public key of an AAuth JWK. -/
theorem translated_jwk_public_members_of_ascii_agreement {B J : Type} (decoder : compact.Base64Url B)
    (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (members : Object) (value : Usize → Value) (jsonAgrees : AsciiJsonAgreement jsonImpl doc source members value)
    (copies : CopiesJwkStrings jsonImpl doc source value) (reads : Decodes64 decoder base64url)
    (raw : Bytes) (seed : Option Bytes) (grammar : JwkGrammar base64url members raw seed) :
    ∃ key, jwk.public_members decoder jsonImpl doc source = ok (.Ok key) ∧ key.x.val = raw := by
  obtain ⟨_, kty, crv, alg, size, x, single, _⟩ := grammar
  have single : lookup (utf8 "use") members = none ∨ lookup (utf8 "key_ops") members = none := single
  have useRun := translated_key_use jsonImpl doc source members value jsonAgrees
  have a : (Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8])).val =
      utf8 "alg" := by decide
  have e : (Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8])).val =
      utf8 "Ed25519" := by decide
  have k : (Array.to_slice (Array.make 3#usize [107#u8, 116#u8, 121#u8])).val =
      utf8 "kty" := by decide
  have o : (Array.to_slice (Array.make 3#usize [79#u8, 75#u8, 80#u8])).val =
      utf8 "OKP" := by decide
  have c : (Array.to_slice (Array.make 3#usize [99#u8, 114#u8, 118#u8])).val =
      utf8 "crv" := by decide
  let memberName := Array.to_slice (Array.make 1#usize [120#u8])
  have nameBytes : memberName.val = utf8 "x" := by decide
  have ktyRun := jsonAgrees.member_eq
    (Array.to_slice (Array.make 3#usize [107#u8, 116#u8, 121#u8]))
    (Array.to_slice (Array.make 3#usize [79#u8, 75#u8, 80#u8]))
    (IsAscii.of_all (by decide)) (IsAscii.of_all (by decide))
  have crvRun := jsonAgrees.member_eq
    (Array.to_slice (Array.make 3#usize [99#u8, 114#u8, 118#u8]))
    (Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8]))
    (IsAscii.of_all (by decide)) (IsAscii.of_all (by decide))
  have algRun := jsonAgrees.member_eq
    (Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8]))
    (Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8]))
    (IsAscii.of_all (by decide)) (IsAscii.of_all (by decide))
  obtain ⟨found, memberRun, lookupMeaning⟩ := jsonAgrees.member memberName (IsAscii.of_all (by decide))
  rw [nameBytes, x] at lookupMeaning
  cases found with
  | none => simp at lookupMeaning
  | some handle =>
    have text : value handle = .text (base64url raw) := Option.some.inj lookupMeaning
    obtain ⟨key, decodeRun, keyBytes⟩ :=
      translated_decode_jwk_key decoder jsonImpl doc source value copies reads handle raw size text
    refine ⟨⟨key⟩, ?_, keyBytes⟩
    dsimp only [memberName] at memberRun
    simp [jwk.public_members, useRun, single, lift, ktyRun, crvRun, algRun, a, e, k, o, c,
      kty, crv, alg, memberRun, decodeRun, core.result.Result.Insts.CoreOpsTry.branch]

theorem translated_jwk_public_members {B J : Type} (decoder : compact.Base64Url B)
    (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (members : Object) (value : Usize → Value) (jsonAgrees : JsonAgreement jsonImpl doc source members value)
    (copies : CopiesJwkStrings jsonImpl doc source value) (reads : Decodes64 decoder base64url)
    (raw : Bytes) (seed : Option Bytes) (grammar : JwkGrammar base64url members raw seed) :
    ∃ key, jwk.public_members decoder jsonImpl doc source = ok (.Ok key) ∧ key.x.val = raw :=
  translated_jwk_public_members_of_ascii_agreement decoder jsonImpl doc source members value
    jsonAgrees.ascii copies reads raw seed grammar

/-- A JSON object in the AAuth JWK grammar decodes to the stated public
key and optional private seed. -/
theorem translated_decode_jwk_of_ascii_agreement (capacity : Usize)
    (source : Slice U8) (limits : fictionet_proto_json.Limits) (members : Object)
    (parsed : ∃ doc values, indexed.object capacity source limits = ok (.Ok doc) ∧
      AsciiJsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source members values ∧
      CopiesJwkStrings (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source values)
    (reads : Decodes64 indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url base64url)
    (raw : Bytes) (seed : Option Bytes) (grammar : JwkGrammar base64url members raw seed) :
    ∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
      key.d.map Array.val = seed := by
  obtain ⟨doc, values, parseRun, jsonAgrees, copies⟩ := parsed
  let jsonImpl := indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity
  obtain ⟨key, publicRun, publicBytes⟩ :=
    translated_jwk_public_members_of_ascii_agreement _ jsonImpl doc source members values
      jsonAgrees copies reads raw seed grammar
  let memberName := Array.to_slice (Array.make 1#usize [100#u8])
  have nameBytes : memberName.val = utf8 "d" := by decide
  obtain ⟨found, memberRun, lookupMeaning⟩ := jsonAgrees.member memberName (IsAscii.of_all (by decide))
  change jsonImpl.member doc source memberName = ok found at memberRun
  dsimp only [jsonImpl] at publicRun
  dsimp only [jsonImpl, memberName] at memberRun
  rw [nameBytes] at lookupMeaning
  have privateGrammar := grammar.2.2.2.2.2.2.2
  cases seed with
  | none =>
    change lookup (utf8 "d") members = none at privateGrammar
    rw [privateGrammar] at lookupMeaning
    cases found with
    | some handle => simp at lookupMeaning
    | none =>
      refine ⟨⟨key, none⟩, ?_, publicBytes, rfl⟩
      simp [jwk.decode_jwk, lift, parseRun, publicRun, memberRun,
        core.result.Result.Insts.CoreOpsTry.branch]
  | some rawSeed =>
    obtain ⟨size, seedMember⟩ := privateGrammar
    rw [seedMember] at lookupMeaning
    cases found with
    | none => simp at lookupMeaning
    | some handle =>
      have text : values handle = .text (base64url rawSeed) := Option.some.inj lookupMeaning
      obtain ⟨seedKey, seedRun, seedBytes⟩ :=
        translated_decode_jwk_key _ jsonImpl doc source values copies reads handle rawSeed size text
      refine ⟨⟨key, some seedKey⟩, ?_, publicBytes, by simp [seedBytes]⟩
      dsimp only [jsonImpl] at seedRun
      simp [jwk.decode_jwk, lift, parseRun, publicRun, memberRun, seedRun,
        core.result.Result.Insts.CoreOpsTry.branch]

theorem translated_decode_jwk (capacity : Usize)
    (source : Slice U8) (limits : fictionet_proto_json.Limits) (members : Object)
    (parsed : ∃ doc values, indexed.object capacity source limits = ok (.Ok doc) ∧
      JsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source members values ∧
      CopiesJwkStrings (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source values)
    (reads : Decodes64 indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url base64url)
    (raw : Bytes) (seed : Option Bytes) (grammar : JwkGrammar base64url members raw seed) :
    ∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
      key.d.map Array.val = seed := by
  obtain ⟨doc, values, read, agrees, copies⟩ := parsed
  exact translated_decode_jwk_of_ascii_agreement capacity source limits members
    ⟨doc, values, read, agrees.ascii, copies⟩ reads raw seed grammar

/-- Public decoding refuses any JSON member named `d`, including a
present value whose JSON type or encoding would make it an invalid seed. -/
theorem translated_decode_public_jwk_refuses_private (capacity : Usize)
    (source : Slice U8) (limits : fictionet_proto_json.Limits) (members : Object)
    (parsed : ∃ doc values, indexed.object capacity source limits = ok (.Ok doc) ∧
      JsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc source members values)
    (privateMember : lookup (utf8 "d") members ≠ none) :
    jwk.decode_public_jwk capacity source limits = ok (.Err .Key) := by
  obtain ⟨doc, values, parseRun, jsonAgrees⟩ := parsed
  let memberName := Array.to_slice (Array.make 1#usize [100#u8])
  have nameBytes : memberName.val = utf8 "d" := by decide
  obtain ⟨found, memberRun, lookupMeaning⟩ := jsonAgrees.member memberName
  rw [nameBytes] at lookupMeaning
  cases found with
  | none => exact (privateMember lookupMeaning.symm).elim
  | some handle =>
    change indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject.member
      doc source memberName = ok (some handle) at memberRun
    dsimp only [memberName] at memberRun
    simp [jwk.decode_public_jwk, lift, parseRun, memberRun,
      core.result.Result.Insts.CoreOpsTry.branch]

end JoseCodec
