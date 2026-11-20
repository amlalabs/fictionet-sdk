module

public import JoseDecodedIndex

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_jose
open Wire (Bytes)
open JoseProtoSpec JoseIndexedAgreement JsonProtoSpec.Runtime
open JoseAsciiAgreement (DecodedSpelling IsAscii)
open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

namespace JoseCodec

private theorem indexed_copy_sound {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (source : Slice U8) (countFits : doc.count.val ≤ capacity.val) {value : Usize → Value}
    (strings : IndexedStringValues doc source value) {i : Usize} {output final : Slice U8} {written : Usize}
    (copied : copy_string doc source i output = ok (.Ok written, final)) :
    ∃ text, value i = .text text ∧ written.val = text.length ∧
      final.val = text ++ output.val.drop written.val := by
  have witness := strings i
  cases found : nodeAt doc i with
  | none => simp [copy_string, translated_node doc countFits, found] at copied
  | some node =>
    rw [found] at witness
    cases shape : node.kind <;>
      try solve | simp [copy_string, translated_node doc countFits, found,
        fictionet_proto_json.Node.impl.kind, shape] at copied
    case String =>
      simp only [shape] at witness
      obtain ⟨text, meaning, quoted, within, spelling⟩ := witness
      obtain ⟨_, _, interior, starts, ends, read, sourceBytes⟩ :=
        read_quoted_interior source node.span quoted within
      have decoded : DecodedSpelling interior.val text := by simpa only [sourceBytes] using spelling
      have ran : indexed.copy_ascii interior output = ok (.Ok written, final) := by
        simpa [copy_string, translated_node doc countFits, found, fictionet_proto_json.Node.impl.kind,
          shape, fictionet_proto_json.Node.impl.span, starts, ends,
          Slice.index_SliceIndexRangeUsizeSliceInst, read] using copied
      exact ⟨text, meaning, decoded.copy_sound ran⟩

/-- Successful decoding of an indexed key value identifies its exact
canonical base64url spelling and the decoded 32 bytes. -/
theorem translated_indexed_jwk_key_sound {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (source : Slice U8) (countFits : doc.count.val ≤ capacity.val) {value : Usize → Value}
    (strings : IndexedStringValues doc source value) {i : Usize} {key : Array U8 32#usize}
    (accepted : jwk.decode_key indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc source i = ok (.Ok key)) :
    key.val.length = 32 ∧ value i = .text (base64url key.val) := by
  let textBuffer := Array.repeat 43#usize 0#u8
  let keyBuffer := Array.repeat 32#usize 0#u8
  simp only [jwk.decode_key, lift, Array.to_slice_mut, bind_ok] at accepted
  obtain ⟨⟨copied, overwritten⟩, copyRun, accepted⟩ := (bind_returns _ _ _).mp accepted
  dsimp only [uncurry] at accepted
  cases copied with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok count =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    split at accepted
    · simp at accepted
    · rename_i exactText
      have countEq : count.val = 43 := by
        simpa [jwk.ENCODED_KEY_BYTES] using exactText
      obtain ⟨text, meaning, length, bytes⟩ := indexed_copy_sound doc source countFits strings
        (output := Array.to_slice textBuffer) copyRun
      have textExact : overwritten.val = text := by
        simp [bytes, countEq, Array.to_slice, textBuffer]
      have size : overwritten.val.length = (43#usize : Usize).val := by
        rw [textExact, ← length]
        exact countEq
      let encoded := Array.to_slice (Array.from_slice textBuffer overwritten)
      have encodedExact : encoded.val = text := by
        rw [Array.val_to_slice, Array.from_slice_val textBuffer overwritten size, textExact]
      obtain ⟨⟨decoded, final⟩, decodeRun, accepted⟩ := (bind_returns _ _ _).mp accepted
      dsimp only [uncurry] at accepted
      cases decoded with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok written =>
        simp only [bind_ok] at accepted
        split at accepted
        · simp at accepted
        · rename_i exactKey
          have bytesWritten : written.val = 32 := by simpa [jwk.PUBLIC_KEY_BYTES] using exactKey
          have keyEq : Array.from_slice keyBuffer final = key := core.result.Result.Ok.inj (ok_injective accepted)
          obtain ⟨raw, canonical, writtenEq, _, initialized⟩ := shared_decodesOnly64.sound
            encoded (Array.to_slice keyBuffer) final written decodeRun
          have rawBytes : final.val = raw := by simp [initialized, bytesWritten, Array.to_slice, keyBuffer]
          have size : final.val.length = (32#usize : Usize).val := by
            rw [rawBytes, ← writtenEq]
            exact bytesWritten
          have occupied : key.val = raw := by
            rw [← keyEq, Array.from_slice_val keyBuffer final size, rawBytes]
          rw [encodedExact] at canonical
          exact ⟨by simp, by rw [meaning, canonical, occupied]⟩

private theorem public_members_sound {capacity : Usize} {doc : indexed.IndexedObject capacity}
    {source : Slice U8} {members : Object} {value : Usize → Value}
    (fits : doc.count.val ≤ capacity.val) (strings : IndexedStringValues doc source value)
    (agrees : AsciiJsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source members value) {key : jwk.PublicJwk}
    (accepted : jwk.public_members indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc source = ok (.Ok key)) :
    lookup (utf8 "kty") members = some (.text (utf8 "OKP")) ∧
      lookup (utf8 "crv") members = some (.text (utf8 "Ed25519")) ∧
      lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
      key.x.val.length = 32 ∧ lookup (utf8 "x") members = some (.text (base64url key.x.val)) ∧
      SingleKeyUse members := by
  have useRun := translated_key_use _ doc source members value agrees
  by_cases single : lookup (utf8 "use") members = none ∨ lookup (utf8 "key_ops") members = none
  swap
  · simp [jwk.public_members, useRun, single, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  simp only [jwk.public_members, useRun, single, ite_true, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at accepted
  let alg := Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8])
  let kty := Array.to_slice (Array.make 3#usize [107#u8, 116#u8, 121#u8])
  let crv := Array.to_slice (Array.make 3#usize [99#u8, 114#u8, 118#u8])
  let ed := Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8])
  let okp := Array.to_slice (Array.make 3#usize [79#u8, 75#u8, 80#u8])
  let x := Array.to_slice (Array.make 1#usize [120#u8])
  have algRun := agrees.member_eq alg ed (IsAscii.of_all (by decide)) (IsAscii.of_all (by decide))
  have ktyRun := agrees.member_eq kty okp (IsAscii.of_all (by decide)) (IsAscii.of_all (by decide))
  have crvRun := agrees.member_eq crv ed (IsAscii.of_all (by decide)) (IsAscii.of_all (by decide))
  obtain ⟨found, xRun, xMeaning⟩ := agrees.member x (IsAscii.of_all (by decide))
  dsimp only [alg, kty, crv, ed, okp, x] at algRun ktyRun crvRun xRun
  simp only [lift, bind_ok, algRun] at accepted
  split at accepted
  · rename_i algMatches
    simp only [bind_ok, ktyRun] at accepted
    split at accepted
    · rename_i ktyMatches
      simp only [bind_ok, crvRun] at accepted
      split at accepted
      · rename_i crvMatches
        simp only [bind_ok, xRun] at accepted
        cases found with
        | none => simp at accepted
        | some handle =>
          obtain ⟨decoded, run, accepted⟩ := (bind_returns _ _ _).mp accepted
          cases decoded with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
          | Ok raw =>
            have same : (⟨raw⟩ : jwk.PublicJwk) = key := by
              simpa [core.result.Result.Insts.CoreOpsTry.branch] using accepted
            subst key
            obtain ⟨length, spelling⟩ := translated_indexed_jwk_key_sound doc source fits strings run
            have xField : lookup (utf8 "x") members = some (.text (base64url raw.val)) := by
              rw [show utf8 "x" = x.val by decide, ← xMeaning]
              exact congrArg some spelling
            exact ⟨of_decide_eq_true ktyMatches, of_decide_eq_true crvMatches,
              of_decide_eq_true algMatches, length, xField, single⟩
      · simp at accepted
    · simp at accepted
  · simp at accepted

private theorem decode_jwk_sound {capacity : Usize} {source : Slice U8} {limits : fictionet_proto_json.Limits}
    {doc : indexed.IndexedObject capacity} {members : Object} {value : Usize → Value}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (agrees : AsciiJsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source members value) (strings : IndexedStringValues doc source value)
    {key : jwk.Jwk} (accepted : jwk.decode_jwk capacity source limits = ok (.Ok key)) :
    JwkGrammar base64url members key.public.x.val (key.d.map Array.val) := by
  have fits := (snapshot_lexemes parsed).1
  simp only [jwk.decode_jwk, parsed, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
  obtain ⟨outcome, publicRun, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases outcome with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok publicKey =>
    have publicFields := public_members_sound fits strings agrees publicRun
    let d := Array.to_slice (Array.make 1#usize [100#u8])
    obtain ⟨found, dRun, dMeaning⟩ := agrees.member d (IsAscii.of_all (by decide))
    have nameBytes : d.val = utf8 "d" := by decide
    rw [nameBytes] at dMeaning
    dsimp only [d] at dRun
    simp only [lift, bind_ok, dRun] at accepted
    cases found with
    | none =>
      have same : (⟨publicKey, none⟩ : jwk.Jwk) = key := core.result.Result.Ok.inj (ok_injective accepted)
      subst key
      exact ⟨agrees.unique, publicFields.1, publicFields.2.1, publicFields.2.2.1,
        publicFields.2.2.2.1, publicFields.2.2.2.2.1, publicFields.2.2.2.2.2, dMeaning.symm⟩
    | some handle =>
      obtain ⟨seed, seedRun, accepted⟩ := (bind_returns _ _ _).mp accepted
      cases seed with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok seed =>
        simp only [bind_ok] at accepted
        have same : (⟨publicKey, some seed⟩ : jwk.Jwk) = key :=
          core.result.Result.Ok.inj (ok_injective accepted)
        subst key
        obtain ⟨length, meaning⟩ := translated_indexed_jwk_key_sound doc source fits strings seedRun
        have dField : lookup (utf8 "d") members = some (.text (base64url seed.val)) := by
          rw [← dMeaning]
          exact congrArg some meaning
        exact ⟨agrees.unique, publicFields.1, publicFields.2.1, publicFields.2.2.1,
          publicFields.2.2.2.1, publicFields.2.2.2.2.1, publicFields.2.2.2.2.2, length, dField⟩

/-- With the root chain from the shared index, the translated decoder
accepts exactly the Ed25519 JWK grammar and returns its key bytes. -/
theorem snapshot_jwk_acceptance {capacity : Usize} {source : Slice U8} {limits : fictionet_proto_json.Limits}
    {doc : indexed.IndexedObject capacity} {root cursor children}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (rootFound : nodeAt doc 0#usize = some root) (object : root.kind = .Object)
    (first : fictionet_proto_json.Node.first_child root = ok cursor) (chain : SiblingChain doc cursor children)
    (childrenAtRoot : ∀ entry ∈ children, entry.1.val ≠ 0 ∧ nodeAt doc entry.1 = some entry.2 ∧
      entry.2.parent = 0#usize)
    (unique : (children.map fun entry => spanText source entry.2.name).Nodup)
    (raw : Bytes) (seed : Option Bytes) :
    (∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
      key.d.map Array.val = seed) ↔
    JwkGrammar base64url (children.map fun entry =>
      (spanText source entry.2.name, headerValue doc source entry.1)) raw seed := by
  constructor
  · rintro ⟨key, decoded, publicBytes, seedBytes⟩
    rw [← publicBytes, ← seedBytes]
    exact decode_jwk_sound parsed
      (snapshot_ascii_agreement parsed rootFound object first chain childrenAtRoot unique)
      (snapshot_string_values parsed) decoded
  · exact snapshot_jwk_complete parsed rootFound object first chain childrenAtRoot unique raw seed

end JoseCodec
