module

public import JoseVerificationProgress

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result fictionet_proto_jose
open fictionet_proto_json (Node Limits)
open JoseIndexedAgreement (nodeAt translated_node read_quoted_interior)
open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

private theorem snapshot_copy_string_returns {capacity : Usize} {source : Slice U8}
    {limits : Limits} {doc : indexed.IndexedObject capacity} (index : Usize) (output : Slice U8)
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ status final, copy_string doc source index output = ok (status, final) := by
  have fits := (snapshot_lexemes parsed).1
  have shape := snapshot_string_values parsed index
  cases found : nodeAt doc index with
  | none => exact ⟨.Err .Json, output, by simp [copy_string, translated_node doc fits, found]⟩
  | some node =>
    cases kind : node.kind
    case String =>
      simp only [found, kind] at shape
      obtain ⟨text, _, quoted, inSource, spelling⟩ := shape
      obtain ⟨start, stop, interior, opening, closing, read, view⟩ :=
        read_quoted_interior source node.span quoted inSource
      have decoded : JoseAsciiAgreement.DecodedSpelling interior.val text := by simpa only [view] using spelling
      obtain ⟨status, final, run, _⟩ := decoded.copy_returns output
      exact ⟨status, final, by simp [copy_string, translated_node doc fits, found, Node.impl.kind, kind, Node.impl.span,
        opening, closing, Slice.index_SliceIndexRangeUsizeSliceInst, read, run]⟩
    all_goals exact ⟨.Err .Json, output, by simp [copy_string, translated_node doc fits, found, Node.impl.kind, kind]⟩

private theorem snapshot_decode_key_returns {capacity : Usize} {source : Slice U8}
    {limits : Limits} {doc : indexed.IndexedObject capacity} (index : Usize)
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ status, jwk.decode_key sharedBase64
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc source index = ok status := by
  let text : Array U8 43#usize := Array.repeat 43#usize 0#u8
  let key : Array U8 32#usize := Array.repeat 32#usize 0#u8
  obtain ⟨copied, final, copyRun⟩ := snapshot_copy_string_returns index (Array.to_slice text) parsed
  simp only [jwk.decode_key, lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  change ∃ status, Std.bind (copy_string doc source index (Array.to_slice text)) _ = ok status
  simp only [copyRun, bind_ok, uncurry_apply_pair]
  cases copied with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok size =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    by_cases correct : size = jwk.ENCODED_KEY_BYTES
    · simp only [correct, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨⟨decoded, bytes⟩, decodeRun, _⟩ :=
        ok_of_spec (shared_jose_decode_work (Array.to_slice (Array.from_slice text final)) (Array.to_slice key))
      change ∃ status, Std.bind
        (indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode
          (Array.to_slice (Array.from_slice text final)) (Array.to_slice key)) _ = ok status
      simp only [decodeRun, bind_ok, uncurry_apply_pair]
      cases decoded with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok written =>
        by_cases full : written = jwk.PUBLIC_KEY_BYTES
        · simp [full]
        · have wrong : written.val ≠ jwk.PUBLIC_KEY_BYTES.val := fun equal =>
            full (UScalar.eq_of_val_eq equal)
          simp [wrong]
    · simp [correct]

private theorem snapshot_public_members_return {capacity : Usize} {source : Slice U8}
    {limits : Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ status, jwk.public_members sharedBase64
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc source = ok status := by
  let alg := Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8])
  let ed25519 := Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8])
  let kty := Array.to_slice (Array.make 3#usize [107#u8, 116#u8, 121#u8])
  let okp := Array.to_slice (Array.make 3#usize [79#u8, 75#u8, 80#u8])
  let crv := Array.to_slice (Array.make 3#usize [99#u8, 114#u8, 118#u8])
  let x := Array.to_slice (Array.make 1#usize [120#u8])
  obtain ⟨a, algRun⟩ := snapshot_member_eq_returns (fieldName := alg) (expected := ed25519) parsed
  obtain ⟨k, ktyRun⟩ := snapshot_member_eq_returns (fieldName := kty) (expected := okp) parsed
  obtain ⟨c, crvRun⟩ := snapshot_member_eq_returns (fieldName := crv) (expected := ed25519) parsed
  obtain ⟨selected, xRun⟩ := snapshot_member_returns (query := x) parsed
  dsimp only [alg, ed25519, kty, okp, crv, x] at algRun ktyRun crvRun xRun
  have useReturns : ∃ status, jwk.key_use
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc source = ok status := by
    let useName := Array.to_slice (Array.make 3#usize [117#u8, 115#u8, 101#u8])
    let operationsName := Array.to_slice
      (Array.make 7#usize [107#u8, 101#u8, 121#u8, 95#u8, 111#u8, 112#u8, 115#u8])
    obtain ⟨use, useRun⟩ := snapshot_member_returns (query := useName) parsed
    obtain ⟨operations, operationsRun⟩ := snapshot_member_returns (query := operationsName) parsed
    dsimp only [useName, operationsName] at useRun operationsRun
    cases use <;> cases operations <;> simp [jwk.key_use, lift, useRun, operationsRun]
  obtain ⟨allowed, useRun⟩ := useReturns
  simp only [jwk.public_members, useRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases allowed with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok _ =>
  simp only [lift, bind_ok, algRun, ktyRun, crvRun, xRun]
  cases a <;> cases k <;> cases c <;> simp
  cases selected with
  | none => simp
  | some index =>
    obtain ⟨status, keyRun⟩ := snapshot_decode_key_returns index parsed
    cases status <;> simp [keyRun, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Both JWK entry points return ordinary Rust results on every input
and capacity, including when a key is malformed or too long. -/
theorem translated_jwk_returns (capacity : Usize) (source : Slice U8) (limits : Limits) :
    (∃ status, jwk.decode_jwk capacity source limits = ok status) ∧
    (∃ status, jwk.decode_public_jwk capacity source limits = ok status) := by
  obtain ⟨object, objectRun⟩ := JsonChains.snapshot_object_returns capacity source limits
  cases object with
  | Err error =>
    simp [jwk.decode_jwk, jwk.decode_public_jwk, objectRun, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok doc =>
    let d := Array.to_slice (Array.make 1#usize [100#u8])
    obtain ⟨selected, dRun⟩ := snapshot_member_returns (query := d) objectRun
    obtain ⟨publicKey, publicRun⟩ := snapshot_public_members_return objectRun
    dsimp only [d] at dRun
    simp only [jwk.decode_jwk, jwk.decode_public_jwk, objectRun, lift, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, publicRun, dRun]
    cases publicKey <;> cases selected <;>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rename_i index
    obtain ⟨status, seedRun⟩ := snapshot_decode_key_returns index objectRun
    cases status <;> simp [seedRun]

end JoseCodec
