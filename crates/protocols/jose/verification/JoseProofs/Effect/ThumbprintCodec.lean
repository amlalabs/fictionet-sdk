module

public import FictionetProtoJose.Groups.jwk_write_key_members
public import Jose.Facts.Base64
public import JoseProofs.Effect.Buffers
import all FictionetProtoJose.Groups.jwk_JWK_SUFFIX
public import FictionetProtoJose.Groups.jwk_encode_public_jwk
public import FictionetProtoJose.Groups.jwk_thumbprint
public import FictionetProtoJose.Groups.jwk_thumbprint_input
import all FictionetProtoJose.Groups.jwk_encode_public_jwk
import all FictionetProtoJose.Groups.jwk_thumbprint

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodec

/-- A caller's SHA-256 implementation returns the core reference digest. -/
def Sha256Agreement {H : Type} (impl : jwk.Sha256 H) : Prop :=
  ∀ input : Slice U8, ∃ digest,
    impl.digest input = ok digest ∧ digest.val = CryptoSpec.sha256Digest input.val

/-- The translated RFC 7638 thumbprint hashes the canonical 79 bytes and
encodes the reference digest in the entire 43-byte output. -/
theorem translated_thumbprint {B H : Type} (encoder : compact.Base64Url B)
    (hash : jwk.Sha256 H) (encodes : Encodes64 encoder JoseProtoSpec.base64url)
    (hashes : Sha256Agreement hash) (key : jwk.PublicJwk) (output : Array U8 43#usize) :
    ∃ input : Array U8 79#usize, ∃ digest final,
      jwk.thumbprint_input encoder key (Array.repeat 79#usize 0#u8) = ok (.Ok (), input) ∧
      input.val = JoseProtoSpec.thumbprintInput JoseProtoSpec.base64url key.x.val ∧
      hash.digest (Array.to_slice input) = ok digest ∧
      digest.val = CryptoSpec.sha256Digest input.val ∧
      jwk.thumbprint encoder hash key output = ok (.Ok (), final) ∧
      final.val = JoseProtoSpec.thumbprint JoseProtoSpec.base64url key.x.val := by
  have keySize : (JoseProtoSpec.base64url key.x.val).length = 43 := by
    exact JoseProtoSpec.base64url_key_length _ (by simp)
  obtain ⟨input, canonicalizes, inputMeaning⟩ :=
    translated_thumbprint_input encoder JoseProtoSpec.base64url encodes key
      (Array.repeat 79#usize 0#u8) keySize
  obtain ⟨digest, hashesInput, digestMeaning⟩ := hashes (Array.to_slice input)
  have encodingSize : (JoseProtoSpec.base64url digest.val).length = 43 := by
    exact JoseProtoSpec.base64url_key_length _ (by simp)
  obtain ⟨enc⟩ :=
    encodes.out (Array.to_slice digest) (Array.to_slice output) (by
      simp [Array.to_slice, encodingSize])
  have writes := enc.run
  have written := enc.lenEq
  have encodedMeaning := enc.outEq
  have nEq : enc.n = jwk.ENCODED_KEY_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [Array.to_slice, encodingSize, JoseCodec.encoded_key_bytes_eq] using written
  have nSize : enc.n.val = 43 := by simpa [Array.to_slice, encodingSize] using written
  have encodedExact : enc.encoded.val = JoseProtoSpec.base64url digest.val := by
    simp [encodedMeaning, Array.to_slice, nSize]
  have encodedSize : enc.encoded.val.length = (43#usize : Usize).val := by
    simp [encodedExact, encodingSize]
  have digestExact : digest.val = CryptoSpec.sha256Digest input.val := by
    simpa [Array.to_slice] using digestMeaning
  exists input, digest, Array.from_slice output enc.encoded
  refine ⟨canonicalizes, inputMeaning, hashesInput, ?_⟩
  refine ⟨digestExact, ?_, ?_⟩
  · simp [jwk.thumbprint, lift, Array.to_slice_mut, canonicalizes, hashesInput, writes, nEq,
      core.result.Result.Insts.CoreOpsTry.branch]
  · rw [Array.from_slice_val output enc.encoded encodedSize, encodedExact, digestExact]
    simpa [JoseProtoSpec.thumbprint, JoseProtoSpec.thumbprintDigest] using
      congrArg (fun bytes => JoseProtoSpec.base64url (CryptoSpec.sha256Digest bytes)) inputMeaning

/-- The translated public JWK encoder writes the four AAuth members,
including the fully specified algorithm, across the entire output. -/
theorem translated_encode_public_jwk {B : Type} (encoder : compact.Base64Url B)
    (encodes : Encodes64 encoder JoseProtoSpec.base64url)
    (key : jwk.PublicJwk) (output : Array U8 95#usize) :
    ∃ final, jwk.encode_public_jwk encoder key output = ok (.Ok (), final) ∧
      final.val = JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++
        JoseProtoSpec.base64url key.x.val ++ JoseProtoSpec.utf8 "\",\"alg\":\"Ed25519\"}" := by
  let body := JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++
    JoseProtoSpec.base64url key.x.val
  let destination := Array.to_slice output
  have keySize : (JoseProtoSpec.base64url key.x.val).length = 43 :=
    JoseProtoSpec.base64url_key_length _ (by simp)
  have bodySize : body.length = 77 := by
    have prefixSize : (JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"").length = 34 := by decide
    simp [body, prefixSize, keySize]
  obtain ⟨middle, writes, members⟩ :=
    translated_key_members encoder JoseProtoSpec.base64url encodes key destination
      (by simp [destination, Array.to_slice]) keySize
  change middle.val = body ++ destination.val.drop 77 at members
  have middleSize : middle.val.length = (95#usize : Usize).val := by
    simp [members, bodySize, destination, Array.to_slice]
  let restored := Array.from_slice output middle
  let range : core.ops.range.RangeFrom Usize := ⟨77#usize⟩
  obtain ⟨⟨tail, restoreTail⟩, indexes, tailView⟩ := ok_of_spec
    (Array.index_mut_SliceIndexRangeFromUsizeSlice restored range (by decide))
  simp only [Std.WP.uncurry'] at tailView
  let suffix := Array.to_slice jwk.JWK_SUFFIX
  have suffixSize : suffix.val.length = 18 := by simp [suffix, Array.to_slice]
  obtain ⟨copied, copies, copiedEq⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 tail suffix (by
      change tail.val.length = suffix.val.length
      rw [suffixSize]
      exact tailView.2.1))
  have suffixMeaning : suffix.val = JoseProtoSpec.utf8 "\",\"alg\":\"Ed25519\"}" := by
    unfold suffix Array.to_slice jwk.JWK_SUFFIX
    decide +kernel
  refine ⟨restoreTail copied, ?_, ?_⟩
  · simp [jwk.encode_public_jwk, lift, Array.to_slice_mut, destination, restored, range,
      suffix, writes, indexes, copies, core.result.Result.Insts.CoreOpsTry.branch]
  · rw [tailView.2.2, copiedEq]
    change restored.val.setSlice! 77 suffix.val = _
    have takeBody : restored.val.take 77 = body := by
      rw [show restored.val = middle.val from Array.from_slice_val output middle middleSize,
        members, ← bodySize, List.take_left]
    have restoredSize : restored.val.length = 95 := by simp
    rw [List.setSlice!]
    simp only [restoredSize, suffixSize, show 95 - 77 = 18 by decide, Nat.min_self, takeBody]
    have suffixFull : suffix.val.take 18 = suffix.val := by
      exact List.take_of_length_le (by omega)
    have tailEmpty : restored.val.drop 95 = [] := by simp [restoredSize]
    rw [suffixFull, show 77 + 18 = 95 by decide, tailEmpty, List.append_nil, suffixMeaning]

end JoseCodec
