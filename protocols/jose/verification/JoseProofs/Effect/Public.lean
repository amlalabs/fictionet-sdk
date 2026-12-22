module

public import JoseProofs.Effect.IndexedParser
public import JoseProofs.Effect.Base64Instance
public import JoseProofs.Effect.Jwt
import all FictionetProtoJose.Groups.jwk_decode_jwk
import all FictionetProtoJose.Groups.jwk_decode_public_jwk
import all FictionetProtoJose.Groups.jwt_verify_jwt

/-!
# Effect lemmas for the public entry points (`verify_jwt`, `decode_jwk`, `decode_public_jwk`)
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseIndexedParser

namespace JosePublicEffect

theorem verify_jwt_inv {V : Type} (VALUES : Usize) (verifier : jwt.VerifyEd25519 V)
    (wire expected : Slice U8) (key : Array U8 32#usize) (recipient : jwt.Recipient)
    (workspace : jwt.Workspace) (verified : jwt.VerifiedJwt) (final : jwt.Workspace)
    (back : jwt.Workspace → jwt.Workspace)
    (accepted : jwt.verify_jwt VALUES verifier wire expected key recipient workspace =
      ok (.Ok verified, final, back)) :
    ∃ back1, jwt.verify_compact_jwt JoseBase64Instance.codec (parser VALUES) verifier wire expected
      key recipient workspace = ok (.Ok verified, final, back1) := by
  unfold jwt.verify_jwt at accepted
  obtain ⟨⟨r, ws1, back1⟩, run, rest⟩ := JoseIndexedObject.bind_inv accepted
  simp at rest
  obtain ⟨rfl, rfl, _⟩ := rest
  exact ⟨back1, run⟩

theorem verify_jwt_of_compact_jwt {V : Type} (VALUES : Usize) (verifier : jwt.VerifyEd25519 V)
    (wire expected : Slice U8) (key : Array U8 32#usize) (recipient : jwt.Recipient)
    (workspace : jwt.Workspace) (verified : jwt.VerifiedJwt) (final : jwt.Workspace)
    (back1 : jwt.Workspace → jwt.Workspace)
    (run : jwt.verify_compact_jwt JoseBase64Instance.codec (parser VALUES) verifier wire expected
      key recipient workspace = ok (.Ok verified, final, back1)) :
    ∃ back, jwt.verify_jwt VALUES verifier wire expected key recipient workspace =
      ok (.Ok verified, final, back) := by
  unfold jwt.verify_jwt
  rw [run]
  simp

theorem decode_jwk_inv (VALUES : Usize) (source : Slice U8) (limits : fictionet_proto_json.Limits)
    (key : jwk.Jwk) (accepted : jwk.decode_jwk VALUES source limits = ok (.Ok key)) :
    ∃ doc, indexed.object VALUES source limits = ok (.Ok doc) ∧
      jwk.key_members JoseBase64Instance.codec
        (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source =
        ok (.Ok key) := by
  unfold jwk.decode_jwk at accepted
  obtain ⟨r, run, rest⟩ := JoseIndexedObject.bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok doc =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
    exact ⟨doc, run, rest⟩

theorem decode_jwk_of_parts (VALUES : Usize) (source : Slice U8)
    (limits : fictionet_proto_json.Limits) (doc : indexed.IndexedObject VALUES) (key : jwk.Jwk)
    (hobj : indexed.object VALUES source limits = ok (.Ok doc))
    (hkey : jwk.key_members JoseBase64Instance.codec
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source =
      ok (.Ok key)) :
    jwk.decode_jwk VALUES source limits = ok (.Ok key) := by
  unfold jwk.decode_jwk
  simp [hobj, core.result.Result.Insts.CoreOpsTry.branch, hkey]

theorem decode_public_jwk_inv (VALUES : Usize) (source : Slice U8)
    (limits : fictionet_proto_json.Limits) (key : jwk.PublicJwk)
    (accepted : jwk.decode_public_jwk VALUES source limits = ok (.Ok key)) :
    ∃ doc, indexed.object VALUES source limits = ok (.Ok doc) ∧
      jwk.public_key_members JoseBase64Instance.codec
        (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source =
        ok (.Ok key) := by
  unfold jwk.decode_public_jwk at accepted
  obtain ⟨r, run, rest⟩ := JoseIndexedObject.bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok doc =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
    exact ⟨doc, run, rest⟩

theorem decode_public_jwk_of_parts (VALUES : Usize) (source : Slice U8)
    (limits : fictionet_proto_json.Limits) (doc : indexed.IndexedObject VALUES)
    (key : jwk.PublicJwk)
    (hobj : indexed.object VALUES source limits = ok (.Ok doc))
    (hkey : jwk.public_key_members JoseBase64Instance.codec
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source =
      ok (.Ok key)) :
    jwk.decode_public_jwk VALUES source limits = ok (.Ok key) := by
  unfold jwk.decode_public_jwk
  simp [hobj, core.result.Result.Insts.CoreOpsTry.branch, hkey]

end JosePublicEffect
