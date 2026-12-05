module

public import JoseProofs.Lemmas.HeaderCodec
public import FictionetProtoJose.Groups.jwk_key_use
public import Jose.Facts.Base64
public import Jose.Spec.Rfc
public import Jose.Facts.Base64

/-!
# The translated JWK reader meets RFC 7517 and RFC 8037

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec`). The JSON
object the Rust reads through its `JsonObject` trait is described by the
RFC's `Object` and a map from the trait's handles to RFC `Value`s, as in
`JoseFieldsRfc`; base64url decoding by the RFC 7515 §2 encoding it inverts.

* `key_members_rfc`: every key `key_members` returns meets RFC 7517 §4 and
  RFC 8037 §2 JWK validation with the RFC 7515 §2 base64url
  (`RfcJwkValidation`) and duplicate refusal, its private seed included
  when present.
* `public_key_members_rfc`: every key `public_key_members` returns meets
  `RfcJwkValidation` with no private seed.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseJwkRfc

open JoseCodec JoseProtoSpec

theorem literal_use :
    (Array.to_slice (Array.make 3#usize [117#u8, 115#u8, 101#u8])).val = utf8 "use" := by decide
theorem literal_key_ops :
    (Array.to_slice (Array.make 7#usize [107#u8, 101#u8, 121#u8, 95#u8, 111#u8, 112#u8, 115#u8])).val =
      utf8 "key_ops" := by decide
theorem literal_alg :
    (Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8])).val = utf8 "alg" := by decide
theorem literal_ed25519 :
    (Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8])).val =
      utf8 "Ed25519" := by decide
theorem literal_kty :
    (Array.to_slice (Array.make 3#usize [107#u8, 116#u8, 121#u8])).val = utf8 "kty" := by decide
theorem literal_okp :
    (Array.to_slice (Array.make 3#usize [79#u8, 75#u8, 80#u8])).val = utf8 "OKP" := by decide
theorem literal_crv :
    (Array.to_slice (Array.make 3#usize [99#u8, 114#u8, 118#u8])).val = utf8 "crv" := by decide
theorem literal_x : (Array.to_slice (Array.make 1#usize [120#u8])).val = utf8 "x" := by decide
theorem literal_d : (Array.to_slice (Array.make 1#usize [100#u8])).val = utf8 "d" := by decide

/-- A `bind` that returns a value ran its first step to a value. -/
theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {v : β} (h : (m >>= f) = ok v) :
    ∃ a, m = ok a ∧ f a = ok v := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A key octet string the translated `decode_key` returns is the one whose
RFC 7515 §2 base64url the JSON string value holds. -/
theorem decode_key_sound {B J : Type} (impl : compact.Base64Url B) (jsonImpl : json.JsonObject J)
    (doc : J) (source : Slice U8) (value : Usize → Value)
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (decodes : ∀ (text output final : Slice U8) (n : Usize),
      impl.decode text output = ok (.Ok n, final) →
      ∃ raw, text.val = base64url raw ∧ n.val = raw.length ∧ raw.length ≤ output.length ∧
        final.val = raw ++ output.val.drop n.val)
    (i : Usize) (key : Array U8 32#usize)
    (accepted : jwk.decode_key impl jsonImpl doc source i = ok (.Ok key)) :
    value i = .text (base64url key.val) := by
  unfold jwk.decode_key at accepted
  simp only [lift, Array.to_slice_mut, bind_ok] at accepted
  obtain ⟨⟨outcome, text⟩, copyRun, accepted⟩ := bind_inv accepted
  cases outcome with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok written =>
    obtain ⟨textLen, _, meaning⟩ := copies _ _ _ _ copyRun
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at accepted
    by_cases full : written = jwk.ENCODED_KEY_BYTES
    · simp [full] at accepted
      have textSize : text.val.length = (43#usize : Usize).val := by
        simpa [Array.to_slice] using textLen
      have restored : (Array.from_slice (Array.repeat 43#usize 0#u8) text).val = text.val :=
        Array.from_slice_val _ _ textSize
      obtain ⟨⟨outcome', raw⟩, decodeRun, accepted⟩ := bind_inv accepted
      cases outcome' with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok n =>
        obtain ⟨octets, spelled, nLen, _, rawVal⟩ := decodes _ _ _ _ decodeRun
        by_cases size : n = jwk.PUBLIC_KEY_BYTES
        · simp [size] at accepted
          have nVal : n.val = 32 := by rw [size]; simp [jwk.PUBLIC_KEY_BYTES]
          have octetsLen : octets.length = 32 := by omega
          have rawExact : raw.val = octets := by
            rw [rawVal, nVal]
            simp [Array.to_slice]
          have rawSize : raw.val.length = (32#usize : Usize).val := by
            rw [rawExact, octetsLen]; rfl
          have keyVal : key.val = octets := by
            rw [← accepted, Array.from_slice_val _ _ rawSize, rawExact]
          have textAll : text.val.take written.val = text.val := by
            rw [full]
            apply List.take_of_length_le
            rw [textSize]
            simp [jwk.ENCODED_KEY_BYTES]
          rw [meaning, textAll, keyVal, ← spelled]
          simp [Array.to_slice, restored]
        · have sizeVal : n.val ≠ jwk.PUBLIC_KEY_BYTES.val := fun h => size (UScalar.eq_of_val_eq h)
          simp [sizeVal] at accepted
    · have fullVal : written.val ≠ jwk.ENCODED_KEY_BYTES.val := fun h => full (UScalar.eq_of_val_eq h)
      simp [fullVal] at accepted

/-- The checks `public_members` makes, read on the RFC object. -/
theorem public_members_sound {B J : Type} (impl : compact.Base64Url B)
    (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8) (members : Object)
    (value : Usize → Value) (handle : Bytes → Option Usize)
    (unique : NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = lookup fieldName members)
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (decodes : ∀ (text output final : Slice U8) (n : Usize),
      impl.decode text output = ok (.Ok n, final) →
      ∃ raw, text.val = base64url raw ∧ n.val = raw.length ∧ raw.length ≤ output.length ∧
        final.val = raw ++ output.val.drop n.val)
    (pk : jwk.PublicJwk)
    (accepted : jwk.public_members impl jsonImpl doc source = ok (.Ok pk)) :
    lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
      lookup (utf8 "kty") members = some (.text (utf8 "OKP")) ∧
      lookup (utf8 "crv") members = some (.text (utf8 "Ed25519")) ∧
      lookup (utf8 "x") members = some (.text (base64url pk.x.val)) ∧
      UseKeyOpsConsistent members := by
  have agree : JsonAgreement jsonImpl doc source members value :=
    ⟨unique, fun fieldName => ⟨_, member fieldName, found _⟩, string⟩
  have eqs := member_eq_spec jsonImpl doc source members value agree
  unfold jwk.public_members at accepted
  obtain ⟨r, keyRun, accepted⟩ := bind_inv accepted
  have keyUse : (r = .Ok () ∧ UseKeyOpsConsistent members) ∨ r = .Err .Key := by
    unfold jwk.key_use at keyRun
    simp only [lift, bind_ok, member, literal_use, literal_key_ops] at keyRun
    unfold UseKeyOpsConsistent
    rw [← found, ← found]
    cases hu : handle (utf8 "use") <;> cases hk : handle (utf8 "key_ops") <;>
      simp [hu, hk] at keyRun <;> simp [← keyRun]
  rcases keyUse with ⟨rfl, consistent⟩ | rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, eqs, literal_alg,
      literal_ed25519, literal_kty, literal_okp, literal_crv, literal_x, member] at accepted
    by_cases alg : lookup (utf8 "alg") members = some (.text (utf8 "Ed25519"))
    swap
    · simp [alg] at accepted
    by_cases kty : lookup (utf8 "kty") members = some (.text (utf8 "OKP"))
    swap
    · simp [alg, kty] at accepted
    by_cases crv : lookup (utf8 "crv") members = some (.text (utf8 "Ed25519"))
    swap
    · simp [alg, kty, crv] at accepted
    simp only [alg, kty, crv, decide_true, ↓reduceIte] at accepted
    cases hx : handle (utf8 "x") with
    | none => simp [hx] at accepted
    | some i =>
      simp only [hx] at accepted
      obtain ⟨r1, decodeRun, accepted⟩ := bind_inv accepted
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok k =>
        simp at accepted
        have spelled := decode_key_sound impl jsonImpl doc source value copies decodes i k decodeRun
        refine ⟨alg, kty, crv, ?_, consistent⟩
        rw [← found, hx]
        simp [spelled, ← accepted]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted

private theorem okp_of_sound {members : Object} {publicKey : Bytes} {seed : Option Bytes}
    (unique : NamesUnique members)
    (facts : lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
      lookup (utf8 "kty") members = some (.text (utf8 "OKP")) ∧
      lookup (utf8 "crv") members = some (.text (utf8 "Ed25519")) ∧
      lookup (utf8 "x") members = some (.text (base64url publicKey)) ∧
      UseKeyOpsConsistent members)
    (size : publicKey.length = 32)
    (private' : match seed with
      | none => lookup (utf8 "d") members = none
      | some d => d.length = 32 ∧ lookup (utf8 "d") members = some (.text (base64url d))) :
    JwkValidation .reject base64url members publicKey seed := by
  obtain ⟨alg, kty, crv, x, consistent⟩ := facts
  exact ⟨members, profile_resolves_unique unique, unique, kty, crv, Or.inr ⟨_, alg⟩, size, x,
    consistent, private'⟩

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2. For a JSON object view
whose member lookups, string comparisons and string copies are those of the
RFC object `members`, which has unique names, and a base64url decoder that
returns only the octets whose RFC 7515 §2 encoding it read, every key the
translated `key_members` returns meets JWK validation with duplicate
refusal: an Ed25519 OKP key whose `x`, and `d` when present, are the
base64url of its 32-octet public key and seed. -/
theorem key_members_rfc {B J : Type}
    (impl : compact.Base64Url B) (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (decodes : ∀ (text output final : Slice U8) (n : Usize),
      impl.decode text output = ok (.Ok n, final) →
      ∃ raw, text.val = JoseProtoSpec.base64url raw ∧ n.val = raw.length ∧ raw.length ≤ output.length ∧
        final.val = raw ++ output.val.drop n.val)
    (key : jwk.Jwk) (accepted : jwk.key_members impl jsonImpl doc source = ok (.Ok key)) :
    JoseProtoSpec.RfcJwkValidation .reject members key.public.x.val (key.d.map (·.val)) := by
  unfold JoseProtoSpec.RfcJwkValidation
  unfold jwk.key_members at accepted
  obtain ⟨r, publicRun, accepted⟩ := bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok pk =>
    have facts := public_members_sound impl jsonImpl doc source members value handle unique member
      found string copies decodes pk publicRun
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, member, literal_d] at accepted
    cases hd : handle (utf8 "d") with
    | none =>
      simp only [hd] at accepted
      simp only [ok.injEq, core.result.Result.Ok.injEq] at accepted
      subst accepted
      refine okp_of_sound unique facts (by simp) ?_
      simp [← found, hd]
    | some i =>
      simp only [hd] at accepted
      obtain ⟨r1, decodeRun, accepted⟩ := bind_inv accepted
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok k =>
        simp at accepted
        subst accepted
        have spelled := decode_key_sound impl jsonImpl doc source value copies decodes i k decodeRun
        refine okp_of_sound unique facts (by simp) ⟨by simp, ?_⟩
        rw [← found, hd]
        simp [spelled]

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2. Under the same JSON and
base64url descriptions, every key the translated `public_key_members`
returns meets JWK validation with duplicate refusal and no private seed. -/
theorem public_key_members_rfc {B J : Type}
    (impl : compact.Base64Url B) (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (decodes : ∀ (text output final : Slice U8) (n : Usize),
      impl.decode text output = ok (.Ok n, final) →
      ∃ raw, text.val = JoseProtoSpec.base64url raw ∧ n.val = raw.length ∧ raw.length ≤ output.length ∧
        final.val = raw ++ output.val.drop n.val)
    (key : jwk.PublicJwk)
    (accepted : jwk.public_key_members impl jsonImpl doc source = ok (.Ok key)) :
    JoseProtoSpec.RfcJwkValidation .reject members key.x.val none := by
  unfold JoseProtoSpec.RfcJwkValidation
  unfold jwk.public_key_members at accepted
  simp only [lift, bind_ok, member, literal_d] at accepted
  cases hd : handle (utf8 "d") with
  | none =>
    simp only [hd] at accepted
    have facts := public_members_sound impl jsonImpl doc source members value handle unique member
      found string copies decodes key accepted
    refine okp_of_sound unique facts (by simp) ?_
    simp [← found, hd]
  | some i => simp [hd] at accepted

end JoseJwkRfc
