import RfcAcceptance
import JoseProofs.Top.AcceptanceHelpers
import Jose.Witnesses.ProtoSpec

/-! # JOSE compact JWS: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/jose` (`Jose.Spec.ProtoSpec`), and the coverage of the spec's codec
rules. See `core/verification/README.md`, "The RFC acceptance test".

The public functions `verify_jws`, `verify_jwt`, `decode_jwk` and
`decode_public_jwk` are stated in `JosePublicRfc` with the shipped codec and
parser (proved from `crates/protocols/json` in `JoseBase64Instance` and
`JoseIndexedParser`); their witnesses (`JosePublicExample`) are runs of the
shipped decoder on the RFC 8037 A.1 key, a JWS, a JWT and a JWK.

The base64url implementation the encoder and decoder theorems quantify
over is shown to exist by `model`, which encodes with
`JoseProtoSpec.base64url` and decodes with the RFC 4648 decoder of
`rfc/json` (`JsonProtoSpec.Base64.decodeWith .reject`). The witnesses use
an empty header and payload and a 64-octet zero signature.
-/

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseAcceptance

#rfc_acceptance JoseCodecRfc.split_rfc
  (witness := ⟨dots, 0#usize, 1#usize, trivial⟩)
  (mutant compact.Compact.split := fun _ => ok (.Err .Compact))
  (refutes := fun claim => by
    have h := (claim dots 0#usize 1#usize).mpr dots_framing_rhs
    simp at h)
  (pin := 11368618360147354964)

#rfc_acceptance JoseCodecRfc.encode_jws_rfc
  (witness := by
    exists Unit, model, model_encodes, none0, none0, room, sig0,
      (by have := wire0_fits; simp only [wire0] at this; simpa [none0] using this))
  (mutant compact.encode_jws := fun _ _ _ _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨stop, final, run, htake⟩ := claim model model_encodes none0 none0 room sig0
      (by have := wire0_fits; simp only [wire0] at this; simpa [none0] using this)
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have hc : (JoseProtoSpec.compact JoseProtoSpec.base64url none0.val none0.val
        sig0.val).length = 88 := by
      have := wire0_length
      simp only [wire0] at this
      simpa [none0] using this
    rw [← htake] at hc
    simp at hc)
  (pin := 4927039874395282595)

#rfc_acceptance JoseCodecRfc.encode_jws_creation_rfc
  (witness := by
    exists Unit, model, model_encodes, fun _ => True, JoseProtoSpec.Satisfiable.privateKey,
      hdrA4, payloadA4, roomA4, sigA4, a4_header, a4_signed, a4_fits)
  (mutant compact.encode_jws := fun _ _ _ _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨stop, final, run, creation⟩ := claim model model_encodes (fun _ => True)
      JoseProtoSpec.Satisfiable.privateKey hdrA4 payloadA4 roomA4 sigA4 a4_header a4_signed a4_fits
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact JoseProtoSpec.Satisfiable.emptyWire_fails _ _ _ _ (by simpa using creation))
  (pin := 2926072692262294114)

#rfc_acceptance JoseCodecRfc.decode_jws_rfc
  (witness := by
    exists Unit, model, model_decodes, [], [], sig0.val, wire0s, none0, none0,
      (by simp [wire0s, wire0]), (by simp [sig0]), (by simp), (by simp))
  (mutant compact.decode_jws := fun _ _ h p => ok (.Err .Compact, h, p))
  (refutes := fun claim => by
    obtain ⟨_, _, _, hres⟩ := claim model model_decodes [] [] sig0.val wire0s none0 none0
      (by simp [wire0s, wire0]) (by simp [sig0]) (by simp) (by simp)
    have run := hres.1
    simp at run)
  (pin := 8437447412990123524)

#rfc_acceptance JoseFieldsRfc.thumbprint_input_rfc
  (witness := by
    exists Unit, model, model_encodes, key0, thumb0)
  (mutant jwk.thumbprint_input := fun _ _ output => ok (.Ok (), output))
  (refutes := fun claim => by
    obtain ⟨final, run, meaning⟩ := claim model model_encodes key0 thumb0
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    have opening : (JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"").head? =
        some 123#u8 := by decide
    have first := congrArg List.head? meaning
    simp only [JoseProtoSpec.thumbprintInput, List.head?_append, opening, Option.some_or] at first
    simp [thumb0] at first)
  (pin := 17488637619573455556)

#rfc_acceptance JoseFieldsRfc.check_header_rfc
  (witness := by
    exists Unit, emptyJson, (), none0, none0, [], fun _ => .other,
      (by simp [JoseProtoSpec.NamesUnique]),
      (fun _ => ⟨none, rfl, by simp [JoseProtoSpec.lookup]⟩),
      (fun _ _ => by simp [emptyJson]))
  (mutant jwt.check_header := fun _ _ _ _ => ok (.Ok ()))
  (refutes := fun claim => by
    have h := (claim emptyJson () none0 none0 [] (fun _ => .other)
      (by simp [JoseProtoSpec.NamesUnique])
      (fun _ => ⟨none, rfl, by simp [JoseProtoSpec.lookup]⟩)
      (fun _ _ => by simp [emptyJson])).mp rfl
    simp [JoseProtoSpec.CompactHeader, JoseProtoSpec.lookup] at h)
  (pin := 16364210646821573948)

#rfc_acceptance JoseFieldsRfc.parse_claims_rfc
  (witness := by
    exists Unit, emptyJson, (), none0, [], fun _ => .other, fun _ => none,
      fun _ => json.Span.mk 0#usize 0#usize, (by simp [JoseProtoSpec.NamesUnique]), fun _ => rfl,
      (fun _ => by simp [JoseProtoSpec.lookup]), (fun _ => ⟨.Other, rfl, by simp⟩),
      (fun _ h => by simp [emptyJson] at h), fun _ => rfl, noClaims)
  (mutant jwt.parse_claims := fun _ _ _ => ok (.Err .Json))
  (refutes := fun claim => by
    have h := (claim emptyJson () none0 [] (fun _ => .other) (fun _ => none)
      (fun _ => json.Span.mk 0#usize 0#usize) (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl)
      (fun _ => by simp [JoseProtoSpec.lookup]) (fun _ => ⟨.Other, rfl, by simp⟩)
      (fun _ h => by simp [emptyJson] at h) (fun _ => rfl) noClaims).mpr
      ⟨rfl, empty_claims_grammar⟩
    simp at h)
  (pin := 15111135551712121021)

#rfc_acceptance JoseJwkRfc.key_members_rfc
  (witness := by
    exists Unit, Unit, model, jwkJson, (), none0, jwkMembers, jwkValue, jwkHandle, jwk_unique,
      fun _ => rfl, jwk_found, fun _ _ => rfl, jwk_copies, model_decodes_only,
      jwk.Jwk.mk key0 none, jwk_accepted)
  (mutant jwk.key_members := fun _ _ _ _ => ok (.Ok (jwk.Jwk.mk key0 none)))
  (refutes := fun claim => by
    have h := claim model emptyJson () none0 [] (fun _ => .other) (fun _ => none)
      (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl) (fun _ => by simp [JoseProtoSpec.lookup])
      emptyJson_string emptyJson_copies model_decodes_only (jwk.Jwk.mk key0 none) rfl
    simp [JoseProtoSpec.RfcJwkValidation, JoseProtoSpec.JwkValidation,
      JoseProtoSpec.resolveMembers, JoseProtoSpec.Ed25519Okp, JoseProtoSpec.lookup] at h)
  (pin := 7856485470769883168)

#rfc_acceptance JoseJwkRfc.public_key_members_rfc
  (witness := by
    exists Unit, Unit, model, jwkJson, (), none0, jwkMembers, jwkValue, jwkHandle, jwk_unique,
      fun _ => rfl, jwk_found, fun _ _ => rfl, jwk_copies, model_decodes_only, key0,
      jwk_public_accepted)
  (mutant jwk.public_key_members := fun _ _ _ _ => ok (.Ok key0))
  (refutes := fun claim => by
    have h := claim model emptyJson () none0 [] (fun _ => .other) (fun _ => none)
      (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl) (fun _ => by simp [JoseProtoSpec.lookup])
      emptyJson_string emptyJson_copies model_decodes_only key0 rfl
    simp [JoseProtoSpec.RfcJwkValidation, JoseProtoSpec.JwkValidation,
      JoseProtoSpec.resolveMembers, JoseProtoSpec.Ed25519Okp, JoseProtoSpec.lookup] at h)
  (pin := 15335473535199577957)

#rfc_acceptance JoseVerifyRfc.verify_compact_rfc
  (witness := by
    obtain ⟨n, final, back, run⟩ := verify_accepted
    exists Unit, Unit, Unit, Unit, model, hdrParser, edVerifier, .cofactored, model_decodes,
      model_progress, model_decodes_only, hdr_parses, ed_verifies, wire1s, typJwt, pk0, ws1, n,
      final, back, run, .acceptViolations)
  (mutant jwt.verify_compact := fun _ _ _ _ _ _ workspace => ok (.Ok 0#usize, workspace, fun w => w))
  (refutes := fun claim => by
    have h := claim model hdrParser edVerifier .cofactored model_decodes model_progress
      model_decodes_only hdr_parses ed_verifies none0 typJwt pk0 ws1 0#usize ws1 (fun w => w) rfl
      .acceptViolations
    exact compact_validation_wire_nonempty h)
  (pin := 1941278360299981404)

#rfc_acceptance JoseUriRfc.is_uri_rfc
  (witness := ⟨sColon, sColon_uri, trivial⟩)
  (mutant uri.is_uri := fun _ => ok true)
  (refutes := fun claim => uri_none0_false (claim none0 rfl))
  (pin := 1293598312096123766)

#rfc_acceptance JoseUriRfc.string_or_uri_rfc
  (witness := ⟨none0, empty_string_or_uri, trivial⟩)
  (mutant uri.string_or_uri := fun _ => ok true)
  (refutes := fun claim => uri_oneColon_false (claim oneColon rfl (by simp [oneColon])))
  (pin := 13801617386503543284)

#rfc_acceptance JoseClaimsRfc.validate_claims_rfc
  (witness := by
    exists Unit, emptyJson, (), none0, [], fun _ => .other, fun _ => none,
      fun _ => json.Span.mk 0#usize 0#usize, (by simp [JoseProtoSpec.NamesUnique]), fun _ => rfl,
      (fun _ => by simp [JoseProtoSpec.lookup]), (fun _ => ⟨.Other, rfl, by simp⟩),
      (fun _ h => by simp [emptyJson] at h), fun _ => rfl, (fun _ _ => by simp [emptyJson]),
      (fun _ _ _ _ h => by simp [emptyJson] at h), (fun _ _ _ _ h => by simp [emptyJson] at h),
      (fun _ _ wrong => by simp at wrong), (fun _ _ _ wrong => by simp at wrong),
      recipient1, none0, noClaims, none0, empty_claims_valid)
  (mutant jwt.validate_claims := fun _ _ _ _ text => ok (.Ok noClaims, text))
  (refutes := fun claim => by
    obtain ⟨claims, hg, hv⟩ :=
      claim expiredJson () none0 expiredMembers expiredValue expiredHandle
        (fun _ => json.Span.mk 0#usize 0#usize)
        (by simp [JoseProtoSpec.NamesUnique, expiredMembers])
        (fun _ => rfl) expired_found expired_kind
        (fun i h => by
          by_cases zero : i = 0#usize <;> simp [expiredJson, zero] at h)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun i ss h => by
          by_cases zero : i = 0#usize <;> simp [expiredValue, zero] at h)
        expired_orders recipient1 none0 noClaims none0 rfl
    exact expired_claims_false hg hv)
  (pin := 14407069469082640914)

#rfc_acceptance JoseClaimsRfc.validate_claims_leeway_rfc
  (witness := by
    exists Unit, emptyJson, (), none0, [], fun _ => .other, fun _ => none,
      fun _ => json.Span.mk 0#usize 0#usize, (by simp [JoseProtoSpec.NamesUnique]), fun _ => rfl,
      (fun _ => by simp [JoseProtoSpec.lookup]), (fun _ => ⟨.Other, rfl, by simp⟩),
      (fun _ h => by simp [emptyJson] at h), fun _ => rfl, (fun _ _ => by simp [emptyJson]),
      (fun _ _ _ _ h => by simp [emptyJson] at h), (fun _ _ _ _ h => by simp [emptyJson] at h),
      (fun _ _ wrong => by simp at wrong), (fun _ _ _ wrong => by simp at wrong),
      recipient1, none0, noClaims, none0, empty_claims_valid)
  (mutant jwt.validate_claims := fun _ _ _ _ text => ok (.Ok noClaims, text))
  (refutes := fun claim => by
    obtain ⟨claims, hg, hv⟩ :=
      claim expiredJson () none0 expiredMembers expiredValue expiredHandle
        (fun _ => json.Span.mk 0#usize 0#usize)
        (by simp [JoseProtoSpec.NamesUnique, expiredMembers])
        (fun _ => rfl) expired_found expired_kind
        (fun i h => by
          by_cases zero : i = 0#usize <;> simp [expiredJson, zero] at h)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun i ss h => by
          by_cases zero : i = 0#usize <;> simp [expiredValue, zero] at h)
        expired_orders recipient1 none0 noClaims none0 rfl
    exact expired_claims_leeway_false hg hv)
  (pin := 17205313881671062086)

#rfc_acceptance JoseJwtRfc.verify_compact_jwt_rfc
  (witness := by
    obtain ⟨verified, final, back, run⟩ := jwt_accepted
    exists Unit, Unit, Bool, Unit, model, jwtParser, edVerifier, .cofactored, model_decodes,
      model_progress, model_decodes_only, jwt_parses, ed_verifies, wire2s, typJwt, pk0,
      recipient1, ws1, verified, final, back, run, .acceptViolations)
  (mutant jwt.verify_compact_jwt :=
    fun _ _ _ _ _ _ _ workspace =>
      ok (.Ok (jwt.VerifiedJwt.mk 0#usize noClaims), workspace, fun w => w))
  (refutes := fun claim => by
    obtain ⟨_, hv, _⟩ :=
      claim model jwtParser edVerifier .cofactored model_decodes model_progress model_decodes_only
        jwt_parses ed_verifies none0 typJwt pk0 recipient1 ws1
        (jwt.VerifiedJwt.mk 0#usize noClaims) ws1 (fun w => w) rfl .acceptViolations
    exact jwt_validation_wire_nonempty hv)
  (pin := 11922679841473877404)

#rfc_acceptance JosePublicRfc.verify_jws_rfc
  (witness := by
    obtain ⟨n, final, back, run⟩ := JosePublicExample.jws_accepted
    exists Unit, JosePublicExample.values, JosePublicExample.exVerifier, .cofactored,
      JosePublicExample.ex_verifies, JosePublicExample.jwsSlice, JosePublicExample.exTyp,
      JosePublicExample.exKey, JosePublicExample.exWorkspace, n, final, back, run, .acceptViolations)
  (mutant jwt.verify_jws := fun _ _ _ _ _ workspace => ok (.Ok 0#usize, workspace, fun w => w))
  (refutes := fun claim => by
    have h := claim JosePublicExample.values JosePublicExample.exVerifier .cofactored
      JosePublicExample.ex_verifies none0 JosePublicExample.exTyp JosePublicExample.exKey
      JosePublicExample.exWorkspace 0#usize JosePublicExample.exWorkspace (fun w => w) rfl
      .acceptViolations
    exact compact_validation_wire_nonempty h)
  (pin := 10654621031263443642)

#rfc_acceptance JosePublicRfc.verify_jwt_rfc
  (witness := by
    obtain ⟨verified, final, back, run⟩ := JosePublicExample.jwt_accepted
    exists Unit, JosePublicExample.values, JosePublicExample.exVerifier, .cofactored,
      JosePublicExample.ex_verifies, JosePublicExample.jwtSlice, JosePublicExample.exTyp,
      JosePublicExample.exKey, JosePublicExample.exRecipient, JosePublicExample.exWorkspace,
      verified, final, back, run, .acceptViolations)
  (mutant jwt.verify_jwt := fun _ _ _ _ _ _ workspace =>
    ok (.Ok (jwt.VerifiedJwt.mk 0#usize JosePublicExample.noClaims), workspace, fun w => w))
  (refutes := fun claim => by
    obtain ⟨_, hv, _⟩ :=
      claim JosePublicExample.values JosePublicExample.exVerifier .cofactored
        JosePublicExample.ex_verifies none0 JosePublicExample.exTyp JosePublicExample.exKey
        JosePublicExample.exRecipient JosePublicExample.exWorkspace
        (jwt.VerifiedJwt.mk 0#usize JosePublicExample.noClaims) JosePublicExample.exWorkspace
        (fun w => w) rfl .acceptViolations
    exact jwt_validation_wire_nonempty hv)
  (pin := 1215306213951627069)

#rfc_acceptance JosePublicRfc.decode_jwk_rfc
  (witness := by
    obtain ⟨key, run⟩ := JosePublicExample.jwk_accepted.1
    exists JosePublicExample.values, JosePublicExample.jwkSlice, JosePublicExample.limitsJ, key, run)
  (mutant jwk.decode_jwk := fun _ _ _ =>
    ok (.Ok (jwk.Jwk.mk (jwk.PublicJwk.mk (Array.repeat 32#usize 0#u8)) none)))
  (refutes := fun claim => by
    obtain ⟨members, object, _⟩ := claim JosePublicExample.values none0 JosePublicExample.limitsJ
      (jwk.Jwk.mk (jwk.PublicJwk.mk (Array.repeat 32#usize 0#u8)) none) rfl
    exact JosePublicExample.no_empty_object members (by simpa [none0] using object))
  (pin := 13607480085297817123)

#rfc_acceptance JosePublicRfc.decode_public_jwk_rfc
  (witness := by
    obtain ⟨key, run⟩ := JosePublicExample.jwk_accepted.2
    exists JosePublicExample.values, JosePublicExample.jwkSlice, JosePublicExample.limitsJ, key, run)
  (mutant jwk.decode_public_jwk := fun _ _ _ =>
    ok (.Ok (jwk.PublicJwk.mk (Array.repeat 32#usize 0#u8))))
  (refutes := fun claim => by
    obtain ⟨members, object, _⟩ := claim JosePublicExample.values none0 JosePublicExample.limitsJ
      (jwk.PublicJwk.mk (Array.repeat 32#usize 0#u8)) rfl
    exact JosePublicExample.no_empty_object members (by simpa [none0] using object))
  (pin := 16460709506955000059)

#rfc_acceptance JoseFieldsRfc.check_header_typ_rfc
  (witness := by
    exists Unit, hdrJson, (), none0, typJwt, JoseVerifyExample.members, hdrValue, hdr_unique,
      (fun _ => ⟨_, rfl, hdr_found _⟩), (fun _ _ => rfl), rfl, hdrTyp_accepted)
  (mutant jwt.check_header := fun _ _ _ _ => ok (.Ok ()))
  (refutes := fun claim => by
    have h := claim typXJson () none0 typJwt
      [(JoseProtoSpec.utf8 "typ", .text (JoseProtoSpec.utf8 "X"))]
      (fun _ => .text (JoseProtoSpec.utf8 "X"))
      (by simp [JoseProtoSpec.NamesUnique])
      (fun fieldName => by
        by_cases h : fieldName.val = JoseProtoSpec.utf8 "typ"
        · exact ⟨some 0#usize, by simp [typXJson, h], by simp [h, JoseProtoSpec.lookup]⟩
        · have h' := Ne.symm h
          exact ⟨none, by simp [typXJson, h], by simp [h', JoseProtoSpec.lookup]⟩)
      (fun _ _ => by simp [typXJson])
      rfl rfl
    unfold JoseProtoSpec.TypRecommendation at h
    revert h
    decide)
  (pin := 1267933605137775784)

#rfc_coverage (spec := Jose.Spec.ProtoSpec, Jose.Spec.Rfc)
  JoseProtoSpec.decode64 => JosePublicRfc.verify_jws_rfc
  JoseProtoSpec.JoseObject => JosePublicRfc.decode_jwk_rfc
  JoseProtoSpec.ed25519FullyValidate => JosePublicRfc.verify_jws_rfc
  JoseProtoSpec.RfcEd25519CompactValidation => JosePublicRfc.verify_jws_rfc
  JoseProtoSpec.RfcEd25519SignedJwtValidation => JosePublicRfc.verify_jwt_rfc
  JoseProtoSpec.RfcJwkValidation => JosePublicRfc.decode_jwk_rfc
  JoseProtoSpec.CompactCreation => JoseCodecRfc.encode_jws_creation_rfc
  JoseProtoSpec.ed25519Validate => not covered
  JoseProtoSpec.RfcCompactValidation => not covered
  JoseProtoSpec.RfcSignedJwtValidation => not covered
  JoseProtoSpec.dot => JoseCodecRfc.split_rfc
  JoseProtoSpec.compact => JoseCodecRfc.encode_jws_rfc
  JoseProtoSpec.signingInput => JoseCodecRfc.decode_jws_rfc
  JoseProtoSpec.CompactValidation => JoseVerifyRfc.verify_compact_rfc
  JoseProtoSpec.CompactHeader => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.SignedJwtValidation => JoseJwtRfc.verify_compact_jwt_rfc
  JoseProtoSpec.DirectSignedJwtValidation => JoseJwtRfc.verify_compact_jwt_rfc
  JoseProtoSpec.ClaimsGrammar => JoseFieldsRfc.parse_claims_rfc
  JoseProtoSpec.ClaimsValid => JoseClaimsRfc.validate_claims_rfc
  JoseProtoSpec.JwkValidation => JoseJwkRfc.key_members_rfc
  JoseProtoSpec.thumbprintInput => JoseFieldsRfc.thumbprint_input_rfc
  JoseProtoSpec.VerifyContract => not covered
  JoseProtoSpec.CriticalRecipient => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.CriticalProducer => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.CriticalChoice.Holds => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.JwtEncodedPayload => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.OptionalClaim => JoseFieldsRfc.parse_claims_rfc
  JoseProtoSpec.Ed25519Okp => JoseJwkRfc.key_members_rfc
  JoseProtoSpec.UseKeyOpsConsistent => JoseJwkRfc.key_members_rfc
  JoseProtoSpec.NamesUnique => JosePublicRfc.decode_jwk_rfc
  JoseProtoSpec.KeyUseProducer => not covered
  JoseProtoSpec.TypRecommendation => JoseFieldsRfc.check_header_typ_rfc
  JoseProtoSpec.JwkSetValidation => not covered
  JoseProtoSpec.JwkSetEd25519Key => not covered
  JoseProtoSpec.ClaimsValidWithLeeway => JoseClaimsRfc.validate_claims_leeway_rfc
  JoseProtoSpec.DateValidWithLeeway => JoseClaimsRfc.validate_claims_leeway_rfc
  JoseProtoSpec.DirectJwtContent => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.jwtMediaType => not covered
  JoseProtoSpec.Uri3986 => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.StringOrURI => JoseUriRfc.string_or_uri_rfc
  JoseProtoSpec.Rfc3986.Uri => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Scheme => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.HierPart => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Authority => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Userinfo => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Host => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPLiteral => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPv6address => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Groups => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Leading => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Ls32 => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.H16 => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPv4address => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.DecOctet => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPvFuture => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.RegName => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.PathAbempty => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.PathAbsolute => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.PathRootless => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Segment => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.SegmentNz => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Query => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.pcharPlain => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.unreserved => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.subDelim => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.alpha => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.digit => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.hexdig => JoseUriRfc.is_uri_rfc

end JoseAcceptance
