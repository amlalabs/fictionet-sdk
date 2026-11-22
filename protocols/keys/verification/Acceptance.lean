import RfcAcceptance
import KeysChecks

/-! # RFC acceptance: private keys

The top theorems of `protocols/keys` (`KeysChecks`), each checked against
the private-key spec (`rfc/keys`, `KeysProtoSpec`) and `rfc/asn1`, and the
coverage of the spec's rules. Each mutant gives a wrong answer that the
spec rules out on one concrete value. See `core/verification/README.md`,
"The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_keys

namespace KeysAcceptance

/-- The Ed25519 seed of the RFC 8410 Section 10.3 example private key. -/
def seed : List UInt8 :=
  [0xD4, 0xEE, 0x72, 0xDB, 0xF9, 0x13, 0x58, 0x4A, 0xD5, 0xB6, 0xD8, 0xF1, 0xF7, 0x69, 0xF8, 0xAD,
   0x3A, 0xFE, 0x7C, 0x28, 0xCB, 0xF1, 0xD4, 0xFB, 0xE0, 0x97, 0xA8, 0x8F, 0x44, 0x75, 0x58, 0x42]

theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  have h := Usize.max_succ_eq_pow
  rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] at h <;> omega

#rfc_acceptance KeysChecks.ed25519_private_key_rfc
  (witness := ⟨seed, 0#usize, by have := usize_max_ge; simp [seed]; omega, trivial⟩)
  (mutant keys.Frame.finish := fun _ => ok (.Ok ()))
  (refutes := fun claim => by
    obtain ⟨f, _, _, h⟩ := claim [] 0#usize (Nat.zero_le _)
    have := h.mpr (by simp [Keys.CurveKeyMust, Keys.CurveAlg.keyLength])
    simp at this)
  (pin := 9846519143950382028)

#rfc_coverage (spec := KeysProtoSpec)
  Keys.CurveKeyMust => KeysChecks.ed25519_private_key_rfc
  Keys.AlgIdTlv => not covered
  Keys.AlgMay => not covered
  Keys.AlgMust => not covered
  Keys.AttributeTlv => not covered
  Keys.AttributesTlv => not covered
  Keys.AttrsEquiv => not covered
  Keys.CurvePublicMay => not covered
  Keys.CurvePublicMust => not covered
  Keys.EcAffineValid => not covered
  Keys.EcInnerDer => not covered
  Keys.EcKeyMay => not covered
  Keys.EcKeyMust => not covered
  Keys.EcKeyReceiver => not covered
  Keys.EcPointCompressed => not covered
  Keys.EcPointEncoding => not covered
  Keys.EcPointLengthOk => not covered
  Keys.EcPointPrefixOk => not covered
  Keys.EcPrivateKeyTlv => not covered
  Keys.EcPublicMay => not covered
  Keys.EcPublicMust => not covered
  Keys.EcRecommended => not covered
  Keys.EncryptedGenerated => not covered
  Keys.EncryptedHolds => not covered
  Keys.EncryptedPlaintextRecommended => not covered
  Keys.EncryptedRecommended => not covered
  Keys.EpkiReceiver => not covered
  Keys.EpkiTlv => not covered
  Keys.HashParamsOk => not covered
  Keys.HashParamsRecommended => not covered
  Keys.HashSame => not covered
  Keys.LayerMay => not covered
  Keys.LayerMust => not covered
  Keys.MaterialOf => not covered
  Keys.Mgf1HashOf => not covered
  Keys.MgfSame => not covered
  Keys.NamedCurveParams => not covered
  Keys.NamedCurvesDiffer => not covered
  Keys.OakGeneratorRules => not covered
  Keys.OakMay => not covered
  Keys.OakMust => not covered
  Keys.OakReceiver => not covered
  Keys.OakRecommended => not covered
  Keys.OakTlv => not covered
  Keys.OtherNamedCurve => not covered
  Keys.OtherPrimeTlv => not covered
  Keys.PackageReceiver => not covered
  Keys.PackageRecommended => not covered
  Keys.PackageTlv => not covered
  Keys.Pkcs8MediaType => not covered
  Keys.PssMay => not covered
  Keys.PssMust => not covered
  Keys.PssParamsAllow => not covered
  Keys.PssParamsTlv => not covered
  Keys.PssRecommended => not covered
  Keys.RsaKeyMay => not covered
  Keys.RsaKeyMust => not covered
  Keys.RsaPrivateKeyTlv => not covered
  Keys.RsaPubField => not covered
  Keys.RsaPubOfBits => not covered
  Keys.RsaPublicKeyTlv => not covered
  Keys.RsaPublicMath => not covered
  Keys.ecPointIsValid => not covered
  Keys.generatorMayTrigger => not covered
  Keys.keyPairMatches => not covered
  Keys.Format.Acceptable => not covered
  Keys.Format.Generated => not covered
  Keys.Format.Valid => not covered
  Keys.Format.denotes => not covered
  Keys.Format.equiv => not covered
  Keys.Format.generatorRules => not covered
  Keys.Format.may => not covered
  Keys.Format.must => not covered
  Keys.KeyMaterial.Permits => not covered
  Keys.KeyMath.ecPointValid => not covered
  Keys.KeyMath.pairMatches => not covered
  Keys.OneAsymmetricKey.Equiv => not covered
  Keys.RsaPrivateKey.MathValid => not covered
  Keys.RsaPublicKey.MathValid => not covered

end KeysAcceptance
