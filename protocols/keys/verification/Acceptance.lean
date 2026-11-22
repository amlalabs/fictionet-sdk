import RfcAcceptance
import KeysChecks
import KeysProperties

/-! # RFC acceptance: private keys

The top theorems of `protocols/keys` (`KeysChecks`), each checked against
the private-key spec (`rfc/keys`, `KeysProtoSpec`) and `rfc/asn1`, and the
coverage of the spec's rules. Each mutant gives a wrong answer that the
spec rules out on one concrete value. See `core/verification/README.md`,
"The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_keys

set_option linter.unusedSimpArgs false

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

/-- The contents of the RFC 5480 secp256r1 identifier. -/
def p256 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]

#rfc_acceptance KeysChecks.named_curve_rfc
  (witness := ⟨p256, 0#usize, by have := usize_max_ge; simp [p256]; omega, trivial⟩)
  (mutant keys.Frame.is_oid := fun _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨f, _, h, _⟩ := claim [] 0#usize (Nat.zero_le _)
    exact absurd (h.mp rfl) (by decide +kernel))
  (pin := 11723991378957379595)

/-- The contents of the RFC 8017 rsaEncryption identifier. -/
def rsa : List UInt8 := [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]

/-- The contents of the RFC 8410 id-Ed25519 identifier. -/
def ed25519 : List UInt8 := [0x2b, 0x65, 0x70]

theorem rsa_node : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) rsa) Keys.oidRsaEncryption := by
  have hv : Keys.oidRsaEncryption.valid := by simp [Keys.oidRsaEncryption, Asn1Spec.Oid.valid]
  have hc : rsa = Keys.oidRsaEncryption.content := by decide +kernel
  rw [hc]
  exact ⟨hv, _, rfl, Keys.oidContent_content _ hv⟩

theorem ed25519_node : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) ed25519) Keys.oidEd25519 := by
  have hv : Keys.oidEd25519.valid := by simp [Keys.oidEd25519, Asn1Spec.Oid.valid]
  have hc : ed25519 = Keys.oidEd25519.content := by decide +kernel
  rw [hc]
  exact ⟨hv, _, rfl, Keys.oidContent_content _ hv⟩

#rfc_acceptance KeysChecks.algorithm_rfc
  (witness := ⟨rsa, Keys.oidRsaEncryption, 0#usize,
    by have := usize_max_ge; simp [rsa]; omega, rsa_node, trivial⟩)
  (mutant keys.Frame.is_oid := fun _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨f, _, h, _⟩ := claim ed25519 Keys.oidEd25519 0#usize
      (by have := usize_max_ge; simp [ed25519]; omega) ed25519_node
    exact absurd (h.mp rfl) (by decide))
  (pin := 6454617649927528676)

/-- BIT STRING contents with no unused bits hold the bits of their octets. -/
theorem octets_bits_tagged (c : Asn1Spec.TagClass) (n : Nat) (rest : List UInt8) :
    Asn1Spec.BitStr .der c n (.prim ⟨c, n⟩ (0 :: rest)) (rest.flatMap Asn1Spec.octetBits) :=
  .prim ⟨0, rest, rfl, by decide, fun _ => rfl, fun _ _ => by show _ % 1 = 0; exact Nat.mod_one _,
    by rw [show UInt8.toNat 0 = 0 from rfl, Nat.sub_zero, ← KeysChecks.octetBits_length,
      List.take_length],
    fun h => absurd h (by decide)⟩

/-- `octets_bits_tagged` for the universal BIT STRING tag. -/
theorem octets_bits (rest : List UInt8) :
    Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ (0 :: rest))
      (rest.flatMap Asn1Spec.octetBits) :=
  octets_bits_tagged .universal 3 rest

/-- An uncompressed P-256 point: the form octet 4 and two coordinates. -/
def point : List UInt8 := 4 :: List.replicate 64 0

theorem point_ok : ∀ e, ¬ Keys.EcPublicMust (some .p256) (point.flatMap Asn1Spec.octetBits) e := by
  have hb := KeysChecks.bitsToBytes_octets point
  have hl := KeysChecks.octetBits_length point
  intro e
  cases e <;> simp only [Keys.EcPublicMust, not_false_eq_true]
  simp only [not_or, not_exists, not_and, not_not]
  refine ⟨⟨by rw [hl]; omega, 4, List.replicate 64 0, hb, by decide⟩, fun c hc => ?_⟩
  cases hc
  exact ⟨4, List.replicate 64 0, hb, Or.inl ⟨rfl, by simp [Keys.Curve.fieldBytes]⟩⟩

#rfc_acceptance KeysChecks.ec_point_rfc
  (witness := ⟨0 :: point, point.flatMap Asn1Spec.octetBits, .p256, 32#usize, 0#usize,
    by have := usize_max_ge; simp [point]; omega, by simp [Keys.Curve.fieldBytes],
    octets_bits point, trivial⟩)
  (mutant keys.point_length := fun _ _ => ok (.Err .Bits))
  (refutes := fun claim => by
    obtain ⟨f, _, h⟩ := claim (0 :: point) (point.flatMap Asn1Spec.octetBits) .p256 32#usize
      0#usize (by have := usize_max_ge; simp [point]; omega) (by simp [Keys.Curve.fieldBytes])
      (octets_bits point)
    have := (h.mpr point_ok).2
    simp at this)
  (pin := 9743340321766148758)

/-- A frame of kind `kind` holding the spans `fields`. -/
def frame (kind : keys.Kind) (fields : List fictionet_codec.parse.Span) (h : fields.length = 10)
    (curve_len : Usize := 0#usize) : keys.Frame :=
  { result := .Ok (), out := none, kind, fields := Std.Array.make 10#usize fields h,
    next := 0#usize, slot := 0#usize, version := 0#u8, first := 0#u8, second := 0#u8,
    nonzero := false, length := 0#usize, oid := none, algorithm := 0#u8, curve_len }

/-- A one-octet span. -/
def one : fictionet_codec.parse.Span := ⟨0#usize, 1#usize⟩

/-- An RSAPrivateKey frame whose nine INTEGER fields are recorded and whose
otherPrimeInfos is absent. -/
def twoPrime : keys.Frame :=
  frame .RsaPrivateKey [one, one, one, one, one, one, one, one, one,
    fictionet_codec.parse.Span.EMPTY] rfl

/-- An empty otherPrimeInfos frame. -/
def primes : keys.Frame := frame .OtherPrimeInfos (List.replicate 10 fictionet_codec.parse.Span.EMPTY) rfl

theorem twoPrime_8 :
    keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call twoPrime 8#usize =
      ok true := by
  simp [keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call, twoPrime, frame, one,
    core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    keys.Frame.finish.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SpanBool.call_once,
    fictionet_codec.parse.Span.is_empty, fictionet_codec.parse.Span.EMPTY, Std.Array.to_slice,
    Std.Array.make_val, lift, Slice.from_val]

theorem twoPrime_9 :
    keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call twoPrime 9#usize =
      ok false := by
  simp [keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call, twoPrime, frame, one,
    core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    keys.Frame.finish.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SpanBool.call_once,
    fictionet_codec.parse.Span.is_empty, fictionet_codec.parse.Span.EMPTY, Std.Array.to_slice,
    Std.Array.make_val, lift, Slice.from_val]

/-- A two-prime key of version `v`. -/
def rsaKey (v : Int) : Keys.RsaPrivateKey := ⟨v, 0, 0, 0, 0, 0, 0, 0, 0, none⟩

theorem version_node (a : UInt8) (h : a.toNat < 128) :
    Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) [a]) a.toNat :=
  ⟨[a], rfl, ⟨by simp, fun _ _ _ he => by simp at he⟩, by
    simp [Asn1Spec.twosComplement, Asn1Spec.bigEndian]; omega⟩

#rfc_acceptance KeysChecks.rsa_versions_rfc
  (witness := ⟨rsaKey 0, [0], twoPrime, primes, 0#usize, false,
    by have := usize_max_ge; simp; omega, version_node 0 (by decide), rfl, twoPrime_8, twoPrime_9,
    by simp [rsaKey], rfl, fun _ h => by simp [rsaKey] at h, trivial⟩)
  (mutant keys.Frame.finish := fun _ => ok (.Ok ()))
  (refutes := fun claim => by
    obtain ⟨f, _, h⟩ := claim (rsaKey 2) [2] twoPrime primes 0#usize false
      (by have := usize_max_ge; simp; omega) (version_node 2 (by decide)) rfl twoPrime_8
      twoPrime_9 (by simp [rsaKey]) rfl (fun _ h => by simp [rsaKey] at h)
    have := h.mp ⟨rfl, rfl, fun _ => rfl⟩ .unsupportedVersion
    simp [Keys.RsaKeyMust, rsaKey] at this)
  (pin := 10111003751752182628)

#rfc_acceptance KeysChecks.ec_public_key_rfc
  (witness := ⟨0 :: point, point.flatMap Asn1Spec.octetBits, .p256, 32#usize, 0#usize,
    by have := usize_max_ge; simp [point]; omega, by simp [Keys.Curve.fieldBytes],
    octets_bits_tagged .contextSpecific 1 point, trivial⟩)
  (mutant keys.public_key_check := fun _ _ _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨f, _, h⟩ := claim (0 :: point) (point.flatMap Asn1Spec.octetBits) .p256 32#usize
      0#usize (by have := usize_max_ge; simp [point]; omega) (by simp [Keys.Curve.fieldBytes])
      (octets_bits_tagged .contextSpecific 1 point)
    have := (h.mpr point_ok).2
    simp at this)
  (pin := 16539048109731605843)

/-- The Ed25519 public key of the RFC 8410 Section 10.3 example. -/
def edPublic : List UInt8 :=
  [0x19, 0xbf, 0x44, 0x09, 0x69, 0x84, 0xcd, 0xfe, 0x85, 0x41, 0xba, 0xc1, 0x67, 0xdc, 0x3b, 0x96,
   0xc8, 0x50, 0x86, 0xaa, 0x30, 0xb6, 0xb6, 0xcb, 0x0c, 0x5c, 0x38, 0xad, 0x70, 0x31, 0x66, 0xe1]

theorem edPublic_ok : ∀ e, ¬ Keys.CurvePublicMust .ed25519 (edPublic.flatMap Asn1Spec.octetBits) e := by
  have hl := KeysChecks.octetBits_length edPublic
  have h32 : edPublic.length = 32 := rfl
  intro e
  cases e <;> simp only [Keys.CurvePublicMust, Keys.CurveAlg.publicKeyLength, hl, h32,
    not_false_eq_true, ne_eq, not_true_eq_false, not_not]

#rfc_acceptance KeysChecks.ed25519_public_key_rfc
  (witness := ⟨0 :: edPublic, edPublic.flatMap Asn1Spec.octetBits, 0#usize, 0#usize,
    by have := usize_max_ge; simp [edPublic]; omega,
    octets_bits_tagged .contextSpecific 1 edPublic, trivial⟩)
  (mutant keys.public_key_check := fun _ _ _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨f, _, h⟩ := claim (0 :: edPublic) (edPublic.flatMap Asn1Spec.octetBits) 0#usize
      0#usize (by have := usize_max_ge; simp [edPublic]; omega)
      (octets_bits_tagged .contextSpecific 1 edPublic)
    have := (h.mpr edPublic_ok).2
    simp at this)
  (pin := 7864332954801977299)

/-- A frame field query, evaluated. -/
macro "field_call" : tactic => `(tactic| simp [keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call,
    frame, one, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    keys.Frame.finish.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SpanBool.call_once,
    fictionet_codec.parse.Span.is_empty, fictionet_codec.parse.Span.EMPTY, Std.Array.to_slice,
    Std.Array.make_val, lift, Slice.from_val])

/-- A OneAsymmetricKey frame whose version, algorithm and privateKey are
recorded, with no publicKey. -/
def v1Frame : keys.Frame :=
  frame .PrivateKeyInfo [one, one, one, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY] rfl

/-- The same with a publicKey. -/
def v2Frame : keys.Frame :=
  frame .PrivateKeyInfo [one, one, one, fictionet_codec.parse.Span.EMPTY, one,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY] rfl

/-- An Ed25519 OneAsymmetricKey of version `v`, with the publicKey `pub`. -/
def oak (v : Int) (pub : Option (List Bool)) : Keys.RawOak :=
  ⟨v, ⟨Keys.oidEd25519, none⟩, [], none, pub, []⟩

#rfc_acceptance KeysChecks.oak_version_rfc
  (witness := ⟨.der, oak 0 none, [0], v1Frame, 0#usize, false,
    by have := usize_max_ge; simp; omega, version_node 0 (by decide), rfl,
    by simp [v1Frame]; field_call, by simp [v1Frame]; field_call, by simp [oak], trivial⟩)
  (mutant keys.Frame.finish := fun _ => ok (.Ok ()))
  (refutes := fun claim => by
    obtain ⟨f, _, h⟩ := claim .der (oak 0 (some [])) [0] v2Frame 0#usize true
      (by have := usize_max_ge; simp; omega) (version_node 0 (by decide)) rfl
      (by simp [v2Frame]; field_call) (by simp [v2Frame]; field_call) (by simp [oak])
    have := (h.mp ⟨rfl, rfl⟩).2
    exact this ((KeysChecks.oak_version_mismatch _ _).mpr ⟨by simp [oak], by simp [oak]⟩))
  (pin := 2229796020376402975)

/-- The span of a 34-octet TLV. -/
def tlv34 : fictionet_codec.parse.Span := ⟨0#usize, 34#usize⟩

/-- A stand-alone ECPrivateKey frame on P-256 with a 32-octet privateKey and
its parameters, or without them. -/
def ecFrame (params : Bool) : keys.Frame :=
  frame .EcPrivateKey [one, tlv34, if params then one else fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY, fictionet_codec.parse.Span.EMPTY,
    fictionet_codec.parse.Span.EMPTY] rfl 32#usize

/-- A P-256 ECPrivateKey with a 32-octet key, with or without parameters. -/
def ecKey (params : Bool) : Keys.EcPrivateKey :=
  ⟨1, List.replicate 32 7, if params then some (.prim ⟨.universal, 6⟩ p256) else none, none⟩

theorem tlv34_len : fictionet_codec.parse.Span.len tlv34 = ok 34#usize := by
  simp only [fictionet_codec.parse.Span.len, tlv34]
  congr 1
  apply UScalar.eq_of_val_eq
  have hmax := usize_max_ge
  have hpow := Usize.max_succ_eq_pow
  change (BitVec.ofNat _ (max 0 ((34#usize).val - (0#usize).val))).toNat = (34#usize).val
  rw [BitVec.toNat_ofNat]
  simp only [Nat.zero_max]
  simp
  apply Nat.mod_eq_of_lt
  omega

#rfc_acceptance KeysChecks.ec_private_key_rfc
  (witness := ⟨ecKey true, ecFrame true, true, tlv34, 34#usize, rfl, by simp [ecFrame]; field_call,
    by simp [ecKey], by simp [ecFrame, frame], tlv34_len, by simp [ecKey],
    fun _ => ⟨.p256, by decide +kernel, by decide, rfl⟩, trivial⟩)
  (mutant keys.Frame.finish := fun _ => ok (.Ok ()))
  (refutes := fun claim => by
    have h := (claim (ecKey false) (ecFrame false) false tlv34 34#usize rfl
      (by simp [ecFrame]; field_call) (by simp [ecKey]) (by simp [ecFrame, frame]) tlv34_len
      (by simp [ecKey]) (fun h => by simp [ecKey] at h)).mp rfl
    exact h.1 (by simp [Keys.EcKeyMust, ecKey]))
  (pin := 6662333196640381473)

#rfc_coverage (spec := KeysProtoSpec)
  Keys.CurveKeyMust => KeysChecks.ed25519_private_key_rfc
  Keys.CurvePublicMust => KeysChecks.ed25519_public_key_rfc
  Keys.RsaKeyMust => KeysChecks.rsa_versions_rfc
  Keys.EcPointLengthOk => KeysChecks.ec_point_rfc
  Keys.EcPointPrefixOk => KeysChecks.ec_point_rfc
  Keys.EcPublicMust => KeysChecks.ec_point_rfc
  Keys.AlgIdTlv => not covered
  Keys.AlgMay => not covered
  Keys.AlgMust => not covered
  Keys.AttributeTlv => not covered
  Keys.AttributesTlv => not covered
  Keys.AttrsEquiv => not covered
  Keys.CurvePublicMay => not covered
  Keys.EcAffineValid => not covered
  Keys.EcInnerDer => not covered
  Keys.EcKeyMay => not covered
  Keys.EcKeyMust => not covered
  Keys.EcKeyReceiver => not covered
  Keys.EcPointCompressed => not covered
  Keys.EcPointEncoding => not covered
  Keys.EcPrivateKeyTlv => not covered
  Keys.EcPublicMay => not covered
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
