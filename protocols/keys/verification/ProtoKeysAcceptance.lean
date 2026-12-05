import RfcAcceptance
import KeysProofs.Lemmas.Checks
import Keys.Facts.Core
import KeysProofs.Top.Parse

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
  (pin := 5259424218584731432)

/-- The contents of the RFC 5480 secp256r1 identifier. -/
def p256 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]

#rfc_acceptance KeysChecks.named_curve_rfc
  (witness := ⟨p256, 0#usize, by have := usize_max_ge; simp [p256]; omega, trivial⟩)
  (mutant keys.Frame.is_oid := fun _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨f, _, h, _⟩ := claim [] 0#usize (Nat.zero_le _)
    exact absurd (h.mp rfl) (by decide +kernel))
  (pin := 10172630863814393206)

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
  (pin := 18250843890011592790)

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
  (pin := 13605973901002659718)

/-- A compressed P-256 point: the form octet 2 and one coordinate. -/
def compressed : List UInt8 := 2 :: List.replicate 32 0

theorem compressed_bits_whole : (compressed.flatMap Asn1Spec.octetBits).length % 8 = 0 := by
  rw [KeysChecks.octetBits_length]
  simp [compressed]

#rfc_acceptance KeysChecks.ec_point_compressed_rfc
  (witness := ⟨0 :: compressed, compressed.flatMap Asn1Spec.octetBits, .p256, 32#usize, 0#usize,
    by have := usize_max_ge; simp [compressed]; omega, by simp [Keys.Curve.fieldBytes],
    octets_bits compressed,
    ⟨2, List.replicate 32 0, KeysChecks.bitsToBytes_octets _, Or.inl rfl⟩,
    compressed_bits_whole,
    ⟨2, List.replicate 32 0, KeysChecks.bitsToBytes_octets _,
      Or.inr ⟨Or.inl rfl, by simp [Keys.Curve.fieldBytes]⟩⟩, trivial⟩)
  (mutant keys.point_length := fun _ _ => ok (.Err .Bits))
  (refutes := fun claim => by
    obtain ⟨f, _, _, h⟩ := claim (0 :: compressed) (compressed.flatMap Asn1Spec.octetBits) .p256
      32#usize 0#usize (by have := usize_max_ge; simp [compressed]; omega)
      (by simp [Keys.Curve.fieldBytes]) (octets_bits compressed)
      ⟨2, List.replicate 32 0, KeysChecks.bitsToBytes_octets _, Or.inl rfl⟩
      (compressed_bits_whole)
      ⟨2, List.replicate 32 0, KeysChecks.bitsToBytes_octets _,
        Or.inr ⟨Or.inl rfl, by simp [Keys.Curve.fieldBytes]⟩⟩
    simp at h)
  (pin := 13775520381794770002)

theorem version_node (a : UInt8) (h : a.toNat < 128) :
    Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) [a]) a.toNat :=
  ⟨[a], rfl, ⟨by simp, fun _ _ _ he => by simp at he⟩, by
    simp [Asn1Spec.twosComplement, Asn1Spec.bigEndian]; omega⟩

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
  (pin := 5525719598971064472)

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
  (pin := 4503523708380796682)


/-! ## The parser, event by event (`KeysParse`) -/

/-- A run whose every step keeps an accepted state accepted. -/
theorem fold_const {F : core.result.Result Unit keys.Error × keys.Get →
      fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8 →
      Result (core.result.Result Unit keys.Error × keys.Get)}
    (hF : ∀ g e, F (.Ok (), g) e = ok (.Ok (), g)) :
    ∀ (l : List (fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8)) (g : keys.Get),
      l.foldlM F (.Ok (), g) = ok (.Ok (), g)
  | [], _ => rfl
  | e :: l, g => by simp [List.foldlM, hF, fold_const hF l g]

/-- A header with the tag `t`. -/
def hdr (t : fictionet_proto_asn1.asn1.Tag) : fictionet_proto_asn1.asn1.Header := ⟨t, .Indefinite⟩

/-- An empty span. -/
def sp0 : fictionet_codec.parse.Span := ⟨0#usize, 0#usize⟩

#rfc_acceptance KeysParse.curve_private_key_rfc
  (witness := ⟨.ed25519, seed, hdr ⟨.Universal, false, 4#u32⟩, sp0, sp0, sp0, ⟨.Universal, false, 4#u32⟩,
    rfl, by have := usize_max_ge; simp [seed]; omega, (KeysParse.get_new _).choose,
    (KeysParse.get_new _).choose_spec.1, trivial⟩)
  (mutant keys.Get.event := fun g _ _ => ok (.Ok (.More (.Contents ⟨0#usize, 0#usize⟩)), g))
  (refutes := fun claim => by
    obtain ⟨g0, hg0, -⟩ := KeysParse.get_new .Ed25519PrivateKey
    obtain ⟨r, g, hrun, hiff⟩ := claim .ed25519 [] (hdr ⟨.Universal, false, 4#u32⟩) sp0 sp0 sp0
      ⟨.Universal, false, 4#u32⟩ rfl (by simp) g0 hg0
    rw [fold_const] at hrun
    · simp only [ok.injEq, Prod.mk.injEq] at hrun
      have := hiff.mp hrun.1.symm .privateKeyLength
      simp [Keys.CurveKeyMust, Keys.CurveAlg.keyLength] at this
    · intro g e; simp)
  (pin := 15099421826613985488)

/-- The RFC 8410 Section 10.3 example private key: `04 20` and the seed. -/
def edKey : List UInt8 := 0x04 :: 0x20 :: seed

#rfc_acceptance KeysParse.one_asymmetric_key_rfc
  (witness := ⟨hdr ⟨.Universal, true, 16#u32⟩, hdr ⟨.Universal, false, 2#u32⟩, hdr ⟨.Universal, true, 16#u32⟩,
    hdr ⟨.Universal, false, 6#u32⟩, hdr ⟨.Universal, false, 4#u32⟩, hdr ⟨.ContextSpecific, false, 1#u32⟩,
    sp0, [0], ed25519, edKey, [], none, false, 0, Keys.oidEd25519, [], rfl, rfl, rfl, rfl, rfl, rfl,
    version_node 0 (by decide), ed25519_node, fun _ h => by simp at h, fun _ h => by simp at h,
    fun h => by simp at h, by decide, by decide,
    by have := usize_max_ge; simp; omega, by have := usize_max_ge; simp [ed25519]; omega,
    by have := usize_max_ge; simp [edKey, seed]; omega, by simp,
    fun _ h => by simp at h, (KeysParse.get_new _).choose, (KeysParse.get_new _).choose_spec.1, trivial⟩)
  (mutant keys.Get.event := fun g _ _ => ok (.Ok (.More (.Contents ⟨0#usize, 0#usize⟩)), g))
  (refutes := fun claim => by
    obtain ⟨g0, hg0, -⟩ := KeysParse.get_new .PrivateKeyInfo
    obtain ⟨r, g, hrun, hiff⟩ := claim (hdr ⟨.Universal, true, 16#u32⟩) (hdr ⟨.Universal, false, 2#u32⟩)
      (hdr ⟨.Universal, true, 16#u32⟩) (hdr ⟨.Universal, false, 6#u32⟩) (hdr ⟨.Universal, false, 4#u32⟩)
      (hdr ⟨.ContextSpecific, false, 1#u32⟩) sp0 [0] ed25519 edKey (0 :: edPublic) none true 0
      Keys.oidEd25519 (edPublic.flatMap Asn1Spec.octetBits) rfl rfl rfl rfl rfl rfl
      (version_node 0 (by decide)) ed25519_node (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ => octets_bits_tagged .contextSpecific 1 edPublic) (by decide) (by decide)
      (by have := usize_max_ge; simp; omega) (by have := usize_max_ge; simp [ed25519]; omega)
      (by have := usize_max_ge; simp [edKey, seed]; omega) (by have := usize_max_ge; simp [edPublic]; omega)
      (fun _ h => by simp at h) g0 hg0
    rw [fold_const] at hrun
    · simp only [ok.injEq, Prod.mk.injEq] at hrun
      have := (hiff.mp hrun.1.symm).1
      exact this ((KeysChecks.oak_version_mismatch _ _).mpr ⟨rfl, by simp⟩)
    · intro g e; simp)
  (pin := 13654605713286441296)
/-- A P-256 private key of 32 octets. -/
def ecPriv : List UInt8 := List.replicate 32 7

#rfc_acceptance KeysParse.ec_private_key_rfc
  (witness := ⟨hdr ⟨.Universal, true, 16#u32⟩, hdr ⟨.Universal, false, 2#u32⟩, hdr ⟨.Universal, false, 4#u32⟩,
    sp0, [1], ecPriv, [], some (hdr ⟨.ContextSpecific, true, 0#u32⟩, hdr ⟨.Universal, false, 6#u32⟩, p256), none,
    1, [], Keys.standardKeyMath, rfl, rfl, rfl, fun _ h => by cases h; exact ⟨rfl, rfl⟩,
    fun _ h => by simp at h, version_node 1 (by decide), fun h => absurd rfl h,
    by have := usize_max_ge; simp; omega, by have := usize_max_ge; simp [ecPriv]; omega, by simp,
    fun _ h => by cases h; have := usize_max_ge; simp [p256]; omega,
    (KeysParse.get_new _).choose, (KeysParse.get_new _).choose_spec.1, trivial⟩)
  (mutant keys.Get.event := fun g _ _ => ok (.Ok (.More (.Contents ⟨0#usize, 0#usize⟩)), g))
  (refutes := fun claim => by
    obtain ⟨g0, hg0, -⟩ := KeysParse.get_new .EcPrivateKey
    obtain ⟨r, g, hrun, hiff⟩ := claim (hdr ⟨.Universal, true, 16#u32⟩) (hdr ⟨.Universal, false, 2#u32⟩)
      (hdr ⟨.Universal, false, 4#u32⟩) sp0 [2] ecPriv [] none none 2 [] Keys.standardKeyMath rfl rfl rfl
      (fun _ h => by simp at h) (fun _ h => by simp at h) (version_node 2 (by decide)) (fun h => absurd rfl h)
      (by have := usize_max_ge; simp; omega) (by have := usize_max_ge; simp [ecPriv]; omega) (by simp)
      (fun _ h => by simp at h) g0 hg0
    rw [fold_const] at hrun
    · simp only [ok.injEq, Prod.mk.injEq] at hrun
      have := (hiff.mp hrun.1.symm).1 .unsupportedVersion
      simp [Keys.EcKeyMust] at this
    · intro g e; simp)
  (pin := 13598445304191219669)

/-- A two-prime RSAPrivateKey of version `v` whose INTEGERs are all 1. -/
def rsaOnes (v : Int) : Keys.RsaPrivateKey := ⟨v, 1, 1, 1, 1, 1, 1, 1, 1, none⟩

/-- Eight INTEGERs with the contents `01`. -/
def ones : List (fictionet_proto_asn1.asn1.Header × List UInt8) :=
  List.replicate 8 (hdr ⟨.Universal, false, 2#u32⟩, [1])

theorem ones_shape (v : Int) : List.Forall₂ (fun (it : fictionet_proto_asn1.asn1.Header × List UInt8) (i : Int) =>
    it.1.tag = ({ «class» := .Universal, constructed := false, number := 2#u32 } : fictionet_proto_asn1.asn1.Tag) ∧
    Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ones
    [(rsaOnes v).modulus, (rsaOnes v).publicExponent, (rsaOnes v).privateExponent, (rsaOnes v).prime1,
      (rsaOnes v).prime2, (rsaOnes v).exponent1, (rsaOnes v).exponent2, (rsaOnes v).coefficient] := by
  have h1 : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) [1]) 1 := version_node 1 (by decide)
  have hl : [(1 : UInt8)].length ≤ Usize.max := by have := usize_max_ge; simp; omega
  simp only [ones, rsaOnes, List.replicate]
  repeat (first | exact .nil | refine .cons ⟨rfl, h1, hl⟩ ?_)

#rfc_acceptance KeysParse.rsa_versions_rfc
  (witness := ⟨hdr ⟨.Universal, true, 16#u32⟩, hdr ⟨.Universal, false, 2#u32⟩, sp0, [0], ones, none, rsaOnes 0,
    rfl, rfl, version_node 0 (by decide), by have := usize_max_ge; simp; omega, ones_shape 0, trivial,
    (KeysParse.get_new _).choose, (KeysParse.get_new _).choose_spec.1, trivial⟩)
  (mutant keys.Get.event := fun g _ _ => ok (.Ok (.More (.Contents ⟨0#usize, 0#usize⟩)), g))
  (refutes := fun claim => by
    obtain ⟨g0, hg0, -⟩ := KeysParse.get_new .RsaPrivateKey
    obtain ⟨r, g, hrun, hiff, -⟩ := claim (hdr ⟨.Universal, true, 16#u32⟩) (hdr ⟨.Universal, false, 2#u32⟩) sp0
      [2] ones none (rsaOnes 2) rfl rfl (version_node 2 (by decide)) (by have := usize_max_ge; simp; omega)
      (ones_shape 2) trivial g0 hg0
    rw [fold_const] at hrun
    · simp only [ok.injEq, Prod.mk.injEq] at hrun
      have := (hiff.mp hrun.1.symm).1 .unsupportedVersion
      simp [Keys.RsaKeyMust, rsaOnes] at this
    · intro g e; simp)
  (pin := 13083430515879806446)

#rfc_coverage (spec := Keys.Spec.ProtoSpec)
  Keys.CurveKeyMust => KeysParse.curve_private_key_rfc
  Keys.CurvePublicMust => KeysParse.one_asymmetric_key_rfc
  Keys.EcPointLengthOk => KeysParse.one_asymmetric_key_rfc
  Keys.EcPointPrefixOk => KeysParse.one_asymmetric_key_rfc
  Keys.EcPublicMust => KeysParse.one_asymmetric_key_rfc
  Keys.RsaKeyMust => KeysParse.rsa_versions_rfc
  Keys.AlgIdTlv => not covered
  Keys.AlgMay => KeysParse.one_asymmetric_key_rfc
  Keys.AlgMust => not covered
  Keys.AttributeTlv => not covered
  Keys.AttributesTlv => not covered
  Keys.AttrsEquiv => not covered
  Keys.CurvePublicMay => not covered
  Keys.EcAffineValid => not covered
  Keys.EcInnerDer => not covered
  Keys.EcKeyMay => not covered
  Keys.EcKeyMust => KeysParse.ec_private_key_rfc
  Keys.EcKeyReceiver => not covered
  Keys.EcPointCompressed => KeysChecks.ec_point_compressed_rfc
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
  Keys.OtherNamedCurve => KeysParse.one_asymmetric_key_rfc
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
  Keys.RsaKeyMay => KeysParse.rsa_versions_rfc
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
