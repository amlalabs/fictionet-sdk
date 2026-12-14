import Keys.Facts.Core.Syntax

section

namespace Keys

open Asn1Spec

/-! ## The RFC 8410 Section 10.3 private key

The first example of RFC 8410 Section 10.3: an Ed25519 PrivateKeyInfo with
no attributes and no public key,
`MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC`. -/

/-- The 32 private key octets of RFC 8410 Section 10.3. -/
def rfc8410Seed : Bytes :=
  [0xD4, 0xEE, 0x72, 0xDB, 0xF9, 0x13, 0x58, 0x4A, 0xD5, 0xB6, 0xD8, 0xF1, 0xF7, 0x69, 0xF8, 0xAD,
   0x3A, 0xFE, 0x7C, 0x28, 0xCB, 0xF1, 0xD4, 0xFB, 0xE0, 0x97, 0xA8, 0x8F, 0x44, 0x75, 0x58, 0x42]

/-- The CurvePrivateKey: an OCTET STRING holding the private key. -/
def rfc8410Inner : Bytes := [0x04, 0x20] ++ rfc8410Seed

def rfc8410InnerTree : Node := .prim ⟨.universal, 4⟩ rfc8410Seed

def rfc8410AlgTree : Node := .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 6⟩ oidEd25519.content]

def rfc8410Tree : Node :=
  .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 2⟩ [0], rfc8410AlgTree, .prim ⟨.universal, 4⟩ rfc8410Inner]

/-- The octets of the example. -/
def rfc8410Bytes : Bytes :=
  [0x30, 0x2E, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2B, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20] ++
    rfc8410Seed

def rfc8410Raw : RawOak := ⟨0, ⟨oidEd25519, none⟩, rfc8410Inner, none, none, []⟩

/-- The example's value: an Ed25519 key with these private key octets. -/
def rfc8410Key : OneAsymmetricKey := ⟨rfc8410Raw, .curve .ed25519 rfc8410Seed none⟩

theorem lengthEncodable_small {n : Nat} (h : n < 256) : LengthEncodable n := by
  unfold LengthEncodable; rw [base256_eq]; simp [h]

theorem classify_ed25519 : classify oidEd25519 = .curve .ed25519 := by decide +kernel

theorem oidEd25519_node : OidNode (.prim ⟨.universal, 6⟩ oidEd25519.content) oidEd25519 := by
  have hv : oidEd25519.valid := by simp [oidEd25519, Oid.valid]
  exact ⟨hv, _, rfl, oidContent_content _ hv⟩

theorem rfc8410_der : NodeEncodes .der rfc8410Tree rfc8410Bytes := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · simp [rfc8410Tree, rfc8410AlgTree, Node.wf, Node.wfList, Tag.univ]
  · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact LengthsOk.prim (lengthEncodable_small (by decide))
    · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
    · exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))

theorem rfc8410_encodes (r : Rules) : NodeEncodes r rfc8410Tree rfc8410Bytes := by
  cases r
  · exact rfc8410_der
  · exact nodeEncodes_der_ber rfc8410_der

theorem rfc8410Inner_encodes : NodeEncodes .ber rfc8410InnerTree rfc8410Inner := by
  apply nodeEncodes_der_ber
  refine ⟨by simp [rfc8410InnerTree, Node.wf, Tag.univ], ?_, by decide +kernel⟩
  exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))

theorem rfc8410Alg_intrinsic (r : Rules) (reg : Charsets.Iso2022.Register) :
    rfc8410AlgTree.intrinsic r reg := by
  refine ⟨?_, ?_, trivial⟩
  · simp only [rfc8410AlgTree, UniversalNode, Node.cls, Node.num, Node.tag]
    simp
    rfl
  · refine ⟨?_, trivial⟩
    simp only [UniversalNode, Node.cls, Node.num, Node.tag]
    simp only [ne_eq, not_true_eq_false, ite_false]
    exact ⟨_, oidEd25519_node⟩

theorem rfc8410_oakTlv (r : Rules) (reg : Charsets.Iso2022.Register) :
    OakTlv r reg rfc8410Tree rfc8410Raw := by
  refine ⟨_, _, _, [], rfl, ⟨[0], rfl, by simp [IntegerContentOk], by decide⟩,
    ⟨_, [], rfl, oidEd25519_node, Or.inl ⟨rfl, rfl⟩⟩, rfc8410Alg_intrinsic r reg, OctetStr.prim,
    [], [], rfl, rfl, rfl, by simp [rfc8410Raw]⟩

theorem rfc8410_material (r : Rules) : MaterialOf r rfc8410Raw (.curve .ed25519 rfc8410Seed none) :=
  ⟨classify_ed25519, ⟨_, rfc8410Inner_encodes, OctetStr.prim⟩, rfl⟩

theorem rfc8410_denotes (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (oneAsymmetricKey km reg).denotes r rfc8410Bytes rfc8410Key :=
  ⟨_, rfc8410_encodes r, rfc8410_oakTlv r reg, rfc8410_material r⟩

theorem rfc8410_oakMust (r : Rules) (e : Error) : ¬ OakMust r rfc8410Raw e := by
  unfold OakMust
  simp only [rfc8410Raw]
  rintro (⟨-, -, hp⟩ | ha | hc)
  · exact hp rfl
  · cases e <;> simp only [AlgMust] at ha
    rw [classify_ed25519] at ha
    exact ha rfl
  · rw [classify_ed25519] at hc
    simp only [LayerMust] at hc
    rcases hc with (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, key, ht, hk, hm⟩) | ⟨bits, hb, -⟩
    · exact hno ⟨_, rfc8410Inner_encodes⟩
    · exact hno ⟨_, _, rfc8410Inner_encodes, OctetStr.prim⟩
    · have := nodeEncodes_unique ht rfc8410Inner_encodes
      subst this
      have := octetStr_fun _ hk (OctetStr.prim (r := .ber))
      subst this
      cases e <;> simp only [CurveKeyMust] at hm
      exact hm (by decide)
    · cases hb

theorem rfc8410_oakMay (km : KeyMath) (r : Rules) (e : Error) : ¬ OakMay km r rfc8410Raw e := by
  unfold OakMay
  simp only [rfc8410Raw]
  rintro (ha | ⟨-, hv, -⟩ | ⟨-, hx⟩ | hc)
  · cases e <;> simp [AlgMay, classify_ed25519] at ha
  · exact hv rfl
  · exact hx rfl
  · rw [classify_ed25519] at hc
    obtain ⟨bits, t, key, hb, -⟩ := hc
    cases hb

theorem rfc8410_must_none (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) (e : Error) :
    ¬ (oneAsymmetricKey km reg).must r rfc8410Bytes e := by
  rintro (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, a, ht, ha, hm⟩)
  · exact hno ⟨_, rfc8410_encodes r⟩
  · exact hno ⟨_, _, rfc8410_encodes r, rfc8410_oakTlv r reg⟩
  · rw [nodeEncodes_unique ht (rfc8410_encodes r)] at ha
    rw [oakTlv_fun ha (rfc8410_oakTlv r reg)] at hm
    exact rfc8410_oakMust r e hm

theorem rfc8410_may_none (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) (e : Error) :
    ¬ (oneAsymmetricKey km reg).may r rfc8410Bytes e := by
  rintro ⟨t, a, ht, ha, hm⟩
  rw [nodeEncodes_unique ht (rfc8410_encodes r)] at ha
  rw [oakTlv_fun ha (rfc8410_oakTlv r reg)] at hm
  exact rfc8410_oakMay km r e hm

/-- The RFC 8410 Section 10.3 key passes every check, under DER and BER, for
every register and every presentation of the key mathematics. -/
theorem rfc8410_valid (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (oneAsymmetricKey km reg).Valid r rfc8410Bytes rfc8410Key :=
  ⟨⟨rfc8410_denotes km reg r, rfc8410_must_none km reg r⟩, rfc8410_may_none km reg r⟩

/-- A generator may write the RFC 8410 key as these octets (RFC 5958
Section 2: generators SHOULD use DER). -/
theorem rfc8410_generated (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (oneAsymmetricKey km reg).Generated r rfc8410Key rfc8410Bytes :=
  ⟨rfc8410_denotes km reg r, rfc8410_must_none km reg r,
    fun e he => absurd he (rfc8410_may_none km reg r e),
    fun bits _ _ _ _ => by simp [rfc8410Key, rfc8410Raw] at *⟩

/-- Every conforming OneAsymmetricKey receiver decodes the RFC 8410 key to
its value. -/
theorem oakReceiver_decodes_rfc8410 {km : KeyMath} {reg : Charsets.Iso2022.Register}
    {dec : Bytes → Except Error OneAsymmetricKey} (h : OakReceiver km reg dec) :
    ∃ v, dec rfc8410Bytes = .ok v ∧ OneAsymmetricKey.Equiv v rfc8410Key :=
  h.2.2.complete _ _ (rfc8410_valid km reg .ber)

/-- The decoder that rejects everything does not conform: RFC 5958
Section 2, receivers "MUST support BER". -/
theorem rejectAll_not_oakReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register) (e : Error) :
    ¬ OakReceiver km reg (fun _ => .error e) := by
  intro h
  obtain ⟨v, hv, -⟩ := oakReceiver_decodes_rfc8410 h
  cases hv

/-- A generator that writes nothing does not produce a OneAsymmetricKey: no
encoding is empty. -/
theorem empty_not_generated (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules)
    (v : OneAsymmetricKey) : ¬ (oneAsymmetricKey km reg).Generated r v [] := by
  rintro ⟨⟨t, ht, -⟩, -⟩
  cases r with
  | ber => exact berNode_ne_nil ht.2 rfl
  | der => exact berNode_ne_nil (nodeEncodes_der_ber ht).2 rfl

/-- Generated output decodes to its value: any conforming decoder that
accepts it returns an equivalent value, and one with no `may` check failing
must accept it. -/
theorem oak_generated_decodes {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {v : OneAsymmetricKey} {b : Bytes} {dec : Bytes → Except Error OneAsymmetricKey}
    (hg : (oneAsymmetricKey km reg).Generated r v b) (hd : (oneAsymmetricKey km reg).Decoder r dec) :
    (∀ v', dec b = .ok v' → OneAsymmetricKey.Equiv v' v) ∧
    ((∀ e, ¬ (oneAsymmetricKey km reg).may r b e) →
      ∃ v', dec b = .ok v' ∧ OneAsymmetricKey.Equiv v' v) := by
  refine ⟨fun v' hv' => ?_, fun hmay => hd.complete b v ⟨⟨hg.1, hg.2.1⟩, hmay⟩⟩
  obtain ⟨v'', hacc, heq⟩ := hd.ok_sound b v' hv'
  rw [oak_denotes_unique hacc.1 hg.1] at heq
  exact heq

/-! ## An AsymmetricKeyPackage holding the RFC 8410 key -/

def packageTree : Node := .cons ⟨.universal, 16⟩ [rfc8410Tree]

def packageBytes : Bytes := [0x30, 0x30] ++ rfc8410Bytes

theorem package_encodes (r : Rules) : NodeEncodes r packageTree packageBytes := by
  have hd : NodeEncodes .der packageTree packageBytes := by
    obtain ⟨hw, hl, -⟩ := rfc8410_der
    refine ⟨⟨by simp [Tag.univ], hw, trivial⟩, ?_, by decide +kernel⟩
    refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hl
  cases r
  · exact hd
  · exact nodeEncodes_der_ber hd

theorem package_valid (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (asymmetricKeyPackage km reg).Valid r packageBytes [rfc8410Key] := by
  have hpk : PackageTlv r reg packageTree [rfc8410Raw] :=
    ⟨_, rfl, .cons (rfc8410_oakTlv r reg) .nil⟩
  have uniq : ∀ t ks, NodeEncodes r t packageBytes → PackageTlv r reg t ks → ks = [rfc8410Raw] := by
    intro t ks ht hk
    rw [nodeEncodes_unique ht (package_encodes r)] at hk
    obtain ⟨ts, he, hf⟩ := hk
    obtain ⟨ts', he', hf'⟩ := hpk
    rw [he] at he'
    simp only [Node.cons.injEq, true_and] at he'
    subst he'
    exact forall2_fun (R := OakTlv r reg) (fun _ _ _ h1 h2 => oakTlv_fun h1 h2) hf hf'
  refine ⟨⟨⟨_, _, package_encodes r, rfl, .cons ⟨rfc8410_oakTlv r reg, rfc8410_material r⟩ .nil⟩,
    ?_⟩, ?_⟩
  · rintro e (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, ks, ht, hk, hm⟩)
    · exact hno ⟨_, package_encodes r⟩
    · exact hno ⟨_, _, package_encodes r, hpk⟩
    · rw [uniq t ks ht hk] at hm
      rcases hm with ⟨-, hm⟩ | ⟨k, hk, hm⟩
      · cases hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        exact rfc8410_oakMust r e hm
  · rintro e ⟨t, ks, ht, hk, k, hkm, hm⟩
    rw [uniq t ks ht hk] at hkm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
    subst hkm
    exact rfc8410_oakMay km r e hm

theorem rejectAll_not_packageReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (e : Error) : ¬ PackageReceiver km reg (fun _ => .error e) := by
  intro h
  obtain ⟨v, hv, -⟩ := h.2.2.complete _ _ (package_valid km reg .ber)
  cases hv

end Keys

namespace Keys

open Asn1Spec

/-! ## A stand-alone ECPrivateKey (RFC 5915)

A P-256 key with private key the integer 1 (in [1, n - 1], SEC 1 3.2.1),
written in the 32 octets RFC 5915 Section 3 requires, with its namedCurve
parameters and no public key. -/

def ecOne : Bytes := List.replicate 31 0 ++ [1]

def p256Params : Node := .prim ⟨.universal, 6⟩ Curve.p256.oid.content

def ecExKey : EcPrivateKey := ⟨1, ecOne, some p256Params, none⟩

def ecExTree : Node :=
  .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 2⟩ [1], .prim ⟨.universal, 4⟩ ecOne,
    .cons ⟨.contextSpecific, 0⟩ [p256Params]]

def ecExBytes : Bytes :=
  [0x30, 0x31, 0x02, 0x01, 0x01, 0x04, 0x20] ++ ecOne ++
    [0xA0, 0x0A, 0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]

def ecExValue : EcKeyValue := ⟨ecExKey, some .p256⟩

theorem ecEx_encodes (r : Rules) : NodeEncodes r ecExTree ecExBytes := by
  have hd : NodeEncodes .der ecExTree ecExBytes := by
    refine ⟨by simp [ecExTree, p256Params, Node.wf, Node.wfList, Tag.univ], ?_, by decide +kernel⟩
    refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact LengthsOk.prim (lengthEncodable_small (by decide))
    · exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
    · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
  cases r
  · exact hd
  · exact nodeEncodes_der_ber hd

theorem p256Params_node : OidNode p256Params Curve.p256.oid :=
  ⟨curve_oid_valid _, _, rfl, oidContent_content _ (curve_oid_valid _)⟩

theorem ecEx_tlv (r : Rules) : EcPrivateKeyTlv r ecExTree ecExKey :=
  ⟨_, _, _, rfl, ⟨[1], rfl, by simp [IntegerContentOk], by decide⟩, OctetStr.prim,
    [.cons ⟨.contextSpecific, 0⟩ [p256Params]], [], rfl, rfl, rfl⟩

theorem ecEx_curve : ecKeyCurve .standalone ecExKey = some .p256 := by
  simp only [ecKeyCurve, ecKeyParams, ecExKey, p256Params]
  exact curveOfParams_content .p256

theorem ecEx_denotes (km : KeyMath) (r : Rules) : (ecPrivateKey km).denotes r ecExBytes ecExValue :=
  ⟨_, ecEx_encodes r, ecEx_tlv r, ecEx_curve⟩

theorem ecOne_length : ecOne.length = Curve.p256.privateKeyLength := by decide +kernel

theorem ecOne_range : 1 ≤ bigEndian ecOne ∧ bigEndian ecOne < Curve.p256.order := by
  decide +kernel

theorem ecEx_must (e : Error) : ¬ EcKeyMust .standalone ecExKey e := by
  intro hm
  cases e <;> simp only [EcKeyMust, ecExKey] at hm
  case unsupportedVersion => exact hm rfl
  case algorithmParameters =>
    obtain ⟨p, hp, hno⟩ := hm
    cases hp
    exact hno ⟨_, p256Params_node⟩
  case missingParameters => obtain ⟨hp, -⟩ := hm; cases hp
  case curveMismatch => obtain ⟨o, ho, -⟩ := hm; cases ho
  case privateKeyLength =>
    obtain ⟨c, hc, hl⟩ := hm
    have h2 : some c = some Curve.p256 := hc.symm.trans ecEx_curve
    cases h2
    exact hl ecOne_length
  all_goals (obtain ⟨bits, hb, -⟩ := hm; cases hb)

theorem ecEx_may (km : KeyMath) (e : Error) : ¬ EcKeyMay km .standalone ecExKey e := by
  intro hm
  have h2 := ecEx_curve
  simp only [ecKeyCurve, ecKeyParams, ecExKey] at h2
  cases e <;> simp only [EcKeyMay, ecExKey] at hm
  case missingParameters => obtain ⟨hp, -⟩ := hm; cases hp
  case unsupportedCurve =>
    simp only [ecKeyParams] at hm
    rw [otherNamedCurve_none hm] at h2; cases h2
  case invalidKey =>
    rcases hm with ⟨c, hc, -, hr⟩ | ⟨bits, hb, -⟩
    · simp only [ecKeyCurve, ecKeyParams] at hc
      rw [h2] at hc; cases hc; exact hr ecOne_range
    · cases hb
  all_goals (obtain ⟨bits, hb, -⟩ := hm; cases hb)

theorem ecEx_valid (km : KeyMath) (r : Rules) : (ecPrivateKey km).Valid r ecExBytes ecExValue := by
  have one : ∀ t a, NodeEncodes r t ecExBytes → EcPrivateKeyTlv r t a → a = ecExKey := by
    intro t a ht ha
    rw [nodeEncodes_unique ht (ecEx_encodes r)] at ha
    exact ecPrivateKeyTlv_fun ha (ecEx_tlv r)
  refine ⟨⟨ecEx_denotes km r, ?_⟩, ?_⟩
  · rintro e (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, a, ht, ha, hm⟩)
    · exact hno ⟨_, ecEx_encodes r⟩
    · exact hno ⟨_, _, ecEx_encodes r, ecEx_tlv r⟩
    · rw [one t a ht ha] at hm
      exact ecEx_must e hm
  · rintro e ⟨t, a, ht, ha, hm⟩
    rw [one t a ht ha] at hm
    exact ecEx_may km e hm

theorem rejectAll_not_ecKeyReceiver (km : KeyMath) (e : Error) :
    ¬ EcKeyReceiver km (fun _ => .error e) := by
  rintro ⟨r, h⟩
  obtain ⟨v, hv, -⟩ := h.complete _ _ (ecEx_valid km r)
  cases hv

/-! ## An EncryptedPrivateKeyInfo

These RFCs state only the syntax of EncryptedPrivateKeyInfo (the encryption
algorithm set is open), so any algorithm identifier and octets will do: here
id-PBES2 (1.2.840.113549.1.5.13) without parameters and the octets 01 02 03
04. -/

def epkiAlg : AlgId := ⟨⟨[1, 2, 840, 113549, 1, 5, 13]⟩, none⟩

def epkiAlgTree : Node := .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 6⟩ epkiAlg.algorithm.content]

def epkiTree : Node := .cons ⟨.universal, 16⟩ [epkiAlgTree, .prim ⟨.universal, 4⟩ [1, 2, 3, 4]]

def epkiBytes : Bytes :=
  [0x30, 0x13, 0x30, 0x0B, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x05, 0x0D,
   0x04, 0x04, 0x01, 0x02, 0x03, 0x04]

def epkiValue : EncryptedPrivateKeyInfo := ⟨epkiAlg, [1, 2, 3, 4]⟩

theorem epki_encodes (r : Rules) : NodeEncodes r epkiTree epkiBytes := by
  have hd : NodeEncodes .der epkiTree epkiBytes := by
    refine ⟨by simp [epkiTree, epkiAlgTree, Node.wf, Node.wfList, Tag.univ], ?_, by decide +kernel⟩
    refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
    · exact LengthsOk.prim (lengthEncodable_small (by decide))
  cases r
  · exact hd
  · exact nodeEncodes_der_ber hd

theorem epki_tlv (r : Rules) (reg : Charsets.Iso2022.Register) : EpkiTlv r reg epkiTree epkiValue := by
  have hv : epkiAlg.algorithm.valid := by simp [epkiAlg, Oid.valid]
  have hn : OidNode (.prim ⟨.universal, 6⟩ epkiAlg.algorithm.content) epkiAlg.algorithm :=
    ⟨hv, _, rfl, oidContent_content _ hv⟩
  refine ⟨_, _, rfl, ⟨_, [], rfl, hn, Or.inl ⟨rfl, rfl⟩⟩, ⟨?_, ⟨?_, trivial⟩, trivial⟩, OctetStr.prim⟩
  · simp only [epkiAlgTree, UniversalNode, Node.cls, Node.num, Node.tag]
    simp
    rfl
  · simp only [UniversalNode, Node.cls, Node.num, Node.tag]
    simp only [ne_eq, not_true_eq_false, ite_false]
    exact ⟨_, hn⟩

theorem epki_valid (reg : Charsets.Iso2022.Register) (r : Rules) :
    (encryptedPrivateKeyInfo reg).Valid r epkiBytes epkiValue := by
  refine ⟨⟨⟨_, epki_encodes r, epki_tlv r reg⟩, ?_⟩, fun _ h => h⟩
  rintro e (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, a, -, -, hm⟩)
  · exact hno ⟨_, epki_encodes r⟩
  · exact hno ⟨_, _, epki_encodes r, epki_tlv r reg⟩
  · exact hm

theorem rejectAll_not_epkiReceiver (reg : Charsets.Iso2022.Register) (e : Error) :
    ¬ EpkiReceiver reg (fun _ => .error e) := by
  rintro ⟨-, -, r, h⟩
  obtain ⟨v, hv, -⟩ := h.complete _ _ (epki_valid reg r)
  cases hv

end Keys

end
