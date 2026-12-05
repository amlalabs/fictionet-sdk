import X509Proofs.Lemmas.Codec
import X509.Spec.Crl
import X509.Facts.ProtoSpec

/-!
# More translated identifier checks meet RFC 5280

`x509::accepts` against the identifier `Asn1Spec.readIdentifier` reads at
the start of the RFC 5280 encoding of each further kind of element the
parser reads: the CHOICE types Time and GeneralName (one identifier per
alternative), the SET and SEQUENCE inside a Name, the universal types the
parser reads by themselves, the certificate extension values of RFC 5280
4.2, and the CRL structures of RFC 5280 5.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_x509
open X509Proofs.Effect

set_option linter.unusedSimpArgs false

namespace X509CodecTags

/-- Whether the spec encodes a node constructed (X.690 8.1.2.5). -/
def form : Asn1Spec.Node → Bool
  | .prim .. => false
  | .cons .. => true

theorem ident_encode (n : Asn1Spec.Node) :
    (Asn1Spec.readIdentifier n.encode).map (fun r => (r.1, r.2.1)) = .ok (n.tag, form n) := by
  cases n <;>
    simp only [Asn1Spec.Node.encode, List.append_assoc, Asn1Spec.readIdentifier_build,
      Except.map, Asn1Spec.Node.tag, form]

theorem ident_iff (n : Asn1Spec.Node) (t : asn1.Tag) :
    (Asn1Spec.readIdentifier n.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) ↔
      n.tag = ⟨Asn1Codec.tagClass t.class, t.number.val⟩ ∧ form n = t.constructed := by
  rw [ident_encode, X509Codec.tagClass_ofBits]
  simp only [Except.ok.injEq, Prod.mk.injEq]

/-- The Rust comparison with a universal identifier against the identifier
of a spec node with that tag and form. -/
theorem universal_check (t : asn1.Tag) (num : U32) (k : Bool) (n : Asn1Spec.Node)
    (hn : n.tag = Asn1Spec.Tag.univ num.val) (hk : form n = k) :
    asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal k num) = ok true ↔
      (Asn1Spec.readIdentifier n.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [Asn1Codec.tag_eq, ident_iff, hn, hk, ok.injEq, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩

theorem tagClass_universal (c : asn1.Class) :
    Asn1Codec.tagClass c = .universal ↔ c = .Universal := by
  cases c <;> simp [Asn1Codec.tagClass]

theorem tagClass_context (c : asn1.Class) :
    Asn1Codec.tagClass c = .contextSpecific ↔ c = .ContextSpecific := by
  cases c <;> simp [Asn1Codec.tagClass]

/-! ## Time and GeneralName: one identifier per alternative -/

/-- A date for the witnesses below. -/
def someDate : X509Spec.DateTime where
  year := 2000
  month := 1
  day := 1
  hour := 0
  minute := 0
  second := 0
  frac := []

theorem time_exists (t : asn1.Tag) :
    (∃ tm : X509Spec.Time, tm.der.tag = ⟨Asn1Codec.tagClass t.class, t.number.val⟩ ∧
        form tm.der = t.constructed) ↔
      t.class = .Universal ∧ t.constructed = false ∧ (t.number.val = 23 ∨ t.number.val = 24) := by
  constructor
  · rintro ⟨tm, h1, h2⟩
    cases tm <;>
      simp only [X509Spec.Time.der, Asn1Spec.Node.tag, form, Asn1Spec.Tag.univ,
        Asn1Spec.Tag.mk.injEq] at h1 h2 <;>
      obtain ⟨h1a, h1b⟩ := h1 <;>
      exact ⟨(tagClass_universal _).mp h1a.symm, h2.symm, by omega⟩
  · rintro ⟨hc, hk, hn⟩
    rcases hn with hn | hn
    · exact ⟨.utc someDate, by simp [X509Spec.Time.der, Asn1Spec.Node.tag, Asn1Spec.Tag.univ, hc,
        hn, Asn1Codec.tagClass], by simp [X509Spec.Time.der, form, hk]⟩
    · exact ⟨.gen someDate, by simp [X509Spec.Time.der, Asn1Spec.Node.tag, Asn1Spec.Tag.univ, hc,
        hn, Asn1Codec.tagClass], by simp [X509Spec.Time.der, form, hk]⟩

theorem is_time_spec (t : asn1.Tag) :
    x509.is_time t = ok true ↔
      t.class = .Universal ∧ t.constructed = false ∧ (t.number.val = 23 ∨ t.number.val = 24) :=
  is_time_effect t

/-- RFC 5280 4.1 (Time ::= CHOICE { utcTime, generalTime }), X.690 8.1.2:
the translated time check accepts exactly the identifiers that start the
DER encoding of some Time. -/
theorem time_tag_rfc (t : asn1.Tag) :
    x509.accepts .Time t false = ok true ↔
      ∃ tm : X509Spec.Time, (Asn1Spec.readIdentifier tm.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_time_effect]
  simp only [ident_iff]
  rw [time_exists, is_time_spec]

/-- One GeneralName per tag number, for the witnesses below. -/
def nameOf : Nat → X509Spec.GeneralName
  | 0 => .otherName ⟨[]⟩ (.prim (Asn1Spec.Tag.univ 5) [])
  | 1 => .rfc822Name []
  | 2 => .dNSName []
  | 3 => .x400Address []
  | 4 => .directoryName []
  | 5 => .ediPartyName none ⟨.utf8, []⟩
  | 6 => .uniformResourceIdentifier []
  | 7 => .iPAddress []
  | _ => .registeredID ⟨[]⟩

theorem nameOf_tag (m : Nat) (h : m ≤ 8) :
    (nameOf m).der.tag = Asn1Spec.Tag.ctx m ∧
      form (nameOf m).der = decide (m = 0 ∨ m = 3 ∨ m = 4 ∨ m = 5) := by
  match m, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
    simp [nameOf, X509Spec.GeneralName.der, Asn1Spec.Node.tag, form]
  | _ + 9, h => omega

theorem general_name_exists (t : asn1.Tag) :
    (∃ g : X509Spec.GeneralName, g.der.tag = ⟨Asn1Codec.tagClass t.class, t.number.val⟩ ∧
        form g.der = t.constructed) ↔
      t.class = .ContextSpecific ∧ t.number.val ≤ 8 ∧
        t.constructed = decide (t.number.val = 0 ∨ t.number.val = 3 ∨ t.number.val = 4 ∨
          t.number.val = 5) := by
  constructor
  · rintro ⟨g, h1, h2⟩
    cases g <;>
      simp only [X509Spec.GeneralName.der, Asn1Spec.Node.tag, form, Asn1Spec.Tag.ctx,
        Asn1Spec.Tag.mk.injEq] at h1 h2 <;>
      obtain ⟨h1a, h1b⟩ := h1 <;>
      refine ⟨(tagClass_context _).mp h1a.symm, by omega, ?_⟩ <;>
      rw [← h2, ← h1b] <;> decide
  · rintro ⟨hc, hn, hk⟩
    obtain ⟨h1, h2⟩ := nameOf_tag t.number.val hn
    refine ⟨nameOf t.number.val, ?_, ?_⟩
    · rw [h1, hc]
      rfl
    · rw [h2, hk]

theorem accepts_general_name (t : asn1.Tag) :
    x509.accepts .GeneralName t false = ok true ↔
      t.class = .ContextSpecific ∧ t.number.val ≤ 8 ∧
        t.constructed = decide (t.number.val = 0 ∨ t.number.val = 3 ∨ t.number.val = 4 ∨
          t.number.val = 5) :=
  accepts_general_name_effect t

/-- RFC 5280 4.2.1.6 (GeneralName ::= CHOICE with nine context tags, IMPLICIT
except [4] Name, which is a CHOICE and so EXPLICIT), X.690 8.1.2, 8.14: the
translated check accepts exactly the identifiers that start the DER encoding
of some GeneralName. -/
theorem general_name_tag_rfc (t : asn1.Tag) :
    x509.accepts .GeneralName t false = ok true ↔
      ∃ g : X509Spec.GeneralName,
        (Asn1Spec.readIdentifier g.der.encode).map (fun r => (r.1, r.2.1)) =
          .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
            t.number.val⟩, t.constructed) := by
  simp only [ident_iff]
  rw [general_name_exists, accepts_general_name]

/-! ## Names -/

/-- RFC 5280 4.1.2.4 (RelativeDistinguishedName ::= SET SIZE (1..MAX) OF
AttributeTypeAndValue), X.690 8.11: the translated check accepts exactly the
identifier at the start of the DER encoding of every RDN. -/
theorem rdn_tag_rfc (r : X509Spec.RDN) (t : asn1.Tag) :
    x509.accepts .Rdn t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.rdnDer r).encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_rdn_effect]
  exact universal_check t 17#u32 true _ rfl rfl

/-- RFC 5280 4.1.2.4 (AttributeTypeAndValue ::= SEQUENCE): the same for
AttributeTypeAndValue. -/
theorem attribute_tag_rfc (a : X509Spec.ATV) (t : asn1.Tag) :
    x509.accepts .Attribute t false = ok true ↔
      (Asn1Spec.readIdentifier a.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_attribute_effect]
  exact universal_check t 16#u32 true _ rfl rfl

/-! ## Universal types read by themselves -/

/-- X.690 8.19, RFC 5280 4.1.1.2, 4.1.2.4, 4.2: the translated OBJECT
IDENTIFIER check accepts exactly the identifier of every OID encoding. -/
theorem oid_tag_rfc (o : Asn1Spec.Oid) (t : asn1.Tag) :
    x509.accepts .Oid t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.oidDer o).encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_oid_effect]
  exact universal_check t 6#u32 false _ rfl rfl

/-- X.690 8.3, RFC 5280 4.1.2.2: the same for INTEGER (serial numbers and
the other integers the parser reads). -/
theorem integer_tag_rfc (v : Int) (t : asn1.Tag) :
    x509.accepts .Integer t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.intDer v).encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_integer_effect]
  exact universal_check t 2#u32 false _ rfl rfl

/-- X.690 8.2: the same for BOOLEAN. -/
theorem boolean_tag_rfc (b : Bool) (t : asn1.Tag) :
    x509.accepts .Boolean t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.boolDer b).encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_boolean_effect]
  exact universal_check t 1#u32 false _ rfl rfl

/-- X.690 8.7: the same for OCTET STRING. -/
theorem octets_tag_rfc (b : X509Spec.Bytes) (t : asn1.Tag) :
    x509.accepts .Octets t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.octetsDer b).encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_octets_effect]
  exact universal_check t 4#u32 false _ rfl rfl

/-- X.690 8.6, RFC 5280 4.1.1.3, 4.1.2.7: the same for BIT STRING. -/
theorem bits_tag_rfc (bs : List Bool) (t : asn1.Tag) :
    x509.accepts .Bits t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.bitsDer bs).encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_bits_effect]
  exact universal_check t 3#u32 false _ rfl rfl

/-! ## Certificate extension values (RFC 5280 4.2) -/

theorem authority_key_identifier_tag_rfc (t : asn1.Tag) (k : Option X509Spec.Bytes)
    (i : Option (List X509Spec.GeneralName)) (s : Option Int) :
    x509.accepts .AuthorityKeyIdentifier t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.authorityKeyIdentifier k i s).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_authority_key_identifier_effect]
  exact universal_check t 16#u32 true _ rfl rfl

theorem subject_key_identifier_tag_rfc (t : asn1.Tag) (k : X509Spec.Bytes) :
    x509.accepts .SubjectKeyIdentifier t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.subjectKeyIdentifier k).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_subject_key_identifier_effect]
  exact universal_check t 4#u32 false _ rfl rfl

theorem key_usage_tag_rfc (t : asn1.Tag) (bs : List Bool) :
    x509.accepts .KeyUsage t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.keyUsage bs).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_key_usage_effect]
  exact universal_check t 3#u32 false _ rfl rfl

theorem subject_alt_name_tag_rfc (t : asn1.Tag) (gs : List X509Spec.GeneralName) :
    x509.accepts .SubjectAltName t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.subjectAltName gs).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_subject_alt_name_effect]
  exact universal_check t 16#u32 true _ rfl rfl

theorem issuer_alt_name_tag_rfc (t : asn1.Tag) (gs : List X509Spec.GeneralName) :
    x509.accepts .IssuerAltName t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.issuerAltName gs).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_issuer_alt_name_effect]
  exact universal_check t 16#u32 true _ rfl rfl

theorem basic_constraints_tag_rfc (t : asn1.Tag) (ca : Bool) (pl : Option Nat) :
    x509.accepts .BasicConstraints t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.basicConstraints ca pl).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_basic_constraints_effect]
  exact universal_check t 16#u32 true _ rfl rfl

theorem extended_key_usage_tag_rfc (t : asn1.Tag) (ps : List Asn1Spec.Oid) :
    x509.accepts .ExtendedKeyUsage t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.extKeyUsage ps).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_extended_key_usage_effect]
  exact universal_check t 16#u32 true _ rfl rfl

theorem crl_distribution_points_tag_rfc (t : asn1.Tag) (ds : List X509Spec.DistributionPoint) :
    x509.accepts .CrlDistributionPoints t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.cRLDistributionPoints ds).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_crl_distribution_points_effect]
  exact universal_check t 16#u32 true _ rfl rfl

theorem authority_info_access_tag_rfc (t : asn1.Tag) (ads : List X509Spec.AccessDescription) :
    x509.accepts .AuthorityInfoAccess t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.authorityInfoAccess ads).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_authority_info_access_effect]
  exact universal_check t 16#u32 true _ rfl rfl

/-- RFC 5280 4.2.1.1-4.2.1.3, 4.2.1.6, 4.2.1.7, 4.2.1.9, 4.2.1.12,
4.2.1.13, 4.2.2.1: for each extension value the parser reads, the
translated check accepts exactly the identifier at the start of the DER
encoding of every value of that extension (`X509Spec.ExtValue.der`). -/
theorem ext_value_tag_rfc (t : asn1.Tag) :
    (∀ k i s, x509.accepts .AuthorityKeyIdentifier t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.authorityKeyIdentifier k i s).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ k, x509.accepts .SubjectKeyIdentifier t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.subjectKeyIdentifier k).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ bs, x509.accepts .KeyUsage t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.keyUsage bs).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ gs, x509.accepts .SubjectAltName t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.subjectAltName gs).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ gs, x509.accepts .IssuerAltName t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.issuerAltName gs).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ ca pl, x509.accepts .BasicConstraints t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.basicConstraints ca pl).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ ps, x509.accepts .ExtendedKeyUsage t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.extKeyUsage ps).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ ds, x509.accepts .CrlDistributionPoints t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.cRLDistributionPoints ds).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ ads, x509.accepts .AuthorityInfoAccess t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.ExtValue.authorityInfoAccess ads).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) := by
  constructor
  · exact authority_key_identifier_tag_rfc t
  constructor
  · exact subject_key_identifier_tag_rfc t
  constructor
  · exact key_usage_tag_rfc t
  constructor
  · exact subject_alt_name_tag_rfc t
  constructor
  · exact issuer_alt_name_tag_rfc t
  constructor
  · exact basic_constraints_tag_rfc t
  constructor
  · exact extended_key_usage_tag_rfc t
  constructor
  · exact crl_distribution_points_tag_rfc t
  · exact authority_info_access_tag_rfc t

/-- RFC 5280 4.2.1.13 (DistributionPoint ::= SEQUENCE): the translated
check accepts exactly the identifier at the start of the DER encoding of
every DistributionPoint. -/
theorem distribution_point_tag_rfc (d : X509Spec.DistributionPoint) (t : asn1.Tag) :
    x509.accepts .DistributionPoint t false = ok true ↔
      (Asn1Spec.readIdentifier d.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_distribution_point_effect]
  exact universal_check t 16#u32 true _ rfl rfl

/-- RFC 5280 4.2.2.1 (AccessDescription ::= SEQUENCE): the same for
AccessDescription. -/
theorem access_description_tag_rfc (a : X509Spec.AccessDescription) (t : asn1.Tag) :
    x509.accepts .AccessDescription t false = ok true ↔
      (Asn1Spec.readIdentifier a.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_access_description_effect]
  exact universal_check t 16#u32 true _ rfl rfl

/-! ## CRLs (RFC 5280 5) -/

/-- RFC 5280 5.1 (CertificateList ::= SEQUENCE): the translated check
accepts exactly the identifier at the start of the DER encoding of every
CertificateList. -/
theorem crl_tag_rfc (c : X509Spec.Crl.CertificateList) (t : asn1.Tag) :
    x509.accepts .Crl t false = ok true ↔
      (Asn1Spec.readIdentifier c.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_crl_effect]
  exact universal_check t 16#u32 true _ rfl rfl

/-- RFC 5280 5.1 (TBSCertList ::= SEQUENCE): the same for tbsCertList. -/
theorem tbs_cert_list_tag_rfc (c : X509Spec.Crl.TBSCertList) (t : asn1.Tag) :
    x509.accepts .TbsCertList t false = ok true ↔
      (Asn1Spec.readIdentifier c.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_tbs_cert_list_effect]
  exact universal_check t 16#u32 true _ rfl rfl

/-- RFC 5280 5.1 (revokedCertificates entries are SEQUENCEs): the same for
a revoked certificate entry. -/
theorem revoked_certificate_tag_rfc (r : X509Spec.Crl.RevokedCertificate) (t : asn1.Tag) :
    x509.accepts .RevokedCertificate t false = ok true ↔
      (Asn1Spec.readIdentifier r.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [accepts_revoked_certificate_effect]
  exact universal_check t 16#u32 true _ rfl rfl

/-- RFC 5280 5.2.3 (CRLNumber ::= INTEGER) and 5.3.1 (CRLReason ::=
ENUMERATED): the translated checks accept exactly the identifiers at the
start of the DER encodings of these CRL and CRL entry extension values. -/
theorem crl_ext_value_tag_rfc (t : asn1.Tag) :
    (∀ n, x509.accepts .CrlNumber t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.Crl.CrlExtValue.crlNumber n).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) ∧
    (∀ r, x509.accepts .CrlReason t false = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.Crl.EntryExtValue.reasonCode r).der.encode).map
          (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed)) := by
  constructor
  · intro _
    rw [accepts_crl_number_effect]
    exact universal_check t 2#u32 false _ rfl rfl
  · intro _
    rw [accepts_crl_reason_effect]
    exact universal_check t 10#u32 false _ rfl rfl

/-! ## The mutant refutations

Every identifier these theorems name is universal or context-specific, never
the private-class identifier 0. -/

/-- The private-class, primitive identifier 0. -/
def private0 : asn1.Tag := asn1.Tag.mk .Private false 0#u32

theorem not_private0 (n : Asn1Spec.Node) (h : n.tag.cls ≠ .«private») :
    (Asn1Spec.readIdentifier n.encode).map (fun r => (r.1, r.2.1)) ≠
      .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant private0.class).val.toNat,
        private0.number.val⟩, private0.constructed) := by
  intro heq
  obtain ⟨h1, -⟩ := (ident_iff n private0).mp heq
  apply h
  rw [h1]
  rfl

theorem time_not_private0 :
    ¬ ∃ tm : X509Spec.Time, (Asn1Spec.readIdentifier tm.der.encode).map (fun r => (r.1, r.2.1)) =
      .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant private0.class).val.toNat,
        private0.number.val⟩, private0.constructed) := by
  rintro ⟨tm, h⟩
  exact not_private0 _ (by cases tm <;> simp [X509Spec.Time.der, Asn1Spec.Node.tag,
    Asn1Spec.Tag.univ]) h

theorem general_name_not_private0 :
    ¬ ∃ g : X509Spec.GeneralName,
      (Asn1Spec.readIdentifier g.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant private0.class).val.toNat,
          private0.number.val⟩, private0.constructed) := by
  rintro ⟨g, h⟩
  exact not_private0 _ (by cases g <;> simp [X509Spec.GeneralName.der, Asn1Spec.Node.tag,
    Asn1Spec.Tag.ctx]) h

end X509CodecTags
