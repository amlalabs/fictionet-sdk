import Library
import FictionetProtoX509.Groups.x509_is_time
import FictionetProtoX509.Groups.x509_Frame_select_ordered_context

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_x509

set_option linter.unusedSimpArgs false

namespace X509Proofs.Effect

/-- A literal pattern the translated `match` did not take. -/
theorem val_ne_of_ne (n : U32) (m : Nat) (hm : m < 2 ^ 32) (h : n ≠ ⟨BitVec.ofNat 32 m⟩) :
    n.val ≠ m := by
  intro he
  apply h
  apply UScalar.eq_of_val_eq
  change n.val = m % 2 ^ 32
  rw [Nat.mod_eq_of_lt hm]
  exact he

theorem class_discriminant_universal :
    (asn1.Class.read_discriminant .Universal).val.toNat = 0 := by
  simp [asn1.Class.read_discriminant]

theorem class_discriminant_application :
    (asn1.Class.read_discriminant .Application).val.toNat = 1 := by
  simp [asn1.Class.read_discriminant]

theorem class_discriminant_context :
    (asn1.Class.read_discriminant .ContextSpecific).val.toNat = 2 := by
  simp [asn1.Class.read_discriminant]

theorem class_discriminant_private :
    (asn1.Class.read_discriminant .Private).val.toNat = 3 := by
  simp [asn1.Class.read_discriminant]

theorem is_time_effect (t : asn1.Tag) :
    x509.is_time t = ok true ↔
      t.class = .Universal ∧ t.constructed = false ∧ (t.number.val = 23 ∨ t.number.val = 24) := by
  obtain ⟨c, k, n⟩ := t
  unfold x509.is_time
  cases c <;> cases k <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, ok.injEq,
    false_and, and_false, and_true, true_and, Bool.true_eq_false, false_iff, not_or]
  · split
    · simp [CodecMeaning.uscalar_mk_val]
    · simp [CodecMeaning.uscalar_mk_val]
    · rename_i h23 h24
      have := val_ne_of_ne n 23 (by decide) h23
      have := val_ne_of_ne n 24 (by decide) h24
      simp_all

theorem accepts_certificate_effect (t : asn1.Tag) :
    x509.accepts .Certificate t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_tbs_certificate_effect (t : asn1.Tag) :
    x509.accepts .TbsCertificate t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_algorithm_identifier_effect (t : asn1.Tag) :
    x509.accepts .AlgorithmIdentifier t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_name_effect (t : asn1.Tag) :
    x509.accepts .Name t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_validity_effect (t : asn1.Tag) :
    x509.accepts .Validity t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_public_key_info_effect (t : asn1.Tag) :
    x509.accepts .PublicKeyInfo t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_extension_effect (t : asn1.Tag) :
    x509.accepts .Extension t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_time_effect (t : asn1.Tag) :
    x509.accepts .Time t false = x509.is_time t := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte]

theorem accepts_general_name_effect (t : asn1.Tag) :
    x509.accepts .GeneralName t false = ok true ↔
      t.class = .ContextSpecific ∧ t.number.val ≤ 8 ∧
        t.constructed = decide (t.number.val = 0 ∨ t.number.val = 3 ∨ t.number.val = 4 ∨
          t.number.val = 5) := by
  obtain ⟨c, k, n⟩ := t
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte]
  cases c <;>
    simp [asn1.Class.Insts.CoreCmpPartialEqClass.eq, asn1.Class.read_discriminant]
  by_cases hle : n ≤ 8#u32
  · have hv : n.val ≤ 8 := by scalar_tac
    simp only [hle, ↓reduceIte, hv, true_and]
    split
    · cases k <;> simp [CodecMeaning.uscalar_mk_val]
    · cases k <;> simp [CodecMeaning.uscalar_mk_val]
    · cases k <;> simp [CodecMeaning.uscalar_mk_val]
    · cases k <;> simp [CodecMeaning.uscalar_mk_val]
    · rename_i h0 h3 h4 h5
      have := val_ne_of_ne n 0 (by decide) h0
      have := val_ne_of_ne n 3 (by decide) h3
      have := val_ne_of_ne n 4 (by decide) h4
      have := val_ne_of_ne n 5 (by decide) h5
      simp_all
  · have hv : ¬ n.val ≤ 8 := by scalar_tac
    simp [hle, hv]

theorem accepts_rdn_effect (t : asn1.Tag) :
    x509.accepts .Rdn t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 17#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SET,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_attribute_effect (t : asn1.Tag) :
    x509.accepts .Attribute t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_oid_effect (t : asn1.Tag) :
    x509.accepts .Oid t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 6#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.OID,
    asn1.Tag.universal, bind_ok]

theorem accepts_integer_effect (t : asn1.Tag) :
    x509.accepts .Integer t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 2#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.INTEGER,
    asn1.Tag.universal, bind_ok]

theorem accepts_boolean_effect (t : asn1.Tag) :
    x509.accepts .Boolean t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 1#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.BOOLEAN,
    asn1.Tag.universal, bind_ok]

theorem accepts_octets_effect (t : asn1.Tag) :
    x509.accepts .Octets t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 4#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.OCTET_STRING,
    asn1.Tag.universal, bind_ok]

theorem accepts_bits_effect (t : asn1.Tag) :
    x509.accepts .Bits t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 3#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.BIT_STRING,
    asn1.Tag.universal, bind_ok]

theorem accepts_authority_key_identifier_effect (t : asn1.Tag) :
    x509.accepts .AuthorityKeyIdentifier t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_subject_key_identifier_effect (t : asn1.Tag) :
    x509.accepts .SubjectKeyIdentifier t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 4#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.OCTET_STRING,
    asn1.Tag.universal, bind_ok]

theorem accepts_key_usage_effect (t : asn1.Tag) :
    x509.accepts .KeyUsage t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 3#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.BIT_STRING,
    asn1.Tag.universal, bind_ok]

theorem accepts_subject_alt_name_effect (t : asn1.Tag) :
    x509.accepts .SubjectAltName t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_issuer_alt_name_effect (t : asn1.Tag) :
    x509.accepts .IssuerAltName t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_basic_constraints_effect (t : asn1.Tag) :
    x509.accepts .BasicConstraints t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_extended_key_usage_effect (t : asn1.Tag) :
    x509.accepts .ExtendedKeyUsage t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_crl_distribution_points_effect (t : asn1.Tag) :
    x509.accepts .CrlDistributionPoints t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_authority_info_access_effect (t : asn1.Tag) :
    x509.accepts .AuthorityInfoAccess t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_distribution_point_effect (t : asn1.Tag) :
    x509.accepts .DistributionPoint t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_access_description_effect (t : asn1.Tag) :
    x509.accepts .AccessDescription t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_crl_effect (t : asn1.Tag) :
    x509.accepts .Crl t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_tbs_cert_list_effect (t : asn1.Tag) :
    x509.accepts .TbsCertList t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_revoked_certificate_effect (t : asn1.Tag) :
    x509.accepts .RevokedCertificate t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal true 16#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]

theorem accepts_crl_number_effect (t : asn1.Tag) :
    x509.accepts .CrlNumber t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 2#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.INTEGER,
    asn1.Tag.universal, bind_ok]

theorem accepts_crl_reason_effect (t : asn1.Tag) :
    x509.accepts .CrlReason t false =
      asn1.Tag.Insts.CoreCmpPartialEqTag.eq t (asn1.Tag.mk .Universal false 10#u32) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.ENUMERATED,
    asn1.Tag.universal, bind_ok]

/-- Which of the three ordered context-specific slots a tag matches. -/
inductive ContextChoice (f0 f1 f2 : Bool) (t : asn1.Tag) : Prop where
  | slot0 : t.number.val = 0 → t.constructed = f0 → ContextChoice f0 f1 f2 t
  | slot1 : t.number.val = 1 → t.constructed = f1 → ContextChoice f0 f1 f2 t
  | slot2 : t.number.val = 2 → t.constructed = f2 → ContextChoice f0 f1 f2 t

private theorem contextChoice_iff (f0 f1 f2 : Bool) (t : asn1.Tag) :
    ContextChoice f0 f1 f2 t ↔
      (t.number.val = 0 ∧ t.constructed = f0) ∨
      (t.number.val = 1 ∧ t.constructed = f1) ∨
      (t.number.val = 2 ∧ t.constructed = f2) := by
  constructor
  · intro h; cases h with
    | slot0 h1 h2 => left; exact ⟨h1, h2⟩
    | slot1 h1 h2 => right; left; exact ⟨h1, h2⟩
    | slot2 h1 h2 => right; right; exact ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .slot0 h1 h2
    · exact .slot1 h1 h2
    · exact .slot2 h1 h2

private theorem select_ordered_context_raw (f : x509.Frame) (t : asn1.Tag) (hn : f.next = 0#usize)
    (f0 f1 f2 : Bool)
    (hk : f.kind = .AuthorityKeyIdentifier ∧ f0 = false ∧ f1 = true ∧ f2 = false ∨
      f.kind = .DistributionPoint ∧ f0 = true ∧ f1 = false ∧ f2 = true) :
    (∃ r, x509.Frame.select_ordered_context f t = ok (core.result.Result.Ok r)) ↔
      t.class = .ContextSpecific ∧
        (t.number.val = 0 ∧ t.constructed = f0 ∨ t.number.val = 1 ∧ t.constructed = f1 ∨
          t.number.val = 2 ∧ t.constructed = f2) := by
  obtain ⟨c, k, n⟩ := t
  unfold x509.Frame.select_ordered_context
  simp only [hn]
  rcases hk with ⟨hk, rfl, rfl, rfl⟩ | ⟨hk, rfl, rfl, rfl⟩ <;> simp only [hk] <;> cases c <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      asn1.Class.Insts.CoreCmpPartialEqClass, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
      asn1.Class.read_discriminant]
  all_goals split
  all_goals (try (cases k <;> simp [CodecMeaning.uscalar_mk_val] <;> done))
  all_goals
    rename_i h0 h1 h2
    have := val_ne_of_ne n 0 (by decide) h0
    have := val_ne_of_ne n 1 (by decide) h1
    have := val_ne_of_ne n 2 (by decide) h2
    simp_all

theorem select_ordered_context_effect (f : x509.Frame) (t : asn1.Tag) (hn : f.next = 0#usize)
    (f0 f1 f2 : Bool)
    (hk : f.kind = .AuthorityKeyIdentifier ∧ f0 = false ∧ f1 = true ∧ f2 = false ∨
      f.kind = .DistributionPoint ∧ f0 = true ∧ f1 = false ∧ f2 = true) :
    (∃ r, x509.Frame.select_ordered_context f t = ok (core.result.Result.Ok r)) ↔
      t.class = .ContextSpecific ∧ ContextChoice f0 f1 f2 t := by
  rw [select_ordered_context_raw f t hn f0 f1 f2 hk, contextChoice_iff]

end X509Proofs.Effect
