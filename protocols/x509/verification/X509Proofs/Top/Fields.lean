import X509Proofs.Lemmas.Tags
import FictionetProtoX509.Groups.x509_Frame_select_ordered_context

/-!
# The translated field selection of two tagged SEQUENCEs meets RFC 5280

`Frame::select_ordered_context` picks the field of an AuthorityKeyIdentifier
or a DistributionPoint that a context-specific identifier starts. The
theorems below say that, at the start of either SEQUENCE, it accepts exactly
the identifiers that start one of the fields of the RFC 5280 DER encoding of
some value (`X509Spec.ExtValue.der` of `authorityKeyIdentifier`, 4.2.1.1, and
`X509Spec.DistributionPoint.der`, 4.2.1.13; IMPLICIT tags except where the
field is a CHOICE).
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_x509
open X509CodecTags

set_option linter.unusedSimpArgs false

namespace X509CodecFields

/-- A frame at the start of a SEQUENCE of kind `k`, for the witnesses. -/
def startFrame (k : x509.Kind) : x509.Frame :=
  { out := none, kind := k, tag := ⟨.Universal, true, 16#u32⟩, span := ⟨0#usize, 0#usize⟩,
    body := ⟨0#usize, 0#usize⟩, fields := Array.repeat 10#usize ⟨0#usize, 0#usize⟩,
    slot := 0#usize, next := 0#usize, count := 0#usize, flags := 0#u8 }

/-- Which context-specific identifiers the translated selection accepts first
in a frame of kind `k` whose three fields have the forms `f0`, `f1`, `f2`. -/
theorem select_spec (f : x509.Frame) (t : asn1.Tag) (hn : f.next = 0#usize)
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

/-- RFC 5280 4.2.1.13 (DistributionPoint ::= SEQUENCE { distributionPoint
[0] DistributionPointName OPTIONAL, reasons [1] ReasonFlags OPTIONAL,
cRLIssuer [2] GeneralNames OPTIONAL }, IMPLICIT tags, [0] explicit since
DistributionPointName is a CHOICE): at the start of a DistributionPoint the
translated selection accepts exactly the identifiers that start a field of
the DER encoding of some DistributionPoint. -/
theorem distribution_point_fields_rfc (f : x509.Frame) (t : asn1.Tag)
    (hk : f.kind = .DistributionPoint) (hn : f.next = 0#usize) :
    (∃ r, x509.Frame.select_ordered_context f t = ok (core.result.Result.Ok r)) ↔
      ∃ (d : X509Spec.DistributionPoint) (cs : List Asn1Spec.Node) (c : Asn1Spec.Node),
        d.der = X509Spec.seqDer cs ∧ c ∈ cs ∧
          (Asn1Spec.readIdentifier c.encode).map (fun r => (r.1, r.2.1)) =
            .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
              t.number.val⟩, t.constructed) := by
  rw [select_spec f t hn true false true (Or.inr ⟨hk, rfl, rfl, rfl⟩)]
  simp only [ident_iff]
  constructor
  · rintro ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨⟨some (.fullName []), none, none⟩, _, _, rfl, List.mem_singleton_self _,
        by simp [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, hc, h1, Asn1Codec.tagClass],
        by simp [form, h2]⟩
    · exact ⟨⟨none, some [], none⟩, _, _, rfl, List.mem_singleton_self _,
        by simp [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, hc, h1, Asn1Codec.tagClass],
        by simp [form, h2]⟩
    · exact ⟨⟨none, none, some []⟩, _, _, rfl, List.mem_singleton_self _,
        by simp [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, hc, h1, Asn1Codec.tagClass],
        by simp [form, h2]⟩
  · rintro ⟨⟨dp, rs, ci⟩, cs, c, hd, hc, h1, h2⟩
    simp only [X509Spec.DistributionPoint.der, X509Spec.seqDer, Asn1Spec.Node.cons.injEq,
      true_and] at hd
    subst hd
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · cases dp <;> simp only [X509Spec.optDer, List.not_mem_nil, List.mem_singleton] at hc
      subst hc
      simp only [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, form] at h1 h2
      exact ⟨(tagClass_context _).mp h1.1.symm, Or.inl ⟨h1.2.symm, h2.symm⟩⟩
    · cases rs <;> simp only [X509Spec.optDer, List.not_mem_nil, List.mem_singleton] at hc
      subst hc
      simp only [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, form] at h1 h2
      exact ⟨(tagClass_context _).mp h1.1.symm, Or.inr (Or.inl ⟨h1.2.symm, h2.symm⟩)⟩
    · cases ci <;> simp only [X509Spec.optDer, List.not_mem_nil, List.mem_singleton] at hc
      subst hc
      simp only [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, form] at h1 h2
      exact ⟨(tagClass_context _).mp h1.1.symm, Or.inr (Or.inr ⟨h1.2.symm, h2.symm⟩)⟩

/-- RFC 5280 4.2.1.1 (AuthorityKeyIdentifier ::= SEQUENCE { keyIdentifier
[0] KeyIdentifier OPTIONAL, authorityCertIssuer [1] GeneralNames OPTIONAL,
authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL }, IMPLICIT
tags): at the start of an AuthorityKeyIdentifier the translated selection
accepts exactly the identifiers that start a field of the DER encoding of
some authority key identifier extension value. -/
theorem authority_key_identifier_fields_rfc (f : x509.Frame) (t : asn1.Tag)
    (hk : f.kind = .AuthorityKeyIdentifier) (hn : f.next = 0#usize) :
    (∃ r, x509.Frame.select_ordered_context f t = ok (core.result.Result.Ok r)) ↔
      ∃ (k : Option X509Spec.Bytes) (i : Option (List X509Spec.GeneralName)) (s : Option Int)
        (cs : List Asn1Spec.Node) (c : Asn1Spec.Node),
        (X509Spec.ExtValue.authorityKeyIdentifier k i s).der = X509Spec.seqDer cs ∧ c ∈ cs ∧
          (Asn1Spec.readIdentifier c.encode).map (fun r => (r.1, r.2.1)) =
            .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
              t.number.val⟩, t.constructed) := by
  rw [select_spec f t hn false true false (Or.inl ⟨hk, rfl, rfl, rfl⟩)]
  simp only [ident_iff]
  constructor
  · rintro ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨some [], none, none, _, _, rfl, List.mem_singleton_self _,
        by simp [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, hc, h1, Asn1Codec.tagClass],
        by simp [form, h2]⟩
    · exact ⟨none, some [], none, _, _, rfl, List.mem_singleton_self _,
        by simp [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, hc, h1, Asn1Codec.tagClass],
        by simp [form, h2]⟩
    · exact ⟨none, none, some 1, _, _, rfl, List.mem_singleton_self _,
        by simp [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, hc, h1, Asn1Codec.tagClass],
        by simp [form, h2]⟩
  · rintro ⟨k, i, s, cs, c, hd, hc, h1, h2⟩
    simp only [X509Spec.ExtValue.der, X509Spec.seqDer, Asn1Spec.Node.cons.injEq,
      true_and] at hd
    subst hd
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · cases k <;> simp only [X509Spec.optDer, List.not_mem_nil, List.mem_singleton] at hc
      subst hc
      simp only [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, form] at h1 h2
      exact ⟨(tagClass_context _).mp h1.1.symm, Or.inl ⟨h1.2.symm, h2.symm⟩⟩
    · cases i <;> simp only [X509Spec.optDer, List.not_mem_nil, List.mem_singleton] at hc
      subst hc
      simp only [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, form] at h1 h2
      exact ⟨(tagClass_context _).mp h1.1.symm, Or.inr (Or.inl ⟨h1.2.symm, h2.symm⟩)⟩
    · cases s <;> simp only [X509Spec.optDer, List.not_mem_nil, List.mem_singleton] at hc
      subst hc
      simp only [Asn1Spec.Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, form] at h1 h2
      exact ⟨(tagClass_context _).mp h1.1.symm, Or.inr (Or.inr ⟨h1.2.symm, h2.symm⟩)⟩

/-- The identifier [0] constructed: the distributionPoint field. -/
def context0 : asn1.Tag := ⟨.ContextSpecific, true, 0#u32⟩

/-- The identifier [0] primitive: the keyIdentifier field. -/
def context0prim : asn1.Tag := ⟨.ContextSpecific, false, 0#u32⟩

theorem dp_accepts_context0 :
    ∃ (d : X509Spec.DistributionPoint) (cs : List Asn1Spec.Node) (c : Asn1Spec.Node),
      d.der = X509Spec.seqDer cs ∧ c ∈ cs ∧
        (Asn1Spec.readIdentifier c.encode).map (fun r => (r.1, r.2.1)) =
          .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant context0.class).val.toNat,
            context0.number.val⟩, context0.constructed) :=
  (distribution_point_fields_rfc (startFrame .DistributionPoint) context0 rfl rfl).mp
    ((select_spec _ _ rfl true false true (Or.inr ⟨rfl, rfl, rfl, rfl⟩)).mpr
      ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)

theorem aki_accepts_context0 :
    ∃ (k : Option X509Spec.Bytes) (i : Option (List X509Spec.GeneralName)) (s : Option Int)
      (cs : List Asn1Spec.Node) (c : Asn1Spec.Node),
      (X509Spec.ExtValue.authorityKeyIdentifier k i s).der = X509Spec.seqDer cs ∧ c ∈ cs ∧
        (Asn1Spec.readIdentifier c.encode).map (fun r => (r.1, r.2.1)) =
          .ok (⟨Asn1Spec.TagClass.ofBits
            (asn1.Class.read_discriminant context0prim.class).val.toNat,
            context0prim.number.val⟩, context0prim.constructed) :=
  (authority_key_identifier_fields_rfc (startFrame .AuthorityKeyIdentifier) context0prim rfl
    rfl).mp
    ((select_spec _ _ rfl false true false (Or.inl ⟨rfl, rfl, rfl, rfl⟩)).mpr
      ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)

end X509CodecFields
