import X509.Facts.Structure

section

/-!
# Extension values: one value per DER value

RFC 5280 4.2: "the corresponding ASN.1 DER encoded structure is the value
of the octet string extnValue". For each extension OID, the `ExtValue` with
that OID and the section 4.2 syntax is determined by its DER value
(`ExtValue.der_injective`), so `ExtDecodes` has at most one value
(`extDecodes_unique`).
-/

namespace X509Spec
namespace Properties


theorem GeneralName.der_injective {g h : GeneralName} (hg : g.Syntax) (hh : h.Syntax) (e : g.der = h.der) :
    g = h := by
  cases g <;> cases h <;>
    simp only [GeneralName.der, Asn1Spec.Tag.ctx, Asn1Spec.Node.cons.injEq, Asn1Spec.Node.prim.injEq, Asn1Spec.Tag.mk.injEq, reduceCtorEq, false_and,
      and_false, Nat.reduceEqDiff, true_and, and_true, List.cons.injEq, GeneralName.Syntax,
      GeneralName.otherName.injEq, GeneralName.rfc822Name.injEq, GeneralName.dNSName.injEq,
      GeneralName.x400Address.injEq, GeneralName.directoryName.injEq, GeneralName.ediPartyName.injEq,
      GeneralName.uniformResourceIdentifier.injEq, GeneralName.iPAddress.injEq,
      GeneralName.registeredID.injEq] at e hg hh ⊢
  all_goals first
    | exact e
    | exact ⟨oidDer_injective hg hh e.1, e.2⟩
    | exact DName.der_injective hg hh e
    | exact oidContent_injective hg hh e
    | skip
  -- ediPartyName
  rename_i a p a' p'
  cases a <;> cases a' <;>
    simp only [optDer, List.nil_append, List.cons_append, List.cons.injEq, Asn1Spec.Node.cons.injEq, Asn1Spec.Tag.mk.injEq,
      true_and, and_true, false_and, and_false, reduceCtorEq, Option.some.injEq] at e ⊢
  · exact Str.der_injective e
  · exact ⟨Str.der_injective e.1, Str.der_injective e.2⟩

theorem generalNames_injective {gs gs' : List GeneralName} (h : GeneralNamesSyntax gs)
    (h' : GeneralNamesSyntax gs') (e : generalNamesChildren gs = generalNamesChildren gs') : gs = gs' :=
  map_inj_on (P := GeneralName.Syntax) (fun _ _ ha hb => GeneralName.der_injective ha hb) h.2 h'.2 e

theorem str_eq_of {s t : Str} (h1 : s.kind.tagNumber = t.kind.tagNumber) (h2 : s.content = t.content) : s = t :=
  Str.der_injective (by simp [Str.der, h1, h2])

theorem intDers_injective {l l' : List Int} (h : l.map intDer = l'.map intDer) : l = l' :=
  map_inj_on (P := fun _ => True) (fun _ _ _ _ e => intDer_injective e) (fun _ _ => trivial)
    (fun _ _ => trivial) h

theorem noticeRef_eq_of {n n' : NoticeReference}
    (h1 : n.organization.kind.tagNumber = n'.organization.kind.tagNumber ∧ n.organization.content = n'.organization.content)
    (h2 : n.noticeNumbers.map intDer = n'.noticeNumbers.map intDer) : n = n' := by
  obtain ⟨o, l⟩ := n
  obtain ⟨o', l'⟩ := n'
  simp only at h1 h2
  rw [str_eq_of h1.1 h1.2, intDers_injective h2]

theorem oidValid_qtCps : oidQtCps.valid := by simp [Asn1Spec.Oid.valid, oidQtCps, idPkix]
theorem oidValid_qtUnotice : oidQtUnotice.valid := by simp [Asn1Spec.Oid.valid, oidQtUnotice, idPkix]

theorem PolicyQualifier.der_injective {q r : PolicyQualifier} (hq : q.Syntax) (hr : r.Syntax)
    (e : q.der = r.der) : q = r := by
  cases q <;> cases r <;>
    simp only [PolicyQualifier.der, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, true_and, and_true,
      PolicyQualifier.Syntax, PolicyQualifier.cps.injEq, PolicyQualifier.userNotice.injEq,
      PolicyQualifier.other.injEq] at e hq hr ⊢
  · have := Str.der_injective e
    simpa using this
  · exact absurd (oidDer_injective oidValid_qtCps oidValid_qtUnotice e.1) (by decide)
  · exact absurd (oidDer_injective oidValid_qtCps hr.1 e.1).symm hr.2.1
  · exact absurd (oidDer_injective oidValid_qtUnotice oidValid_qtCps e.1) (by decide)
  · rename_i n t n' t'
    cases n <;> cases n' <;> cases t <;> cases t' <;>
      simp only [optDer, List.nil_append, List.cons_append, List.cons.injEq, NoticeReference.der, seqDer,
        Str.der, Asn1Spec.Node.cons.injEq, Asn1Spec.Node.prim.injEq, reduceCtorEq, and_false, true_and, and_true,
        Option.some.injEq, Asn1Spec.Tag.univ, Asn1Spec.Tag.mk.injEq] at e ⊢
    all_goals first
      | rfl
      | exact str_eq_of e.1 e.2
      | exact noticeRef_eq_of e.1 e.2
      | exact ⟨noticeRef_eq_of e.1.1 e.1.2, str_eq_of e.2.1 e.2.2⟩
  · exact absurd (oidDer_injective oidValid_qtUnotice hr.1 e.1).symm hr.2.2
  · exact absurd (oidDer_injective hq.1 oidValid_qtCps e.1) hq.2.1
  · exact absurd (oidDer_injective hq.1 oidValid_qtUnotice e.1) hq.2.2
  · exact ⟨oidDer_injective hq.1 hr.1 e.1, e.2⟩

/-- The syntax `ExtValue.Syntax` asks of each certificate policy. -/
def PolicyInformationOk (p : PolicyInformation) : Prop :=
  p.policyIdentifier.valid ∧ ∀ qs, p.policyQualifiers = some qs → qs ≠ [] ∧ ∀ q ∈ qs, q.Syntax

theorem PolicyInformation.der_injective {p q : PolicyInformation} (hp : PolicyInformationOk p)
    (hq : PolicyInformationOk q) (e : p.der = q.der) : p = q := by
  obtain ⟨o, qs⟩ := p
  obtain ⟨o', qs'⟩ := q
  simp only [PolicyInformationOk] at hp hq
  cases qs <;> cases qs' <;>
    simp only [PolicyInformation.der, optDer, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, List.nil_append,
      List.cons_append, true_and, and_true, reduceCtorEq, and_false, PolicyInformation.mk.injEq,
      Option.some.injEq] at e ⊢
  · exact oidDer_injective hp.1 hq.1 e
  · rename_i l l'
    exact ⟨oidDer_injective hp.1 hq.1 e.1,
      map_inj_on (P := PolicyQualifier.Syntax) (fun _ _ ha hb => PolicyQualifier.der_injective ha hb)
        (hp.2 l rfl).2 (hq.2 l' rfl).2 e.2⟩

theorem GeneralSubtree.der_injective {t u : GeneralSubtree} (ht : t.base.Syntax) (hu : u.base.Syntax)
    (e : t.der = u.der) : t = u := by
  obtain ⟨b, m, x⟩ := t
  obtain ⟨b', m', x'⟩ := u
  simp only at ht hu
  simp only [GeneralSubtree.der, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq,
    List.cons_append, true_and] at e
  obtain ⟨eb, e⟩ := e
  rw [GeneralName.der_injective ht hu eb]
  by_cases h0 : m = 0 <;> by_cases h0' : m' = 0 <;> cases x <;> cases x' <;>
    simp only [h0, h0', ite_true, ite_false, optDer, List.nil_append, List.cons_append, List.cons.injEq,
      Asn1Spec.Node.prim.injEq, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, reduceCtorEq, and_false, false_and, true_and, and_true,
      GeneralSubtree.mk.injEq, Option.some.injEq, List.append_nil] at e ⊢ <;>
    first
    | omega
    | exact intContent_nat_injective e
    | exact ⟨by omega, intContent_nat_injective e⟩
    | exact ⟨intContent_nat_injective e.1, intContent_nat_injective e.2⟩
    | exact ⟨intContent_nat_injective e, rfl⟩
    | skip

/-- The syntax `DistributionPoint.Syntax` asks of a distribution point name. -/
def DPNameOk (n : DistributionPointName) : Prop :=
  match n with
  | .fullName gs => GeneralNamesSyntax gs
  | .nameRelativeToCRLIssuer r => RDN.Syntax r

theorem DistributionPointName.der_injective (a b : DistributionPointName) (ha : DPNameOk a)
    (hb : DPNameOk b) (e : a.der = b.der) : a = b := by
  cases a <;> cases b <;>
    simp only [DPNameOk, DistributionPointName.der, Asn1Spec.Node.cons.injEq, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, Nat.reduceEqDiff,
      true_and, false_and, DistributionPointName.fullName.injEq,
      DistributionPointName.nameRelativeToCRLIssuer.injEq] at e ha hb ⊢
  · exact generalNames_injective ha hb e
  · exact map_inj_on (P := fun a : ATV => a.type.valid) (fun _ _ ha hb => ATV.der_injective ha hb)
      ha.2.1 hb.2.1 e

theorem DistributionPoint.der_injective {d d' : DistributionPoint} (hd : d.Syntax) (hd' : d'.Syntax)
    (e : d.der = d'.der) : d = d' := by
  obtain ⟨n, r, c⟩ := d
  obtain ⟨n', r', c'⟩ := d'
  obtain ⟨hn, -, hc⟩ := hd
  obtain ⟨hn', -, hc'⟩ := hd'
  simp only at hn hc hn' hc'
  simp only [DistributionPoint.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
  have hname := @DistributionPointName.der_injective
  cases n <;> cases n' <;> cases r <;> cases r' <;> cases c <;> cases c' <;>
    simp only [optDer, List.nil_append, List.cons_append, List.cons.injEq, Asn1Spec.Node.prim.injEq, Asn1Spec.Node.cons.injEq,
      Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, reduceCtorEq, and_false, false_and, true_and, and_true,
      DistributionPoint.mk.injEq, Option.some.injEq, List.append_nil] at e ⊢ <;>
    first
    | rfl
    | exact hname _ _ (hn _ rfl) (hn' _ rfl) e
    | exact bitContent_injective e
    | exact generalNames_injective (hc _ rfl) (hc' _ rfl) e
    | exact ⟨hname _ _ (hn _ rfl) (hn' _ rfl) e.1, bitContent_injective e.2⟩
    | exact ⟨hname _ _ (hn _ rfl) (hn' _ rfl) e.1, generalNames_injective (hc _ rfl) (hc' _ rfl) e.2⟩
    | exact ⟨bitContent_injective e.1, generalNames_injective (hc _ rfl) (hc' _ rfl) e.2⟩
    | exact ⟨hname _ _ (hn _ rfl) (hn' _ rfl) e.1, bitContent_injective e.2.1,
        generalNames_injective (hc _ rfl) (hc' _ rfl) e.2.2⟩

theorem AccessDescription.der_injective {a b : AccessDescription} (ha : a.Syntax) (hb : b.Syntax)
    (e : a.der = b.der) : a = b := by
  obtain ⟨m, l⟩ := a
  obtain ⟨m', l'⟩ := b
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp only at ha1 ha2 hb1 hb2
  simp only [AccessDescription.der, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, true_and, and_true] at e
  rw [oidDer_injective ha1 hb1 e.1, GeneralName.der_injective ha2 hb2 e.2]

theorem oid_ne_of_decide {a b : Oid} (h : decide (a = b) = false) : a ≠ b := by
  simpa using h

/-- RFC 5280 4.2: for one extension OID, one extension value per DER value
among the values with the section 4.2 syntax. -/
theorem ExtValue.der_injective {v w : ExtValue} (ho : v.oid = w.oid) (hv : v.Syntax) (hw : w.Syntax)
    (e : v.der = w.der) : v = w := by
  cases v <;> cases w <;> simp only [ExtValue.oid] at ho <;>
    first
    | (exact absurd ho (oid_ne_of_decide (by decide)))
    | skip
  all_goals simp only [ExtValue.Syntax] at hv hw
  case authorityKeyIdentifier.authorityKeyIdentifier k i s k' i' s' =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    cases k <;> cases k' <;> cases i <;> cases i' <;> cases s <;> cases s' <;>
      simp only [optDer, List.nil_append, List.cons_append, List.cons.injEq, Asn1Spec.Node.prim.injEq, Asn1Spec.Node.cons.injEq,
        Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, reduceCtorEq, and_false, false_and, true_and, and_true,
        ExtValue.authorityKeyIdentifier.injEq, Option.some.injEq, List.append_nil] at e ⊢ <;>
      first
      | rfl
      | exact e
      | exact intContent_injective e
      | exact generalNames_injective (hv _ rfl) (hw _ rfl) e
      | exact ⟨e.1, generalNames_injective (hv _ rfl) (hw _ rfl) e.2⟩
      | exact ⟨e.1, intContent_injective e.2⟩
      | exact ⟨generalNames_injective (hv _ rfl) (hw _ rfl) e.1, intContent_injective e.2⟩
      | exact ⟨e.1, generalNames_injective (hv _ rfl) (hw _ rfl) e.2.1, intContent_injective e.2.2⟩
  case subjectKeyIdentifier.subjectKeyIdentifier =>
    simp only [ExtValue.der, octetsDer, Asn1Spec.Node.prim.injEq, true_and] at e
    rw [e]
  case keyUsage.keyUsage =>
    simp only [ExtValue.der, bitsDer, Asn1Spec.Node.prim.injEq, true_and] at e
    rw [bitContent_injective e]
  case certificatePolicies.certificatePolicies ps ps' =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := PolicyInformationOk) (fun _ _ ha hb => PolicyInformation.der_injective ha hb)
      hv.2 hw.2 e]
  case policyMappings.policyMappings ms ms' =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := fun m : Oid × Oid => m.1.valid ∧ m.2.valid)
      (fun a b ha hb e => by
        simp only [Asn1Spec.Node.cons.injEq, List.cons.injEq, true_and, and_true] at e
        exact Prod.ext (oidDer_injective ha.1 hb.1 e.1) (oidDer_injective ha.2 hb.2 e.2))
      hv.2 hw.2 e]
  case subjectAltName.subjectAltName =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [generalNames_injective hv hw e]
  case issuerAltName.issuerAltName =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [generalNames_injective hv hw e]
  case subjectDirectoryAttributes.subjectDirectoryAttributes =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := fun a : Attribute => a.type.valid)
      (fun a b ha hb e => by
        obtain ⟨t, vs⟩ := a
        obtain ⟨t', vs'⟩ := b
        simp only [setDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, true_and, and_true] at e ha hb
        rw [oidDer_injective ha hb e.1, e.2])
      (fun a h => (hv.2 a h).1) (fun a h => (hw.2 a h).1) e]
  case basicConstraints.basicConstraints ca pl ca' pl' =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    cases ca <;> cases ca' <;> cases pl <;> cases pl' <;>
      simp only [optDer, ite_true, ite_false, Bool.false_eq_true, List.nil_append, List.cons_append,
        List.cons.injEq, boolDer, intDer, Asn1Spec.Node.prim.injEq, Asn1Spec.Tag.univ, Asn1Spec.Tag.mk.injEq, reduceCtorEq, and_false,
        false_and, true_and, and_true, Nat.reduceEqDiff, ExtValue.basicConstraints.injEq,
        Option.some.injEq, List.append_nil] at e ⊢ <;>
      first
      | rfl
      | exact intContent_nat_injective e
      | exact intContent_nat_injective e.2
      | (simp [boolContent] at e)
  case nameConstraints.nameConstraints p x p' x' =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    have hts : ∀ ts ts' : List GeneralSubtree, GeneralSubtreesSyntax ts → GeneralSubtreesSyntax ts' →
        ts.map GeneralSubtree.der = ts'.map GeneralSubtree.der → ts = ts' := fun ts ts' h h' e =>
      map_inj_on (P := fun t : GeneralSubtree => t.base.Syntax)
        (fun _ _ ha hb => GeneralSubtree.der_injective ha hb) h.2 h'.2 e
    cases p <;> cases p' <;> cases x <;> cases x' <;>
      simp only [optDer, List.nil_append, List.cons_append, List.cons.injEq, Asn1Spec.Node.cons.injEq,
        Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, reduceCtorEq, and_false, false_and, true_and, and_true,
        ExtValue.nameConstraints.injEq, Option.some.injEq, List.append_nil] at e ⊢ <;>
      first
      | rfl
      | exact hts _ _ (hv.1 _ rfl) (hw.1 _ rfl) e
      | exact hts _ _ (hv.2 _ rfl) (hw.2 _ rfl) e
      | exact ⟨hts _ _ (hv.1 _ rfl) (hw.1 _ rfl) e.1, hts _ _ (hv.2 _ rfl) (hw.2 _ rfl) e.2⟩
  case policyConstraints.policyConstraints r i r' i' =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    cases r <;> cases r' <;> cases i <;> cases i' <;>
      simp only [optDer, List.nil_append, List.cons_append, List.cons.injEq, Asn1Spec.Node.prim.injEq,
        Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, reduceCtorEq, and_false, false_and, true_and, and_true,
        ExtValue.policyConstraints.injEq, Option.some.injEq, List.append_nil] at e ⊢ <;>
      first
      | rfl
      | exact intContent_nat_injective e
      | exact ⟨intContent_nat_injective e.1, intContent_nat_injective e.2⟩
  case extKeyUsage.extKeyUsage =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := Asn1Spec.Oid.valid) (fun _ _ ha hb => oidDer_injective ha hb) hv.2 hw.2 e]
  case cRLDistributionPoints.cRLDistributionPoints =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := DistributionPoint.Syntax) (fun _ _ ha hb => DistributionPoint.der_injective ha hb)
      hv.2 hw.2 e]
  case inhibitAnyPolicy.inhibitAnyPolicy =>
    simp only [ExtValue.der, intDer, Asn1Spec.Node.prim.injEq, true_and] at e
    rw [intContent_nat_injective e]
  case freshestCRL.freshestCRL =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := DistributionPoint.Syntax) (fun _ _ ha hb => DistributionPoint.der_injective ha hb)
      hv.2 hw.2 e]
  case authorityInfoAccess.authorityInfoAccess =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := AccessDescription.Syntax) (fun _ _ ha hb => AccessDescription.der_injective ha hb)
      hv.2 hw.2 e]
  case subjectInfoAccess.subjectInfoAccess =>
    simp only [ExtValue.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at e
    rw [map_inj_on (P := AccessDescription.Syntax) (fun _ _ ha hb => AccessDescription.der_injective ha hb)
      hv.2 hw.2 e]

/-- RFC 5280 4.2: an extension's octets decode to at most one value of its
type. -/
theorem extDecodes_unique {o : Oid} {b : Bytes} {v w : ExtValue} (hv : ExtDecodes o b v)
    (hw : ExtDecodes o b w) : v = w :=
  ExtValue.der_injective (hv.1.trans hw.1.symm) hv.2.1 hw.2.1
    (Asn1Spec.node_encode_inj (hv.2.2.1).lengthsOk (hw.2.2.1).lengthsOk (hv.2.2.2.trans hw.2.2.2.symm))

end Properties
end X509Spec

end
