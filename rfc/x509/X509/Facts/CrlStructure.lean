import X509.Facts.Extensions
import X509.Spec.Crl

import X509.Spec.Crl.Rules6
section

/-!
# CRLs: one value per DER value

RFC 5280 5.1: a CRL is the DER encoding of a `CertificateList`. The `der`
functions of `X509CrlSpec` for the CRL, its entries and its extension
values (5.2, 5.3) are injective on the values the spec's `Syntax`
predicates allow, so a CRL encoding has at most one valid decoding
(`ParsedCrl.valid_unique` in `CrlParser`).
-/

namespace X509Spec
namespace Properties

open Crl

/-! ## Optional fields told apart by their tags -/

/-- An optional field: absent, or one element that satisfies `P`. -/
def OptP (P : Node → Prop) (a : List Node) : Prop := a = [] ∨ ∃ x, a = [x] ∧ P x

/-- An optional field is told apart from what follows it when the next
element can never be taken for it. -/
theorem peelP {P : Node → Prop} {a b r s : List Node} (ha : OptP P a) (hb : OptP P b)
    (hr : ∀ x, r.head? = some x → ¬ P x) (hs : ∀ x, s.head? = some x → ¬ P x) (e : a ++ r = b ++ s) :
    a = b ∧ r = s := by
  rcases ha with rfl | ⟨x, rfl, hx⟩ <;> rcases hb with rfl | ⟨y, rfl, hy⟩
  · exact ⟨rfl, by simpa using e⟩
  · simp only [List.nil_append, List.singleton_append] at e
    subst e
    exact absurd hy (hr y rfl)
  · simp only [List.nil_append, List.singleton_append] at e
    subst e
    exact absurd hx (hs x rfl)
  · simp only [List.singleton_append, List.cons.injEq] at e
    rw [e.1, e.2]
    exact ⟨rfl, rfl⟩

/-- An optional field: absent, or one element with tag `T`. -/
def OptTagged (T : Tag) (a : List Node) : Prop := OptP (fun x => x.tag = T) a

theorem peel {T : Tag} {a b r s : List Node} (ha : OptTagged T a) (hb : OptTagged T b)
    (hr : ∀ x ∈ r, x.tag ≠ T) (hs : ∀ x ∈ s, x.tag ≠ T) (e : a ++ r = b ++ s) : a = b ∧ r = s :=
  peelP ha hb (fun x hx => hr x (List.mem_of_head? hx)) (fun x hx => hs x (List.mem_of_head? hx)) e

theorem optP_opt {α : Type} {P : Node → Prop} (x : Option α) (f : α → Node) (hf : ∀ a, P (f a)) :
    OptP P (optDer x f) := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl, hf _⟩

theorem optTagged_opt {α : Type} {T : Tag} (x : Option α) (f : α → Node) (hf : ∀ a, (f a).tag = T) :
    OptTagged T (optDer x f) := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl, hf _⟩

theorem optTagged_ite {T : Tag} (b : Bool) (d : Node) (hd : d.tag = T) :
    OptTagged T (if b then [d] else []) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr ⟨d, rfl, hd⟩

theorem mem_opt_tag {α : Type} {x : Option α} {f : α → Node} {T : Tag} (hf : ∀ a, (f a).tag = T) :
    ∀ d ∈ optDer x f, d.tag = T := by
  cases x <;> simp [optDer, hf]

theorem mem_ite_tag {b : Bool} {d : Node} {T : Tag} (hd : d.tag = T) :
    ∀ e ∈ (if b then [d] else []), e.tag = T := by
  cases b <;> simp [hd]

theorem ite_single_injective {b b' : Bool} {d : Node} (e : (if b then [d] else []) = (if b' then [d] else [])) :
    b = b' := by
  cases b <;> cases b' <;> simp_all

/-! ## Issuing distribution point (RFC 5280 5.2.5) -/

theorem IssuingDistributionPoint.der_injective {i j : IssuingDistributionPoint} (hi : i.Syntax)
    (hj : j.Syntax) (e : i.der = j.der) : i = j := by
  obtain ⟨dp, u, ca, rs, ind, ab⟩ := i
  obtain ⟨dp', u', ca', rs', ind', ab'⟩ := j
  obtain ⟨hdp, -⟩ := hi
  obtain ⟨hdp', -⟩ := hj
  simp only at hdp hdp'
  simp only [IssuingDistributionPoint.der, seqDer, Asn1Spec.Node.cons.injEq, true_and, List.append_assoc] at e
  have t0 : ∀ a : DistributionPointName, (Node.cons (Asn1Spec.Tag.ctx 0) [a.der]).tag = Asn1Spec.Tag.ctx 0 := fun _ => rfl
  have t3 : ∀ r : List Bool, (Node.prim (Asn1Spec.Tag.ctx 3) (bitContent r)).tag = Asn1Spec.Tag.ctx 3 := fun _ => rfl
  have ne : ∀ {m n : Nat}, m ≠ n → ∀ {d : Node}, d.tag = Asn1Spec.Tag.ctx m → d.tag ≠ Asn1Spec.Tag.ctx n := by
    intro m n h d hd hd'
    rw [hd] at hd'
    simp [Asn1Spec.Tag.ctx] at hd'
    exact h hd'
  have tagsAfter : ∀ (k : Nat) (u ca : Bool) (rs : Option (List Bool)) (ind ab : Bool),
      ∀ x ∈ (if u then [Node.prim (Asn1Spec.Tag.ctx 1) (boolContent true)] else []) ++
        ((if ca then [Node.prim (Asn1Spec.Tag.ctx 2) (boolContent true)] else []) ++
        (optDer rs (fun r => Node.prim (Asn1Spec.Tag.ctx 3) (bitContent r)) ++
        ((if ind then [Node.prim (Asn1Spec.Tag.ctx 4) (boolContent true)] else []) ++
        (if ab then [Node.prim (Asn1Spec.Tag.ctx 5) (boolContent true)] else [])))),
      k = 0 → x.tag ≠ Asn1Spec.Tag.ctx k := by
    intro k u ca rs ind ab x hx hk
    subst hk
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx | hx | hx
    · exact ne (by decide) (mem_ite_tag rfl x hx)
    · exact ne (by decide) (mem_ite_tag rfl x hx)
    · exact ne (by decide) (mem_opt_tag t3 x hx)
    · exact ne (by decide) (mem_ite_tag rfl x hx)
    · exact ne (by decide) (mem_ite_tag rfl x hx)
  obtain ⟨e0, e⟩ := peel (optTagged_opt dp _ t0) (optTagged_opt dp' _ t0)
    (fun x hx => tagsAfter 0 u ca rs ind ab x hx rfl) (fun x hx => tagsAfter 0 u' ca' rs' ind' ab' x hx rfl) e
  have hrest : ∀ (k : Nat), 1 ≤ k → ∀ (ca : Bool) (rs : Option (List Bool)) (ind ab : Bool),
      ∀ x ∈ (if ca then [Node.prim (Asn1Spec.Tag.ctx 2) (boolContent true)] else []) ++
        (optDer rs (fun r => Node.prim (Asn1Spec.Tag.ctx 3) (bitContent r)) ++
        ((if ind then [Node.prim (Asn1Spec.Tag.ctx 4) (boolContent true)] else []) ++
        (if ab then [Node.prim (Asn1Spec.Tag.ctx 5) (boolContent true)] else []))), k < 2 → x.tag ≠ Asn1Spec.Tag.ctx k := by
    intro k hk1 ca rs ind ab x hx hk2
    have : k = 1 := by omega
    subst this
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · exact ne (by decide) (mem_ite_tag rfl x hx)
    · exact ne (by decide) (mem_opt_tag t3 x hx)
    · exact ne (by decide) (mem_ite_tag rfl x hx)
    · exact ne (by decide) (mem_ite_tag rfl x hx)
  obtain ⟨e1, e⟩ := peel (T := Asn1Spec.Tag.ctx 1) (optTagged_ite u _ rfl) (optTagged_ite u' _ rfl)
    (fun x hx => hrest 1 (Nat.le_refl _) ca rs ind ab x hx (by decide))
    (fun x hx => hrest 1 (Nat.le_refl _) ca' rs' ind' ab' x hx (by decide)) e
  obtain ⟨e2, e⟩ := peel (optTagged_ite ca _ rfl) (optTagged_ite ca' _ rfl)
    (fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact ne (by decide) (mem_opt_tag t3 x hx)
      · exact ne (by decide) (mem_ite_tag rfl x hx)
      · exact ne (by decide) (mem_ite_tag rfl x hx))
    (fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact ne (by decide) (mem_opt_tag t3 x hx)
      · exact ne (by decide) (mem_ite_tag rfl x hx)
      · exact ne (by decide) (mem_ite_tag rfl x hx)) e
  obtain ⟨e3, e⟩ := peel (optTagged_opt rs _ t3) (optTagged_opt rs' _ t3)
    (fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ne (by decide) (mem_ite_tag rfl x hx)
      · exact ne (by decide) (mem_ite_tag rfl x hx))
    (fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ne (by decide) (mem_ite_tag rfl x hx)
      · exact ne (by decide) (mem_ite_tag rfl x hx)) e
  obtain ⟨e4, e5⟩ := peel (optTagged_ite ind _ rfl) (optTagged_ite ind' _ rfl)
    (fun x hx => ne (by decide) (mem_ite_tag rfl x hx))
    (fun x hx => ne (by decide) (mem_ite_tag rfl x hx)) e
  have hdpEq : dp = dp' := by
    cases dp <;> cases dp' <;> simp only [optDer, List.cons.injEq, Asn1Spec.Node.cons.injEq, and_true, true_and,
      List.nil_eq, List.cons_ne_nil] at e0
    · rfl
    · rw [DistributionPointName.der_injective _ _ (hdp _ rfl) (hdp' _ rfl) e0]
  have hrsEq : rs = rs' := by
    cases rs <;> cases rs' <;> simp only [optDer, List.cons.injEq, Asn1Spec.Node.prim.injEq, and_true, true_and,
      List.nil_eq, List.cons_ne_nil] at e3
    · rfl
    · rw [bitContent_injective e3]
  rw [hdpEq, ite_single_injective e1, ite_single_injective e2, hrsEq, ite_single_injective e4,
    ite_single_injective e5]

/-! ## CRL extension values (RFC 5280 5.2) and entry extension values (5.3) -/

theorem CRLReason.value_injective {r s : CRLReason} (h : r.value = s.value) : r = s := by
  cases r <;> cases s <;> simp_all [CRLReason.value]

theorem crlOid_ne_of_decide {a b : Oid} (h : decide (a = b) = false) : a ≠ b := by
  simpa using h

/-- For one CRL extension OID, one value per DER value among the values
with the section 5.2 syntax. -/
theorem CrlExtValue.der_injective {v w : CrlExtValue} (ho : v.oid = w.oid) (hv : v.Syntax) (hw : w.Syntax)
    (e : v.der = w.der) : v = w := by
  cases v <;> cases w <;> simp only [CrlExtValue.oid] at ho <;>
    first
    | (exact absurd ho (crlOid_ne_of_decide (by decide)))
    | skip
  all_goals simp only [CrlExtValue.Syntax, CrlExtValue.der] at hv hw e
  case authorityKeyIdentifier.authorityKeyIdentifier =>
    have := ExtValue.der_injective (by rfl) hv hw e
    simp only [ExtValue.authorityKeyIdentifier.injEq] at this
    rw [this.1, this.2.1, this.2.2]
  case issuerAltName.issuerAltName =>
    have := ExtValue.der_injective (by rfl) hv hw e
    simp only [ExtValue.issuerAltName.injEq] at this
    rw [this]
  case crlNumber.crlNumber => rw [intDer_injective e]
  case deltaCrlIndicator.deltaCrlIndicator => rw [intDer_injective e]
  case issuingDistributionPoint.issuingDistributionPoint =>
    rw [IssuingDistributionPoint.der_injective hv hw e]
  case freshestCRL.freshestCRL =>
    have := ExtValue.der_injective (by rfl) hv hw e
    simp only [ExtValue.freshestCRL.injEq] at this
    rw [this]
  case authorityInfoAccess.authorityInfoAccess =>
    have := ExtValue.der_injective (by rfl) hv hw e
    simp only [ExtValue.authorityInfoAccess.injEq] at this
    rw [this]

theorem crlExtDecodes_unique {o : Oid} {b : Bytes} {v w : CrlExtValue} (hv : CrlExtDecodes o b v)
    (hw : CrlExtDecodes o b w) : v = w :=
  CrlExtValue.der_injective (hv.1.trans hw.1.symm) hv.2.1 hw.2.1
    (Asn1Spec.node_encode_inj (hv.2.2.1).lengthsOk (hw.2.2.1).lengthsOk (hv.2.2.2.trans hw.2.2.2.symm))

/-- For one CRL entry extension OID, one value per DER value. -/
theorem EntryExtValue.der_injective {v w : EntryExtValue} (ho : v.oid = w.oid) (hv : v.Syntax)
    (hw : w.Syntax) (e : v.der = w.der) : v = w := by
  cases v <;> cases w <;> simp only [EntryExtValue.oid] at ho <;>
    first
    | (exact absurd ho (crlOid_ne_of_decide (by decide)))
    | skip
  all_goals simp only [EntryExtValue.Syntax, EntryExtValue.der, Asn1Spec.Node.prim.injEq, true_and, seqDer,
    Asn1Spec.Node.cons.injEq] at hv hw e
  case reasonCode.reasonCode =>
    rw [CRLReason.value_injective (intContent_nat_injective e)]
  case invalidityDate.invalidityDate => rw [genContent_injective hv hw e]
  case certificateIssuer.certificateIssuer => rw [generalNames_injective hv hw e]

theorem entryExtDecodes_unique {o : Oid} {b : Bytes} {v w : EntryExtValue} (hv : EntryExtDecodes o b v)
    (hw : EntryExtDecodes o b w) : v = w :=
  EntryExtValue.der_injective (hv.1.trans hw.1.symm) hv.2.1 hw.2.1
    (Asn1Spec.node_encode_inj (hv.2.2.1).lengthsOk (hw.2.2.1).lengthsOk (hv.2.2.2.trans hw.2.2.2.symm))

/-! ## The CRL (RFC 5280 5.1) -/

/-- The syntax `CertificateList.Syntax` asks of a revoked-certificate entry. -/
def EntryOk (r : RevokedCertificate) : Prop :=
  r.revocationDate.Syntax ∧ ∀ es, r.crlEntryExtensions = some es → es ≠ [] ∧ ∀ e ∈ es, e.extnID.valid

theorem extensions_injective {es es' : List Extension} (h : ∀ e ∈ es, e.extnID.valid)
    (h' : ∀ e ∈ es', e.extnID.valid) (e : es.map Extension.der = es'.map Extension.der) : es = es' :=
  map_inj_on (P := fun e : Extension => e.extnID.valid) (fun _ _ ha hb => Extension.der_injective ha hb)
    h h' e

theorem RevokedCertificate.der_injective {r s : RevokedCertificate} (hr : EntryOk r) (hs : EntryOk s)
    (e : r.der = s.der) : r = s := by
  obtain ⟨n, t, x⟩ := r
  obtain ⟨n', t', x'⟩ := s
  obtain ⟨ht, hx⟩ := hr
  obtain ⟨ht', hx'⟩ := hs
  simp only at ht hx ht' hx'
  simp only [RevokedCertificate.der, seqDer, Asn1Spec.Node.cons.injEq, true_and, List.cons_append,
    List.cons.injEq, List.nil_append] at e
  obtain ⟨e1, e2, e3⟩ := e
  rw [intDer_injective e1, Time.der_injective ht ht' e2]
  cases x <;> cases x' <;> simp only [optDer, List.cons.injEq, Asn1Spec.Node.cons.injEq, and_true, true_and,
    List.nil_eq, List.cons_ne_nil] at e3
  · rfl
  · rw [extensions_injective (hx _ rfl).2 (hx' _ rfl).2 e3]

theorem TBSCertList.der_injective {t t' : TBSCertList}
    (hs : t.signature.algorithm.valid) (hs' : t'.signature.algorithm.valid)
    (hi : t.issuer.Syntax) (hi' : t'.issuer.Syntax) (hu : t.thisUpdate.Syntax) (hu' : t'.thisUpdate.Syntax)
    (hn : ∀ n, t.nextUpdate = some n → n.Syntax) (hn' : ∀ n, t'.nextUpdate = some n → n.Syntax)
    (hr : ∀ rs, t.revokedCertificates = some rs → ∀ r ∈ rs, EntryOk r)
    (hr' : ∀ rs, t'.revokedCertificates = some rs → ∀ r ∈ rs, EntryOk r)
    (he : ∀ es, t.crlExtensions = some es → ∀ e ∈ es, e.extnID.valid)
    (he' : ∀ es, t'.crlExtensions = some es → ∀ e ∈ es, e.extnID.valid)
    (e : t.der = t'.der) : t = t' := by
  obtain ⟨v, sig, iss, tu, nu, rv, ex⟩ := t
  obtain ⟨v', sig', iss', tu', nu', rv', ex'⟩ := t'
  simp only at hs hs' hi hi' hu hu' hn hn' hr hr' he he'
  simp only [TBSCertList.der, seqDer, Asn1Spec.Node.cons.injEq, true_and, List.append_assoc] at e
  -- the optional version: an INTEGER, while the next field is a SEQUENCE
  obtain ⟨hv, e⟩ := peelP (P := fun x => x.tag = Asn1Spec.Tag.univ 2) (optTagged_opt v intDer (fun _ => rfl))
    (optTagged_opt v' intDer (fun _ => rfl))
    (fun x hx => by simp at hx; subst hx; simp [AlgorithmIdentifier.der, seqDer, Node.tag, Asn1Spec.Tag.univ])
    (fun x hx => by simp at hx; subst hx; simp [AlgorithmIdentifier.der, seqDer, Node.tag, Asn1Spec.Tag.univ]) e
  simp only [List.cons_append, List.cons.injEq, List.nil_append] at e
  obtain ⟨e1, e2, e3, e⟩ := e
  have timeTag : ∀ t : Time, t.der.tag = Asn1Spec.Tag.univ 23 ∨ t.der.tag = Asn1Spec.Tag.univ 24 := by
    intro t; cases t <;> simp [Time.der, Node.tag]
  have afterNext : ∀ (rv : Option (List RevokedCertificate)) (ex : Option (List Extension)) x,
      (optDer rv (fun rs => seqDer (rs.map RevokedCertificate.der)) ++
        optDer ex (fun es => Node.cons (Asn1Spec.Tag.ctx 0) [seqDer (es.map Extension.der)])).head? = some x →
      ¬ (x.tag = Asn1Spec.Tag.univ 23 ∨ x.tag = Asn1Spec.Tag.univ 24) := by
    intro rv ex x hx
    cases rv <;> cases ex <;> simp [optDer] at hx <;> subst hx <;> simp [Node.tag, seqDer, Asn1Spec.Tag.univ, Asn1Spec.Tag.ctx]
  obtain ⟨hnu, e⟩ := peelP (P := fun x => x.tag = Asn1Spec.Tag.univ 23 ∨ x.tag = Asn1Spec.Tag.univ 24)
    (optP_opt nu Time.der timeTag) (optP_opt nu' Time.der timeTag)
    (afterNext rv ex) (afterNext rv' ex') e
  obtain ⟨hrv, hex⟩ := peelP (P := fun x => x.tag = Asn1Spec.Tag.univ 16)
    (optTagged_opt rv _ (fun _ => rfl)) (optTagged_opt rv' _ (fun _ => rfl))
    (fun x hx => by cases ex <;> simp [optDer] at hx; subst hx; simp [Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.univ])
    (fun x hx => by cases ex' <;> simp [optDer] at hx; subst hx; simp [Node.tag, Asn1Spec.Tag.ctx, Asn1Spec.Tag.univ]) e
  have hvEq : v = v' := by
    cases v <;> cases v' <;> simp only [optDer, List.cons.injEq, and_true, List.nil_eq,
      List.cons_ne_nil] at hv
    · rfl
    · rw [intDer_injective hv]
  have hnEq : nu = nu' := by
    cases nu <;> cases nu' <;> simp only [optDer, List.cons.injEq, and_true, List.nil_eq,
      List.cons_ne_nil] at hnu
    · rfl
    · rw [Time.der_injective (hn _ rfl) (hn' _ rfl) hnu]
  have hrvEq : rv = rv' := by
    cases rv <;> cases rv' <;> simp only [optDer, List.cons.injEq, and_true, List.nil_eq,
      List.cons_ne_nil, seqDer, Asn1Spec.Node.cons.injEq, true_and] at hrv
    · rfl
    · rw [map_inj_on (P := EntryOk) (fun _ _ ha hb => RevokedCertificate.der_injective ha hb)
        (hr _ rfl) (hr' _ rfl) hrv]
  have hexEq : ex = ex' := by
    cases ex <;> cases ex' <;> simp only [optDer, List.cons.injEq, and_true, List.nil_eq,
      List.cons_ne_nil, seqDer, Asn1Spec.Node.cons.injEq, true_and] at hex
    · rfl
    · rw [extensions_injective (he _ rfl) (he' _ rfl) hex]
  rw [hvEq, AlgorithmIdentifier.der_injective hs hs' e1, DName.der_injective hi hi' e2,
    Time.der_injective hu hu' e3, hnEq, hrvEq, hexEq]

/-- RFC 5280 5.1: one CRL per DER value, among CRLs whose fields have the
syntax the spec requires. -/
theorem CertificateList.der_injective {c c' : CertificateList} (hc : c.Syntax) (hc' : c'.Syntax)
    (e : c.der = c'.der) : c = c' := by
  obtain ⟨t, a, s⟩ := c
  obtain ⟨t', a', s'⟩ := c'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hc
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', -⟩ := hc'
  simp only [CertificateList.der, bitsDer, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, Asn1Spec.Node.prim.injEq,
    and_true, true_and] at e
  simp only at h1 h2 h3 h4 h5 h6 h7 h1' h2' h3' h4' h5' h6' h7'
  rw [TBSCertList.der_injective h1 h1' h3 h3' h4 h4' h5 h5' h6 h6'
      (fun es hes e he => (h7 es hes).2 e he) (fun es hes e he => (h7' es hes).2 e he) e.1,
    AlgorithmIdentifier.der_injective h2 h2' e.2.1, bitContent_injective e.2.2]

end Properties
end X509Spec

end
