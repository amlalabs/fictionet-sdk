import X509.Facts.Content

section

/-!
# Certificates and extension values: one value per DER value

Each `der` function of `X509ProtoSpec` that maps a certificate, or a
section 4.2 extension value, to its DER value is injective on the values
the spec's `Syntax` predicates allow. With `Asn1Spec.node_encode_inj` this says
a certificate's encoding has one meaning (RFC 5280 4.1: the certificate is
the DER encoding of the `Certificate` value).
-/

namespace X509Spec
namespace Properties


theorem map_inj_on {α β : Type} {f : α → β} {P : α → Prop}
    (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ {l l' : List α}, (∀ a ∈ l, P a) → (∀ a ∈ l', P a) → l.map f = l'.map f → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: l', hl, hl', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b (hl a (by simp)) (hl' b (by simp)) h.1,
      map_inj_on hf (fun x hx => hl x (by simp [hx])) (fun x hx => hl' x (by simp [hx])) h.2]

theorem oidDer_injective {o o' : Oid} (ho : o.valid) (ho' : o'.valid) (h : oidDer o = oidDer o') :
    o = o' := by
  simp only [oidDer, Asn1Spec.Node.prim.injEq, true_and] at h
  exact oidContent_injective ho ho' h

theorem intDer_injective {v w : Int} (h : intDer v = intDer w) : v = w := by
  simp only [intDer, Asn1Spec.Node.prim.injEq, true_and] at h
  exact intContent_injective h

theorem intContent_nat_injective {v w : Nat} (h : intContent (v : Int) = intContent (w : Int)) : v = w := by
  have := intContent_injective h
  omega

/-! ## Names and the certificate fields (RFC 5280 4.1) -/

theorem AlgorithmIdentifier.der_injective {a b : AlgorithmIdentifier} (ha : a.algorithm.valid)
    (hb : b.algorithm.valid) (h : a.der = b.der) : a = b := by
  obtain ⟨o, p⟩ := a
  obtain ⟨o', p'⟩ := b
  simp only at ha hb
  simp only [AlgorithmIdentifier.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at h
  cases p <;> cases p' <;> simp [optDer] at h
  · rw [oidDer_injective ha hb h]
  · rw [oidDer_injective ha hb h.1, h.2]

theorem ATV.der_injective {a b : ATV} (ha : a.type.valid) (hb : b.type.valid) (h : a.der = b.der) :
    a = b := by
  obtain ⟨t, v⟩ := a
  obtain ⟨t', v'⟩ := b
  simp only at ha hb
  simp only [ATV.der, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, and_true, true_and] at h
  rw [oidDer_injective ha hb h.1, h.2]

theorem rdnDer_injective {r r' : RDN} (hr : RDN.Syntax r) (hr' : RDN.Syntax r') (h : rdnDer r = rdnDer r') :
    r = r' := by
  simp only [rdnDer, setDer, Asn1Spec.Node.cons.injEq, true_and] at h
  exact map_inj_on (P := fun a : ATV => a.type.valid) (fun a b ha hb => ATV.der_injective ha hb)
    hr.2.1 hr'.2.1 h

theorem DName.der_injective {n n' : DName} (hn : n.Syntax) (hn' : n'.Syntax) (h : n.der = n'.der) :
    n = n' := by
  simp only [DName.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at h
  exact map_inj_on (P := RDN.Syntax) (fun a b ha hb => rdnDer_injective ha hb) hn hn' h

theorem Validity.der_injective {v w : Validity} (h1 : v.notBefore.Syntax) (h2 : v.notAfter.Syntax)
    (h1' : w.notBefore.Syntax) (h2' : w.notAfter.Syntax) (h : v.der = w.der) : v = w := by
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := w
  simp only at h1 h2 h1' h2'
  simp only [Validity.der, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, and_true, true_and] at h
  rw [Time.der_injective h1 h1' h.1, Time.der_injective h2 h2' h.2]

theorem SubjectPublicKeyInfo.der_injective {s t : SubjectPublicKeyInfo} (hs : s.algorithm.algorithm.valid)
    (ht : t.algorithm.algorithm.valid) (h : s.der = t.der) : s = t := by
  obtain ⟨a, k⟩ := s
  obtain ⟨a', k'⟩ := t
  simp only at hs ht
  simp only [SubjectPublicKeyInfo.der, bitsDer, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, Asn1Spec.Node.prim.injEq,
    and_true, true_and] at h
  rw [AlgorithmIdentifier.der_injective hs ht h.1, bitContent_injective h.2]

theorem Extension.der_injective {e f : Extension} (he : e.extnID.valid) (hf : f.extnID.valid)
    (h : e.der = f.der) : e = f := by
  obtain ⟨o, c, v⟩ := e
  obtain ⟨o', c', v'⟩ := f
  simp only at he hf
  simp only [Extension.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at h
  cases c <;> cases c' <;> simp [boolDer, octetsDer, Asn1Spec.Tag.univ] at h
  · rw [oidDer_injective he hf h.1, h.2]
  · rw [oidDer_injective he hf h.1, h.2]

theorem TBSCertificate.der_injective {t t' : TBSCertificate}
    (hs : t.signature.algorithm.valid) (hs' : t'.signature.algorithm.valid)
    (hk : t.subjectPublicKeyInfo.algorithm.algorithm.valid)
    (hk' : t'.subjectPublicKeyInfo.algorithm.algorithm.valid)
    (hi : t.issuer.Syntax) (hi' : t'.issuer.Syntax) (hu : t.subject.Syntax) (hu' : t'.subject.Syntax)
    (hb : t.validity.notBefore.Syntax) (ha : t.validity.notAfter.Syntax)
    (hb' : t'.validity.notBefore.Syntax) (ha' : t'.validity.notAfter.Syntax)
    (he : ∀ es, t.extensions = some es → ∀ e ∈ es, e.extnID.valid)
    (he' : ∀ es, t'.extensions = some es → ∀ e ∈ es, e.extnID.valid)
    (h : t.der = t'.der) : t = t' := by
  obtain ⟨v, s, sig, iss, val, sub, spki, iu, su, ex⟩ := t
  obtain ⟨v', s', sig', iss', val', sub', spki', iu', su', ex'⟩ := t'
  simp only at hs hs' hk hk' hi hi' hu hu' hb ha hb' ha' he he'
  simp only [TBSCertificate.der, seqDer, Asn1Spec.Node.cons.injEq, true_and] at h
  -- the version element, present exactly when the version is not v1
  obtain ⟨hvv, hrest⟩ : v = v' ∧ _ := by
    by_cases h0 : v = 0 <;> by_cases h0' : v' = 0 <;>
      simp only [h0, h0', ite_true, ite_false, List.nil_append, List.cons_append, List.append_assoc,
        List.cons.injEq, Asn1Spec.Node.cons.injEq, true_and, and_true] at h
    · exact ⟨by rw [h0, h0'], h⟩
    · simp [intDer] at h
    · simp [intDer] at h
    · exact ⟨intDer_injective h.1, h.2⟩
  clear h
  subst hvv
  have h := hrest
  clear hrest
  obtain ⟨h1, h2, h3, h4, h5, h6, h⟩ := h
  have := intDer_injective h1; subst this
  have := AlgorithmIdentifier.der_injective hs hs' h2; subst this
  have := DName.der_injective hi hi' h3; subst this
  have := Validity.der_injective hb ha hb' ha' h4; subst this
  have := DName.der_injective hu hu' h5; subst this
  have := SubjectPublicKeyInfo.der_injective hk hk' h6; subst this
  have hex : ∀ es es' : List Extension, (∀ e ∈ es, e.extnID.valid) → (∀ e ∈ es', e.extnID.valid) →
      es.map Extension.der = es'.map Extension.der → es = es' := by
    intro es es' h1 h2 h
    exact map_inj_on (P := fun e : Extension => e.extnID.valid)
      (fun a b ha hb => Extension.der_injective ha hb) h1 h2 h
  cases iu <;> cases iu' <;> cases su <;> cases su' <;> cases ex <;> cases ex' <;>
    simp only [optDer, List.nil_append, List.cons_append, List.cons.injEq, List.nil_eq, List.cons_ne_nil,
      reduceCtorEq, Asn1Spec.Node.prim.injEq, Asn1Spec.Node.cons.injEq, Asn1Spec.Tag.ctx, Asn1Spec.Tag.mk.injEq, and_true, true_and, and_false,
      false_and, Nat.reduceEqDiff, List.append_nil] at h <;>
    first
    | rfl
    | (simp only [TBSCertificate.mk.injEq, Option.some.injEq, true_and, and_true]
       first
       | exact bitContent_injective h
       | exact hex _ _ (he _ rfl) (he' _ rfl) h
       | exact ⟨bitContent_injective h.1, bitContent_injective h.2⟩
       | exact ⟨bitContent_injective h.1, hex _ _ (he _ rfl) (he' _ rfl) h.2⟩
       | exact ⟨bitContent_injective h.1, bitContent_injective h.2.1, hex _ _ (he _ rfl) (he' _ rfl) h.2.2⟩)

/-- RFC 5280 4.1: one certificate per DER value, among certificates whose
fields have the syntax the spec requires. -/
theorem Certificate.der_injective {c c' : Certificate} (hc : c.Syntax) (hc' : c'.Syntax)
    (h : c.der = c'.der) : c = c' := by
  obtain ⟨t, a, s⟩ := c
  obtain ⟨t', a', s'⟩ := c'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hc
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8', -⟩ := hc'
  simp only [Certificate.der, bitsDer, seqDer, Asn1Spec.Node.cons.injEq, List.cons.injEq, Asn1Spec.Node.prim.injEq,
    and_true, true_and] at h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h1' h2' h3' h4' h5' h6' h7' h8'
  rw [TBSCertificate.der_injective h1 h1' h3 h3' h4 h4' h5 h5' h6 h7 h6' h7'
      (fun es hes e he => (h8 es hes).2 e he) (fun es hes e he => (h8' es hes).2 e he) h.1,
    AlgorithmIdentifier.der_injective h2 h2' h.2.1, bitContent_injective h.2.2]

end Properties
end X509Spec

end
