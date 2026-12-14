import Asn1.Facts.PrimUnique
import Charsets.Iso2022
import Charsets.PrepFacts
import Charsets.Repertoire
import X509.Spec.ProtoSpec
import X509.Spec.ProtoSpec.Tail10

section

namespace X509Spec
open Classical
export Asn1Spec (digits2 digits4 utf8Encode Oid StringKind Node Node.prim Node.cons Node.tag Node.encode Node.encodeAll Node.IsDer Tag Tag.univ
  Tag.ctx TagClass SetOfOrder lexLe)
export Charsets.Iso2022 (held)
noncomputable section
/-- Matching of attribute values is symmetric. -/
theorem NameMatching.valueMatch_symm (M : NameMatching) (o : Oid) (v w : Node)
    (h : M.valueMatch o v w) : M.valueMatch o w v := by
  unfold NameMatching.valueMatch at h ⊢
  by_cases ho : o = oidDomainComponent ∨ o = oidEmailAddress
  · simp only [ho, ↓reduceIte] at h ⊢
    obtain ⟨a, b, hv, hw, hab⟩ := h
    exact ⟨b, a, hw, hv, hab.symm⟩
  · have hswap : (IsDirectoryStringValue w ∨ IsDirectoryStringValue v) ↔
        (IsDirectoryStringValue v ∨ IsDirectoryStringValue w) := Or.comm
    simp only [ho, ↓reduceIte, hswap] at h ⊢
    by_cases hd : IsDirectoryStringValue v ∨ IsDirectoryStringValue w
    · simp only [hd, ↓reduceIte] at h ⊢
      obtain ⟨s, t, hv, hw, a, b, ha, hb, hm⟩ := h
      exact ⟨t, s, hw, hv, b, a, hb, ha, hm.symm⟩
    · simp only [hd, ↓reduceIte] at h ⊢
      exact M.otherSymm o v w h

/-- A string value has one kind and one content. -/
theorem Str.der_injective {s t : Str} (h : s.der = t.der) : s = t := by
  obtain ⟨k, c⟩ := s
  obtain ⟨k', c'⟩ := t
  unfold Str.der Tag.univ at h
  injection h with htag hcontent
  injection htag with _ hnum
  have hk : k = k' := by
    cases k <;> cases k' <;> first | rfl | (simp [Asn1Spec.StringKind.tagNumber] at hnum)
  subst hk
  subst hcontent
  rfl

/-- Only the DirectoryString kinds transcode. -/
theorem NameMatching.transcode_kind (M : NameMatching) {s : Str} {a : List Nat}
    (h : M.Transcodes s a) : isDirectoryString s.kind := by
  unfold NameMatching.Transcodes at h
  cases hk : s.kind <;> simp only [hk] at h <;> simp [isDirectoryString]

/-- A string value transcodes to one string. -/
theorem NameMatching.transcodes_unique (M : NameMatching) {s : Str} {a b : List Nat}
    (ha : M.Transcodes s a) (hb : M.Transcodes s b) : a = b := by
  unfold NameMatching.Transcodes at ha hb
  cases hk : s.kind <;> simp only [hk] at ha hb
  · exact Asn1Spec.stringContent_unique ha hb
  · exact Asn1Spec.stringContent_unique ha hb
  · exact Option.some.inj (ha.2.symm.trans hb.2)
  · exact Asn1Spec.stringContent_unique ha.2 hb.2
  · exact Asn1Spec.stringContent_unique ha.2 hb.2

/-- Matching of attribute values is transitive. -/
theorem NameMatching.valueMatch_trans (M : NameMatching) (o : Oid) (u v w : Node)
    (huv : M.valueMatch o u v) (hvw : M.valueMatch o v w) : M.valueMatch o u w := by
  unfold NameMatching.valueMatch at huv hvw ⊢
  by_cases ho : o = oidDomainComponent ∨ o = oidEmailAddress
  · simp only [ho, ↓reduceIte] at huv hvw ⊢
    obtain ⟨a, b, hu, hv, hab⟩ := huv
    obtain ⟨b', c, hv', hw, hbc⟩ := hvw
    have hb : b = b' := by
      have := Str.der_injective (hv.symm.trans hv')
      injection this
    subst hb
    exact ⟨a, c, hu, hw, hab.trans hbc⟩
  · simp only [ho, ↓reduceIte] at huv hvw ⊢
    have strings : ∀ {x y : Node}, (∃ s t : Str, x = s.der ∧ y = t.der ∧ M.stringMatch s t) →
        IsDirectoryStringValue x ∧ IsDirectoryStringValue y := by
      rintro x y ⟨s, t, hx, hy, a, b, ha, hb, _⟩
      exact ⟨⟨s, hx, M.transcode_kind ha⟩, ⟨t, hy, M.transcode_kind hb⟩⟩
    by_cases hd : IsDirectoryStringValue u ∨ IsDirectoryStringValue v
    · simp only [hd, ↓reduceIte] at huv
      have hdv := (strings huv).2
      have hdu := (strings huv).1
      simp only [hdv, true_or, ↓reduceIte] at hvw
      simp only [hdu, true_or, ↓reduceIte]
      obtain ⟨s, t, hu, hv, a, b, ha, hb, hab⟩ := huv
      obtain ⟨t', r, hv', hw, b', c, hb', hc, hbc⟩ := hvw
      have ht : t = t' := Str.der_injective (hv.symm.trans hv')
      subst ht
      have hbb := M.transcodes_unique hb hb'
      subst hbb
      exact ⟨s, r, hu, hw, a, c, ha, hc, hab.trans hbc⟩
    · simp only [hd, ↓reduceIte] at huv
      have hnu : ¬ IsDirectoryStringValue u := fun h => hd (.inl h)
      have hnv : ¬ IsDirectoryStringValue v := fun h => hd (.inr h)
      by_cases hdw : IsDirectoryStringValue w
      · simp only [hdw, or_true, ↓reduceIte] at hvw
        exact absurd (strings hvw).1 hnv
      · simp only [hnv, hdw, or_self, ↓reduceIte] at hvw
        simp only [hnu, hdw, or_self, ↓reduceIte]
        exact M.otherTrans o u v w huv hvw

end
namespace MailExamples
theorem codes_bytesOf (l : List Nat) (small : ∀ c ∈ l, c < 256) : (bytesOf l).codes = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [bytesOf, Bytes.codes, List.map_cons, List.map_map] at ih ⊢
    rw [ih (fun x hx => small x (List.mem_cons_of_mem _ hx))]
    simp [Nat.mod_eq_of_lt (small c (List.mem_cons_self ..))]

theorem mailAddress_rfc822 (R : Recognition) (b : Bytes) :
    R.MailAddress (.rfc822Name b) = some b.codes := rfl

theorem mailAddress_smtp (R : Recognition) (aware : R.SmtpUtf8Aware) (b : Bytes) :
    R.MailAddress (smtp b) = some b.codes := by
  simp [Recognition.MailAddress, GeneralName.smtpUtf8Mailbox?, smtp, aware]

theorem constraintForm_smtp (R : Recognition) (aware : R.SmtpUtf8Aware) (b : Bytes) :
    R.ConstraintForm (smtp b) = .rfc822Name := by
  simp [Recognition.ConstraintForm, mailAddress_smtp R aware]

/-- For an RFC 9598 application, a mail address and the unbounded
rfc822Name subtree compare by `MailWithin9598`. -/
theorem inSubtree_mail (R : Recognition) (M : NameMatching) (g : GeneralName) (n : List Nat)
    (aware : R.SmtpUtf8Aware) (addr : R.MailAddress g = some n) :
    R.InSubtree M g subtree ↔ MailWithin9598 n hostCodes := by
  unfold Recognition.InSubtree
  rw [addr]
  simp [subtree, aware, GeneralSubtree.Unbounded, host,
    codes_bytesOf hostCodes (by decide)]

/-- "example.com" is an RFC 5321 domain. -/
theorem host_domain : MailDomain hostCodes := by
  refine Or.inl ⟨[[101, 120, 97, 109, 112, 108, 101], [99, 111, 109]], by decide, ?_, rfl⟩
  simp [SubDomain, isLdh, isLetDig, isAlpha, isUpper, isLower, isDigit]

theorem within (lp : List Nat) (nonempty : lp ≠ []) :
    MailWithin9598 (lp ++ [64] ++ hostCodes) hostCodes :=
  ⟨lp, hostCodes, hostCodes, rfl, nonempty, by decide, host_domain, Or.inr ⟨by decide, rfl⟩,
    Or.inr ⟨by decide, rfl⟩⟩

/-- Against a host constraint, the address's last `c.length` octets must
equal the constraint, ignoring ASCII case. -/
theorem mailWithin_host_suffix {n c : List Nat} (noAt : 64 ∉ c) (noDot : c.head? ≠ some 46)
    (h : MailWithin9598 n c) : CiEq (n.drop (n.length - c.length)) c := by
  obtain ⟨lp, d, cd, rfl, -, -, -, part, inside⟩ := h
  obtain ⟨clp, rfl, -⟩ | ⟨-, rfl⟩ := part
  · exact absurd (by simp) noAt
  · obtain ⟨r, rfl, -⟩ | ⟨-, same⟩ := inside
    · exact absurd rfl noDot
    · have length : d.length = cd.length := by
        simpa using congrArg List.length same
      have drop : (lp ++ [64] ++ d).drop ((lp ++ [64] ++ d).length - cd.length) = d := by
        have prefixLength : (lp ++ [64] ++ d).length - cd.length = (lp ++ [64]).length := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [prefixLength, List.drop_left]
      rw [drop]
      exact same

theorem outside (lp : List Nat) : ¬ MailWithin9598 (lp ++ [64] ++ otherCodes) hostCodes := by
  intro h
  have suffix := mailWithin_host_suffix (by decide) (by decide) h
  have drop : (lp ++ [64] ++ otherCodes).drop ((lp ++ [64] ++ otherCodes).length - hostCodes.length) =
      [104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101] := by
    simp [otherCodes, hostCodes, List.drop_append]
  rw [drop] at suffix
  simp [CiEq, hostCodes, foldCase, isUpper] at suffix

/-- The pair: both forms inside, neither form outside. -/
theorem paired (R : Recognition) (M : NameMatching) (aware : R.SmtpUtf8Aware) :
    R.InSubtree M (.rfc822Name asciiInside) subtree ∧
    R.InSubtree M (smtp utf8Inside) subtree ∧
    ¬ R.InSubtree M (.rfc822Name asciiOutside) subtree ∧
    ¬ R.InSubtree M (smtp utf8Outside) subtree := by
  rw [inSubtree_mail R M _ _ aware (mailAddress_rfc822 R _),
    inSubtree_mail R M _ _ aware (mailAddress_smtp R aware _),
    inSubtree_mail R M _ _ aware (mailAddress_rfc822 R _),
    inSubtree_mail R M _ _ aware (mailAddress_smtp R aware _)]
  simp only [asciiInside, utf8Inside, asciiOutside, utf8Outside]
  rw [codes_bytesOf _ (by decide), codes_bytesOf _ (by decide), codes_bytesOf _ (by decide),
    codes_bytesOf _ (by decide)]
  exact ⟨within _ (by decide), within _ (by decide), outside _, outside _⟩

/-- Permitted: a certificate holding an SmtpUTF8Mailbox outside every
processed rfc822Name subtree must be rejected, by the mail subtree alone. -/
theorem smtp_outside_permitted_rejected (R : Recognition) (M : NameMatching) (crit : Bool)
    (ex : Option (List GeneralSubtree)) (q : Parsed) (aware : R.SmtpUtf8Aware)
    (processed : R.ProcessesSubtree subtree)
    (holds : q.ConstrainedName (smtp utf8Outside)) :
    SubtreesMustReject R M crit (some [subtree]) ex q := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨[subtree], smtp utf8Outside, rfl, holds,
    ⟨subtree, List.mem_singleton_self _, processed, ?_⟩, ?_⟩)))
  · rw [constraintForm_smtp R aware]
    rfl
  · rintro ⟨t, member, -, -, inside⟩
    rw [List.mem_singleton] at member
    subst member
    exact (paired R M aware).2.2.2 inside

/-- Excluded: a certificate holding an SmtpUTF8Mailbox inside a processed
excluded rfc822Name subtree must be rejected. -/
theorem smtp_inside_excluded_rejected (R : Recognition) (M : NameMatching) (crit : Bool)
    (pe : Option (List GeneralSubtree)) (q : Parsed) (aware : R.SmtpUtf8Aware)
    (processed : R.ProcessesSubtree subtree)
    (holds : q.ConstrainedName (smtp utf8Inside)) :
    SubtreesMustReject R M crit pe (some [subtree]) q :=
  Or.inr (Or.inr (Or.inl ⟨[subtree], subtree, smtp utf8Inside, rfl, List.mem_singleton_self _,
    processed, holds, (paired R M aware).2.1⟩))

end MailExamples
end X509Spec

end
