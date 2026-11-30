import X509.Facts.Extensions
import X509.Facts.PathExamples

section

/-!
# The certificate parser contract is satisfiable, and rejecting everything breaks it

`ParserSpec R parse` (RFC 5280 4.1, 4.2 and the receiver rules of 4.1.2)
asks three things of a parser for recognition set `R`: what it accepts is
a valid, rule-abiding decoding of the input; every rejection is justified;
and every certificate with no mandatory rejection, no broken rule and no
refusable form is accepted with exactly its value.

* `Parsed.valid_unique`: a well-formed certificate encoding has one valid
  decoding under `R` (one certificate, one content per extension).
* `refParse` is a parser that accepts exactly the certificates clause 3
  names and gives every other input a justified rejection;
  `refParse_meets_spec` proves it meets `ParserSpec R` for every `R`.
  It is defined by choice over the spec's own predicates, which is what a
  satisfiability witness needs: the content of the proof is that its
  choices are forced (`Parsed.valid_unique`) and that every input falls in
  one of the justified cases (`exists_valid_or_malformed`).
* `rejectAll_fails`: a parser that rejects every input does not meet
  `ParserSpec R`, for any `R`: the RFC 5280 certificate `leaf` of
  `X509PathExamples` (a v3 certificate with no extensions) must be accepted.
-/

namespace X509Spec
namespace Properties

/-! ## One decoding per encoding -/

theorem contentsMatch_unique {R : Recognition} :
    ∀ {es : List Extension} {ks ks' : List ExtnContent},
      ContentsMatch R es ks → ContentsMatch R es ks' → ks = ks'
  | [], [], [], _, _ => rfl
  | e :: es, k :: ks, k' :: ks', h, h' => by
    simp only [ContentsMatch] at h h'
    rw [contentsMatch_unique h.2 h'.2]
    split at h
    · rename_i hin
      rw [ite_eq_left hin] at h'
      obtain ⟨v, rfl, hv⟩ := h.1
      obtain ⟨v', rfl, hv'⟩ := h'.1
      rw [extDecodes_unique hv hv']
    · rename_i hin
      rw [ite_eq_right hin] at h'
      rw [h.1, h'.1]
  | [], [], _ :: _, _, h' => by simp [ContentsMatch] at h'
  | [], _ :: _, _, h, _ => by simp [ContentsMatch] at h
  | _ :: _, [], _, h, _ => by simp [ContentsMatch] at h
  | _ :: _, _ :: _, [], _, h' => by simp [ContentsMatch] at h'

theorem cert_unique {c c' : Certificate} (hc : c.Syntax) (hc' : c'.Syntax)
    (e : c.der.encode = c'.der.encode) : c = c' :=
  Certificate.der_injective hc hc' (Asn1Spec.node_encode_inj (hc.2.2.2.2.2.2.2.2).lengthsOk (hc'.2.2.2.2.2.2.2.2).lengthsOk e)

/-- RFC 5280 4.1, 4.2: a byte string is the encoding of at most one valid
decoded certificate under a recognition set. -/
theorem Parsed.valid_unique {R : Recognition} {p q : Parsed} (hp : p.Valid R) (hq : q.Valid R)
    (e : p.encode = q.encode) : p = q := by
  obtain ⟨c, ks⟩ := p
  obtain ⟨c', ks'⟩ := q
  have hc : c = c' := cert_unique hp.1 hq.1 e
  subst hc
  have := contentsMatch_unique hp.2 hq.2
  subst this
  rfl

/-! ## Every encoding of a certificate decodes, or has a malformed recognized extension -/

open Classical in
/-- The content `ContentsMatch` asks for, chosen per extension. -/
noncomputable def contentFor (R : Recognition) (e : Extension) : ExtnContent :=
  if h : e.extnID ∈ R.oids ∧ ∃ v, ExtDecodes e.extnID e.extnValue v then .known (Classical.choose h.2)
  else .opaque

theorem contentsMatch_contentFor (R : Recognition) :
    ∀ es : List Extension, (∀ e ∈ es, e.extnID ∈ R.oids → ∃ v, ExtDecodes e.extnID e.extnValue v) →
      ContentsMatch R es (es.map (contentFor R))
  | [], _ => trivial
  | e :: es, h => by
    simp only [List.map_cons, ContentsMatch]
    refine ⟨?_, contentsMatch_contentFor R es (fun e' he' => h e' (by simp [he']))⟩
    split
    · rename_i hin
      have hd := h e (by simp) hin
      refine ⟨Classical.choose hd, ?_, Classical.choose_spec hd⟩
      unfold contentFor
      rw [dite_eq_left ⟨hin, hd⟩]
    · rename_i hin
      unfold contentFor
      rw [dite_eq_right (fun h => hin h.1)]

theorem exists_valid_or_malformed (R : Recognition) {input : Bytes} {c : Certificate}
    (hc : Denotes input c) :
    (∃ p : Parsed, p.Valid R ∧ p.encode = input) ∨ Justified R input (.malformedExtension
      (Classical.epsilon fun o => ∃ e ∈ c.tbsCertificate.extensions.getD [], o ∈ R.oids ∧ e.extnID = o ∧
        ¬ ∃ v, ExtDecodes o e.extnValue v)) := by
  by_cases hall : ∀ e ∈ c.tbsCertificate.extensions.getD [], e.extnID ∈ R.oids →
      ∃ v, ExtDecodes e.extnID e.extnValue v
  · left
    exact ⟨⟨c, (c.tbsCertificate.extensions.getD []).map (contentFor R)⟩,
      ⟨hc.1, contentsMatch_contentFor R _ hall⟩, hc.2⟩
  · right
    have hex : ∃ o, ∃ e ∈ c.tbsCertificate.extensions.getD [], o ∈ R.oids ∧ e.extnID = o ∧
        ¬ ∃ v, ExtDecodes o e.extnValue v := by
      simp only [not_forall] at hall
      obtain ⟨e, he, hin, hno⟩ := hall
      exact ⟨e.extnID, e, he, hin, rfl, hno⟩
    obtain ⟨e, he, hin, hid, hno⟩ := Classical.epsilon_spec hex
    exact ⟨c, hc, hin, e, he, hid, hid ▸ hno⟩

/-! ## A parser that meets the contract -/

/-- Some decoding of the input breaks a `CertRule`. -/
def BreaksRule (R : Recognition) (input : Bytes) : Prop :=
  ∃ r, ∃ q : Parsed, (q.Valid R ∨ q.Valid Recognition.full) ∧ q.encode = input ∧ q.Violates r

open Classical in
/-- A parser for recognition set `R`: decode, then reject exactly when a
mandatory rejection, a broken rule or a refusable form applies. -/
noncomputable def refParse (R : Recognition) (input : Bytes) : Except Rejection Parsed :=
  if h : ∃ p : Parsed, p.Valid R ∧ p.encode = input then
    if hm : ∃ m, (Classical.choose h).Must R m then .error (.mandatory (Classical.choose hm))
    else if hr : BreaksRule R input then .error (.rule (Classical.choose hr))
    else if hc : ∃ ch, (Classical.choose h).Uses R ch then .error (.choice (Classical.choose hc))
    else .ok (Classical.choose h)
  else if hd : ∃ c, Denotes input c then
    .error (.malformedExtension (Classical.epsilon fun o =>
      ∃ e ∈ (Classical.choose hd).tbsCertificate.extensions.getD [], o ∈ R.oids ∧ e.extnID = o ∧
        ¬ ∃ v, ExtDecodes o e.extnValue v))
  else .error .notDer

/-- RFC 5280 4.1, 4.2: the parser contract is satisfiable for every
recognition set. -/
theorem refParse_meets_spec (R : Recognition) : ParserSpec R (refParse R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro input p hp
    unfold refParse at hp
    split at hp
    · rename_i h
      split at hp
      · cases hp
      · rename_i hm
        split at hp
        · cases hp
        · split at hp
          · cases hp
          · cases hp
            obtain ⟨hv, he⟩ := Classical.choose_spec h
            exact ⟨hv, he, fun m hm' => hm ⟨m, hm'⟩⟩
    · split at hp <;> cases hp
  · intro input r hr
    unfold refParse at hr
    split at hr
    · rename_i h
      obtain ⟨hv, he⟩ := Classical.choose_spec h
      split at hr
      · rename_i hm
        cases hr
        exact ⟨_, hv, he, Classical.choose_spec hm⟩
      · split at hr
        · rename_i hb
          cases hr
          exact Classical.choose_spec hb
        · split at hr
          · rename_i hc
            cases hr
            exact ⟨_, hv, he, Classical.choose_spec hc⟩
          · cases hr
    · rename_i h
      split at hr
      · rename_i hd
        cases hr
        rcases exists_valid_or_malformed R (Classical.choose_spec hd) with hv | hj
        · exact absurd hv h
        · exact hj
      · rename_i hd
        cases hr
        exact hd
  · intro p hp hm hq hc
    have h : ∃ q : Parsed, q.Valid R ∧ q.encode = p.encode := ⟨p, hp, rfl⟩
    have hp' : Classical.choose h = p :=
      Parsed.valid_unique (Classical.choose_spec h).1 hp (Classical.choose_spec h).2
    unfold refParse
    rw [dite_eq_left h, dite_eq_right (fun ⟨m, hm'⟩ => hm m (hp' ▸ hm')),
      dite_eq_right (fun ⟨r, q, hq', he, hv⟩ => hq q hq' he r hv),
      dite_eq_right (fun ⟨ch, hc'⟩ => hc ch (hp' ▸ hc')), hp']

/-! ## Rejecting every input breaks the contract -/

open Path.Examples in
/-- The leaf of `X509PathExamples`, field by field. -/
theorem leaf_eq : leaf = ⟨⟨⟨2, 1, ⟨⟨[1, 3, 101, 112]⟩, none⟩, [[⟨oidDomainComponent, Str.der ⟨.ia5, [114]⟩⟩]],
    ⟨.utc (day 1), .utc (day 2)⟩, [[⟨oidDomainComponent, Str.der ⟨.ia5, [108]⟩⟩]],
    ⟨⟨⟨[1, 3, 101, 112]⟩, none⟩, [true]⟩, none, none, none⟩, ⟨⟨[1, 3, 101, 112]⟩, none⟩,
    Algorithms.octetBits leafSignature⟩, []⟩ := rfl

open Path.Examples in
theorem leaf_valid (R : Recognition) : leaf.Valid R := ⟨leafSyntax, trivial⟩

open Path.Examples in
theorem leaf_no_violation : ∀ r, ¬ leaf.Violates r := by
  intro r
  cases r <;>
    rw [leaf_eq] <;>
    simp [Parsed.Violates, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs,
      intContent, intBytes, AttributeValueOk, directoryStringBound, oidDomainComponent, oidAtCountryName,
      oidAtSerialNumber, oidAtDnQualifier, oidEmailAddress, oidAtCommonName, oidAtName, oidAtSurname,
      oidAtGivenName, oidAtInitials, oidAtGenerationQualifier, oidAtLocalityName, oidAtStateOrProvinceName,
      oidAtOrganizationName, oidAtOrganizationalUnitName, oidAtTitle, oidAtPseudonym, idAt,
      Parsed.CriticalOid, Parsed.HasOid, Parsed.isCA, Parsed.keyUsageBit, Parsed.AltName, Parsed.Subtree,
      Parsed.Policy, Parsed.DistPoints, Parsed.NameAt, Parsed.ATVs, Time.dateTime, day]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

open Path.Examples in
theorem leaf_no_must (R : Recognition) : ∀ m, ¬ leaf.Must R m := by
  intro m
  cases m <;>
    simp [Parsed.Must, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs, leaf,
      Parsed.NameAt]
  rename_i site
  cases site <;> simp

open Path.Examples in
theorem leaf_no_choice (R : Recognition) : ∀ ch, ¬ leaf.Uses R ch := by
  intro ch
  cases ch <;>
    rw [leaf_eq] <;>
    simp [Parsed.Uses, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs,
      mustReceiveAttributeTypes, Str.der, oidDomainComponent, Asn1Spec.StringKind.tagNumber,
      Parsed.NameAt, Parsed.AltName, Parsed.Policy, Parsed.ATVs, Time.dateTime, day]
  refine ⟨?_, ?_⟩ <;> intro x hx _ <;> obtain ⟨k, c⟩ := x <;> cases k <;> simp_all [Asn1Spec.Tag.univ]

open Path.Examples in
/-- Every valid decoding of the leaf's encoding, under any recognition set,
is the leaf: it has no extensions to decode differently. -/
theorem leaf_only_decoding {R : Recognition} {q : Parsed} (hq : q.Valid R) (e : q.encode = leaf.encode) :
    q = leaf := by
  obtain ⟨c, ks⟩ := q
  have hc : c = leaf.cert := cert_unique hq.1 leafSyntax e
  subst hc
  have := contentsMatch_unique (R := R) hq.2 (es := []) (ks' := []) trivial
  subst this
  rfl

open Path.Examples in
/-- RFC 5280 4.1, 4.1.2.1 ("conforming implementations MUST recognize
version 3 certificates"): the leaf must be accepted with exactly its value. -/
theorem parserSpec_accepts_leaf {R : Recognition} {parse : Bytes → Except Rejection Parsed}
    (h : ParserSpec R parse) : parse leaf.encode = .ok leaf :=
  h.2.2 leaf (leaf_valid R) (leaf_no_must R)
    (fun q hq e r => by
      rcases hq with hq | hq
      · rw [leaf_only_decoding hq e]; exact leaf_no_violation r
      · rw [leaf_only_decoding hq e]; exact leaf_no_violation r)
    (leaf_no_choice R)

/-- A parser that rejects every input does not meet `ParserSpec`. -/
theorem rejectAll_fails (R : Recognition) (reason : Bytes → Rejection) :
    ¬ ParserSpec R (fun b => .error (reason b)) := by
  intro h
  have := parserSpec_accepts_leaf h
  cases this

end Properties
end X509Spec

end
