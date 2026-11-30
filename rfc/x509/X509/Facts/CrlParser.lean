import X509.Facts.CrlStructure
import X509.Facts.Encoder

section

/-!
# The CRL parser contract is satisfiable, and rejecting everything breaks it

`CrlParserSpec R parse` (RFC 5280 5, 5.2, 5.3): an accepted input is a
valid decoding of it, every rejection is justified, and every usable CRL
that breaks no rule and uses no refusable form is accepted with exactly its
value.

* `ParsedCrl.valid_unique`: a CRL encoding has one valid decoding.
* `refParseCrl_meets_spec`: `refParseCrl R` meets `CrlParserSpec R` for
  every recognition set.
* `crlRejectAll_fails`: a parser that rejects every input does not:
  `exampleCrl`, a version 1 CRL with a next update and no entries ("required
  to process both version 1 and version 2 complete CRLs", 5), must be
  accepted.
-/

namespace X509Spec
namespace Properties

open Crl

/-! ## One decoding per encoding -/

theorem crlContentsMatch_unique {R : CrlRecognition} :
    ∀ {es : List Extension} {ks ks' : List CrlExtnContent},
      CrlContentsMatch R es ks → CrlContentsMatch R es ks' → ks = ks'
  | [], [], [], _, _ => rfl
  | e :: es, k :: ks, k' :: ks', h, h' => by
    simp only [CrlContentsMatch] at h h'
    rw [crlContentsMatch_unique h.2 h'.2]
    split at h
    · rename_i hin
      rw [ite_eq_left hin] at h'
      obtain ⟨v, rfl, hv⟩ := h.1
      obtain ⟨v', rfl, hv'⟩ := h'.1
      rw [crlExtDecodes_unique hv hv']
    · rename_i hin
      rw [ite_eq_right hin] at h'
      rw [h.1, h'.1]
  | [], [], _ :: _, _, h' => by simp [CrlContentsMatch] at h'
  | [], _ :: _, _, h, _ => by simp [CrlContentsMatch] at h
  | _ :: _, [], _, h, _ => by simp [CrlContentsMatch] at h
  | _ :: _, _ :: _, [], _, h' => by simp [CrlContentsMatch] at h'

theorem entryContentsMatch_unique {R : CrlRecognition} :
    ∀ {es : List Extension} {ks ks' : List EntryExtnContent},
      EntryContentsMatch R es ks → EntryContentsMatch R es ks' → ks = ks'
  | [], [], [], _, _ => rfl
  | e :: es, k :: ks, k' :: ks', h, h' => by
    simp only [EntryContentsMatch] at h h'
    rw [entryContentsMatch_unique h.2 h'.2]
    split at h
    · rename_i hin
      rw [ite_eq_left hin] at h'
      obtain ⟨v, rfl, hv⟩ := h.1
      obtain ⟨v', rfl, hv'⟩ := h'.1
      rw [entryExtDecodes_unique hv hv']
    · rename_i hin
      rw [ite_eq_right hin] at h'
      rw [h.1, h'.1]
  | [], [], _ :: _, _, h' => by simp [EntryContentsMatch] at h'
  | [], _ :: _, _, h, _ => by simp [EntryContentsMatch] at h
  | _ :: _, [], _, h, _ => by simp [EntryContentsMatch] at h
  | _ :: _, _ :: _, [], _, h' => by simp [EntryContentsMatch] at h'

theorem entriesMatch_unique {R : CrlRecognition} :
    ∀ {rs : List RevokedCertificate} {kss kss' : List (List EntryExtnContent)},
      EntriesMatch R rs kss → EntriesMatch R rs kss' → kss = kss'
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, h' => by
    simp only [EntriesMatch] at h h'
    rw [entryContentsMatch_unique h.1 h'.1, entriesMatch_unique h.2 h'.2]
  | [], [], _ :: _, _, h' => by simp [EntriesMatch] at h'
  | [], _ :: _, _, h, _ => by simp [EntriesMatch] at h
  | _ :: _, [], _, h, _ => by simp [EntriesMatch] at h
  | _ :: _, _ :: _, [], _, h' => by simp [EntriesMatch] at h'

theorem crl_unique {c c' : CertificateList} (hc : c.Syntax) (hc' : c'.Syntax)
    (e : c.der.encode = c'.der.encode) : c = c' :=
  CertificateList.der_injective hc hc' (Asn1Spec.node_encode_inj (hc.2.2.2.2.2.2.2).lengthsOk (hc'.2.2.2.2.2.2.2).lengthsOk e)

/-- RFC 5280 5.1, 5.2, 5.3: a byte string is the encoding of at most one
valid decoded CRL under a recognition set. -/
theorem ParsedCrl.valid_unique {R : CrlRecognition} {p q : ParsedCrl} (hp : p.Valid R) (hq : q.Valid R)
    (e : p.encode = q.encode) : p = q := by
  obtain ⟨c, ks, kss⟩ := p
  obtain ⟨c', ks', kss'⟩ := q
  have hc : c = c' := crl_unique hp.1 hq.1 e
  subst hc
  have h1 := crlContentsMatch_unique hp.2.1 hq.2.1
  have h2 := entriesMatch_unique hp.2.2 hq.2.2
  subst h1 h2
  rfl

/-! ## Every encoding of a CRL decodes, or has a malformed recognized extension -/

open Classical in
noncomputable def crlContentFor (R : CrlRecognition) (e : Extension) : CrlExtnContent :=
  if h : e.extnID ∈ R.oids ∧ ∃ v, CrlExtDecodes e.extnID e.extnValue v then .known (Classical.choose h.2)
  else .opaque

open Classical in
noncomputable def entryContentFor (R : CrlRecognition) (e : Extension) : EntryExtnContent :=
  if h : e.extnID ∈ R.entryOids ∧ ∃ v, EntryExtDecodes e.extnID e.extnValue v then
    .known (Classical.choose h.2)
  else .opaque

theorem crlContentsMatch_for (R : CrlRecognition) :
    ∀ es : List Extension, (∀ e ∈ es, e.extnID ∈ R.oids → ∃ v, CrlExtDecodes e.extnID e.extnValue v) →
      CrlContentsMatch R es (es.map (crlContentFor R))
  | [], _ => trivial
  | e :: es, h => by
    simp only [List.map_cons, CrlContentsMatch]
    refine ⟨?_, crlContentsMatch_for R es (fun e' he' => h e' (by simp [he']))⟩
    split
    · rename_i hin
      have hd := h e (by simp) hin
      refine ⟨Classical.choose hd, ?_, Classical.choose_spec hd⟩
      unfold crlContentFor
      rw [dite_eq_left ⟨hin, hd⟩]
    · rename_i hin
      unfold crlContentFor
      rw [dite_eq_right (fun h => hin h.1)]

theorem entryContentsMatch_for (R : CrlRecognition) :
    ∀ es : List Extension, (∀ e ∈ es, e.extnID ∈ R.entryOids → ∃ v, EntryExtDecodes e.extnID e.extnValue v) →
      EntryContentsMatch R es (es.map (entryContentFor R))
  | [], _ => trivial
  | e :: es, h => by
    simp only [List.map_cons, EntryContentsMatch]
    refine ⟨?_, entryContentsMatch_for R es (fun e' he' => h e' (by simp [he']))⟩
    split
    · rename_i hin
      have hd := h e (by simp) hin
      refine ⟨Classical.choose hd, ?_, Classical.choose_spec hd⟩
      unfold entryContentFor
      rw [dite_eq_left ⟨hin, hd⟩]
    · rename_i hin
      unfold entryContentFor
      rw [dite_eq_right (fun h => hin h.1)]

theorem entriesMatch_for (R : CrlRecognition) :
    ∀ rs : List RevokedCertificate,
      (∀ r ∈ rs, ∀ e ∈ r.extensions, e.extnID ∈ R.entryOids → ∃ v, EntryExtDecodes e.extnID e.extnValue v) →
      EntriesMatch R rs (rs.map fun r => r.extensions.map (entryContentFor R))
  | [], _ => trivial
  | r :: rs, h => by
    simp only [List.map_cons, EntriesMatch]
    exact ⟨entryContentsMatch_for R _ (h r (by simp)),
      entriesMatch_for R rs (fun r' hr' => h r' (by simp [hr']))⟩

/-- A recognized CRL extension in `c` that does not decode. -/
def MalformedCrlExt (R : CrlRecognition) (c : CertificateList) (o : Oid) : Prop :=
  ∃ e ∈ c.tbsCertList.crlExtensions.getD [], o ∈ R.oids ∧ e.extnID = o ∧ ¬ ∃ v, CrlExtDecodes o e.extnValue v

/-- A recognized CRL entry extension in `c` that does not decode. -/
def MalformedEntryExt (R : CrlRecognition) (c : CertificateList) (o : Oid) : Prop :=
  ∃ r ∈ c.tbsCertList.revokedCertificates.getD [], ∃ e ∈ r.extensions, o ∈ R.entryOids ∧ e.extnID = o ∧
    ¬ ∃ v, EntryExtDecodes o e.extnValue v

theorem crl_valid_or_malformed (R : CrlRecognition) {input : Bytes} {c : CertificateList}
    (hc : CrlDenotes input c) :
    (∃ p : ParsedCrl, p.Valid R ∧ p.encode = input) ∨ (∃ o, MalformedCrlExt R c o) ∨
      (∃ o, MalformedEntryExt R c o) := by
  by_cases h1 : ∀ e ∈ c.tbsCertList.crlExtensions.getD [], e.extnID ∈ R.oids →
      ∃ v, CrlExtDecodes e.extnID e.extnValue v
  · by_cases h2 : ∀ r ∈ c.tbsCertList.revokedCertificates.getD [], ∀ e ∈ r.extensions,
        e.extnID ∈ R.entryOids → ∃ v, EntryExtDecodes e.extnID e.extnValue v
    · left
      exact ⟨⟨c, (c.tbsCertList.crlExtensions.getD []).map (crlContentFor R),
        (c.tbsCertList.revokedCertificates.getD []).map
          fun (r : RevokedCertificate) => r.extensions.map (entryContentFor R)⟩,
        ⟨hc.1, crlContentsMatch_for R _ h1, entriesMatch_for R _ h2⟩, hc.2⟩
    · right; right
      simp only [not_forall] at h2
      obtain ⟨r, hr, e, he, hin, hno⟩ := h2
      exact ⟨e.extnID, r, hr, e, he, hin, rfl, hno⟩
  · right; left
    simp only [not_forall] at h1
    obtain ⟨e, he, hin, hno⟩ := h1
    exact ⟨e.extnID, e, he, hin, rfl, hno⟩

/-! ## A parser that meets the contract -/

/-- Some decoding of the input breaks a `CrlRule`. -/
def BreaksCrlRule (R : CrlRecognition) (input : Bytes) : Prop :=
  ∃ r, ∃ q : ParsedCrl, (q.Valid R ∨ q.Valid CrlRecognition.full) ∧ q.encode = input ∧ q.Violates r

open Classical in
/-- A CRL parser for recognition set `R`: decode, then reject exactly when
the CRL is unusable, breaks a rule or uses a refusable form. -/
noncomputable def refParseCrl (R : CrlRecognition) (input : Bytes) : Except CrlRejection ParsedCrl :=
  if h : ∃ p : ParsedCrl, p.Valid R ∧ p.encode = input then
    if hu : ∃ u, (Classical.choose h).Unusable R u then .error (.unusable (Classical.choose hu))
    else if hr : BreaksCrlRule R input then .error (.rule (Classical.choose hr))
    else if hc : ∃ ch, (Classical.choose h).Uses ch then .error (.choice (Classical.choose hc))
    else .ok (Classical.choose h)
  else if hd : ∃ c, CrlDenotes input c then
    if hm : ∃ o, MalformedCrlExt R (Classical.choose hd) o then
      .error (.malformedExtension (Classical.choose hm))
    else .error (.malformedEntryExtension (Classical.epsilon (MalformedEntryExt R (Classical.choose hd))))
  else .error .notDer

/-- RFC 5280 5, 5.2, 5.3: the CRL parser contract is satisfiable for every
recognition set. -/
theorem refParseCrl_meets_spec (R : CrlRecognition) : CrlParserSpec R (refParseCrl R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro input p hp
    unfold refParseCrl at hp
    split at hp
    · rename_i h
      split at hp
      · cases hp
      · split at hp
        · cases hp
        · split at hp
          · cases hp
          · cases hp
            exact Classical.choose_spec h
    · split at hp
      · split at hp <;> cases hp
      · cases hp
  · intro input r hr
    unfold refParseCrl at hr
    split at hr
    · rename_i h
      obtain ⟨hv, he⟩ := Classical.choose_spec h
      split at hr
      · rename_i hu
        cases hr
        exact ⟨_, hv, he, Classical.choose_spec hu⟩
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
        have hden := Classical.choose_spec hd
        split at hr
        · rename_i hm
          cases hr
          obtain ⟨e, he, hin, hid, hno⟩ := Classical.choose_spec hm
          exact ⟨_, hden, hin, e, he, hid, hid ▸ hno⟩
        · rename_i hm
          cases hr
          rcases crl_valid_or_malformed R hden with hv | hx | hx
          · exact absurd hv h
          · exact absurd hx hm
          · obtain ⟨r, hr, e, he, hin, hid, hno⟩ := Classical.epsilon_spec hx
            exact ⟨_, hden, hin, r, hr, e, he, hid, hid ▸ hno⟩
      · rename_i hd
        cases hr
        exact hd
  · intro p hp hu hq hc
    have h : ∃ q : ParsedCrl, q.Valid R ∧ q.encode = p.encode := ⟨p, hp, rfl⟩
    have hp' : Classical.choose h = p :=
      ParsedCrl.valid_unique (Classical.choose_spec h).1 hp (Classical.choose_spec h).2
    unfold refParseCrl
    rw [dite_eq_left h, dite_eq_right (fun ⟨u, hu'⟩ => hu u (hp' ▸ hu')),
      dite_eq_right (fun ⟨r, q, hq', he, hv⟩ => hq q hq' he r hv),
      dite_eq_right (fun ⟨ch, hc'⟩ => hc ch (hp' ▸ hc')), hp']

/-! ## A CRL that must be accepted -/

open Path.Examples in
/-- A version 1 CRL from `dc=r`, issued on day 1 with its next update on
day 2, listing no certificate. -/
def exampleCrl : ParsedCrl :=
  ⟨⟨⟨none, ⟨⟨[1, 3, 101, 112]⟩, none⟩, selfName, .utc (day 1), some (.utc (day 2)), none, none⟩,
    ⟨⟨[1, 3, 101, 112]⟩, none⟩, Algorithms.octetBits leafSignature⟩, [], []⟩

open Path.Examples in
theorem exampleCrl_syntax : exampleCrl.crl.Syntax := by
  have h := leafSyntax
  rw [leaf_eq] at h
  obtain ⟨o1, o2, -, hi, -, hb, ha, -, hwf⟩ := h
  refine ⟨o1, o2, hi, hb, (fun n hn => by cases hn; exact ha), (fun rs hrs => by cases hrs),
    (fun es hes => by cases hes), ?_⟩
  have top := wf_children hwf
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at top
  obtain ⟨htbs, halg, hbits⟩ := top
  have tbs := wf_children htbs
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append, optDer] at tbs
  have hn := tbs (DName.der selfName) (by simp [selfName])
  have hval := tbs (Validity.der ⟨.utc (day 1), .utc (day 2)⟩) (by simp)
  have times := wf_children hval
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at times
  change Node.IsDer held (seqDer [TBSCertList.der _, AlgorithmIdentifier.der _, bitsDer _])
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, halg, hbits⟩
  change Node.IsDer held (seqDer [AlgorithmIdentifier.der _, DName.der selfName, Time.der _, Time.der _])
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨halg, hn, times.1, times.2⟩

theorem exampleCrl_valid (R : CrlRecognition) : exampleCrl.Valid R :=
  ⟨exampleCrl_syntax, trivial, trivial⟩

theorem exampleCrl_usable (R : CrlRecognition) : exampleCrl.Usable R := by
  intro u
  cases u <;>
    simp [ParsedCrl.Unusable, ParsedCrl.pairs, ParsedCrl.extensions, ParsedCrl.tbs, exampleCrl,
      ParsedCrl.NameAt, ParsedCrl.Has, ParsedCrl.HasV, ParsedCrl.HasOid, ParsedCrl.entryPairs,
      ParsedCrl.entries]
  rename_i site
  cases site <;> simp

theorem exampleCrl_no_violation : ∀ r, ¬ exampleCrl.Violates r := by
  intro r
  cases r <;>
    simp [ParsedCrl.Violates, ParsedCrl.pairs, ParsedCrl.extensions, ParsedCrl.tbs, exampleCrl,
      ParsedCrl.Has, ParsedCrl.HasV, ParsedCrl.HasOid, ParsedCrl.CriticalOid, ParsedCrl.entryPairs,
      ParsedCrl.entries, ParsedCrl.IsDelta, ParsedCrl.times, selfName, AttributeValueOk,
      directoryStringBound, oidDomainComponent, oidAtCountryName, oidAtSerialNumber, oidAtDnQualifier,
      oidEmailAddress, oidAtCommonName, oidAtName, oidAtSurname, oidAtGivenName, oidAtInitials,
      oidAtGenerationQualifier, oidAtLocalityName, oidAtStateOrProvinceName, oidAtOrganizationName,
      oidAtOrganizationalUnitName, oidAtTitle, oidAtPseudonym, idAt, Time.dateTime, Path.Examples.day]
  exact ⟨_, rfl⟩

theorem exampleCrl_no_choice : ∀ ch, ¬ exampleCrl.Uses ch := by
  intro ch
  cases ch <;>
    simp [ParsedCrl.Uses, ParsedCrl.pairs, ParsedCrl.extensions, ParsedCrl.tbs, exampleCrl,
      ParsedCrl.entryPairs, ParsedCrl.entries, ParsedCrl.times, Time.dateTime, Path.Examples.day]

theorem exampleCrl_only_decoding {R : CrlRecognition} {q : ParsedCrl} (hq : q.Valid R)
    (e : q.encode = exampleCrl.encode) : q = exampleCrl := by
  obtain ⟨c, ks, kss⟩ := q
  have hc : c = exampleCrl.crl := crl_unique hq.1 exampleCrl_syntax e
  subst hc
  have h1 := crlContentsMatch_unique (R := R) hq.2.1 (es := []) (ks' := []) trivial
  have h2 := entriesMatch_unique (R := R) hq.2.2 (rs := []) (kss' := []) trivial
  subst h1 h2
  rfl

/-- RFC 5280 5: "Conforming applications that support CRLs are REQUIRED to
process both version 1 and version 2 complete CRLs": the example version 1
CRL must be accepted with exactly its value. -/
theorem crlParserSpec_accepts_example {R : CrlRecognition} {parse : Bytes → Except CrlRejection ParsedCrl}
    (h : CrlParserSpec R parse) : parse exampleCrl.encode = .ok exampleCrl :=
  h.2.2 exampleCrl (exampleCrl_valid R) (exampleCrl_usable R)
    (fun q hq e r => by
      rcases hq with hq | hq
      · rw [exampleCrl_only_decoding hq e]; exact exampleCrl_no_violation r
      · rw [exampleCrl_only_decoding hq e]; exact exampleCrl_no_violation r)
    exampleCrl_no_choice

/-- A CRL parser that rejects every input does not meet `CrlParserSpec`. -/
theorem crlRejectAll_fails (R : CrlRecognition) (reason : Bytes → CrlRejection) :
    ¬ CrlParserSpec R (fun b => .error (reason b)) := by
  intro h
  have := crlParserSpec_accepts_example h
  cases this

end Properties
end X509Spec

end
