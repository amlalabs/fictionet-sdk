import DnsEngine.Lemmas.Responder.Lookup.Exact
import DnsEngine.Lemmas.Responder.Lookup.Absent
import DnsEngine.Lemmas.Responder.Lookup.Referral
import DnsEngine.Lemmas.Responder.Lookup

/-! # The names a complete answer reaches, against the zone rules

`Dns.ZoneAnswerComplete` and `Dns.ZoneWildcardRules` quantify over every
name reached from the question along the answer's CNAME chain
(`Dns.AnswerName`). The lookup (`Server::follow`) visits one name per
`one_name` call; this file shows the reached names are the visited ones and
what the rules ask at each visited name (RFC 1034 4.3.2 step 3a, RFC 6672
3.2).

* `answerName_cases`: a reached name is the question's name or the target of
  a CNAME of the answer, the latter only when QTYPE is neither CNAME nor ANY.
* `NameRules`: what `Dns.ZoneAnswerComplete` (but AA) and the DNAME part of
  `Dns.ZoneWildcardRules` ask at one reached name of one zone;
  `nameRules_congr`: the same for every name DNS compares equal to it.
* `rules_of_visits`: the zone rules from `NameRules` at every visited name,
  the CNAME targets of the answer among the visited names, and where each
  answer RR comes from (`ProvE`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupExact

namespace DnsResponderLookupChain

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## Names reached along the answer -/

theorem answerName_mono {qn : Dns.Question} {ans ans' : List Dns.RR} {cls : Fin (2 ^ 16)} {n : Dns.Name}
    (h : Dns.AnswerName qn ans cls n) (hs : ∀ x ∈ ans, x ∈ ans') : Dns.AnswerName qn ans' cls n := by
  induction h with
  | question n hn => exact .question n hn
  | cname r n hr hc ht hd _ h5 h255 ih => exact .cname r n (hs r hr) hc ht hd ih h5 h255
  | equiv m n _ he ih => exact .equiv m n ih he

/-- A reached name is the question's name or the target of a CNAME of the
answer (RFC 1034 4.3.2 step 3a), the latter only when QTYPE is neither CNAME
nor ANY. -/
theorem answerName_cases {qn : Dns.Question} {ans : List Dns.RR} {cls : Fin (2 ^ 16)} {n : Dns.Name}
    (h : Dns.AnswerName qn ans cls n) :
    Dns.Name.Equiv n qn.qname ∨ (qn.qtype.val ≠ Dns.RRType.cname ∧ qn.qtype.val ≠ Dns.RRType.any ∧
      ∃ x ∈ ans, x.rclass = cls ∧ x.type.val = Dns.RRType.cname ∧ ∃ t, x.rdata = .cname t ∧
        Dns.Name.Equiv t n) := by
  induction h with
  | question n hn => exact Or.inl hn
  | cname r n hr hc ht hd _ h5 h255 ih => exact Or.inr ⟨h5, h255, r, hr, hc, ht, n, hd, rfl⟩
  | equiv m n _ he ih =>
    rcases ih with hm | ⟨h5, h255, x, hx, hc, ht, t, hd, htm⟩
    · exact Or.inl (Eq.trans (Eq.symm he) hm)
    · exact Or.inr ⟨h5, h255, x, hx, hc, ht, t, hd, Eq.trans htm he⟩

/-! ## DNAME substitution -/

theorem wireLength_canon (n : Dns.Name) : Dns.Name.wireLength (Dns.Name.canon n) = Dns.Name.wireLength n := by
  induction n with
  | nil => rfl
  | cons l ls ih =>
    show (Dns.Label.canon l).length + 1 + Dns.Name.wireLength (Dns.Name.canon ls) =
      l.length + 1 + Dns.Name.wireLength ls
    rw [ih]; simp [Dns.Label.canon]

theorem wireLength_congr {a b : Dns.Name} (h : Dns.Name.Equiv a b) :
    Dns.Name.wireLength a = Dns.Name.wireLength b := by
  rw [← wireLength_canon a, ← wireLength_canon b, show Dns.Name.canon a = Dns.Name.canon b from h]

theorem lt_of_below {n o : Dns.Name} (hb : Dns.Name.AtOrBelow n o) (hne : ¬ Dns.Name.Equiv n o) :
    o.length < n.length := by
  have hl := hb.length_le
  simp only [Dns.Name.canon, List.length_map] at hl
  refine Nat.lt_of_le_of_ne hl fun he => hne ?_
  have := hb.eq_of_length (by simp [Dns.Name.canon, he])
  exact this.symm

theorem drop_of_below {n o : Dns.Name} (hb : Dns.Name.AtOrBelow n o) :
    Dns.Name.canon (n.drop (n.length - o.length)) = Dns.Name.canon o := by
  obtain ⟨p, hp⟩ := hb
  have hl := congrArg List.length hp
  simp only [List.length_append, Dns.Name.canon, List.length_map] at hl
  unfold Dns.Name.canon at hp ⊢
  rw [List.map_drop, ← hp]
  exact List.drop_left' (by omega)

/-- RFC 6672 2.2: a name strictly below the DNAME's owner is substituted, the
result too long exactly when it is over 255 octets. -/
theorem dnameSubstitute_below {n o t : Dns.Name} (hb : Dns.Name.AtOrBelow n o) (hne : ¬ Dns.Name.Equiv n o) :
    n.dnameSubstitute o t = if Dns.Name.wireLength (n.take (n.length - o.length) ++ t) ≤ 255 then
      .redirected (n.take (n.length - o.length) ++ t) else .yxdomain := by
  have hl := lt_of_below hb hne
  have hd := drop_of_below hb
  unfold Dns.Name.dnameSubstitute Dns.Name.dnameReplacement
  simp only [hl, hd, and_self, ↓reduceIte]

theorem subst_equiv {n n' o t : Dns.Name} (h : Dns.Name.Equiv n n') :
    Dns.Name.Equiv (n.take (n.length - o.length) ++ t) (n'.take (n'.length - o.length) ++ t) := by
  have hl := DnsResponderLookupNegative.equiv_length h
  unfold Dns.Name.Equiv Dns.Name.canon at *
  rw [List.map_append, List.map_append, List.map_take, List.map_take, h, hl]

theorem subst_yx_congr {n n' o t : Dns.Name} (h : Dns.Name.Equiv n n') (hb : Dns.Name.AtOrBelow n o)
    (hne : ¬ Dns.Name.Equiv n o) :
    (n.dnameSubstitute o t = .yxdomain ↔ n'.dnameSubstitute o t = .yxdomain) ∧
      ((∃ r, n.dnameSubstitute o t = .redirected r) ↔ ∃ r, n'.dnameSubstitute o t = .redirected r) := by
  have hb' : Dns.Name.AtOrBelow n' o := below_congr h (eqv_refl _) hb
  have hne' : ¬ Dns.Name.Equiv n' o := fun he => hne (Eq.trans h he)
  rw [dnameSubstitute_below hb hne, dnameSubstitute_below hb' hne', wireLength_congr (subst_equiv (o := o) (t := t) h)]
  by_cases hw : Dns.Name.wireLength (n'.take (n'.length - o.length) ++ t) ≤ 255 <;> simp [hw]

/-! ## What the rules ask at one reached name -/

/-- What `Dns.ZoneAnswerComplete` (but its AA clause) and the DNAME part of
`Dns.ZoneWildcardRules` ask of the reply `full` at the reached name `v` of
zone `z` (class `cls`, RRs `cfg`) for the question `qn`: an existing name
not followed through a CNAME gets no NXDOMAIN, a CNAME at `v` is copied, on
NOERROR every RR at `v` the QTYPE selects is in the answer (RFC 1034 4.3.2
step 3a, 3b), and the DNAME rules (RFC 6672 3.2 step 3c). -/
def NameRules (z : Dns.Zone) (cls : Fin (2 ^ 16)) (cfg : List Dns.RR) (qn : Dns.Question) (full : Dns.Message)
    (v : Dns.Name) : Prop :=
  (z.NameExists cls cfg v →
    (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
      (¬ ∃ c ∈ cfg, c.rclass = cls ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∨
      Dns.BesideCnameAnswers cls cfg qn.qtype.val v) →
    full.rcode ≠ Dns.Rcode.nxDomain) ∧
  ((full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain) →
    qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
    ∀ c ∈ cfg, c.rclass = cls → Dns.Name.Equiv c.name v → c.type.val = Dns.RRType.cname →
      ¬ Dns.BesideCnameAnswers cls cfg qn.qtype.val v →
      ∃ x ∈ full.answer, Dns.SameRR x c) ∧
  (full.rcode = Dns.Rcode.noError →
    (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
      (¬ ∃ c ∈ cfg, c.rclass = cls ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∨
      Dns.BesideCnameAnswers cls cfg qn.qtype.val v) →
    ∀ a ∈ cfg, a.rclass = cls → Dns.Name.Equiv a.name v →
      Dns.QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ full.answer, Dns.SameRR x a) ∧
  ((full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain) →
    Dns.BesideCnameAnswers cls cfg qn.qtype.val v →
    ∀ x ∈ full.answer, x.rclass = cls → Dns.Name.Equiv x.name v → x.type.val ≠ Dns.RRType.cname) ∧
  DnamePart z cls cfg full qn v

theorem eqv_trans' {a b c : Dns.Name} (h1 : Dns.Name.Equiv a b) (h2 : Dns.Name.Equiv b c) :
    Dns.Name.Equiv a c := Eq.trans h1 h2

theorem nameRules_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {qn : Dns.Question}
    {full : Dns.Message} {v n : Dns.Name} (h : Dns.Name.Equiv v n) (hr : NameRules z cls cfg qn full v) :
    NameRules z cls cfg qn full n := by
  have hs := eqv_symm h
  obtain ⟨h1, h2, h3, hb4, h4⟩ := hr
  refine ⟨fun he hc => h1 (DnsResponderLookupNegative.nameExists_congr hs he) ?_, fun hr h5 h255 c hc hcl hcn ht hnb =>
    h2 hr h5 h255 c hc hcl (eqv_trans' hcn hs) ht (fun hB => hnb (DnsResponderLookupNegative.beside_congr h hB)),
    fun hr hc a ha hal han hsel => h3 hr ?_ a ha hal (eqv_trans' han hs) hsel,
    fun hr hB x hx hxc hxn => hb4 hr (DnsResponderLookupNegative.beside_congr hs hB) x hx hxc (eqv_trans' hxn hs), ?_⟩
  · rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl fun ⟨c, hcm, hcl, hcn, ht⟩ => hc ⟨c, hcm, hcl, eqv_trans' hcn h, ht⟩))
    · exact Or.inr (Or.inr (Or.inr (DnsResponderLookupNegative.beside_congr hs hc)))
  · rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl fun ⟨c, hcm, hcl, hcn, ht⟩ => hc ⟨c, hcm, hcl, eqv_trans' hcn h, ht⟩))
    · exact Or.inr (Or.inr (Or.inr (DnsResponderLookupNegative.beside_congr hs hc)))
  · intro hne d hd hdc hdt hdo hnb hnq target htg
    have hvb : Dns.Name.AtOrBelow v d.name := below_congr hs (eqv_refl _) hnb
    have hvq : ¬ Dns.Name.Equiv v d.name := fun he => hnq (eqv_trans' hs he)
    obtain ⟨hyx, hred⟩ := subst_yx_congr (o := d.name) (t := target) h hvb hvq
    obtain ⟨k1, k2⟩ := h4 (fun he => hne (DnsResponderLookupNegative.nameExists_congr h he)) d hd hdc hdt hdo hvb hvq
      target htg
    refine ⟨fun hy => k1 (hyx.mpr hy), fun n' hn' => ?_⟩
    obtain ⟨r, hr⟩ := hred.mpr ⟨n', hn'⟩
    obtain ⟨a1, a2, a3, c, hc, hcn, hcs⟩ := k2 r hr
    exact ⟨a1, a2, a3, c, hc, eqv_trans' hcn h, hcs⟩

/-! ## Visited names -/

theorem below_of_eqv {a b : Dns.Name} (h : Dns.Name.Equiv a b) : Dns.Name.AtOrBelow a b := by
  unfold Dns.Name.AtOrBelow; rw [show Dns.Name.canon a = Dns.Name.canon b from h]

theorem rdata_fields {r : Dns.RData} {a b c} (h : r.canon = .fields a b c) : r = .fields a b c := by
  (cases r <;> simp [Dns.RData.canon] at h ⊢); exact h

theorem rdata_cname {r : Dns.RData} {n : Dns.Name} (h : r.canon = .cname n) :
    ∃ n', r = .cname n' ∧ Dns.Name.canon n' = n := by
  (cases r <;> simp [Dns.RData.canon] at h ⊢); exact h

/-- Zone `zd` of the question's class contains `v`, and `v` is not the
origin for a DS query a served zone above the cut answers (`Dns.Run.ParentDsAt`). -/
def InZ (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q : Dns.Message) (qn : Dns.Question)
    (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (v : Dns.Name) : Prop :=
  zd ∈ Zs ∧ zd.2.1 = qn.qclass ∧ zd.1.Contains v ∧
    ¬ (Dns.Run.ParentDsAt Zs q zd ∧ Dns.Name.Equiv v zd.1.origin)

/-- Where an answer RR owned by an existing name of a zone comes from: that
zone's RRs or a DNAME of it (the last clause of `Dns.ZoneWildcardRules`). -/
def ProvE (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q : Dns.Message) (x : Dns.RR) : Prop :=
  ∀ zd ∈ Zs, zd.2.1 = x.rclass → zd.1.Contains x.name →
    ¬ (Dns.Run.ParentDsAt Zs q zd ∧ Dns.Name.Equiv x.name zd.1.origin) →
    zd.1.NameExists zd.2.1 zd.2.2 x.name →
    (∃ a ∈ zd.2.2, Dns.SameRR a x) ∨ (∃ d ∈ zd.2.2, Dns.CnameSynthesizable d x)

/-- Every DNAME of zone `zd` above `v` redirected `v`, its RR and the CNAME
it makes for `v` in the answer `A` (RFC 6672 3.2 step 3c). -/
def DnameDone (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (v : Dns.Name) (A : List Dns.RR) : Prop :=
  ∀ d ∈ zd.2.2, d.rclass = zd.2.1 → d.type.val = 39 → Dns.Name.AtOrBelow d.name zd.1.origin →
    Dns.Name.AtOrBelow v d.name → ¬ Dns.Name.Equiv v d.name →
    ∀ target, d.rdata = .fields [] [target] [] →
      (∃ r, v.dnameSubstitute d.name target = .redirected r) ∧ (∃ x ∈ A, Dns.SameRR x d) ∧
      (∃ c ∈ A, Dns.Name.Equiv c.name v ∧ Dns.CnameSynthesizable d c ∧ c.ttlRaw = d.ttlRaw)

/-- A name the lookup went on from, with the answer `A` so far: in its zone,
an alias whose CNAMEs are all in `A` (QTYPE neither CNAME nor ANY), or a name
the zone does not hold, redirected by its DNAME if any. -/
def Settled (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q : Dns.Message) (qn : Dns.Question)
    (A : List Dns.RR) (v : Dns.Name) : Prop :=
  ∀ zd, InZ Zs q qn zd v →
    (qn.qtype.val ≠ Dns.RRType.cname ∧ qn.qtype.val ≠ Dns.RRType.any ∧
      (∃ c ∈ zd.2.2, c.rclass = zd.2.1 ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∧
      ¬ Dns.BesideCnameAnswers zd.2.1 zd.2.2 qn.qtype.val v ∧
      ∀ c ∈ zd.2.2, c.rclass = zd.2.1 → Dns.Name.Equiv c.name v → c.type.val = Dns.RRType.cname →
        ∃ x ∈ A, Dns.SameRR x c) ∨
    (¬ zd.1.NameExists zd.2.1 zd.2.2 v ∧ DnameDone zd v A)

theorem settled_mono {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {q : Dns.Message} {qn : Dns.Question}
    {A A' : List Dns.RR} {v : Dns.Name} (h : Settled Zs q qn A v) (hA : ∀ x ∈ A, x ∈ A') :
    Settled Zs q qn A' v := by
  intro zd hz
  rcases h zd hz with ⟨h5, h255, hex, hnb, hcp⟩ | ⟨hne, hdd⟩
  · exact Or.inl ⟨h5, h255, hex, hnb, fun c hc hcl hn ht => let ⟨x, hx, hs⟩ := hcp c hc hcl hn ht; ⟨x, hA x hx, hs⟩⟩
  · refine Or.inr ⟨hne, fun d hd hdc hdt hdo hvb hvq target htg => ?_⟩
    obtain ⟨hr, ⟨x, hx, hs⟩, ⟨c, hc, h1, h2, h3⟩⟩ := hdd d hd hdc hdt hdo hvb hvq target htg
    exact ⟨hr, ⟨x, hA x hx, hs⟩, ⟨c, hA c hc, h1, h2, h3⟩⟩

/-- The RCODE of a reply the DNAME rules allow after a redirect: NOERROR,
NXDOMAIN, or YXDOMAIN from a DNAME at a later reached name (RFC 6672 3.2). -/
def RCok (qn : Dns.Question) (full : Dns.Message) : Prop :=
  full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨
    (full.rcode = Dns.Rcode.yxDomain ∧ ∃ d2 ∈ full.answer, d2.type.val = 39 ∧ d2.rclass = qn.qclass ∧
      ∃ n2, Dns.AnswerName qn full.answer qn.qclass n2 ∧ Dns.Name.AtOrBelow n2 d2.name ∧
        ¬ Dns.Name.Equiv n2 d2.name ∧ ∃ t2, d2.rdata = .fields [] [t2] [] ∧
          n2.dnameSubstitute d2.name t2 = .yxdomain) ∨
    (full.rcode = Dns.Rcode.servFail ∧ Dns.CnameLoopIn qn full.answer)

/-- A settled name meets `NameRules` in a reply whose answer keeps `A`, with
an RCODE the DNAME rules allow and AA set. -/
theorem settled_rules {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {q full : Dns.Message}
    {qn : Dns.Question} {A : List Dns.RR} {v : Dns.Name}
    (hZ : ∀ zd ∈ Zs, ∀ r ∈ zd.2.2, r.rclass = zd.2.1 ∧ Dns.Name.AtOrBelow r.name zd.1.origin)
    (h : Settled Zs q qn A v) (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (hin : InZ Zs q qn zd v)
    (hA : ∀ x ∈ A, x ∈ full.answer) (hrc : RCok qn full) (haa : full.header.aa = true) :
    NameRules zd.1 zd.2.1 zd.2.2 qn full v := by
  have hs := h zd hin
  obtain ⟨hzm, hcl, -, -⟩ := hin
  have hZ' := hZ zd hzm
  obtain ⟨z, cls, cfg⟩ := zd
  simp only at hcl hs hZ' ⊢
  subst hcl
  rcases hs with ⟨h5, h255, hex, hnb, hcp⟩ | ⟨hne, hdd⟩
  · have hpre : ¬ (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
        (¬ ∃ c ∈ cfg, c.rclass = qn.qclass ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∨
        Dns.BesideCnameAnswers qn.qclass cfg qn.qtype.val v) := by
      rintro (h | h | h | h)
      · exact h5 h
      · exact h255 h
      · exact h hex
      · exact hnb h
    obtain ⟨c0, hc0, hc0l, hc0n, -⟩ := hex
    refine ⟨fun _ hp => absurd hp hpre, fun _ _ _ c hc hcl hn ht _ =>
      let ⟨x, hx, hs⟩ := hcp c hc hcl hn ht; ⟨x, hA x hx, hs⟩, fun _ hp => absurd hp hpre,
      fun _ hB => absurd hB hnb, fun hne => ?_⟩
    exact absurd ⟨c0, hc0, hc0l, (hZ' c0 hc0).2, below_of_eqv hc0n⟩ hne
  · refine ⟨fun he => absurd he hne, fun _ _ _ c hc hcl hn _ _ =>
      absurd ⟨c, hc, hcl, (hZ' c hc).2, below_of_eqv hn⟩ hne, fun _ _ a ha hal han _ =>
      absurd ⟨a, ha, hal, (hZ' a ha).2, below_of_eqv han⟩ hne,
      fun _ ⟨_, a, ha, hal, han, _⟩ => absurd ⟨a, ha, hal, (hZ' a ha).2, below_of_eqv han⟩ hne, ?_⟩
    intro _ d hd hdc hdt hdo hvb hvq target htg
    obtain ⟨⟨r, hr⟩, ⟨x, hx, hxs⟩, ⟨c, hc, h1, h2, h3⟩⟩ := hdd d hd hdc hdt hdo hvb hvq target htg
    refine ⟨fun hy => (by rw [hr] at hy; cases hy), fun n' _ => ⟨hrc, haa, ⟨x, hA x hx, hxs⟩, ⟨c, hA c hc, h1, h2, h3⟩⟩⟩

/-! ## The zone rules from the visited names -/

/-- `Dns.ZoneWildcardRules` with the origin skipped for `parentDs`, from its
three parts at every reached name of the zone but that origin. -/
theorem zoneWildcardRules_of_parts' (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR)
    (q full : Dns.Message) (pd : Prop)
    (hd : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      (z.Contains n ∧ ¬ (pd ∧ Dns.Name.Equiv n z.origin)) → DnamePart z cls configured full qn n)
    (ha : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      (z.Contains n ∧ ¬ (pd ∧ Dns.Name.Equiv n z.origin)) → AbsentPart z cls configured full qn n)
    (he : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      (z.Contains n ∧ ¬ (pd ∧ Dns.Name.Equiv n z.origin)) → ExistsPart z cls configured full qn n) :
    Dns.ZoneWildcardRules z cls configured q full pd := fun qn hqn hc n han hz =>
  ⟨hd qn hqn hc n han hz, ha qn hqn hc n han hz, he qn hqn hc n han hz⟩

/-- The zone rules of every served zone at every reached name, from what
holds at the visited names `V`: the question's name is visited, every CNAME
of the answer points at a visited name (QTYPE neither CNAME nor ANY),
`NameRules` holds at each visited name in its zone, every answer RR comes
from its zone (`ProvE`). With AA and the zone structure, this is
`Dns.ZoneAnswerComplete`; with `AbsentPart`, `Dns.ZoneWildcardRules`. -/
theorem rules_of_visits (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q full : Dns.Message)
    (qn : Dns.Question) (hq : q.question = [qn]) (hqcl : qn.qclass.val ≠ Dns.RRClass.any) (V : List Dns.Name)
    (hqn : ∃ v ∈ V, Dns.Name.Equiv v qn.qname)
    (hcn : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ full.answer,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V, Dns.Name.Equiv v t)
    (hv : ∀ v ∈ V, ∀ zd, InZ Zs q qn zd v → NameRules zd.1 zd.2.1 zd.2.2 qn full v)
    (hp : ∀ x ∈ full.answer, ProvE Zs q x)
    (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (hzd : zd ∈ Zs)
    (hstr : Dns.ZoneStructure zd.1 zd.2.1 zd.2.2)
    (haa : (full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨
      full.rcode = Dns.Rcode.yxDomain) →
      (∃ qn ∈ q.question, zd.1.Contains qn.qname ∧ qn.qclass = zd.2.1) → full.header.aa = true) :
    Dns.ZoneAnswerComplete zd.1 zd.2.1 zd.2.2 q full (Dns.Run.ParentDsAt Zs q zd) ∧
    (∀ qn ∈ q.question, qn.qclass = zd.2.1 → ∀ n, Dns.AnswerName qn full.answer zd.2.1 n →
      (zd.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt Zs q zd ∧ Dns.Name.Equiv n zd.1.origin)) →
      DnamePart zd.1 zd.2.1 zd.2.2 full qn n ∧ ExistsPart zd.1 zd.2.1 zd.2.2 full qn n) := by
  have hrules : ∀ qn' ∈ q.question, (qn'.qclass = zd.2.1 ∨ qn'.qclass.val = Dns.RRClass.any) →
      ∀ n, Dns.AnswerName qn' full.answer zd.2.1 n →
      (zd.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt Zs q zd ∧ Dns.Name.Equiv n zd.1.origin)) →
      qn' = qn ∧ NameRules zd.1 zd.2.1 zd.2.2 qn full n := by
    intro qn' hqn' hcl n han hz
    rw [hq, List.mem_singleton] at hqn'
    subst hqn'
    have hcl' : qn'.qclass = zd.2.1 := by
      rcases hcl with h | h
      · exact h
      · exact absurd h hqcl
    obtain ⟨v, hvV, hvn⟩ : ∃ v ∈ V, Dns.Name.Equiv v n := by
      rcases answerName_cases han with hn | ⟨h5, h255, x, hx, hxc, hxt, t, hxd, htn⟩
      · obtain ⟨v, hv, hvq⟩ := hqn
        exact ⟨v, hv, eqv_trans' hvq (eqv_symm hn)⟩
      · obtain ⟨v, hv, hvt⟩ := hcn h5 h255 x hx (hxc.trans hcl'.symm) hxt t hxd
        exact ⟨v, hv, eqv_trans' hvt htn⟩
    have hin : InZ Zs q qn' zd v :=
      ⟨hzd, hcl'.symm, DnsResponderLookupNegative.contains_congr (eqv_symm hvn) hz.1,
        fun ⟨hpd, ho⟩ => hz.2 ⟨hpd, eqv_trans' (eqv_symm hvn) ho⟩⟩
    exact ⟨rfl, nameRules_congr hvn (hv v hvV zd hin)⟩
  refine ⟨⟨hstr, haa, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro qn' hqn' hcl n han hz hex hpre
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' (Or.inl hcl) n han hz
    exact hr.1 hex hpre
  · intro hrc qn' hqn' hcl h5 h255 n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' hcl n han hz
    exact hr.2.1 hrc h5 h255
  · intro hrc qn' hqn' hcl n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' hcl n han hz
    exact hr.2.2.1 hrc
  · intro hrc qn' hqn' hcl n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' hcl n han hz
    exact hr.2.2.2.1 hrc
  · intro qn' hqn' hcl n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' (Or.inl hcl) n han hz
    refine ⟨hr.2.2.2.2, fun hex => ⟨fun hpre => hr.1 hex hpre, fun x hx hxn hxc => ?_⟩⟩
    exact hp x hx zd hzd hxc.symm (DnsResponderLookupNegative.contains_congr (eqv_symm hxn) hz.1)
      (fun ⟨hpd, ho⟩ => hz.2 ⟨hpd, eqv_trans' (eqv_symm hxn) ho⟩)
      (DnsResponderLookupNegative.nameExists_congr (eqv_symm hxn) hex)

/-! ## The zone of a visited name -/

section Store

variable (MI : responder.Memory M Z R B O S X)

/-- `cut_of_loop` finds none: no record row from `i` on is a cut candidate. -/
theorem cut_of_loop_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (origin origin_len : Usize) (on : Dns.Name)
    (hon : NameAt (octetsOf MI s) s.octets_len.val origin.val origin_len.val on) :
    ∀ k (best : Option Usize) (bl i : Usize), s.records_len.val - i.val ≤ k →
      responder.store.Server.cut_of_loop MI s z x a origin best bl i = ok none →
      best = none ∧ ∀ j, i.val ≤ j → ¬ CutCand MI s z on n j := by
  have hlen := recordRows_length MI hg
  intro k
  induction k with
  | zero =>
    intro best bl i hk h
    rw [responder.store.Server.cut_of_loop] at h
    have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    exact ⟨h, fun j hj ⟨hj', _⟩ => by omega⟩
  | succ k ih =>
    intro best bl i hk h
    rw [responder.store.Server.cut_of_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      have : s.records_len.val ≤ i.val := by simpa using hlt
      exact ⟨h, fun j hj ⟨hj', _⟩ => by omega⟩
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hrec⟩ := bind_eq_ok h
    have hi1' : i1.val = i.val + 1 := by simpa using add_val hi1
    obtain ⟨hb1, hlater⟩ := ih b1 l1 i1 (by omega) hrec
    subst hb1
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      rw [hoc, ok.injEq] at ho1
      subst ho1
      obtain ⟨c1, hc1, hp⟩ := bind_eq_ok hp
      obtain ⟨c2, hc2, hp⟩ := bind_eq_ok hp
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc oc oc _ origin y.name on _ _
        hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n y.name rest _ hv hy.owner.1 hx
        (drop_of_nameAt oc hov hy.owner)
      rw [hsb, ok.injEq] at hc1; subst hc1
      rw [hbb, ok.injEq] at hc2; subst hc2
      split at hp
      · exfalso
        obtain ⟨l2, hl2, hp⟩ := bind_eq_ok hp
        cases best with
        | none => simp at hp
        | some b0 =>
          simp only [bind_ok] at hp
          split at hp <;> simp at hp
      · rename_i hc3
        rw [ok.injEq, Prod.mk.injEq] at hp
        refine ⟨hp.1, fun j hj => ?_⟩
        by_cases hji : j = i.val
        · subst hji
          rintro ⟨hj, y', hy', -, -, hb1, hb2, hb3⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact hc3 (by simp [hsbv.mpr ⟨hb1, hb2⟩, hbbv.mpr hb3])
        · exact hlater j (by omega)
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      rw [ok.injEq, Prod.mk.injEq] at hp
      refine ⟨hp.1, fun j hj => ?_⟩
      by_cases hji : j = i.val
      · subst hji
        rintro ⟨hj, y', -, hz, hk, -⟩
        exact hc hz hk
      · exact hlater j (by omega)

/-- `cut_of` finds no cut: the name is at or below no cut of the zone. -/
theorem cut_of_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hz : z.val < s.zones_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hzl : z.val < (zoneRows MI s).length)
    (h : responder.store.Server.cut_of MI s z x a = ok none) :
    ∀ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts, ¬ Dns.Name.AtOrBelow n c := by
  have hgw := hg.toW MI none
  obtain ⟨hzl', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hz
  unfold responder.store.Server.cut_of at h
  rw [hzr, bind_ok] at h
  obtain ⟨-, hno⟩ := cut_of_loop_none MI hlaw hgw z x a n rest hv hx _ _ _
    (DnsResponderLookupNegative.origin_at MI hg z.val hzl') (s.records_len.val + 1) none 0#usize 0#usize
    (by omega) h
  intro c hc hnc
  obtain ⟨r, hr, hns, hro, hrne, rfl⟩ := (DnsResponderStore.cutsOf_props _ _).1 c hc
  obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val r).mp hr
  have hk : ((recordRows MI s)[j]'hj).kind = responder.store.NS := by
    obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hjr
    rw [DnsResponderStore.kind_eq_iff, DnsResponderStore.NS_val]
    have := congrArg Fin.val hty
    rw [DnsResponderStore.fin16_val] at this
    rw [← this]; exact hns
  exact hno j (Nat.zero_le _) ⟨hj, r, hjr, UScalar.eq_of_val_eq hjz, hk, hro, hrne, hnc⟩

/-- Two served zones of a class containing a name are the same zone. -/
theorem zone_unique {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR}
    (hzd : zd ∈ (dataOf MI s).zones) (p : Nat) (hp : p < (zoneRows MI s).length) {n : Dns.Name}
    (hcl : zd.2.1 = (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1) (h1 : zd.1.Contains n)
    (h2 : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains n) :
    zd = zoneOf MI s p ((zoneRows MI s)[p]'hp) := by
  obtain ⟨q, hq, rfl⟩ := mem_zones MI s hzd
  have hc : ((zoneRows MI s)[q]'hq).class = ((zoneRows MI s)[p]'hp).class := fin16_inj hcl
  have := contains_row_unique MI hg.nested q p hq hp hc h1 h2
  subst this; rfl

/-- The zone `best_zone` finds for a name, when it has no cut above the name:
of the asked class, containing the name. -/
theorem visit_zone (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8)
    (a : Usize) (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {best : Usize}
    (hb : responder.store.Server.best_zone MI s x a cls = ok (some best))
    (hcut : responder.store.Server.cut_of MI s best x a = ok none) :
    ∃ hbl : best.val < (zoneRows MI s).length,
      (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).2.1.val = cls.val ∧
      (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.Contains n := by
  obtain ⟨bl, hbs, -⟩ := best_zone_full MI hlaw (hg.toW MI none) x a cls n rest hv hx hb
  obtain ⟨hbl, hcls, hbelow, -, -⟩ := hbs best rfl
  have hz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hbl
  refine ⟨hbl, ?_, hbelow, cut_of_none MI hlaw hg best hz x a n rest hv hx hbl hcut⟩
  show (fin16 _).val = _
  rw [DnsResponderStore.fin16_val, hcls]

theorem ds_zone_loop_cases (s : responder.Server M Z R B O S X) (best a : Usize) (stage : Slice U8)
    (cls : U16) (outer z : Usize) (fuel : Nat) (hbound : s.zones_len.val ≤ outer.val + fuel)
    (h : responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok z) :
    z = best ∨ ∃ cut, responder.store.Server.cut_of MI s z stage a = ok (some cut) ∧
      responder.resolve.Server.at_cut MI s cut a = ok true := by
  induction fuel generalizing outer with
  | zero =>
    have hstop : ¬ outer < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    simp only [hstop, ↓reduceIte, ok.injEq] at h
    exact Or.inl h.symm
  | succ fuel ih =>
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : (do let i ← outer + 1#usize; loop i) = ok z → z = best ∨ ∃ cut,
          responder.store.Server.cut_of MI s z stage a = ok (some cut) ∧
          responder.resolve.Server.at_cut MI s cut a = ok true := by
        rw [hnext]
        exact ih next (by omega)
      simp only [hlt, ↓reduceIte] at h
      split at h
      · obtain ⟨zone, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨cut, hcut, h⟩ := bind_eq_ok h
          cases cut with
          | none => exact hcontinue h
          | some i =>
            obtain ⟨owns, hown, h⟩ := bind_eq_ok h
            split at h
            · rename_i ho
              rw [ok.injEq] at h
              subst h
              subst ho
              exact Or.inr ⟨i, hcut, hown⟩
            · exact hcontinue h
        · exact hcontinue h
      · exact hcontinue h
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      exact Or.inl h.symm

/-- `ds_zone` answers from the closest zone, or, for a DS query, from a zone
with a cut at the name. -/
theorem ds_zone_cases (s : responder.Server M Z R B O S X) (best : Usize) (qtype : U16) (a z : Usize)
    (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) :
    z = best ∨ (qtype = responder.store.DS ∧ ∃ st cut,
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      responder.store.Server.cut_of MI s z st a = ok (some cut) ∧
      responder.resolve.Server.at_cut MI s cut a = ok true) := by
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rw [ok.injEq] at h
    exact Or.inl h.symm
  · rename_i hq
    have hqd : qtype = responder.store.DS := (DnsResponderStore.kind_eq_iff _ _).mpr (by simpa using hq)
    obtain ⟨stage, hst, h⟩ := bind_eq_ok h
    obtain ⟨zone, -, h⟩ := bind_eq_ok h
    obtain ⟨octets, -, h⟩ := bind_eq_ok h
    obtain ⟨same, -, h⟩ := bind_eq_ok h
    split at h
    · rcases ds_zone_loop_cases MI s best a stage zone.class 0#usize z s.zones_len.val (by omega) h with
        hb | ⟨cut, hc, ha⟩
      · exact Or.inl hb
      · exact Or.inr ⟨hqd, stage, cut, hst, hc, ha⟩
    · rw [ok.injEq] at h
      exact Or.inl h.symm

/-- `exists_at` true: a row of the zone is owned by the name. -/
theorem exists_at_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.exists_at MI s z x a = ok true) :
    ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.Equiv y.name n := by
  obtain ⟨o, ho, hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z x a none n rest hv hx
  unfold responder.store.Server.exists_at at h
  rw [ho, bind_ok, ok.injEq] at h
  cases o with
  | none => simp [core.option.Option.is_some] at h
  | some c =>
    by_contra hno
    have : (some c : Option Usize) = none :=
      hiff.mpr (fun j hj y hy hz _ hn => hno ⟨j, hj, y, hy, hz, hn⟩)
    cases this

/-- `exists_at` false: no row of the zone is owned by the name. -/
theorem exists_at_false (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.exists_at MI s z x a = ok false) :
    ∀ j (hj : j < (recordRows MI s).length) y, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).zone = z → ¬ Dns.Name.Equiv y.name n := by
  obtain ⟨o, ho, hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z x a none n rest hv hx
  unfold responder.store.Server.exists_at at h
  rw [ho, bind_ok, ok.injEq] at h
  cases o with
  | some c => simp [core.option.Option.is_some] at h
  | none => exact fun j hj y hy hz => hiff.mp rfl j hj y hy hz (fun kk hk => by cases hk)

/-! ## Rows as the zone's RRs -/

theorem mem_rows {s : responder.Server M Z R B O S X} {p : Nat} {x : Dns.RR} :
    x ∈ zoneRRs MI s p ↔ ∃ r ∈ recordRows MI s, r.zone.val = p ∧ rrOf (octetsOf MI s) r = some x := by
  simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, hz⟩, hx⟩; exact ⟨r, hr, hz, hx⟩
  · rintro ⟨r, hr, hz, hx⟩; exact ⟨r, ⟨hr, hz⟩, hx⟩

theorem type_val {o : Dns.Bytes} {r : responder.RecordRow} {x : Dns.RR} (h : rrOf o r = some x) :
    x.type.val = r.kind.val := by
  obtain ⟨hty, -, -⟩ := rrOf_fields h; rw [hty, fin16_val]

theorem kind_of_type {o : Dns.Bytes} {r : responder.RecordRow} {x : Dns.RR} {k : U16} (h : rrOf o r = some x)
    (ht : x.type.val = k.val) : r.kind = k := by
  rw [kind_eq_iff, ← type_val h, ht]

theorem sameRR_cname {a b : Dns.RR} (ha : a.type.val = Dns.RRType.cname) (hb : b.type.val = Dns.RRType.cname)
    (hn : Dns.Name.Equiv a.name b.name) (hc : a.rclass = b.rclass) (hd : a.rdata.canon = b.rdata.canon) :
    Dns.SameRR a b := by
  have ht : a.type = b.type := Fin.ext (by rw [ha, hb])
  refine ⟨⟨hn, hc, ht, ?_, fun h30 => absurd (ha ▸ h30 : Dns.RRType.cname = 30) (by decide)⟩, hd⟩
  simp [Dns.RR.covered, ha, hb, Dns.RRType.cname]

/-- A zone containing a name contains every name above it at or below its
origin. -/
theorem contains_up {z : Dns.Zone} {m n : Dns.Name} (hc : z.Contains m) (hb : Dns.Name.AtOrBelow m n)
    (ho : Dns.Name.AtOrBelow n z.origin) : z.Contains n :=
  ⟨ho, fun c hcm hnc => hc.2 c hcm (below_trans hb hnc)⟩

/-- RFC 6672 2.4 (`DnameRules`): at most one DNAME of a zone is at or above
a name. -/
theorem dname_unique {rs : List Dns.RR} (hr : DnameRules rs) {d d' : Dns.RR} (hd : d ∈ rs) (hd' : d' ∈ rs)
    (h39 : d.type.val = 39) (h39' : d'.type.val = 39) {m : Dns.Name} (hm : Dns.Name.AtOrBelow m d.name)
    (hm' : Dns.Name.AtOrBelow m d'.name) : d' = d := by
  rcases suffix_total hm hm' with h | h
  · have he : Dns.Name.Equiv d'.name d.name := (hr d hd h39).1 d' hd' h
    exact (hr d hd h39).2 d' hd' h39' he
  · have he : Dns.Name.Equiv d.name d'.name := (hr d' hd' h39').1 d hd h
    exact ((hr d' hd' h39').2 d hd h39 he).symm

theorem zone_rules {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p : Nat) (hp : p < (zoneRows MI s).length) :
    ZoneRules (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1 (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 :=
  hg.zones _ (zoneOf_mem MI s p hp)

/-- The cut-free branches of `one_name`: `ds_zone` kept the closest zone,
which is of the class and contains the name. -/
theorem inzone (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (at_ : Usize) (cls qtype : U16)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {best z : Usize}
    (hzone : responder.store.Server.best_zone MI s st at_ cls = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) :
    z = best ∧ ∃ hzl : z.val < (zoneRows MI s).length,
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1.val = cls.val ∧
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains n := by
  rcases ds_zone_cases MI s best qtype at_ z hz with h | ⟨-, st', cut, hst', hc, -⟩
  · subst h; exact ⟨rfl, visit_zone MI hlaw hg st at_ cls n rest hv hx hzone ho⟩
  · rw [hst, ok.injEq] at hst'; subst hst'
    rw [ho, ok.injEq] at hc; cases hc

theorem inz_eq {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    (hzs : (dataOf MI s).zones = Zs) {q : Dns.Message} {qn : Dns.Question}
    {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {v : Dns.Name} (p : Nat) (hp : p < (zoneRows MI s).length)
    (hcl : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1.val = qn.qclass.val)
    (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v) (h : InZ Zs q qn zd v) :
    zd = zoneOf MI s p ((zoneRows MI s)[p]'hp) :=
  zone_unique MI hg (by rw [hzs]; exact h.1) p hp (Fin.ext (by rw [h.2.1]; exact hcl.symm)) h.2.2.1 hc

/-- `ds_zone`'s loop: the closest zone, or a zone of the class `cls`. -/
theorem ds_zone_loop_class (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (best a : Usize)
    (stage : Slice U8) (cls : U16) (outer z : Usize) (fuel : Nat) (hbound : s.zones_len.val ≤ outer.val + fuel)
    (h : responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok z) :
    z = best ∨ ∃ hzl : z.val < (zoneRows MI s).length, ((zoneRows MI s)[z.val]'hzl).class = cls := by
  induction fuel generalizing outer with
  | zero =>
    have hstop : ¬ outer < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    simp only [hstop, ↓reduceIte, ok.injEq] at h
    exact Or.inl h.symm
  | succ fuel ih =>
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : (do let i ← outer + 1#usize; loop i) = ok z → z = best ∨
          ∃ hzl : z.val < (zoneRows MI s).length, ((zoneRows MI s)[z.val]'hzl).class = cls := by
        rw [hnext]
        exact ih next (by omega)
      simp only [hlt, ↓reduceIte] at h
      split at h
      · obtain ⟨zone, hzr, h⟩ := bind_eq_ok h
        obtain ⟨hzl, hzv⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) outer hlt'
        have hzr' : responder.store.Server.zone MI s outer = ok zone := hzr
        rw [hzv, ok.injEq] at hzr'
        split at h
        · rename_i hcl
          obtain ⟨cut, -, h⟩ := bind_eq_ok h
          cases cut with
          | none => exact hcontinue h
          | some i =>
            obtain ⟨owns, -, h⟩ := bind_eq_ok h
            split at h
            · rw [ok.injEq] at h
              subst h
              exact Or.inr ⟨hzl, by rw [hzr']; exact hcl⟩
            · exact hcontinue h
        · exact hcontinue h
      · exact hcontinue h
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      exact Or.inl h.symm

/-- `ds_zone` answered from a zone other than the closest: a DS query at the
closest zone's origin, from a zone of its class. -/
theorem ds_zone_outer (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (best : Usize)
    (hbl : best.val < (zoneRows MI s).length) (qtype : U16) (a z : Usize) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) (hne : z ≠ best) :
    ∃ hzl : z.val < (zoneRows MI s).length,
      ((zoneRows MI s)[z.val]'hzl).class = ((zoneRows MI s)[best.val]'hbl).class ∧
      Dns.Name.Equiv (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.origin n := by
  have hbz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hbl
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rw [ok.injEq] at h; exact absurd h.symm hne
  · obtain ⟨stage, hst', h⟩ := bind_eq_ok h
    rw [hst, ok.injEq] at hst'; subst hst'
    obtain ⟨child, hch, h⟩ := bind_eq_ok h
    obtain ⟨hbl', hzv⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) best hbz
    rw [hzv, ok.injEq] at hch; subst hch
    obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
    obtain ⟨oc', hoc', hov⟩ := octets_ok MI hlaw s
    rw [hoc', ok.injEq] at hoc; subst hoc
    obtain ⟨same, hsame, h⟩ := bind_eq_ok h
    have hon := DnsResponderLookupNegative.origin_at MI hg best.val hbl'
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc' st _ a _ n _ rest hon.1 hv
      (drop_of_nameAt oc' hov hon) hx
    rw [hres, ok.injEq] at hsame; subst hsame
    split at h
    · rename_i htrue
      rcases ds_zone_loop_class MI hlaw hg best a st _ 0#usize z s.zones_len.val (by omega) h with
        hb | ⟨hzl, hcl⟩
      · exact absurd hb hne
      · exact ⟨hzl, hcl, hiff.mp htrue⟩
    · rw [ok.injEq] at h; exact absurd h.symm hne

/-- `at_cut` true: the name is the owner of the cut's NS row. -/
theorem at_cut_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (cut a : Usize)
    (hc : cut.val < s.records_len.val) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.resolve.Server.at_cut MI s cut a = ok true) :
    ∃ (hil : cut.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[cut.val]'hil) = some y ∧ Dns.Name.Equiv y.name n := by
  obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw (hg.toW MI none) cut hc
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  unfold responder.resolve.Server.at_cut at h
  rw [hrec, bind_ok, hoc, bind_ok, hst, bind_ok] at h
  obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc st _ a y.name n _ rest hy.owner.1 hv
    (drop_of_nameAt oc hov hy.owner) hx
  rw [hres, ok.injEq] at h
  exact ⟨hil, y, hy.rr, hiff.mp h⟩

/-- The DS query `node` answers at a cut (RFC 4035 3.1.4.1): every served
zone of the class containing the name is the child zone with the name as its
origin, and a served zone above the cut answers it (`Dns.Run.ParentDsAt`). -/
theorem dsnode_exempt (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (q : Dns.Message)
    (qn : Dns.Question) (hq : q.question = [qn]) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (at_ : Usize) (cls qtype : U16)
    (hqc : cls.val = qn.qclass.val) (hqt : qtype.val = qn.qtype.val) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    {best z cut : Usize} (hzone : responder.store.Server.best_zone MI s st at_ cls = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hds : qtype = responder.store.DS) :
    ∃ hzl : z.val < (zoneRows MI s).length, (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass ∧
      ∀ zd ∈ (dataOf MI s).zones, zd.2.1 = qn.qclass → zd.1.Contains n →
        Dns.Run.ParentDsAt (dataOf MI s).zones q zd ∧ Dns.Name.Equiv n zd.1.origin := by
  have hgw := hg.toW MI none
  obtain ⟨bl, hbs, -⟩ := best_zone_full MI hlaw hgw st at_ cls n rest hv hx hzone
  obtain ⟨hbl, hbcls, hbelow, -, -⟩ := hbs best rfl
  have hzlen : z.val < s.zones_len.val := by
    have := DnsResponderLookupBuilt.ds_zone_lt MI best
      (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hbl) qtype at_ z hz
    exact this
  have hzl : z.val < (zoneRows MI s).length := by rw [DnsResponderStore.zoneRows_length MI hgw]; exact hzlen
  by_cases hzb : z = best
  · subst hzb
    refine ⟨hzl, Fin.ext (by show (fin16 _).val = _; rw [fin16_val, hbcls, hqc]), fun zd hzd hzc hc => ?_⟩
    exfalso
    obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
    have hclp : ((zoneRows MI s)[p]'hp).class = cls := by
      apply UScalar.eq_of_val_eq
      have := congrArg Fin.val hzc
      simp only [zoneOf, fin16_val] at this
      rw [this, hqc]
    obtain ⟨b, hb', hbv⟩ := DnsResponderLookupNegative.best_of_contains MI hlaw hg hg.zonesNested st at_ n rest hv
      hx cls p hp hclp hc
    rw [hzone, ok.injEq, Option.some.injEq] at hb'
    subst hb'
    have hc' : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains n := by
      have e : z.val = p := hbv
      subst e; exact hc
    have := DnsResponderLookupNegative.cut_none_of_contains MI hlaw hg z hzlen st at_ n rest hv hx hzl hc' ho
    cases this
  · obtain ⟨hzl', hcl, heq⟩ := ds_zone_outer MI hlaw hg best hbl qtype at_ z hst n rest hv hx hz hzb
    have hzcls : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass :=
      Fin.ext (by show (fin16 _).val = _; rw [fin16_val, hcl, hbcls, hqc])
    refine ⟨hzl, hzcls, fun zd hzd hzc hc => ?_⟩
    -- the closest zone contains its own origin
    have hstr := (zone_rules MI hg best.val hbl).1
    have hbc : (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.Contains n := by
      refine ⟨below_of_eqv (eqv_symm heq), fun c hc hnc => ?_⟩
      obtain ⟨-, hco, hcne, -⟩ := hstr.2.2.2.1 c hc
      have hoc : Dns.Name.AtOrBelow (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.origin c :=
        below_congr (eqv_symm heq) (eqv_refl _) hnc
      exact hcne (hoc.eq_of_length (Nat.le_antisymm hoc.length_le hco.length_le))
    have hbq : (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).2.1.val = qn.qclass.val := by
      show (fin16 _).val = _; rw [fin16_val, hbcls, hqc]
    have e : zd = zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl) :=
      zone_unique MI hg hzd best.val hbl (Fin.ext (by rw [hzc]; exact hbq.symm)) hc hbc
    subst e
    refine ⟨⟨⟨qn, by rw [hq]; exact List.mem_singleton_self _, by rw [← hqt, hds, DS_val], by
      exact Fin.ext hbq.symm⟩, zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl), zoneOf_mem MI s z.val hzl,
      by rw [hzcls]; exact Fin.ext hbq.symm, ?_⟩, eqv_symm heq⟩
    -- the cut `cut_of` finds is the name, and a cut of the zone
    obtain ⟨hzl'', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hzlen
    unfold responder.store.Server.cut_of at ho
    rw [hzr, bind_ok] at ho
    obtain ⟨⟨hj, y, hy, hyz, hyk, hyb, hyne, hny⟩, lb, hlb, hmin⟩ := DnsResponderStore.cut_of_loop_spec MI hlaw
      hgw z st at_ n rest hv hx _ _ _ (DnsResponderLookupNegative.origin_at MI hg z.val hzl'')
      (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp) (fun _ j hj => by simp at hj) ho cut rfl
    have hcr : cut.val < s.records_len.val := by rw [← recordRows_length MI hgw]; exact hj
    obtain ⟨hil, y', hy', hyn⟩ := at_cut_true MI hlaw hg hst cut at_ hcr n rest hv hx hb
    have e' : y' = y := by
      have : ((recordRows MI s)[cut.val]'hil) = ((recordRows MI s)[cut.val]'hj) := rfl
      rw [this, hy, Option.some.injEq] at hy'; exact hy'.symm
    subst e'
    have hym : y' ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y').mpr ⟨cut.val, hj, by rw [hyz], hy⟩
    have hns : y'.type.val = Dns.RRType.ns := by rw [type_val hy, hyk, NS_val]; rfl
    obtain ⟨-, -, hcov⟩ := DnsResponderStore.cutsOf_props
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin (zoneRRs MI s z.val)
    obtain ⟨c, hcm, hyc⟩ := hcov y' hym hns hyb hyne
    obtain ⟨r, hr, hrns, hro, hrne, hrc⟩ := (DnsResponderStore.cutsOf_props _ _).1 c hcm
    obtain ⟨j', hj', hjz', hjr'⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val r).mp hr
    have hcand : CutCand MI s z (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin n j' :=
      ⟨hj', r, hjr', UScalar.eq_of_val_eq hjz', kind_of_type hjr' (by rw [hrns, NS_val]; rfl), hro, hrne,
        hrc ▸ below_trans hny hyc⟩
    have hrl : RowLabels MI s j' r.name.length := by
      intro hj2 y2 hy2
      have : ((recordRows MI s)[j']'hj2) = ((recordRows MI s)[j']'hj') := rfl
      rw [this, hjr', Option.some.injEq] at hy2; rw [hy2]
    have h1 := hmin j' hcand r.name.length hrl
    have h2 : lb = y'.name.length := (hlb hj y' hy).symm
    have hyc' : Dns.Name.AtOrBelow y'.name r.name := hrc ▸ hyc
    have hl := hyc'.length_le
    simp only [Dns.Name.canon, List.length_map] at hl
    have hcy : Dns.Name.Equiv r.name y'.name :=
      hyc'.eq_of_length (by simp only [Dns.Name.canon, List.length_map]; omega)
    refine ⟨c, ?_, ?_⟩
    · have : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)) = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')) := rfl
      rw [this]; exact hcm
    · rw [← hrc]; exact eqv_trans' hcy (eqv_trans' hyn heq.symm)

/-! ## A DS query at a cut (RFC 4035 3.1.4.1) -/

theorem below_antisymm {a b : Dns.Name} (h1 : Dns.Name.AtOrBelow a b) (h2 : Dns.Name.AtOrBelow b a) :
    Dns.Name.Equiv a b := by
  unfold Dns.Name.AtOrBelow at h1 h2
  unfold Dns.Name.Equiv
  exact h2.eq_of_length (le_antisymm h2.length_le h1.length_le)

/-- Zone `j`'s origin at or below zone `p`'s: no cut of `j` is a cut of `p`. -/
theorem cut_zone_aux {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p j : Nat) (hp : p < (zoneRows MI s).length)
    (hj : j < (zoneRows MI s).length) (hne : p ≠ j)
    (hcl : ((zoneRows MI s)[p]'hp).class = ((zoneRows MI s)[j]'hj).class)
    (hjp : Dns.Name.AtOrBelow (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.origin
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) {c c' : Dns.Name}
    (hc : c ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts)
    (hc' : c' ∈ (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.cuts) (he : Dns.Name.Equiv c c') : False := by
  obtain ⟨c1, hc1, hjc1⟩ := hg.nested p j hp hj hne hcl hjp
  have hsp := (zone_rules MI hg p hp).1
  have hsj := (zone_rules MI hg j hj).1
  obtain ⟨-, hc'o, hc'ne, -⟩ := hsj.2.2.2.1 c' hc'
  have hcj : Dns.Name.AtOrBelow c (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.origin :=
    below_trans (below_of_eqv he) hc'o
  have e := pairwise_eq_of_below hsp.2.2.2.2.1 hc hc1 (below_trans hcj hjc1)
  subst e
  exact hc'ne (eqv_trans (eqv_symm he) (below_antisymm hcj hjc1))

/-- Two served zones of a class with cuts at one name are the same zone
(cuts strictly below the origin, not below one another; nested zones). -/
theorem cut_zone_unique {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p j : Nat) (hp : p < (zoneRows MI s).length)
    (hj : j < (zoneRows MI s).length) (hcl : ((zoneRows MI s)[p]'hp).class = ((zoneRows MI s)[j]'hj).class)
    {c c' : Dns.Name} (hc : c ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts)
    (hc' : c' ∈ (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.cuts) (he : Dns.Name.Equiv c c') : p = j := by
  by_contra hne
  obtain ⟨-, hco, -, -⟩ := (zone_rules MI hg p hp).1.2.2.2.1 c hc
  obtain ⟨-, hc'o, -, -⟩ := (zone_rules MI hg j hj).1.2.2.2.1 c' hc'
  have h1 : Dns.Name.AtOrBelow c (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.origin :=
    below_trans (below_of_eqv he) hc'o
  rcases suffix_total hco h1 with h | h
  · exact cut_zone_aux MI hg p j hp hj hne hcl h hc hc' he
  · exact cut_zone_aux MI hg j p hj hp (Ne.symm hne) hcl.symm h hc' hc (eqv_symm he)

/-- At a name `n` ≡ a cut `c` of zone `z`, `cut_of` finds a cut row and
`at_cut` says the name is its owner. -/
theorem cut_at_name (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hz : z.val < s.zones_len.val) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (a : Usize)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hzl : z.val < (zoneRows MI s).length) {c : Dns.Name}
    (hc : c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts) (hnc : Dns.Name.Equiv n c)
    {o : Option Usize} (h : responder.store.Server.cut_of MI s z st a = ok o) :
    ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut a = ok b → b = true := by
  have hgw := hg.toW MI none
  cases o with
  | none => exact absurd (below_of_eqv hnc) (cut_of_none MI hlaw hg z hz st a n rest hv hx hzl h c hc)
  | some cut =>
    refine ⟨cut, rfl, fun b hb => ?_⟩
    obtain ⟨hzl'', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hz
    unfold responder.store.Server.cut_of at h
    rw [hzr, bind_ok] at h
    obtain ⟨⟨hj, y, hy, hyz, hyk, hyb, hyne, hny⟩, -⟩ := DnsResponderStore.cut_of_loop_spec MI hlaw
      hgw z st a n rest hv hx _ _ _ (DnsResponderLookupNegative.origin_at MI hg z.val hzl'')
      (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp) (fun _ j hj => by simp at hj) h cut rfl
    have hcr : cut.val < s.records_len.val := by rw [← recordRows_length MI hgw]; exact hj
    obtain ⟨hil, y', hrec, hy'⟩ := row_view MI hlaw hgw cut hcr
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    unfold responder.resolve.Server.at_cut at hb
    rw [hrec, bind_ok, hoc, bind_ok, hst, bind_ok] at hb
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc st _ a y'.name n _ rest hy'.owner.1 hv
      (drop_of_nameAt oc hov hy'.owner) hx
    rw [hres, ok.injEq] at hb
    subst hb
    apply hiff.mpr
    have e' : y' = y := by
      have h1 := hy'.rr
      have : ((recordRows MI s)[cut.val]'hil) = ((recordRows MI s)[cut.val]'hj) := rfl
      rw [this, hy, Option.some.injEq] at h1
      exact h1.symm
    subst e'
    have hym : y' ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y').mpr ⟨cut.val, hj, by rw [hyz], hy⟩
    have hns : y'.type.val = Dns.RRType.ns := by rw [type_val hy, hyk, NS_val]; rfl
    obtain ⟨-, hpw, hcov⟩ := DnsResponderStore.cutsOf_props
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin (zoneRRs MI s z.val)
    obtain ⟨c1, hc1, hyc1⟩ := hcov y' hym hns hyb hyne
    have hcn : Dns.Name.AtOrBelow c n := below_of_eqv (eqv_symm hnc)
    have e := pairwise_eq_of_below hpw hc hc1 (below_trans (below_trans hcn hny) hyc1)
    subst e
    exact below_antisymm (below_trans hyc1 hcn) hny

/-- `cut_of` found a cut row whose owner is the name: a cut of the zone ≡ the
name. -/
theorem found_cut (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hz : z.val < s.zones_len.val) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (a : Usize)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {cut : Usize}
    (ho : responder.store.Server.cut_of MI s z st a = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut a = ok true) :
    ∃ hzl : z.val < (zoneRows MI s).length,
      ∃ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts, Dns.Name.Equiv c n := by
  have hgw := hg.toW MI none
  obtain ⟨hzl'', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hz
  unfold responder.store.Server.cut_of at ho
  rw [hzr, bind_ok] at ho
  obtain ⟨⟨hj, y, hy, hyz, hyk, hyb, hyne, hny⟩, lb, hlb, hmin⟩ := DnsResponderStore.cut_of_loop_spec MI hlaw
    hgw z st a n rest hv hx _ _ _ (DnsResponderLookupNegative.origin_at MI hg z.val hzl'')
    (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp) (fun _ j hj => by simp at hj) ho cut rfl
  have hcr : cut.val < s.records_len.val := by rw [← recordRows_length MI hgw]; exact hj
  obtain ⟨hil, y', hy', hyn⟩ := at_cut_true MI hlaw hg hst cut a hcr n rest hv hx hb
  have e' : y' = y := by
    have : ((recordRows MI s)[cut.val]'hil) = ((recordRows MI s)[cut.val]'hj) := rfl
    rw [this, hy, Option.some.injEq] at hy'; exact hy'.symm
  subst e'
  have hym : y' ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y').mpr ⟨cut.val, hj, by rw [hyz], hy⟩
  have hns : y'.type.val = Dns.RRType.ns := by rw [type_val hy, hyk, NS_val]; rfl
  obtain ⟨-, -, hcov⟩ := DnsResponderStore.cutsOf_props
    (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin (zoneRRs MI s z.val)
  obtain ⟨c, hcm, hyc⟩ := hcov y' hym hns hyb hyne
  obtain ⟨r, hr, hrns, hro, hrne, hrc⟩ := (DnsResponderStore.cutsOf_props _ _).1 c hcm
  obtain ⟨j', hj', hjz', hjr'⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val r).mp hr
  have hcand : CutCand MI s z (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin n j' :=
    ⟨hj', r, hjr', UScalar.eq_of_val_eq hjz', kind_of_type hjr' (by rw [hrns, NS_val]; rfl), hro, hrne,
      hrc ▸ below_trans hny hyc⟩
  have hrl : RowLabels MI s j' r.name.length := by
    intro hj2 y2 hy2
    have : ((recordRows MI s)[j']'hj2) = ((recordRows MI s)[j']'hj') := rfl
    rw [this, hjr', Option.some.injEq] at hy2; rw [hy2]
  have h1 := hmin j' hcand r.name.length hrl
  have h2 : lb = y'.name.length := (hlb hj y' hy).symm
  have hyc' : Dns.Name.AtOrBelow y'.name r.name := hrc ▸ hyc
  have hl := hyc'.length_le
  simp only [Dns.Name.canon, List.length_map] at hl
  have hcy : Dns.Name.Equiv r.name y'.name :=
    hyc'.eq_of_length (by simp only [Dns.Name.canon, List.length_map]; omega)
  exact ⟨hzl'', c, hcm, by rw [← hrc]; exact eqv_trans' hcy hyn⟩

/-- `ds_zone`'s loop returned the closest zone `best`: no zone `j` at or after
`outer` of the class answers at the name (a cut row found and owned by it). -/
theorem ds_zone_loop_skips (s : responder.Server M Z R B O S X) (best a : Usize) (stage : Slice U8)
    (cls : U16) (j : Nat) (hjb : j ≠ best.val)
    (hzc : ∀ u : Usize, u.val = j → ∀ zr, responder.store.Server.zone MI s u = ok zr → zr.class = cls)
    (hq : ∀ u : Usize, u.val = j → ∀ o, responder.store.Server.cut_of MI s u stage a = ok o →
      ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut a = ok b → b = true)
    (hjl : j < s.zones_len.val) (fuel : Nat) :
    ∀ outer : Usize, s.zones_len.val ≤ outer.val + fuel → outer.val ≤ j →
      responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok best → False := by
  induction fuel with
  | zero => intro outer hbound hoj _; omega
  | succ fuel ih =>
    intro outer hbound hoj h
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : outer.val ≠ j → (do let i ← outer + 1#usize; loop i) = ok best → False := by
        intro hne h'
        rw [hnext] at h'
        exact ih next (by omega) (by omega) h'
      simp only [hlt, ↓reduceIte] at h
      split at h
      · rename_i hob
        obtain ⟨zone, hzone, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨cut, hcut, h⟩ := bind_eq_ok h
          cases cut with
          | none =>
            by_cases hoj' : outer.val = j
            · obtain ⟨_, e, -⟩ := hq outer hoj' _ hcut
              cases e
            · exact hcontinue hoj' h
          | some i =>
            obtain ⟨owns, hown, h⟩ := bind_eq_ok h
            split at h
            · rw [ok.injEq] at h
              subst h
              simp at hob
            · rename_i hf
              by_cases hoj' : outer.val = j
              · obtain ⟨c', e, hb⟩ := hq outer hoj' _ hcut
                cases e
                exact hf (hb owns hown)
              · exact hcontinue hoj' h
        · rename_i hcl
          by_cases hoj' : outer.val = j
          · exact hcl (hzc outer hoj' zone hzone)
          · exact hcontinue hoj' h
      · rename_i hob
        by_cases hoj' : outer.val = j
        · apply hjb
          simp at hob
          rw [← hoj', hob]
        · exact hcontinue hoj' h
    · exfalso
      simp only [UScalar.lt_equiv, not_lt] at hlt
      omega

/-- `ds_zone` for a DS query at the closest zone's origin does not keep the
closest zone when a zone `j` of the class answers at the name. -/
theorem ds_zone_skips (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (best : Usize)
    (hbl : best.val < (zoneRows MI s).length) (a : Usize) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hbo : Dns.Name.Equiv (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.origin n)
    (j : Nat) (hjl : j < (zoneRows MI s).length) (hjb : j ≠ best.val)
    (hjc : ((zoneRows MI s)[j]'hjl).class = ((zoneRows MI s)[best.val]'hbl).class)
    (hq : ∀ u : Usize, u.val = j → ∀ o, responder.store.Server.cut_of MI s u st a = ok o →
      ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut a = ok b → b = true)
    (h : responder.resolve.Server.ds_zone MI s best responder.store.DS a = ok best) : False := by
  have hgw := hg.toW MI none
  have hbz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hbl
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rename_i hq'
    simp at hq'
  · obtain ⟨stage, hst', h⟩ := bind_eq_ok h
    rw [hst, ok.injEq] at hst'; subst hst'
    obtain ⟨child, hch, h⟩ := bind_eq_ok h
    obtain ⟨hbl', hzv⟩ := DnsResponderStore.zone_view MI hlaw hgw best hbz
    rw [hzv, ok.injEq] at hch; subst hch
    obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
    obtain ⟨oc', hoc', hov⟩ := octets_ok MI hlaw s
    rw [hoc', ok.injEq] at hoc; subst hoc
    obtain ⟨same, hsame, h⟩ := bind_eq_ok h
    have hon := DnsResponderLookupNegative.origin_at MI hg best.val hbl'
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc' st _ a _ n _ rest hon.1 hv
      (drop_of_nameAt oc' hov hon) hx
    rw [hres, ok.injEq] at hsame; subst hsame
    split at h
    · refine ds_zone_loop_skips MI s best a st _ j hjb ?_ hq
        (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hjl) s.zones_len.val 0#usize (by simp)
        (Nat.zero_le _) h
      intro u hu zr hzr
      have hu' : u.val < s.zones_len.val := by
        rw [hu, ← DnsResponderStore.zoneRows_length MI hgw]; exact hjl
      obtain ⟨hul, hzu⟩ := DnsResponderStore.zone_view MI hlaw hgw u hu'
      rw [hzu, ok.injEq] at hzr; subst hzr
      subst hu
      exact hjc
    · rename_i hfalse
      exact hfalse (hiff.mpr hbo)

/-- At a name `n` ≡ a cut `c` of served zone `p` of the class, a DS query:
`best_zone` finds a zone and `ds_zone` answers from `p`, where `cut_of` finds
a cut row `at_cut` says the name owns (RFC 4035 3.1.4.1: the zone above the
cut holds the DS RRset). -/
theorem at_cut_zone (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (at_ : Usize) (cls : U16)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (p : Nat) (hp : p < (zoneRows MI s).length) (hpc : ((zoneRows MI s)[p]'hp).class = cls) {c : Dns.Name}
    (hc : c ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts) (hnc : Dns.Name.Equiv n c) :
    responder.store.Server.best_zone MI s st at_ cls ≠ ok none ∧
    ∀ best z, responder.store.Server.best_zone MI s st at_ cls = ok (some best) →
      responder.resolve.Server.ds_zone MI s best responder.store.DS at_ = ok z → z.val = p ∧
        ∀ o, responder.store.Server.cut_of MI s z st at_ = ok o →
          ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut at_ = ok b → b = true := by
  have hgw := hg.toW MI none
  have hsp := (zone_rules MI hg p hp).1
  obtain ⟨-, hco, -, -⟩ := hsp.2.2.2.1 c hc
  have hcn : Dns.Name.AtOrBelow c n := below_of_eqv (eqv_symm hnc)
  have hpo : Dns.Name.AtOrBelow n (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin :=
    below_trans (below_of_eqv hnc) hco
  have hq : ∀ u : Usize, u.val = p → ∀ o, responder.store.Server.cut_of MI s u st at_ = ok o →
      ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut at_ = ok b → b = true := by
    intro u hu o ho
    subst hu
    exact cut_at_name MI hlaw hg u (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp) hst at_ n
      rest hv hx hp hc hnc ho
  refine ⟨fun h => DnsResponderLookupReferral.none_of_best_zone MI hlaw hg st at_ cls n rest hv hx h p hp hp hpc hpo,
    fun best z hzone hz => ?_⟩
  have hzp : z.val = p := by
    obtain ⟨bl, hbs, -⟩ := best_zone_full MI hlaw hgw st at_ cls n rest hv hx hzone
    obtain ⟨hbl, hbcls, hbelow, hbll, hclose⟩ := hbs best rfl
    by_cases hzb : z = best
    · subst hzb
      by_contra hne
      have hbo : Dns.Name.Equiv (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hbl)).1.origin n := by
        rcases suffix_total hbelow hpo with h | h
        · exfalso
          have hl : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length ≤ bl.val := hclose p hp hp hpc hpo
          have hbl2 : bl.val = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hbl)).1.origin.length := hbll
          have hl2 := h.length_le
          simp only [Dns.Name.canon, List.length_map] at hl2
          have heq : Dns.Name.Equiv (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hbl)).1.origin
              (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin :=
            h.eq_of_length (by simp only [Dns.Name.canon, List.length_map]; omega)
          exact hg.origins z.val p hbl hp hne (hbcls.trans hpc.symm) heq
        · obtain ⟨c1, hc1, hbc1⟩ := hg.nested p z.val hp hbl (fun e => hne e.symm) (hpc.trans hbcls.symm) h
          have e := pairwise_eq_of_below hsp.2.2.2.2.1 hc hc1 (below_trans (below_trans hcn hbelow) hbc1)
          subst e
          exact below_antisymm (below_trans hbc1 hcn) hbelow
      exact ds_zone_skips MI hlaw hg z hbl at_ hst n rest hv hx hbo p hp (fun e => hne e.symm)
        (hpc.trans hbcls.symm) hq hz
    · obtain ⟨hzl, hcl, -⟩ := ds_zone_outer MI hlaw hg best hbl _ at_ z hst n rest hv hx hz hzb
      rcases ds_zone_cases MI s best _ at_ z hz with e | ⟨-, st', cut, hst', hcut, hat⟩
      · exact absurd e hzb
      · rw [hst, ok.injEq] at hst'; subst hst'
        have hzlen : z.val < s.zones_len.val := by
          rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hzl
        obtain ⟨hzl', c0, hc0, hc0n⟩ := found_cut MI hlaw hg z hzlen hst at_ n rest hv hx hcut hat
        exact cut_zone_unique MI hg z.val p hzl' hp (hcl.trans (hbcls.trans hpc.symm)) hc0 hc (eqv_trans hc0n hnc)
  exact ⟨hzp, fun o ho => hq z hzp o ho⟩

/-- `node`'s scan (node_loop0) where no row of zone `z` the QTYPE selects is
owned by the name `m` from row `i` on, with nothing added: NODATA, the
zone's SOA from `negative`. -/
theorem node_loop0_skip (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (fresh : Bool) (added : I32)
    (hadd : added = 0#i32) :
    ∀ k (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ k → DnsResponderStore.StoreGood MI config s → StagedName MI s rp at_ m →
      (∀ j (hj : j < (recordRows MI s).length), i.val ≤ j → ∀ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
        Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val → ¬ Dns.Name.Equiv y.name m) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
    intro s rp i r s' rp' hi h st hst
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false hi, ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [branch_cont hcf] at h1
        exact h1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hst
    · rename_i h0
      exact absurd hadd h0
  intro k
  induction k with
  | zero =>
    intro s rp i r s' rp' hn _ _ _ h
    exact hend s rp i r s' rp' (by omega) h
  | succ k ih =>
    intro s rp i r s' rp' hn hg hm hno h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    have hskip : ∀ i1 : Usize, i1.val = i.val + 1 →
        responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st →
          responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') :=
      fun i1 hi1 h' => ih s rp i1 r s' rp' (by omega) hg hm
        (fun j hj hij => hno j hj (by omega)) h'
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        exact absurd (hcv.mp hb1) (hno i.val hil le_rfl y hrow.rr hcz hsel)
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) h

/-- `node` for a DS query where no DS row of the zone is owned by the name,
completing the answer: NODATA from `negative`. -/
theorem node_nodata (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {rp : responder.write.Reply} (z at_ len : Usize) (m : Dns.Name) (hmv : m.Valid)
    (hm : StagedName MI s rp at_ m) (hqd : rp.qtype = responder.store.DS)
    (hno : ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
      y.type.val = 43 → ¬ Dns.Name.Equiv y.name m) {s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (.Ok .Done, s', rp')) :
    responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
  -- DS is not a TYPE that may be beside a CNAME
  have hnb : ¬ Beside rp.qtype.val := by rw [hqd, DS_val]; unfold Beside; decide
  have hbf : bb = false := by
    unfold responder.resolve.Server.beside_answers at hbb
    rw [beside_cname_eq] at hbb
    simp only [bind_ok, decide_eq_true_eq, hnb, ↓reduceIte, ok.injEq] at hbb
    exact hbb.symm
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      refine node_loop0_skip MI hlaw z at_ rp.qtype m hmv _ _ rfl _ s rp 0#usize _ s' rp' le_rfl hg hm ?_ h _ rfl
      intro j hj _ y hy hjz hs
      refine hno j hj y hy hjz ?_
      rw [type_val hy]
      rw [hqd, DS_val] at hs
      simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila] at hs
      omega
    | some c =>
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨row, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        cases h.1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨e, he⟩ := from_residual_err hr2
        rw [he] at h
        cases h.1
  · rename_i hc
    exfalso
    apply hc
    rw [hqd, hbf]
    simp [kind_eq_iff, DS_val, CNAME_val, DnsResponderLookupNegative.ANY_val]

end Store

/-! ## The walk -/

section Walk

variable (MI : responder.Memory M Z R B O S X)

theorem noerror_val : responder.write.NOERROR.val = 0 := by unfold responder.write.NOERROR; rfl
theorem nxdomain_val : responder.write.NXDOMAIN.val = 3 := by unfold responder.write.NXDOMAIN; rfl
theorem yxdomain_val : responder.write.YXDOMAIN.val = 6 := by unfold responder.write.YXDOMAIN; rfl

theorem inz_congr {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {q : Dns.Message} {qn : Dns.Question}
    {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {v w : Dns.Name} (h : InZ Zs q qn zd v)
    (he : Dns.Name.Equiv v w) : InZ Zs q qn zd w :=
  ⟨h.1, h.2.1, DnsResponderLookupNegative.contains_congr he h.2.2.1,
    fun ⟨hp, ho⟩ => h.2.2.2 ⟨hp, eqv_trans' he ho⟩⟩

/-- QTYPE neither CNAME nor ANY selects no CNAME. -/
theorem not_selects_cname {qt t : Nat} (h5 : qt ≠ Dns.RRType.cname) (h255 : qt ≠ Dns.RRType.any)
    (ht : t = Dns.RRType.cname) (hs : Dns.QuestionSelectsType qt t) : False := by
  subst ht
  simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.cname, Dns.RRType.mailb, Dns.RRType.mb,
    Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.maila, Dns.RRType.md, Dns.RRType.mf] at *
  omega

/-- RFC 4035 3.1.4.1: for a DS question `qn`, the name `v` is ≡ a cut of a
served zone of the question's class. -/
def AtCut (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (v : Dns.Name) : Prop :=
  qn.qtype.val = 43 ∧ ∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ ∃ c ∈ zd.1.cuts, Dns.Name.Equiv v c

/-- What `Dns.Run.DsAtCutRules` asks of the reply `full` at the name `v`: for
a DS question and every served zone `zd` of its class with a cut `c` ≡ `v`,
NOERROR, AA when `c` is the question's name, every DS RR of `zd` at `c` in
the answer, and without one `zd`'s SOA in the authority section with the
negative TTL. -/
def DsAt (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (full : Dns.Message)
    (v : Dns.Name) : Prop :=
  qn.qtype.val = 43 → ∀ zd ∈ Zs, zd.2.1 = qn.qclass → ∀ c ∈ zd.1.cuts, Dns.Name.Equiv v c →
    full.rcode = Dns.Rcode.noError ∧ (Dns.Name.Equiv qn.qname c → full.header.aa = true) ∧
    (∀ a ∈ zd.2.2, a.rclass = zd.2.1 → a.type.val = 43 → Dns.Name.Equiv a.name c →
      ∃ x ∈ full.answer, Dns.SameRR x a) ∧
    ((¬ ∃ a ∈ zd.2.2, a.rclass = zd.2.1 ∧ a.type.val = 43 ∧ Dns.Name.Equiv a.name c) →
      ∀ s ∈ zd.2.2, s.type.val = Dns.RRType.soa → s.rclass = zd.2.1 → Dns.Name.Equiv s.name zd.1.origin →
        ∃ mn rn ser rf rt ex mi, s.rdata = .soa mn rn ser rf rt ex mi ∧
          ∃ sent ∈ full.authority, Dns.SameRR s sent ∧ sent.ttlRaw.val = min s.ttl (Dns.ttlClamp mi.val))

theorem dsAt_of_not {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question}
    {full : Dns.Message} {v : Dns.Name} (h : ¬ AtCut Zs qn v) : DsAt Zs qn full v :=
  fun h43 zd hzd hzc c hc he => absurd ⟨h43, zd, hzd, hzc, c, hc, he⟩ h

theorem atCut_congr {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question} {v w : Dns.Name}
    (h : AtCut Zs qn w) (he : Dns.Name.Equiv v w) : AtCut Zs qn v := by
  obtain ⟨h43, zd, hzd, hzc, c, hc, hwc⟩ := h
  exact ⟨h43, zd, hzd, hzc, c, hc, eqv_trans' he hwc⟩

theorem nocut_snoc {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question} {V : List Dns.Name}
    {m : Dns.Name} (h : ∀ v ∈ V, ¬ AtCut Zs qn v) (hm : ¬ AtCut Zs qn m) : ∀ v ∈ V ++ [m], ¬ AtCut Zs qn v := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h v hv
  · rw [List.mem_singleton] at hv; subst hv; exact hm

/-- `x` stands for the followed CNAME `g`: the same owner and the same
target, as DNS compares names. -/
def SameEdge (x g : Dns.RR) : Prop :=
  Dns.Name.Equiv x.name g.name ∧ ∀ t u, x.rdata = .cname t → g.rdata = .cname u → Dns.Name.Equiv t u

/-- The CNAMEs already followed, in traversal order: in the answer, owning
the visited names, a chain from QNAME to the current name, owned by names
DNS tells apart, and standing for every CNAME of the answer (`SameEdge`). -/
def FollowedChain (qn : Dns.Question) (visited : List Dns.Name)
    (answer : List Dns.RR) (current : Dns.Name) : Prop :=
  ∃ chain : List Dns.RR,
    (∀ r ∈ chain, r ∈ answer) ∧
    (∀ v ∈ visited, ∃ r ∈ chain, Dns.Name.Equiv r.name v) ∧
    (∀ tail, Dns.CnameChainFrom qn.qclass current tail →
      Dns.CnameChainFrom qn.qclass qn.qname (chain ++ tail)) ∧
    (chain = [] ∨ ∃ before last target, chain = before ++ [last] ∧
      last.rdata = .cname target ∧ Dns.Name.Equiv target current) ∧
    chain.Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name) ∧
    (∀ x ∈ answer, x.type.val = Dns.RRType.cname → ∃ r ∈ chain, SameEdge x r)

theorem sameEdge_refl (x : Dns.RR) : SameEdge x x :=
  ⟨eqv_refl _, fun t u h1 h2 => by rw [h1] at h2; cases h2; exact eqv_refl _⟩

theorem followedChain_nil (qn : Dns.Question) :
    FollowedChain qn [] [] qn.qname := by
  refine ⟨[], fun _ h => h, ?_, fun _ h => h, Or.inl rfl, List.Pairwise.nil, fun _ h => by cases h⟩
  intro _ seen
  cases seen

/-- One more CNAME `edge` followed from the current name, which owns no
CNAME of the answer (the walk's loop check), every new CNAME of the answer
standing for `edge`. -/
theorem followedChain_next {qn : Dns.Question} {visited : List Dns.Name}
    {answer nextAnswer : List Dns.RR} {current target nextName : Dns.Name} {edge : Dns.RR}
    (path : FollowedChain qn visited answer current) (kept : ∀ r ∈ answer, r ∈ nextAnswer)
    (added : edge ∈ nextAnswer) (kind : edge.type.val = Dns.RRType.cname)
    (cls : edge.rclass = qn.qclass) (owner : Dns.Name.Equiv edge.name current)
    (data : edge.rdata = .cname target) (targetName : Dns.Name.Equiv target nextName)
    (fresh : ∀ x ∈ answer, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name current)
    (covered : ∀ x ∈ nextAnswer, x.type.val = Dns.RRType.cname → x ∈ answer ∨ SameEdge x edge) :
    FollowedChain qn (visited ++ [current]) nextAnswer nextName := by
  obtain ⟨chain, members, owners, extend, -, apart, cover⟩ := path
  have hch0 : Dns.CnameChainFrom qn.qclass qn.qname chain := by
    simpa only [List.append_nil] using extend [] trivial
  have chainCname : ∀ r ∈ chain, r.type.val = Dns.RRType.cname := Dns.Run.cnameChainFrom_cname hch0
  refine ⟨chain ++ [edge], ?_, ?_, ?_, Or.inr ⟨chain, edge, target, rfl, data, targetName⟩, ?_, ?_⟩
  · intro r member
    rcases List.mem_append.mp member with h | h
    · exact kept r (members r h)
    · obtain rfl := List.mem_singleton.mp h
      exact added
  · intro v seen
    rcases List.mem_append.mp seen with h | h
    · obtain ⟨r, hr, same⟩ := owners v h
      exact ⟨r, List.mem_append_left _ hr, same⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨edge, List.mem_append_right _ (List.mem_singleton_self _), owner⟩
  · intro tail rest
    have atTarget : Dns.CnameChainFrom qn.qclass target tail := by
      cases tail with
      | nil => trivial
      | cons r tail =>
        obtain ⟨htype, hclass, howner, hrest⟩ := rest
        exact ⟨htype, hclass, Eq.trans howner (Eq.symm targetName), hrest⟩
    rw [List.append_assoc]
    exact extend (edge :: tail) ⟨kind, cls, owner, target, data, atTarget⟩
  · refine List.pairwise_append.mpr ⟨apart, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb same
    obtain rfl := List.mem_singleton.mp hb
    exact fresh a (members a ha) (chainCname a ha) (Eq.trans same owner)
  · intro x hx hx5
    rcases covered x hx hx5 with old | hedge
    · obtain ⟨r, hr, hs⟩ := cover x old hx5
      exact ⟨r, List.mem_append_left _ hr, hs⟩
    · exact ⟨edge, List.mem_append_right _ (List.mem_singleton_self _), hedge⟩

theorem followedChain_loop {qn : Dns.Question} {visited : List Dns.Name}
    {answer : List Dns.RR} {current v : Dns.Name}
    (path : FollowedChain qn visited answer current) (seen : v ∈ visited)
    (same : Dns.Name.Equiv v current) :
    Dns.CnameLoopIn qn answer := by
  obtain ⟨chain, members, owners, extend, last, -, -⟩ := path
  obtain ⟨r, hr, owner⟩ := owners v seen
  rcases last with empty | ⟨before, last, target, shape, data, targetName⟩
  · rw [empty] at hr
    cases hr
  · subst chain
    refine ⟨before, last, target, members, ?_, data,
      r, hr, Eq.trans owner (Eq.trans same (Eq.symm targetName))⟩
    simpa only [List.append_nil] using extend [] trivial

/-- CNAMEs `G` leading from `s` to `m`: each owned by the name the previous
one pointed to (by `s` for the first), the last pointing at `m`. -/
def Trail (cls : Fin (2 ^ 16)) : Dns.Name → List Dns.RR → Dns.Name → Prop
  | s, [], m => Dns.Name.Equiv s m
  | s, g :: gs, m => g.type.val = Dns.RRType.cname ∧ g.rclass = cls ∧ Dns.Name.Equiv g.name s ∧
      ∃ t, g.rdata = .cname t ∧ Trail cls t gs m

theorem trail_of_chain {cls : Fin (2 ^ 16)} {m : Dns.Name} (before : List Dns.RR) :
    ∀ {s : Dns.Name} {last : Dns.RR} {target : Dns.Name},
      Dns.CnameChainFrom cls s (before ++ [last]) → last.rdata = .cname target → Dns.Name.Equiv target m →
      Trail cls s (before ++ [last]) m := by
  induction before with
  | nil =>
    intro s last target h hd he
    simp only [List.nil_append] at h ⊢
    obtain ⟨h1, h2, h3, t, ht, -⟩ := h
    rw [hd] at ht
    cases ht
    exact ⟨h1, h2, h3, _, hd, he⟩
  | cons b before ih =>
    intro s last target h hd he
    simp only [List.cons_append] at h ⊢
    obtain ⟨h1, h2, h3, t, ht, hrest⟩ := h
    exact ⟨h1, h2, h3, t, ht, ih hrest hd he⟩

theorem trail_data {cls : Fin (2 ^ 16)} {m : Dns.Name} :
    ∀ {s : Dns.Name} {G : List Dns.RR}, Trail cls s G m → ∀ g ∈ G, ∃ u, g.rdata = .cname u := by
  intro s G
  induction G generalizing s with
  | nil => intro _ g hg; cases hg
  | cons g0 rest ih =>
    intro h g hg
    obtain ⟨-, -, -, t, ht, hrest⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨t, ht⟩
    · exact ih hrest g hg

/-- Every CNAME of a trail points at its end or at the owner of a later one. -/
theorem trail_targets {cls : Fin (2 ^ 16)} {m : Dns.Name} :
    ∀ {s : Dns.Name} {G : List Dns.RR}, Trail cls s G m → ∀ g ∈ G, ∀ u, g.rdata = .cname u →
      Dns.Name.Equiv u m ∨ ∃ g' ∈ G.tail, Dns.Name.Equiv u g'.name := by
  intro s G
  induction G generalizing s with
  | nil => intro _ g hg; cases hg
  | cons g0 rest ih =>
    intro h g hg u hu
    obtain ⟨-, -, -, t, ht, hrest⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [ht] at hu
      cases hu
      cases rest with
      | nil => exact Or.inl hrest
      | cons g1 rest =>
        obtain ⟨-, -, h3, -⟩ := hrest
        exact Or.inr ⟨g1, by simp, eqv_symm h3⟩
    · rcases ih hrest g hg u hu with h | ⟨g', hg', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨g', List.mem_of_mem_tail hg', h⟩

/-- No CNAME of a trail whose owners DNS tells apart, none of them its end,
points back at its start. -/
theorem trail_avoid {cls : Fin (2 ^ 16)} {s m : Dns.Name} {g0 : Dns.RR} {rest : List Dns.RR}
    (ht : Trail cls s (g0 :: rest) m) (hpw : (g0 :: rest).Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name))
    (hm : ∀ g ∈ g0 :: rest, ¬ Dns.Name.Equiv g.name m) :
    ∀ g ∈ g0 :: rest, ∀ u, g.rdata = .cname u → ¬ Dns.Name.Equiv u s := by
  intro g hg u hu hus
  have h0 : Dns.Name.Equiv g0.name s := by obtain ⟨-, -, h, -⟩ := ht; exact h
  rcases trail_targets ht g hg u hu with h | ⟨g', hg', h⟩
  · exact hm g0 (by simp) (eqv_trans' h0 (eqv_trans' (eqv_symm hus) h))
  · exact List.rel_of_pairwise_cons hpw (show g' ∈ rest from hg') (eqv_trans' h0 (eqv_trans' (eqv_symm hus) h))

/-- The same for CNAMEs that stand for ones of the trail. -/
theorem edge_avoid {cls : Fin (2 ^ 16)} {s m : Dns.Name} {G l : List Dns.RR} (ht : Trail cls s G m)
    (hpw : G.Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name)) (hm : ∀ g ∈ G, ¬ Dns.Name.Equiv g.name m)
    (hcorr : ∀ r ∈ l, ∃ g ∈ G, SameEdge r g) :
    ∀ r ∈ l, ∀ u, r.rdata = .cname u → ¬ Dns.Name.Equiv u s := by
  intro r hr u hu hus
  obtain ⟨g, hg, -, hst⟩ := hcorr r hr
  cases G with
  | nil => cases hg
  | cons g0 rest =>
    obtain ⟨u', hu'⟩ := trail_data ht g hg
    exact trail_avoid ht hpw hm g hg u' hu' (eqv_trans' (eqv_symm (hst u u' hu hu')) hus)

/-- Each RR of a CNAME chain is owned by its start or by the target of a
CNAME of the chain. -/
theorem chain_names {cls : Fin (2 ^ 16)} : ∀ {s : Dns.Name} {l : List Dns.RR}, Dns.CnameChainFrom cls s l →
    ∀ r ∈ l, Dns.Name.Equiv r.name s ∨ ∃ r' ∈ l, ∃ u, r'.rdata = .cname u ∧ Dns.Name.Equiv r.name u := by
  intro s l
  induction l generalizing s with
  | nil => intro _ r hr; cases hr
  | cons r0 l ih =>
    intro h r hr
    obtain ⟨-, -, h3, t, ht, hrest⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl h3
    · rcases ih hrest r hr with h | ⟨r', hr', u, hu, h⟩
      · exact Or.inr ⟨r0, by simp, t, ht, h⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', u, hu, h⟩

/-- A CNAME chain from the start of a trail whose owners DNS tells apart,
none of them its end, made of CNAMEs standing for ones of the trail, has no
loop: its last CNAME points at no owner of the chain. -/
theorem trail_free {cls : Fin (2 ^ 16)} {m : Dns.Name} (chain : List Dns.RR) :
    ∀ {s s' : Dns.Name} {G : List Dns.RR} {last : Dns.RR} {t : Dns.Name},
      Trail cls s G m → G.Pairwise (fun a b => ¬ Dns.Name.Equiv a.name b.name) →
      (∀ g ∈ G, ¬ Dns.Name.Equiv g.name m) → Dns.Name.Equiv s' s →
      Dns.CnameChainFrom cls s' (chain ++ [last]) → (∀ r ∈ chain ++ [last], ∃ g ∈ G, SameEdge r g) →
      last.rdata = .cname t → ∀ r ∈ chain ++ [last], ¬ Dns.Name.Equiv r.name t := by
  induction chain with
  | nil =>
    intro s s' G last t ht hpw hm hs hch hcorr hlt r hr hrt
    have hK := edge_avoid ht hpw hm hcorr
    simp only [List.nil_append] at hch hr
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨-, -, h3, -⟩ := hch
    exact hK r (by simp) t hlt (eqv_trans' (eqv_symm hrt) (eqv_trans' h3 hs))
  | cons c chain ih =>
    intro s s' G last t ht hpw hm hs hch hcorr hlt
    simp only [List.cons_append] at hch hcorr ⊢
    have hK := edge_avoid ht hpw hm hcorr
    obtain ⟨-, -, hc3, t0, hct0, hrest⟩ := hch
    obtain ⟨g, hg, hcg⟩ := hcorr c (by simp)
    cases G with
    | nil => cases hg
    | cons g0 rest =>
      have h0 : Dns.Name.Equiv g0.name s := by obtain ⟨-, -, h, -⟩ := ht; exact h
      have hcs : Dns.Name.Equiv c.name s := eqv_trans' hc3 hs
      have hg0 : g = g0 := by
        rcases List.mem_cons.mp hg with h | h
        · exact h
        · exact absurd (eqv_trans' h0 (eqv_trans' (eqv_symm hcs) hcg.1)) (List.rel_of_pairwise_cons hpw h)
      subst hg0
      obtain ⟨-, -, -, t1, ht1, htr⟩ := ht
      have ht01 : Dns.Name.Equiv t0 t1 := hcg.2 t0 t1 hct0 ht1
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fun hrt => hK last (by simp) t hlt (eqv_trans' (eqv_symm hrt) hcs)
      · refine ih htr (List.Pairwise.of_cons hpw) (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) ht01 hrest
          ?_ hlt r hr
        intro r' hr'
        obtain ⟨g', hg', hs'⟩ := hcorr r' (List.mem_cons_of_mem _ hr')
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exfalso
          have hrs : Dns.Name.Equiv r'.name s := eqv_trans' hs'.1 h0
          rcases chain_names hrest r' hr' with h | ⟨r'', hr'', u, hu, h⟩
          · exact hK c (by simp) t0 hct0 (eqv_trans' (eqv_symm h) hrs)
          · exact hK r'' (List.mem_cons_of_mem _ hr'') u hu (eqv_trans' (eqv_symm h) hrs)
        · exact ⟨g', hg', hs'⟩

/-- The answer `final` has no CNAME loop when its CNAMEs are the answer's so
far and the current name owns none of them (the walk's loop check). -/
theorem followedChain_free {qn : Dns.Question} {visited : List Dns.Name} {answer : List Dns.RR}
    {current : Dns.Name} (path : FollowedChain qn visited answer current)
    (fresh : ∀ x ∈ answer, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name current)
    {final : List Dns.RR} (kept : ∀ x ∈ final, x.type.val = Dns.RRType.cname → x ∈ answer) :
    ¬ Dns.CnameLoopIn qn final := by
  rintro ⟨cl, last, t, hmem, hch, hlt, r, hr, hrt⟩
  obtain ⟨chain, members, -, extend, hend, apart, cover⟩ := path
  have hcn := Dns.Run.cnameChainFrom_cname hch
  have hcorr : ∀ x ∈ cl ++ [last], ∃ g ∈ chain, SameEdge x g := fun x hx =>
    cover x (kept x (hmem x hx) (hcn x hx)) (hcn x hx)
  rcases hend with rfl | ⟨before, lst, target, rfl, hd, he⟩
  · obtain ⟨g, hg, -⟩ := hcorr last (by simp)
    cases hg
  · have hch0 : Dns.CnameChainFrom qn.qclass qn.qname (before ++ [lst]) := by
      simpa only [List.append_nil] using extend [] trivial
    have chainCname := Dns.Run.cnameChainFrom_cname hch0
    exact trail_free cl (trail_of_chain before hch0 hd he) apart
      (fun g hg => fresh g (members g hg) (chainCname g hg)) (eqv_refl _) hch hcorr hlt r hr hrt

/-- What holds before each `one_name` call of the walk: the answer `A` so
far, the names `V` visited before the name `m` at `at_`. -/
structure WalkInv (config : responder.Config) (held : List Dns.RR) (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR))
    (q : Dns.Message) (qn : Dns.Question) (V : List Dns.Name) (A : List Dns.RR) (m : Dns.Name) (first : Bool)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) : Prop where
  ainv : DnsResponderLookupNegative.AInv MI config held .Answer A s rp
  zones : (dataOf MI s).zones = Zs
  rcode : rp.rcode = responder.write.NOERROR
  named : DnsResponderLookupNegative.NameIs MI s rp at_ len m
  qtype : rp.qtype.val = qn.qtype.val
  qclass : rp.qclass.val = qn.qclass.val
  fst : first = true → V = [] ∧ Dns.Name.Equiv m qn.qname
  later : first = false → rp.aa = true ∧ ∃ v ∈ V, Dns.Name.Equiv v qn.qname
  settled : ∀ v ∈ V, Settled Zs q qn A v
  prov : ∀ x ∈ A, ProvE Zs q x
  owners : ∀ x ∈ A, x.type.val = Dns.RRType.cname → ∃ v ∈ V, Dns.Name.Equiv x.name v
  targets : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ A,
    x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
      ∃ v ∈ V ++ [m], Dns.Name.Equiv v t
  reach : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
    Dns.AnswerName qn A qn.qclass m
  nocut : ∀ v ∈ V, ¬ AtCut Zs qn v
  later_qtype : first = false → qn.qtype.val ≠ Dns.RRType.cname ∧ qn.qtype.val ≠ Dns.RRType.any
  chain : FollowedChain qn V A m

/-- What the walk from the names `V` gives once the answer completes, the
names `W` visited from there on. -/
def WalkOut (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q : Dns.Message) (qn : Dns.Question)
    (V W : List Dns.Name) (first : Bool) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    Prop :=
  ∃ L, Built MI s' rp' L ∧ (∀ full : Dns.Message, full.answer = L.an → full.rcode = rp'.rcode.val →
    full.header.aa = rp'.aa →
    (∀ v ∈ V ++ W, ∀ zd, InZ Zs q qn zd v → NameRules zd.1 zd.2.1 zd.2.2 qn full v) ∧
    (∀ x ∈ full.answer, ProvE Zs q x) ∧
    (qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ full.answer,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V ++ W, Dns.Name.Equiv v t) ∧
    (∃ v ∈ V ++ W, Dns.Name.Equiv v qn.qname) ∧
    (first = false → rp'.aa = true) ∧
    (first = true → (∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ zd.1.Contains qn.qname) → rp'.aa = true)) ∧
  (∀ full : Dns.Message, full.answer = L.an → full.authority = L.ns → full.rcode = rp'.rcode.val →
    full.header.aa = rp'.aa → ∀ v ∈ V ++ W, DsAt Zs qn full v) ∧
  (qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L.an →
    rp'.rcode ≠ responder.write.NOERROR)

/-- The RCODE the last name leaves, for the names redirected before it. -/
def LastRc (qn : Dns.Question) (m : Dns.Name) (L : Secs) (first : Bool) (rp' : responder.write.Reply) : Prop :=
  first = true ∨ rp'.rcode = responder.write.NOERROR ∨ rp'.rcode = responder.write.NXDOMAIN ∨
    (rp'.rcode = responder.write.YXDOMAIN ∧ ∃ d2 ∈ L.an, d2.type.val = 39 ∧ d2.rclass = qn.qclass ∧
      Dns.Name.AtOrBelow m d2.name ∧ ¬ Dns.Name.Equiv m d2.name ∧ ∃ t2, d2.rdata = .fields [] [t2] [] ∧
        m.dnameSubstitute d2.name t2 = .yxdomain) ∨
    (rp'.rcode = responder.write.SERVFAIL ∧ Dns.CnameLoopIn qn L.an)

/-- Closing the walk at its last name `m`. -/
theorem walk_close {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (L : Secs) (hB : Built MI s' rp' L)
    (hA : ∀ x ∈ A, x ∈ L.an)
    (hm : ∀ full : Dns.Message, full.answer = L.an → full.rcode = rp'.rcode.val → full.header.aa = rp'.aa →
      ∀ zd, InZ Zs q qn zd m → NameRules zd.1 zd.2.1 zd.2.2 qn full m)
    (hprov : ∀ x ∈ L.an, ProvE Zs q x)
    (htar : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ L.an,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V ++ [m], Dns.Name.Equiv v t)
    (hrc : LastRc qn m L first rp')
    (haa : first = false → rp'.aa = true)
    (haa1 : first = true → (∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ zd.1.Contains m) → rp'.aa = true)
    (hds : ∀ full : Dns.Message, full.answer = L.an → full.authority = L.ns → full.rcode = rp'.rcode.val →
      full.header.aa = rp'.aa → DsAt Zs qn full m)
    (hloop : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L.an →
      rp'.rcode ≠ responder.write.NOERROR) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hg := hW.ainv.good
  have hZ : ∀ zd ∈ Zs, ∀ r ∈ zd.2.2, r.rclass = zd.2.1 ∧ Dns.Name.AtOrBelow r.name zd.1.origin := by
    intro zd hzd
    rw [← hW.zones] at hzd
    exact (hg.zones zd hzd).2.2.2.2
  refine ⟨L, hB, fun full hfa hfr hfaa => ⟨?_, by rw [hfa]; exact hprov, by rw [hfa]; exact htar, ?_,
    haa, fun hf ⟨zd, hzd, hzc, hc⟩ => haa1 hf ⟨zd, hzd, hzc,
      DnsResponderLookupNegative.contains_congr (eqv_symm (hW.fst hf).2) hc⟩⟩,
    fun full hfa hfn hfr hfaa v hv => ?_, hloop⟩
  · intro v hv zd hin
    rcases List.mem_append.mp hv with hv | hv
    · cases hf : first with
      | true => rw [(hW.fst hf).1] at hv; cases hv
      | false =>
        have hrc' : RCok qn full := by
          rcases hrc with h | h | h | ⟨h, d2, hd2, h39, hcl, hb, hne, t2, ht2, hsub⟩ | ⟨h, cycle⟩
          · rw [hf] at h; cases h
          · left; rw [hfr, h, noerror_val]; rfl
          · right; left; rw [hfr, h, nxdomain_val]; rfl
          · obtain ⟨notCname, notAny⟩ := hW.later_qtype hf
            exact Or.inr (Or.inr (Or.inl ⟨by rw [hfr, h, yxdomain_val]; rfl, d2, by rw [hfa]; exact hd2, h39, hcl, m,
              answerName_mono (hW.reach notCname notAny) (fun x hx => by rw [hfa]; exact hA x hx),
              hb, hne, t2, ht2, hsub⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by rw [hfr, h]; unfold responder.write.SERVFAIL Dns.Rcode.servFail; rfl,
              by rw [hfa]; exact cycle⟩))
        exact settled_rules hZ (hW.settled v hv) zd hin (fun x hx => by rw [hfa]; exact hA x hx) hrc'
          (by rw [hfaa]; exact haa hf)
    · rw [List.mem_singleton] at hv; subst hv
      exact hm full hfa hfr hfaa zd hin
  · cases hf : first with
    | true => exact ⟨m, by simp, (hW.fst hf).2⟩
    | false =>
      obtain ⟨v, hv, hvq⟩ := (hW.later hf).2
      exact ⟨v, List.mem_append_left _ hv, hvq⟩
  · rcases List.mem_append.mp hv with hv | hv
    · exact dsAt_of_not (hW.nocut v hv)
    · rw [List.mem_singleton] at hv; subst hv; exact hds full hfa hfn hfr hfaa

/-- A name no zone of the class is at or above is in no zone of the class. -/
theorem not_contained_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize)
    (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.best_zone MI s x a cls = ok none) :
    ∀ zd ∈ (dataOf MI s).zones, zd.2.1.val = cls.val → ¬ zd.1.Contains n := by
  intro zd hzd hcl hc
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
  have hclp : ((zoneRows MI s)[p]'hp).class = cls := by
    apply UScalar.eq_of_val_eq
    simp only [zoneOf, fin16_val] at hcl; exact hcl
  exact DnsResponderLookupReferral.none_of_best_zone MI hlaw hg x a cls n rest hv hx h p hp hp hclp hc.1

/-- A name below a cut of the closest zone is in no zone of the class. -/
theorem not_contained_cut (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize)
    (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {best cut : Usize}
    (h : responder.store.Server.best_zone MI s x a cls = ok (some best))
    (hc : responder.store.Server.cut_of MI s best x a = ok (some cut)) :
    ∀ zd ∈ (dataOf MI s).zones, zd.2.1.val = cls.val → ¬ zd.1.Contains n := by
  intro zd hzd hcl hcn
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
  have hclp : ((zoneRows MI s)[p]'hp).class = cls := by
    apply UScalar.eq_of_val_eq
    simp only [zoneOf, fin16_val] at hcl; exact hcl
  obtain ⟨b, hb, hbv⟩ := DnsResponderLookupNegative.best_of_contains MI hlaw hg hg.zonesNested x a n rest hv hx
    cls p hp hclp hcn
  rw [h, ok.injEq, Option.some.injEq] at hb
  subst hb
  have hbz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none), hbv]; exact hp
  have hbl : best.val < (zoneRows MI s).length := by rw [hbv]; exact hp
  have hc' : (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.Contains n := by
    have e : best.val = p := hbv
    subst e; exact hcn
  have := DnsResponderLookupNegative.cut_none_of_contains MI hlaw hg best hbz x a n rest hv hx hbl hc' hc
  cases this

/-- The name exists in held zone `p` when a row of `p` is owned by it. -/
theorem exists_of_row {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p : Nat) (hp : p < (zoneRows MI s).length) {n : Dns.Name}
    (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR)
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y) (hz : ((recordRows MI s)[j]'hj).zone.val = p)
    (hb : Dns.Name.AtOrBelow y.name n) :
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.NameExists (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 n :=
  (DnsResponderLookupNegative.nameExists_iff MI hg p hp n).mpr ⟨j, hj, y, hy, hz, hb⟩

end Walk

/-! ## Each completing branch -/

section Done

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

theorem WalkInv.aaT (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) : (first || rp.aa) = true := by
  cases hf : first
  · simp [(hW.later hf).1]
  · rfl

theorem WalkInv.head (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) :
    DnsResponderLookupNegative.AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
  hW.ainv.head rp.rcode (first || rp.aa) rp.blocked

theorem WalkInv.hZ (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) :
    ∀ zd ∈ Zs, ∀ r ∈ zd.2.2, r.rclass = zd.2.1 ∧ Dns.Name.AtOrBelow r.name zd.1.origin := by
  intro zd hzd
  rw [← hW.zones] at hzd
  exact (hW.ainv.good.zones zd hzd).2.2.2.2

/-- No CNAME of the answer so far is owned by the name `one_name` takes
past its loop check (the question's name, or a name `followed` finds no
CNAME of the answer at). -/
theorem WalkInv.fresh (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∀ x ∈ A, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m := by
  intro x hx h5 hxm
  rcases hnl with hf | hfol
  · obtain ⟨v, hv, -⟩ := hW.owners x hx h5
    rw [(hW.fst hf).1] at hv
    cases hv
  · have := (followed_spec MI hlaw hW.ainv at_ m hW.named.1 hW.named.2.2 hfol).mpr ⟨x, hx, h5, hxm⟩
    cases this

/-- A completed answer past the loop check whose CNAMEs are the answer's so
far holds no CNAME loop, so its RCODE may be NOERROR. -/
theorem WalkInv.loopOut (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) {L' : List Dns.RR} {rc : U16}
    (kept : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ x ∈ L', x.type.val = Dns.RRType.cname → x ∈ A) :
    qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L' →
      rc ≠ responder.write.NOERROR :=
  fun h5 h255 hl => absurd hl (followedChain_free hW.chain (hW.fresh MI hlaw hnl) (kept h5 h255))

theorem ne_noerror {rc : U16} (h : rc.val ≠ 0) : rc ≠ responder.write.NOERROR := fun e => h (by rw [e, noerror_val])

theorem servfail_val : responder.write.SERVFAIL.val = 2 := by unfold responder.write.SERVFAIL; rfl

/-- At a name ≡ a cut of served zone `zd` (DS question, `zd` of its class),
the branch `one_name` takes: a zone is found, and `ds_zone` answers from `zd`,
where `cut_of` finds a cut `at_cut` says the name owns. -/
theorem atcut_of (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {c : Dns.Name} (h43 : qn.qtype.val = 43) (hzd : zd ∈ Zs)
    (hzc : zd.2.1 = qn.qclass) (hc : c ∈ zd.1.cuts) (hmc : Dns.Name.Equiv m c) :
    rp.qtype = responder.store.DS ∧ responder.store.Server.best_zone MI s st at_ rp.qclass ≠ ok none ∧
    ∀ best z, responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      (∃ hzl : z.val < (zoneRows MI s).length, zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl) = zd) ∧
      ∀ o, responder.store.Server.cut_of MI s z st at_ = ok o →
        ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut at_ = ok b → b = true := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hqd : rp.qtype = responder.store.DS := (kind_eq_iff _ _).mpr (by rw [hW.qtype, h43, DS_val])
  rw [← hW.zones] at hzd
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
  have hpc : ((zoneRows MI s)[p]'hp).class = rp.qclass := by
    apply UScalar.eq_of_val_eq
    have := congrArg Fin.val hzc
    simp only [zoneOf, fin16_val] at this
    rw [this, hW.qclass]
  obtain ⟨hb, hz⟩ := at_cut_zone MI hlaw hg hst at_ rp.qclass m rest hW.named.1 hx p hp hpc hc hmc
  refine ⟨hqd, hb, fun best z hzone hzz => ?_⟩
  rw [hqd] at hzz
  obtain ⟨hzp, hcut⟩ := hz best z hzone hzz
  have key : ∀ (i : Nat) (hi : i < (zoneRows MI s).length), i = p →
      zoneOf MI s i ((zoneRows MI s)[i]'hi) = zoneOf MI s p ((zoneRows MI s)[p]'hp) := by
    intro i hi e; subst e; rfl
  exact ⟨⟨by rw [hzp]; exact hp, key z.val _ hzp⟩, hcut⟩

/-- A name `cut_of` finds no cut above is at no DS cut. -/
theorem nc_cutnone (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) : ¬ AtCut Zs qn m := by
  rintro ⟨h43, zd, hzd, hzc, c, hc, hmc⟩
  obtain ⟨cut, e, -⟩ := ((atcut_of MI hlaw hW hst h43 hzd hzc hc hmc).2.2 best z hzone hz).2 none ho
  cases e

/-- A name in no zone is at no DS cut. -/
theorem nc_bznone (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok none) : ¬ AtCut Zs qn m := by
  rintro ⟨h43, zd, hzd, hzc, c, hc, hmc⟩
  exact (atcut_of MI hlaw hW hst h43 hzd hzc hc hmc).2.1 hzone

/-- A referral is not the answer at a DS cut. -/
theorem nc_referral (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize} {b : Bool}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok b) (hnds : ¬ (rp.qtype = responder.store.DS ∧ b = true)) :
    ¬ AtCut Zs qn m := by
  rintro ⟨h43, zd, hzd, hzc, c, hc, hmc⟩
  obtain ⟨hqd, -, hz'⟩ := atcut_of MI hlaw hW hst h43 hzd hzc hc hmc
  obtain ⟨_, e, hb'⟩ := (hz' best z hzone hz).2 _ ho
  cases e
  exact hnds ⟨hqd, hb' b hb⟩

theorem noerror_ne_nx (full : Dns.Message) (rc : U16) (hfr : full.rcode = rc.val) (h : rc = responder.write.NOERROR) :
    full.rcode ≠ Dns.Rcode.nxDomain := by
  rw [hfr, h, noerror_val]; simp [Dns.Rcode.nxDomain]

theorem yx_not (full : Dns.Message) (rc : U16) (hfr : full.rcode = rc.val) (h : rc = responder.write.YXDOMAIN) :
    full.rcode ≠ Dns.Rcode.noError ∧ full.rcode ≠ Dns.Rcode.nxDomain := by
  rw [hfr, h, yxdomain_val]; simp [Dns.Rcode.noError, Dns.Rcode.nxDomain]

/-- `name_exists` false: the zone does not hold the name. -/
theorem not_exists_of (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.name_exists MI s z x a = ok false) :
    ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n := by
  obtain ⟨b, hb, hiff⟩ := DnsResponderLookupNegative.name_exists_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at hb; subst hb
  intro hex
  obtain ⟨j, hj, y, hy, hz, hb⟩ := (DnsResponderLookupNegative.nameExists_iff MI hg z.val hzl n).mp hex
  exact hiff.mp rfl j hj y hy (UScalar.eq_of_val_eq hz) hb

/-- `name_exists` true: the zone holds the name. -/
theorem exists_of (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.name_exists MI s z x a = ok true) :
    (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n := by
  obtain ⟨b, hb, hiff⟩ := DnsResponderLookupExact.name_exists_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at hb; subst hb
  obtain ⟨j, hj, y, hy, hz, hb⟩ := hiff.mp rfl
  exact exists_of_row MI hg z.val hzl j hj y hy (by rw [hz]) hb

/-- No DNAME of the zone above the name: the DNAME part holds. -/
theorem dnamePart_none (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.dname_above MI s z x a = ok none) (full : Dns.Message) (qn : Dns.Question) :
    DnamePart (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 full qn n := by
  obtain ⟨o, ho, hnone⟩ := DnsResponderStore.dname_above_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at ho; subst ho
  intro _ d hd _ hdt _ hmb hmne
  obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val d).mp hd
  exact absurd ⟨hmb, hmne⟩ (hnone rfl j hj d hjr (UScalar.eq_of_val_eq hjz)
    (kind_of_type hjr (by rw [hdt, DNAME_val])))

/-- At a name the zone does not hold, with no DNAME above it, `NameRules`
holds whatever the reply. -/
theorem absent_rules (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hne : ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n)
    (h : responder.store.Server.dname_above MI s z x a = ok none) (full : Dns.Message) (qn : Dns.Question) :
    NameRules (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 qn full n := by
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  refine ⟨fun he => absurd he hne, fun _ _ _ c hc hcl hcn _ _ => absurd ⟨c, hc, hcl, (hf c hc).2, below_of_eqv hcn⟩ hne,
    fun _ _ c hc hcl hcn _ => absurd ⟨c, hc, hcl, (hf c hc).2, below_of_eqv hcn⟩ hne,
    fun _ ⟨_, c, hc, hcl, hcn, _⟩ => absurd ⟨c, hc, hcl, (hf c hc).2, below_of_eqv hcn⟩ hne,
    dnamePart_none MI hlaw hg z hzl x a n rest hv hx h full qn⟩

theorem done_loop (hlaw : DnsResponderArena.MemoryLawful MI) (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    (hf : first = false) (hfol : responder.resolve.Server.followed MI s rp at_ = ok true) :
    WalkOut MI Zs q qn V [m] first s { rp with rcode := responder.write.SERVFAIL } := by
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hW.ainv
  obtain ⟨x, hx, hx5, hxm⟩ := (followed_spec MI hlaw hW.ainv at_ m hW.named.1 hW.named.2.2 hfol).mp rfl
  obtain ⟨v, hv, hxv⟩ := hW.owners x hx hx5
  have hmv : Dns.Name.Equiv m v := eqv_trans' (eqv_symm hxm) hxv
  have cycle : Dns.CnameLoopIn qn L.an := by
    rw [hLA]
    exact followedChain_loop hW.chain hv (eqv_symm hmv)
  have hb : Built MI s { rp with rcode := responder.write.SERVFAIL } L := hB
  have hncut : ¬ AtCut Zs qn m := fun h => hW.nocut v hv (atCut_congr h (eqv_symm hmv))
  refine walk_close MI hW L hb (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.prov)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, cycle⟩)))) (fun _ => (hW.later hf).1)
    (fun h => by rw [hf] at h; cases h) (fun _ _ _ _ _ => dsAt_of_not hncut)
    (fun _ _ _ => ne_noerror (by show responder.write.SERVFAIL.val ≠ 0; rw [servfail_val]; decide))
  intro full hfa hfr hfaa zd hin
  exact nameRules_congr (eqv_symm hmv) (settled_rules (hW.hZ MI) (hW.settled v hv) zd (inz_congr hin hmv)
    (fun y hy => by rw [hfa, hLA]; exact hy) (Or.inr (Or.inr (Or.inr ⟨by rw [hfr]; unfold responder.write.SERVFAIL Dns.Rcode.servFail; rfl,
      by rw [hfa]; exact cycle⟩)))
    (by rw [hfaa]; exact (hW.later hf).1))

theorem done_outsideFirst (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hf : first = true) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok none) {s1 rp1}
    (hout : responder.resolve.Server.outside MI s rp at_ = ok (s1, rp1)) :
    WalkOut MI Zs q qn V [m] first s1 rp1 := by
  obtain ⟨hs1, st', bl, hst', -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
  rw [hs1]
  have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer A s rp1 := by
    rw [hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hW.ainv.head responder.write.REFUSED rp.aa rp.blocked
    · simp only [↓reduceIte]
      exact hW.ainv.head responder.write.NXDOMAIN rp.aa true
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hnc := not_contained_none MI hlaw hW.ainv.good st at_ rp.qclass m rest hW.named.1 hx hzone
  have hncut := nc_bznone MI hlaw hW hst hzone
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.prov)
    (by rw [hLA]; exact hW.targets) (Or.inl hf) (fun h => by rw [hf] at h; cases h) ?_
    (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw (Or.inl hf) fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  · intro full _ _ _ zd hin
    exact absurd hin.2.2.1 (hnc zd (by rw [hW.zones]; exact hin.1) (by rw [hin.2.1, hW.qclass]))
  · intro _ ⟨zd, hzd, hzc, hc⟩
    exact absurd hc (hnc zd (by rw [hW.zones]; exact hzd) (by rw [hzc, hW.qclass]))

theorem done_outsideLater (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hf : first = false)
    (hfol : responder.resolve.Server.followed MI s rp at_ = ok false) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok none) :
    WalkOut MI Zs q qn V [m] first s rp := by
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hW.ainv
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hnc := not_contained_none MI hlaw hW.ainv.good st at_ rp.qclass m rest hW.named.1 hx hzone
  have hncut := nc_bznone MI hlaw hW hst hzone
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.prov)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inl hW.rcode)) (fun _ => (hW.later hf).1)
    (fun h => by rw [hf] at h; cases h) (fun _ _ _ _ _ => dsAt_of_not hncut)
    (hW.loopOut MI hlaw (Or.inr hfol) fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  intro full _ _ _ zd hin
  exact absurd hin.2.2.1 (hnc zd (by rw [hW.zones]; exact hin.1) (by rw [hin.2.1, hW.qclass]))

theorem done_referral (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize} {b : Bool}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok b) (hnds : ¬ (rp.qtype = responder.store.DS ∧ b = true))
    {s1 rp1} (href : responder.resolve.Server.referral MI s rp z cut = ok (.Ok (), s1, rp1))
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s1 rp1 := by
  have hncut := nc_referral MI hlaw hW hst hzone hz ho hb hnds
  obtain ⟨hrc, haa, -, hI1⟩ := DnsResponderLookupNegative.referral_ainv MI hlaw hW.ainv (by simp [rank]) z cut href
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1 rfl
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hzb : z = best := by
    rcases ds_zone_cases MI s best rp.qtype at_ z hz with h | ⟨hqd, st', cut', hst', hc', ha'⟩
    · exact h
    · rw [hst, ok.injEq] at hst'; subst hst'
      rw [ho, ok.injEq, Option.some.injEq] at hc'; subst hc'
      rw [hb, ok.injEq] at ha'; subst ha'
      exact absurd ⟨hqd, rfl⟩ hnds
  subst hzb
  have hnc := not_contained_cut MI hlaw hW.ainv.good st at_ rp.qclass m rest hW.named.1 hx hzone ho
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.prov)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inl hrc)) (fun hf => by rw [haa]; exact (hW.later hf).1) ?_
    (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  · intro full _ _ _ zd hin
    exact absurd hin.2.2.1 (hnc zd (by rw [hW.zones]; exact hin.1) (by rw [hin.2.1, hW.qclass]))
  · intro _ ⟨zd, hzd, hzc, hc⟩
    exact absurd hc (hnc zd (by rw [hW.zones]; exact hzd) (by rw [hzc, hW.qclass]))

theorem done_ent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb2 : responder.store.Server.exists_at MI s z st at_ = ok false)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok true) {s1 rp1}
    (hneg : responder.resolve.Server.negative MI s { rp with aa := first || rp.aa } z responder.write.NOERROR =
      ok (.Ok (), s1, rp1)) (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s1 rp1 := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hneg'⟩ := DnsResponderLookupNegative.negative_ainv MI hlaw (hW.head MI) (by simp [rank]) z hzlen
    responder.write.NOERROR hneg
  obtain ⟨hI1, hrc1, haa1, -⟩ := hneg' rfl
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
  have hexn := exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hnorow := exists_at_false MI hlaw hg z st at_ m rest hW.named.1 hx hb2
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.prov)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inl hrc1)) (fun hf => by rw [haa1]; exact hW.aaT MI)
    (fun _ _ => by rw [haa1]; exact hW.aaT MI) (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  intro full hfa hfr hfaa zd hin
  have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
  subst e
  have hrow : ∀ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2, ¬ Dns.Name.Equiv c.name m := by
    intro c hc hcn
    obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val c).mp hc
    exact hnorow j hj c hjr (UScalar.eq_of_val_eq hjz) hcn
  exact ⟨fun _ _ => noerror_ne_nx full rp1.rcode hfr hrc1, fun _ _ _ c hc _ hcn _ _ => absurd hcn (hrow c hc),
    fun _ _ a ha _ han _ => absurd han (hrow a ha), fun _ ⟨_, a, ha, _, han, _⟩ => absurd han (hrow a ha),
    fun hne => absurd hexn hne⟩

theorem done_node (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb2 : responder.store.Server.exists_at MI s z st at_ = ok true) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp'))
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hdone⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  obtain ⟨hcn, Bs, ph, hI1, hsel, hselin, haa1, -, hrc1⟩ := hdone rfl
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
  have hrc1' : rp'.rcode = responder.write.NOERROR := by
    rcases hrc1 with h | h
    · rw [h]; exact hW.rcode
    · exact h
  obtain ⟨j0, hj0, y0, hy0, hz0, hym0⟩ := exists_at_true MI hlaw hg z st at_ m rest hW.named.1 hx hb2
  have hexn := exists_of_row MI hg z.val hzl j0 hj0 y0 hy0 (by rw [hz0]) (below_of_eqv hym0)
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hBs : ∀ x ∈ Bs, x ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv x.name m ∧
      ∃ r ∈ recordRows MI s, rrOf (octetsOf MI s) r = some x ∧ Dns.QuestionSelectsType rp.qtype.val r.kind.val := by
    intro x hx
    obtain ⟨r, hr, hrr, hrz, hrs, hxm⟩ := hsel x hx
    exact ⟨(mem_rows MI).mpr ⟨r, hr, by rw [hrz], hrr⟩, hxm, r, hr, hrr, hrs⟩
  have hkeep : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → x ∈ A := by
    intro h5 h255 x hx hx5
    rw [hLA] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · obtain ⟨-, -, r, -, hrr, hrs⟩ := hBs x hx
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact List.mem_append_left _ hx) ?_ ?_ ?_
    (Or.inr (Or.inl hrc1')) (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
    (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl hkeep)
  · intro full hfa hfr hfaa zd hin
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    refine ⟨fun _ _ => noerror_ne_nx full rp'.rcode hfr hrc1', fun _ h5 h255 c hc hcl hcm ht hnb => ?_,
      fun _ _ a ha hal han hs => ?_, fun _ hB x hx hxc hxm => ?_, fun hne => absurd hexn hne⟩
    · exfalso
      rcases hcn with h | h | h | h
      · exact h5 (by rw [← hW.qtype]; show rp.qtype.val = _; rw [show rp.qtype = responder.store.CNAME from h, CNAME_val]; rfl)
      · exact h255 (by rw [← hW.qtype]; show rp.qtype.val = _; rw [show rp.qtype = responder.resolve.ANY from h,
          DnsResponderLookupNegative.ANY_val]; rfl)
      · obtain ⟨r, hr, hrz, hrr⟩ := (mem_rows MI).mp hc
        exact h ⟨r, hr, c, hrr, UScalar.eq_of_val_eq hrz, kind_of_type hrr (by rw [ht, CNAME_val]; rfl), hcm⟩
      · exact hnb (by rw [← hW.qtype]; exact (besideAt_iff MI hg z hzl rp.qtype m).mp h)
    · obtain ⟨r, hr, hrz, hrr⟩ := (mem_rows MI).mp ha
      obtain ⟨x, hx, hxs⟩ := hselin r hr a hrr (UScalar.eq_of_val_eq hrz)
        (by show Dns.QuestionSelectsType rp.qtype.val r.kind.val; rw [hW.qtype, ← type_val hrr]; exact hs) han
      exact ⟨x, by rw [hfa, hLA]; exact hx, hxs⟩
    · -- RFC 1034 4.3.2 step 3a "Otherwise": the QTYPE RRset beside the CNAME, no CNAME
      rw [hfa, hLA] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact fun h5 => hW.fresh MI hlaw hnl x hx h5 hxm
      · obtain ⟨-, -, r, -, hrr, hrs⟩ := hBs x hx
        intro h5
        have hq : Dns.BesideCnameType rp.qtype.val := by rw [hW.qtype]; exact hB.1
        have e := DnsResponderLookupNegative.beside_selects hq hrs
        rw [← type_val hrr] at e
        rw [e] at h5
        exact (DnsResponderLookupNegative.beside_ne hq).1 h5
  · rw [hLA]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.prov x hx
    · obtain ⟨hxm, hxn, -⟩ := hBs x hx
      intro zd hzd hzc' hcx _ _
      have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans (hf x hxm).1) hcx
        (DnsResponderLookupNegative.contains_congr (eqv_symm hxn) hcont)
      subst e
      exact Or.inl ⟨x, hxm, sameRR_refl' x⟩
  · rw [hLA]
    intro h5 h255 x hx hxc hx5 t ht
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨v, hv, hvt⟩ := hW.targets h5 h255 x hx hxc hx5 t ht
      exact ⟨v, hv, hvt⟩
    · obtain ⟨-, -, r, -, hrr, hrs⟩ := hBs x hx
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs

theorem done_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp'))
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨hzl, hzcls, hex⟩ := dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype hW.qclass hW.qtype m rest
    hW.named.1 hx hzone hz ho hb hqd
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hdone⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  obtain ⟨-, Bs, ph, hI1, hsel, hselin, haa1, -, hrc1⟩ := hdone rfl
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
  have hrc1' : rp'.rcode = responder.write.NOERROR := by
    rcases hrc1 with h | h
    · rw [h]; exact hW.rcode
    · exact h
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hkeep : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → x ∈ A := by
    intro h5 h255 x hx hx5
    rw [hLA] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · obtain ⟨r, -, hrr, -, hrs, -⟩ := hsel x hx
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact List.mem_append_left _ hx) ?_ ?_ ?_
    (Or.inr (Or.inl hrc1')) (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI) ?_
    (hW.loopOut MI hlaw hnl hkeep)
  · intro full _ _ _ zd hin
    have := hex zd (by rw [hW.zones]; exact hin.1) hin.2.1 hin.2.2.1
    exact absurd ⟨by rw [← hW.zones]; exact this.1, this.2⟩ hin.2.2.2
  · rw [hLA]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.prov x hx
    · obtain ⟨r, hr, hrr, hrz, hrs, hxm⟩ := hsel x hx
      have hxm' : x ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := (mem_rows MI).mpr ⟨r, hr, by rw [hrz], hrr⟩
      intro zd hzd hzc' hcx hnpd _
      exfalso
      have := hex zd (by rw [hW.zones]; exact hzd) (hzc'.trans ((hf x hxm').1.trans hzcls))
        (DnsResponderLookupNegative.contains_congr hxm hcx)
      exact hnpd ⟨by rw [← hW.zones]; exact this.1, eqv_trans' hxm this.2⟩
  · rw [hLA]
    intro h5 h255 x hx hxc hx5 t ht
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.targets h5 h255 x hx hxc hx5 t ht
    · obtain ⟨r, -, hrr, -, hrs, -⟩ := hsel x hx
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs
  · -- RFC 4035 3.1.4.1: the DS RRset of the zone above the cut, or its NODATA
    intro full hfa hfn hfr hfaa h43 zd hzd hzc c hc hmc
    obtain ⟨-, -, hz'⟩ := atcut_of MI hlaw hW hst h43 hzd hzc hc hmc
    obtain ⟨⟨hzl', hzd'⟩, -⟩ := hz' best z hzone hz
    subst hzd'
    refine ⟨by rw [hfr, hrc1', noerror_val]; rfl, fun _ => by rw [hfaa, haa1]; exact hW.aaT MI, ?_, ?_⟩
    · intro a ha _ ha43 hac
      obtain ⟨r, hr, hrz, hrr⟩ := (mem_rows MI).mp ha
      obtain ⟨x, hx, hxs⟩ := hselin r hr a hrr (UScalar.eq_of_val_eq hrz)
        (by show Dns.QuestionSelectsType rp.qtype.val r.kind.val
            rw [hqd, DS_val, ← type_val hrr, ha43]
            exact Or.inl rfl)
        (eqv_trans' hac (eqv_symm hmc))
      exact ⟨x, by rw [hfa, hLA]; exact hx, hxs⟩
    · intro hnone s0 hs0 hs0t _ hs0n
      have hno : ∀ j (hj : j < (recordRows MI s).length) y,
          rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
          y.type.val = 43 → ¬ Dns.Name.Equiv y.name m := by
        intro j hj y hy hjz hy43 hym
        have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
          (mem_rows MI).mpr ⟨_, List.getElem_mem hj, by rw [hjz], hy⟩
        exact hnone ⟨y, hyM, (hf y hyM).1, hy43, eqv_trans' hym hmc⟩
      have hneg := node_nodata MI hlaw hg (rp := { rp with aa := first || rp.aa }) z at_ len m hW.named.1 hW.named.2.2 hqd
        hno hnode
      obtain ⟨hzl2, hsl, y, mn, rn, ser, rf, rt, ex, mi, L0, L', sent, hyrr, hyz, hyt, hyr, -, -, hB', -, hns,
        hsent, httl, -, -⟩ := DnsResponderLookupAbsent.negative_soa MI hlaw (hW.head MI) (by simp [rank]) z hzlen
          responder.write.NOERROR hneg
      have e := DnsResponderLookupNegative.built_unique hB' hB
      subst e
      have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl2)).2.2 :=
        (mem_rows MI).mpr ⟨_, List.getElem_mem hsl, by rw [hyz], hyrr⟩
      have hyn : Dns.Name.Equiv y.name (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl2)).1.origin := by
        rw [DnsResponderLookupAbsent.soa_name MI hg z.val hzl2 hsl hyrr]; exact eqv_refl _
      obtain ⟨mn', rn', ser', rf', rt', ex', mi', hsr, hss, hst'⟩ := DnsResponderLookupAbsent.soa_sent MI hg z.val
        hzl2 hyM hyt hyn hyr hsent httl s0 hs0 hs0t hs0n
      exact ⟨mn', rn', ser', rf', rt', ex', mi', hsr, sent, by rw [hfn, hns]; simp, hss, hst'⟩

end Done

section Done2

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

/-- The name of the walk lies in the stage. -/
theorem name_in (hlaw : DnsResponderArena.MemoryLawful MI) (hm : DnsResponderLookupNegative.NameIs MI s rp at_ len m)
    {L : Nat} (hL : StageLen MI s L) : at_.val + len.val ≤ L ∧ len.val ≤ 65535 := by
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  have h1 := DnsResponderLookupAbsent.at_len (hm.2.2 st hst) (DnsResponderLookupAbsent.flat_pos m)
  have h2 := hL st hst
  have h3 : m.flat.length ≤ 255 := by rw [DnsResponderStore.flat_length]; exact hm.1.2
  simp only [wireOf, List.length_map, List.length_take] at h1
  have : st.length = st.val.length := rfl
  rw [hm.2.1]; omega

/-- A copy of the DNAME `y` the name `m` is too long below. -/
theorem yx_witness {x y : Dns.RR} {m t : Dns.Name} (hs : Dns.SameRR x y) (hyt : y.rdata = .fields [] [t] [])
    (hy39 : y.type.val = 39) (hmy : Dns.Name.AtOrBelow m y.name) (hne : ¬ Dns.Name.Equiv m y.name)
    (hsub : m.dnameSubstitute y.name t = .yxdomain) :
    x.type.val = 39 ∧ x.rclass = y.rclass ∧ Dns.Name.AtOrBelow m x.name ∧ ¬ Dns.Name.Equiv m x.name ∧
      x.rdata = .fields [] [t] [] ∧ m.dnameSubstitute x.name t = .yxdomain := by
  obtain ⟨⟨hn, hc, ht, -, -⟩, hd⟩ := hs
  have hmx : Dns.Name.AtOrBelow m x.name := below_congr (eqv_refl _) (eqv_symm hn) hmy
  have hnx : ¬ Dns.Name.Equiv m x.name := fun h => hne (eqv_trans' h hn)
  refine ⟨by rw [ht]; exact hy39, hc, hmx, hnx, rdata_fields (by rw [hd, hyt]; rfl), ?_⟩
  rw [dnameSubstitute_below hmy hne] at hsub
  rw [dnameSubstitute_below hmx hnx, DnsResponderLookupNegative.equiv_length hn]
  exact hsub

theorem done_dname (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {s' rp'}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (.Ok .Done, s', rp')) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, hmy0, hne0⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hW.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, hyt, htv, hy39, hdone, -⟩ := dname_ainv MI hlaw (hW.head MI) d at_ len hd_lt
    (fun hj => hkk) m hW.named.1 hW.named.2.1 hW.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, outcome⟩ := hdone rfl
  have hym : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hyc := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym
  have hcy := contains_up hcont hmy0 hyc.2
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hycl : y0.rclass = qn.qclass := hyc.1.trans (Fin.ext (by rw [hzc, hW.qclass]))
  have hcopy : ∃ x ∈ A1, Dns.SameRR x y0 := by
    rcases hA1 with ⟨rfl, x, hx, hxs⟩ | rfl
    · exact ⟨x, hx, hxs⟩
    · exact ⟨y0, by simp, sameRR_refl' y0⟩
  have hprovY : ProvE Zs q y0 := by
    intro zd hzd hzc' hcx _ _
    have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans hyc.1) hcx hcy
    subst e
    exact Or.inl ⟨y0, hym, sameRR_refl' y0⟩
  have hsub : ∀ x ∈ A1, x ∈ A ∨ x = y0 := by
    intro x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact Or.inl hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.mp hx)
  obtain ⟨x2, hx2, hx2s⟩ := hcopy
  rcases outcome with ⟨hI1, hrc1, haa1, _, _, hlong⟩ | ⟨stopType, headSame, _, valid, answerInv⟩
  · obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
    have hsubyx : m.dnameSubstitute y0.name t = .yxdomain := by
      rw [dnameSubstitute_below hmy0 hne0]
      have : ¬ Dns.Name.wireLength (m.take (m.length - y0.name.length) ++ t) ≤ 255 := by
        rw [← DnsResponderStore.flat_length]; omega
      simp [this]
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := yx_witness hx2s hyt hy39 hmy0 hne0 hsubyx
    refine walk_close MI hW L hB ?_ ?_ ?_ ?_
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrc1, x2, by rw [hLA]; exact hx2, w1, w2.trans hycl, w3, w4, t, w5, w6⟩))))
      (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
      (fun _ _ _ _ _ => dsAt_of_not hncut) (fun _ _ _ => ne_noerror (by rw [hrc1, yxdomain_val]; decide))
    · intro x hx
      rw [hLA]
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact hx
      · exact List.mem_append_left _ hx
    · intro full hfa hfr hfaa zd hin
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      obtain ⟨hn0, hn1⟩ := yx_not full rp'.rcode hfr hrc1
      refine ⟨fun he => absurd he hnex, fun h => by rcases h with h | h <;> contradiction,
        fun h => absurd h hn0, fun h => by rcases h with h | h <;> contradiction, ?_⟩
      intro _ d' hd' _ hdt _ hmb _ target htg
      have e := dname_unique (zone_rules MI hg z.val hzl).2.2.1 hym hd' hy39 hdt hmy0 hmb
      subst e
      rw [hyt] at htg
      simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
      subst htg
      refine ⟨fun _ => ⟨by rw [hfr, hrc1, yxdomain_val]; rfl, by rw [hfaa, haa1]; exact hW.aaT MI,
        x2, by rw [hfa, hLA]; exact hx2, hx2s⟩, fun n' hn' => by rw [hsubyx] at hn'; cases hn'⟩
    · rw [hLA]
      intro x hx
      rcases hsub x hx with hx | rfl
      · exact hW.prov x hx
      · exact hprovY
    · rw [hLA]
      intro h5 h255 x hx hxc hx5 t' ht'
      rcases hsub x hx with hx | rfl
      · exact hW.targets h5 h255 x hx hxc hx5 t' ht'
      · rw [hy39] at hx5; cases hx5

  · obtain ⟨-, -, L, hB, -, -, hLA⟩ := answerInv
    have hrc1 := headSame.1.trans hW.rcode
    have hsubstitute : m.dnameSubstitute y0.name t = .redirected (m.take (m.length - y0.name.length) ++ t) := by
      rw [dnameSubstitute_below hmy0 hne0]
      simp [valid.2]
    have cnameType : (synthCname m y0 t).type.val = Dns.RRType.cname := by
      unfold synthCname
      rw [fin16_val, CNAME_val]
      rfl
    have hstop : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → False := by
      intro notCname notAny
      rcases stopType with stop | stop
      · exact notCname (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.store.CNAME from stop, CNAME_val]
          rfl)
      · exact notAny (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.resolve.ANY from stop, DnsResponderLookupNegative.ANY_val]
          rfl)
    refine walk_close MI hW L hB ?_ ?_ ?_ ?_
      (Or.inr (Or.inl hrc1))
      (fun _ => by rw [headSame.2.1]; exact hW.aaT MI)
      (fun _ _ => by rw [headSame.2.1]; exact hW.aaT MI)
      (fun _ _ _ _ _ => dsAt_of_not hncut) (fun h5 h255 _ => (hstop h5 h255).elim)
    · intro x hx
      rw [hLA]
      apply List.mem_append_left
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact hx
      · exact List.mem_append_left _ hx
    · intro full hfa hfr hfaa zd hin
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      have noRecord : ∀ r ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2,
          ¬ Dns.Name.Equiv r.name m := by
        intro r member eqName
        have facts := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl r member
        exact hnex ⟨r, member, facts.1, facts.2, below_of_eqv eqName⟩
      refine ⟨fun he => absurd he hnex,
        fun _ _ _ r member _ eqName _ _ => absurd eqName (noRecord r member),
        fun _ _ r member _ eqName _ => absurd eqName (noRecord r member),
        fun _ ⟨_, r, member, _, eqName, _⟩ => absurd eqName (noRecord r member), ?_⟩
      intro _ d' hd' _ hdt _ hmb _ target htg
      have e := dname_unique (zone_rules MI hg z.val hzl).2.2.1 hym hd' hy39 hdt hmy0 hmb
      subst d'
      rw [hyt] at htg
      simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
      subst target
      constructor
      · intro overflow
        rw [hsubstitute] at overflow
        cases overflow
      intro n' redirects
      rw [hsubstitute] at redirects
      cases redirects
      refine ⟨Or.inl ?_, ?_, ⟨x2, ?_, hx2s⟩, ⟨synthCname m y0 t, ?_, eqv_refl _, ?_, rfl⟩⟩
      · rw [hfr, hrc1, noerror_val]
        rfl
      · rw [hfaa, headSame.2.1]
        exact hW.aaT MI
      · rw [hfa, hLA]
        exact List.mem_append_left _ hx2
      · rw [hfa, hLA]
        simp
      · exact ⟨hy39, cnameType, rfl, t, _, hyt, rfl, _, hsubstitute, eqv_refl _⟩
    · rw [hLA]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases hsub x hx with hx | rfl
        · exact hW.prov x hx
        · exact hprovY
      · rw [List.mem_singleton] at hx
        subst hx
        intro zd hzd hzc' hcx _ hex
        exfalso
        have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl
          (hzc'.trans hyc.1) hcx hcont
        subst e
        exact hnex hex
    · intro notCname notAny
      rcases stopType with stop | stop
      · exact False.elim (notCname (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.store.CNAME from stop, CNAME_val]
          rfl))
      · exact False.elim (notAny (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.resolve.ANY from stop, DnsResponderLookupNegative.ANY_val]
          rfl))

theorem done_absent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok none) (ask : responder.Ask) {s' rp'}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok .Done, s', rp')) (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hrules := absent_rules MI hlaw hg z hzl st at_ m rest hW.named.1 hx hnex hda
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (name_in MI hlaw hW.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hcl : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass := Fin.ext (by rw [hzc, hW.qclass])
  -- the NXDOMAIN ends
  have hnxd : DnsResponderLookupAbsent.NxOut MI config held A (first || rp.aa) (.Ok .Done) s' rp' →
      WalkOut MI Zs q qn V [m] first s' rp' := by
    intro hnx
    obtain ⟨hI1, hrc1, haa1⟩ := hnx.1 rfl
    obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
    refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.prov)
      (by rw [hLA]; exact hW.targets) (Or.inr (Or.inr (Or.inl hrc1))) (fun hf => by rw [haa1]; exact hW.aaT MI)
      (fun _ _ => by rw [haa1]; exact hW.aaT MI) (fun _ _ _ _ _ => dsAt_of_not hncut)
      (fun _ _ _ => ne_noerror (by rw [hrc1, nxdomain_val]; decide))
    intro full _ _ _ zd hin
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    exact hrules full qn
  rcases hout with ⟨k, -, -, -, -, hw, hnx⟩ | ⟨-, hnx⟩
  · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · obtain ⟨cn, -, hwc⟩ := hw hwo
      obtain ⟨L, hB, -, hrc1, haa1, ⟨N, hN, hNs⟩, -, hno5⟩ := hwc.1 rfl
      have hNx : ∀ x ∈ N, ∃ y, y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧
          x = { y with «name» := m } := by
        intro x hx
        obtain ⟨j, y, hat, rfl⟩ := hNs x hx
        obtain ⟨hj, hy, hyz, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
        exact ⟨y, (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, rfl⟩
      have hkeep : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
          ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → x ∈ A := by
        intro h5 h255 x hx hx5
        rw [hN] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · obtain ⟨j, y, hat, rfl⟩ := hNs x hx
          exact absurd hx5 (hno5 (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255) j y hat)
      refine walk_close MI hW L hB (fun x hx => by rw [hN]; exact List.mem_append_left _ hx) ?_ ?_ ?_
        (Or.inr (Or.inl hrc1)) (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
        (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl hkeep)
      · intro full _ _ _ zd hin
        have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
        subst e
        exact hrules full qn
      · rw [hN]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hW.prov x hx
        · obtain ⟨y, hy, rfl⟩ := hNx x hx
          intro zd hzd hzc' hcx _ hex
          exfalso
          have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans (hf y hy).1) hcx hcont
          subst e
          exact hnex hex
      · rw [hN]
        intro h5 h255 x hx hxc hx5 t ht
        rcases List.mem_append.mp hx with hx | hx
        · exact hW.targets h5 h255 x hx hxc hx5 t ht
        · obtain ⟨j, y, hat, rfl⟩ := hNs x hx
          exact absurd hx5 (hno5 (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255) j y hat)
    · exact hnxd (hnx hwo)
  · exact hnxd hnx

end Done2

section Next

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

theorem WalkInv.qname_in (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) :
    ∃ v ∈ V ++ [m], Dns.Name.Equiv v qn.qname := by
  cases hf : first
  · obtain ⟨v, hv, hvq⟩ := (hW.later hf).2; exact ⟨v, List.mem_append_left _ hv, hvq⟩
  · exact ⟨m, by simp, (hW.fst hf).2⟩

theorem WalkInv.settled' (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {A' : List Dns.RR}
    (hA : ∀ x ∈ A, x ∈ A') (hm : Settled Zs q qn A' m) : ∀ v ∈ V ++ [m], Settled Zs q qn A' v := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact settled_mono (hW.settled v hv) hA
  · rw [List.mem_singleton] at hv; subst hv; exact hm

theorem WalkInv.owners' (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {x : Dns.RR} (hx : x ∈ A)
    (h5 : x.type.val = Dns.RRType.cname) : ∃ v ∈ V ++ [m], Dns.Name.Equiv x.name v := by
  obtain ⟨v, hv, hxv⟩ := hW.owners x hx h5; exact ⟨v, List.mem_append_left _ hv, hxv⟩

theorem WalkInv.targets' (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (t : Dns.Name)
    (h5 : qn.qtype.val ≠ Dns.RRType.cname) (h255 : qn.qtype.val ≠ Dns.RRType.any) {x : Dns.RR} (hx : x ∈ A)
    (hxc : x.rclass = qn.qclass) (hx5 : x.type.val = Dns.RRType.cname) (u : Dns.Name) (hu : x.rdata = .cname u) :
    ∃ v ∈ V ++ [m] ++ [t], Dns.Name.Equiv v u := by
  obtain ⟨v, hv, hvu⟩ := hW.targets h5 h255 x hx hxc hx5 u hu; exact ⟨v, List.mem_append_left _ hv, hvu⟩

theorem no_dname (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.dname_above MI s z x a = ok none) (A : List Dns.RR) :
    DnameDone (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)) n A := by
  obtain ⟨o, ho, hnone⟩ := DnsResponderStore.dname_above_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at ho; subst ho
  intro d hd _ hdt _ hmb hmne
  obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val d).mp hd
  exact absurd ⟨hmb, hmne⟩ (hnone rfl j hj d hjr (UScalar.eq_of_val_eq hjz)
    (kind_of_type hjr (by rw [hdt, DNAME_val])))

theorem canon_exclusive {rs : List Dns.RR} (hr : Dns.CnameExclusive rs) {a b : Dns.RR} (ha : a ∈ rs) (hb : b ∈ rs)
    (ha5 : a.type.val = Dns.RRType.cname) (hb5 : b.type.val = Dns.RRType.cname) (hn : Dns.Name.Equiv b.name a.name)
    (hc : b.rclass = a.rclass) : b.rdata.canon = a.rdata.canon := by
  rcases hr a ha ha5 b hb hn hc with h | h | h | h | h | ⟨-, h⟩
  all_goals first | exact h | (exfalso; rw [hb5] at h; revert h; decide)

theorem next_node (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨hnext, -⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  obtain ⟨hq5, hq255, hnb, hsh, c, hc, y, hyr, hcz, hck, hym, hI1, t, hyt, htv, hl, hsn⟩ := hnext a l rfl
  have h5 : qn.qtype.val ≠ Dns.RRType.cname := fun h => hq5 ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, CNAME_val]; rfl))
  have h255 : qn.qtype.val ≠ Dns.RRType.any := fun h => hq255 ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, DnsResponderLookupNegative.ANY_val]; rfl))
  have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := (mem_rows MI).mpr ⟨c, hc, by rw [hcz], hyr⟩
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hy5 : y.type.val = Dns.RRType.cname := by rw [type_val hyr, hck, CNAME_val]; rfl
  have hycl : y.rclass = qn.qclass := (hf y hyM).1.trans (Fin.ext (by rw [hzc, hW.qclass]))
  have hcy := DnsResponderLookupNegative.contains_congr (eqv_symm hym) hcont
  refine ⟨A ++ [y], t, ⟨hI1, by rw [hdat]; exact hW.zones, by rw [hsh.1]; exact hW.rcode, ⟨htv, hl, hsn⟩,
    by rw [hqt]; exact hW.qtype, by rw [hqc]; exact hW.qclass, fun h => (by cases h),
    fun _ => ⟨by rw [hsh.2.1]; exact hW.aaT MI, hW.qname_in MI⟩, ?_, ?_, ?_, ?_, ?_, nocut_snoc hW.nocut hncut, fun _ => ⟨h5, h255⟩, ?_⟩⟩
  · refine hW.settled' MI (fun x hx => List.mem_append_left _ hx) fun zd hin => ?_
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    refine Or.inl ⟨h5, h255, ⟨y, hyM, (hf y hyM).1, hym, hy5⟩,
      fun hB => hnb ((besideAt_iff MI hg z hzl rp.qtype m).mpr (by rw [hW.qtype]; exact hB)),
      fun c' hc' hcl' hcn' ht' => ⟨y, by simp, ?_⟩⟩
    exact sameRR_cname hy5 ht' (eqv_trans' hym (eqv_symm hcn')) ((hf y hyM).1.trans hcl'.symm)
      (canon_exclusive (zone_rules MI hg z.val hzl).2.1 hyM hc' hy5 ht' (eqv_trans' hcn' (eqv_symm hym))
        (hcl'.trans (hf y hyM).1.symm)).symm
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.prov x hx
    · rw [List.mem_singleton] at hx; subst hx
      intro zd hzd hzc' hcx _ _
      have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans (hf x hyM).1) hcx hcy
      subst e
      exact Or.inl ⟨x, hyM, sameRR_refl' x⟩
  · intro x hx h5'
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.owners' MI hx h5'
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨m, by simp, hym⟩
  · intro h5' h255' x hx hxc hx5 u hu
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.targets' MI t h5' h255' hx hxc hx5 u hu
    · rw [List.mem_singleton] at hx; subst hx
      rw [hyt] at hu
      simp only [Dns.RData.cname.injEq] at hu
      subst hu
      exact ⟨t, by simp, eqv_refl _⟩
  · intro h5' h255'
    exact .cname y t (by simp) hycl hy5 hyt
      (.equiv m y.name (answerName_mono (hW.reach h5' h255') (fun x hx => List.mem_append_left _ hx))
        (eqv_symm hym)) h5' h255'
  · refine followedChain_next hW.chain (fun r hr => List.mem_append_left _ hr)
      (by simp) hy5 hycl hym hyt (eqv_refl _) (hW.fresh MI hlaw hnl) fun x hx _ => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · rw [List.mem_singleton] at hx; subst hx; exact Or.inr (sameEdge_refl _)

theorem next_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS)
    {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (_hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (_hqt : rp1.qtype = rp.qtype) (_hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨hzl, -, -⟩ := dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype hW.qclass hW.qtype m rest
    hW.named.1 hx hzone hz ho hb hqd
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨hnext, -⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  obtain ⟨-, -, -, -, c, hc, y, hyr, hcz, hck, hym, -⟩ := hnext a l rfl
  have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := (mem_rows MI).mpr ⟨c, hc, by rw [hcz], hyr⟩
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hy5 : y.type.val = Dns.RRType.cname := by rw [type_val hyr, hck, CNAME_val]; rfl
  -- a CNAME at the name would sit beside the cut's NS RR (RFC 2181 10.1)
  exfalso
  obtain ⟨_, c0, hc0, hc0n⟩ := found_cut MI hlaw hg z hzlen hst at_ m rest hW.named.1 hx ho hb
  obtain ⟨-, -, -, r, hrM, hrc0, hrcl, hrns⟩ := (zone_rules MI hg z.val hzl).1.2.2.2.1 c0 hc0
  rcases (zone_rules MI hg z.val hzl).2.1 y hyM hy5 r hrM (eqv_trans' hrc0 (eqv_trans' hc0n (eqv_symm hym)))
      (hrcl.trans (hf y hyM).1.symm) with h | h | h | h | h | ⟨h, -⟩ <;>
    (rw [hrns] at h; revert h; decide)

theorem next_dname (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {a l : Usize} {s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, hmy0, hne0⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hW.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, hyt, htv, hy39, -, hnext⟩ := dname_ainv MI hlaw (hW.head MI) d at_ len hd_lt
    (fun hj => hkk) m hW.named.1 hW.named.2.1 hW.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, hsh, hyl, hvalid, hl, hsn, hI1, noCname, noAny⟩ := hnext a l rfl
  have h5 : qn.qtype.val ≠ Dns.RRType.cname := fun h => noCname ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, CNAME_val]; rfl))
  have h255 : qn.qtype.val ≠ Dns.RRType.any := fun h => noAny ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, DnsResponderLookupNegative.ANY_val]; rfl))
  have hym : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hyc := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym
  have hcy := contains_up hcont hmy0 hyc.2
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hycl : y0.rclass = qn.qclass := hyc.1.trans (Fin.ext (by rw [hzc, hW.qclass]))
  have hred : m.dnameSubstitute y0.name t = .redirected (m.take (m.length - y0.name.length) ++ t) := by
    rw [dnameSubstitute_below hmy0 hne0]; simp [hvalid.2]
  have hc5 : (synthCname m y0 t).type.val = Dns.RRType.cname := by
    unfold synthCname; rw [fin16_val, CNAME_val]; rfl
  have hsub : ∀ x ∈ A1, x ∈ A ∨ x = y0 := by
    intro x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact Or.inl hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.mp hx)
  have hAA : ∀ x ∈ A, x ∈ A1 ++ [synthCname m y0 t] := by
    intro x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact List.mem_append_left _ hx
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
  refine ⟨A1 ++ [synthCname m y0 t], m.take (m.length - y0.name.length) ++ t, ⟨hI1, by rw [hdat]; exact hW.zones,
    by rw [hsh.1]; exact hW.rcode, ⟨hvalid, hl, hsn⟩, by rw [hqt]; exact hW.qtype, by rw [hqc]; exact hW.qclass,
    fun h => (by cases h), fun _ => ⟨by rw [hsh.2.1]; exact hW.aaT MI, hW.qname_in MI⟩, ?_, ?_, ?_, ?_, ?_, nocut_snoc hW.nocut hncut, fun _ => ⟨h5, h255⟩, ?_⟩⟩
  · refine hW.settled' MI hAA fun zd hin => ?_
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    refine Or.inr ⟨hnex, fun d' hd' _ hdt _ hmb _ target htg => ?_⟩
    have e := dname_unique (zone_rules MI hg z.val hzl).2.2.1 hym hd' hy39 hdt hmy0 hmb
    subst d'
    rw [hyt] at htg
    simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
    subst target
    refine ⟨⟨_, hred⟩, ?_, synthCname m y0 t, by simp, eqv_refl _,
      ⟨hy39, hc5, rfl, t, _, hyt, rfl, _, hred, eqv_refl _⟩, rfl⟩
    rcases hA1 with ⟨rfl, x, hx, hxs⟩ | rfl
    · exact ⟨x, List.mem_append_left _ hx, hxs⟩
    · exact ⟨y0, by simp, sameRR_refl' y0⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact hW.prov x hx
      · intro zd hzd hzc' hcx _ _
        have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans hyc.1) hcx hcy
        subst e
        exact Or.inl ⟨x, hym, sameRR_refl' x⟩
    · rw [List.mem_singleton] at hx; subst hx
      intro zd hzd hzc' hcx _ hex
      exfalso
      have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans hyc.1) hcx hcont
      subst e
      exact hnex hex
  · intro x hx h5'
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact hW.owners' MI hx h5'
      · rw [hy39] at h5'; cases h5'
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨m, by simp, eqv_refl _⟩
  · intro h5' h255' x hx hxc hx5 u hu
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact hW.targets' MI _ h5' h255' hx hxc hx5 u hu
      · rw [hy39] at hx5; cases hx5
    · rw [List.mem_singleton] at hx; subst hx
      have : u = m.take (m.length - y0.name.length) ++ t := by
        simp only [synthCname, Dns.RData.cname.injEq] at hu; exact hu.symm
      subst this
      exact ⟨_, by simp, eqv_refl _⟩
  · intro h5' h255'
    exact .cname (synthCname m y0 t) _ (by simp) hycl hc5 rfl
      (answerName_mono (hW.reach h5' h255') hAA) h5' h255'
  · refine followedChain_next hW.chain hAA
      (by simp) hc5 hycl (eqv_refl _) rfl (eqv_refl _) (hW.fresh MI hlaw hnl) fun x hx h5' => ?_
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact Or.inl hx
      · rw [hy39] at h5'; cases h5'
    · rw [List.mem_singleton] at hx; subst hx; exact Or.inr (sameEdge_refl _)

theorem next_absent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok none) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1))
    (hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (name_in MI hlaw hW.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hcl : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass := Fin.ext (by rw [hzc, hW.qclass])
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
    intro src cn hw
    obtain ⟨t, L, hni, hinv, hB, hrc1, haa1, ⟨N, hN, hNs⟩, hall, hq5, hq255, j, y, hat, hy5, hyt⟩ := hw.2 a l rfl
    have h5 : qn.qtype.val ≠ Dns.RRType.cname := by rw [← hW.qtype]; exact hq5
    have h255 : qn.qtype.val ≠ Dns.RRType.any := by rw [← hW.qtype]; exact hq255
    have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z rp.qtype cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src := by
      intro j y hat
      obtain ⟨hj, hy, hyz, hys, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
      exact ⟨(DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, hys⟩
    obtain ⟨hyM, hys⟩ := hsrc j y hat
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      obtain ⟨hg', hd', L0, hB0, hf0, ho0⟩ := hinv
      exact ⟨hg', hd', L0, hB0, hf0, ho0, by rw [DnsResponderLookupNegative.built_unique hB0 hB]⟩
    have hAA : ∀ x ∈ A, x ∈ L.an := fun x hx => by rw [hN]; exact List.mem_append_left _ hx
    refine ⟨L.an, t, ⟨hI1, by rw [hdat]; exact hW.zones, hrc1, hni, by rw [hqt]; exact hW.qtype,
      by rw [hqc]; exact hW.qclass, fun h => (by cases h), fun _ => ⟨by rw [haa1]; exact hW.aaT MI, hW.qname_in MI⟩,
      ?_, ?_, ?_, ?_, ?_, nocut_snoc hW.nocut hncut, fun _ => ⟨h5, h255⟩, ?_⟩⟩
    · refine hW.settled' MI hAA fun zd hin => ?_
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      exact Or.inr ⟨hnex, no_dname MI hlaw hg z hzl st at_ m rest hW.named.1 hx hda _⟩
    · rw [hN]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hW.prov x hx
      · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
        obtain ⟨hyM', -⟩ := hsrc j' y' hat'
        intro zd hzd hzc' hcx _ hex
        exfalso
        have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans (hf y' hyM').1) hcx hcont
        subst e
        exact hnex hex
    · rw [hN]
      intro x hx h5'
      rcases List.mem_append.mp hx with hx | hx
      · exact hW.owners' MI hx h5'
      · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
        exact ⟨m, by simp, eqv_refl _⟩
    · rw [hN]
      intro h5' h255' x hx hxc hx5 u hu
      rcases List.mem_append.mp hx with hx | hx
      · exact hW.targets' MI t h5' h255' hx hxc hx5 u hu
      · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
        obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
        have hce := canon_exclusive (zone_rules MI hg z.val hzl).2.1 hyM hyM' hy5 hx5
          (eqv_trans' hys' (eqv_symm hys)) ((hf y' hyM').1.trans (hf y hyM).1.symm)
        have hu' : y'.rdata = .cname u := hu
        rw [hu', hyt] at hce
        simp only [Dns.RData.canon, Dns.RData.cname.injEq] at hce
        exact ⟨t, by simp, hce.symm⟩
    · intro h5' h255'
      obtain ⟨x, hx, hxs⟩ := hall j y hat
      obtain ⟨⟨hxn, hxc, hxt, -, -⟩, hxd⟩ := hxs
      have hxd' : x.rdata.canon = .cname (Dns.Name.canon t) := by
        have : ({ y with «name» := m } : Dns.RR).rdata = .cname t := hyt
        rw [hxd, this]; rfl
      obtain ⟨t2, hxr, hct⟩ := rdata_cname hxd'
      have hx5 : x.type.val = Dns.RRType.cname := by rw [hxt]; exact hy5
      have hxcl : x.rclass = qn.qclass := hxc.trans ((hf y hyM).1.trans hcl)
      exact .equiv t2 t (.cname x t2 hx hxcl hx5 hxr
        (.equiv m x.name (answerName_mono (hW.reach h5' h255') hAA) (eqv_symm hxn)) h5' h255') hct
    · obtain ⟨x, hx, hxs⟩ := hall j y hat
      obtain ⟨⟨hxn, hxc, hxt, -, -⟩, hxd⟩ := hxs
      have hxd' : x.rdata.canon = .cname (Dns.Name.canon t) := by
        have : ({ y with «name» := m } : Dns.RR).rdata = .cname t := hyt
        rw [hxd, this]; rfl
      obtain ⟨t2, hxr, hct⟩ := rdata_cname hxd'
      have hx5 : x.type.val = Dns.RRType.cname := by rw [hxt]; exact hy5
      have hxcl : x.rclass = qn.qclass := hxc.trans ((hf y hyM).1.trans hcl)
      refine followedChain_next hW.chain hAA hx hx5 hxcl hxn hxr hct (hW.fresh MI hlaw hnl) fun x' hx' hx5' => ?_
      rw [hN] at hx'
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact Or.inl hx'
      · obtain ⟨j', y', hat', rfl⟩ := hNs x' hx'
        obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
        have hce := canon_exclusive (zone_rules MI hg z.val hzl).2.1 hyM hyM' hy5 hx5'
          (eqv_trans' hys' (eqv_symm hys)) ((hf y' hyM').1.trans (hf y hyM).1.symm)
        refine Or.inr ⟨eqv_symm hxn, fun t' u ht' hu => ?_⟩
        have ht'' : y'.rdata = .cname t' := ht'
        rw [ht'', hyt] at hce
        simp only [Dns.RData.canon, Dns.RData.cname.injEq] at hce
        rw [hxr] at hu
        cases hu
        exact hce.trans hct.symm
  rcases hout with ⟨k, -, -, -, -, hw, hnx⟩ | ⟨-, hnx⟩
  · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · obtain ⟨cn, -, hw'⟩ := hw hwo
      exact hwild _ cn hw'
    · exact absurd rfl ((hnx hwo).2 a l)
  · exact absurd rfl (hnx.2 a l)

end Next

section Walk2

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question}

theorem walk_next (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hg := hW.ainv.good
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := DnsResponderLookupFrame.one_name_moves MI hlaw _ Ls s rp at_ len first ask le_rfl hLs
    (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (name_in MI hlaw hW.named hLs) h
  have hdat : (dataOf MI s1).zones = (dataOf MI s).zones := by rw [(keeps_good MI hmv.keeps hg).2]
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    exact next_dsNode MI hlaw hq hW hst hzone hz ho hb hqd hn hdat hmv.qtype hmv.qclass
  | node hnl hst hzone hz ho _ hn => exact next_node MI hlaw hW hst hzone hz ho hn hdat hmv.qtype hmv.qclass hnl
  | dname hnl hst hzone hz ho _ hb3 hda hn =>
    exact next_dname MI hlaw hW hst hzone hz ho hb3 hda hn hdat hmv.qtype hmv.qclass hnl
  | absent hnl hst hzone hz ho _ hb3 hda hn =>
    exact next_absent MI hlaw hW hst hzone hz ho hb3 hda ask hn hdat hmv.qtype hmv.qclass hnl

theorem walk_done (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact done_loop MI hlaw hW hf hfol
  | outsideFirst hf hst hzone hout => exact done_outsideFirst MI hlaw hW hf hst hzone hout
  | outsideLater hf hfol hst hzone => exact done_outsideLater MI hlaw hW hf hfol hst hzone
  | referral hnl hst hzone hz ho hb hnds href => exact done_referral MI hlaw hW hst hzone hz ho hb hnds href hnl
  | dsNode hnl hst hzone hz ho hb hqd hn => exact done_dsNode MI hlaw hq hW hst hzone hz ho hb hqd hn hnl
  | node hnl hst hzone hz ho hb2 hn => exact done_node MI hlaw hW hst hzone hz ho hb2 hn hnl
  | ent hnl hst hzone hz ho hb2 hb3 hneg => exact done_ent MI hlaw hW hst hzone hz ho hb2 hb3 hneg hnl
  | dname _ hst hzone hz ho _ hb3 hda hn => exact done_dname MI hlaw hW hst hzone hz ho hb3 hda hn
  | absent hnl hst hzone hz ho _ hb3 hda hn => exact done_absent MI hlaw hW hst hzone hz ho hb3 hda ask hn hnl

/-- The walk of `Server::follow`, name by name (`Follows`). -/
theorem walk (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ V A m, WalkInv MI config held Zs q qn V A m first s rp at_ len →
      ∃ W, WalkOut MI Zs q qn V W first s' rp' := by
  induction hf with
  | done h => intro V A m hW; exact ⟨[m], walk_done MI hlaw hq ask hW h⟩
  | next h1 _ ih =>
    intro V A m hW
    obtain ⟨A1, t, hW1⟩ := walk_next MI hlaw hq ask hW h1
    obtain ⟨W, L, hB, hout, hds, hlp⟩ := ih (V ++ [m]) A1 t hW1
    have e : V ++ m :: W = (V ++ [m]) ++ W := by simp
    refine ⟨m :: W, L, hB, fun full e1 e2 e3 => ?_, fun full e1 e2 e3 e4 => by
      rw [e]; exact hds full e1 e2 e3 e4, hlp⟩
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := hout full e1 e2 e3
    rw [e]
    exact ⟨o1, o2, o3, o4, fun _ => o5 rfl, fun _ _ => o5 rfl⟩

end Walk2

/-! ## The exact-answer group -/

/-- The exact-answer group of `DnsResponderLookupDone.ContentOk.zones`: for
a completed walk from the question's name (`Follows` from `follow_follows`),
in the reply `full` the rows stand for, every served zone meets
`Dns.ZoneAnswerComplete` (origin skipped for `Dns.Run.ParentDsAt`) and, at
every reached name it contains but that origin, the DNAME and existing-name
parts of `Dns.ZoneWildcardRules` (RFC 1034 4.3.2, RFC 6672 3.2). -/
theorem exact_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (hqcl : qn.qclass.val ≠ Dns.RRClass.any) (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) (full : Dns.Message) (hfa : full.answer = L.an) (hfr : full.rcode = rp'.rcode.val)
    (hfaa : full.header.aa = rp'.aa) :
    ∀ zd ∈ (dataOf MI s).zones,
      Dns.ZoneAnswerComplete zd.1 zd.2.1 zd.2.2 q full (Dns.Run.ParentDsAt (dataOf MI s).zones q zd) ∧
      (∀ qn ∈ q.question, qn.qclass = zd.2.1 → ∀ n, Dns.AnswerName qn full.answer zd.2.1 n →
        (zd.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt (dataOf MI s).zones q zd ∧ Dns.Name.Equiv n zd.1.origin)) →
        DnamePart zd.1 zd.2.1 zd.2.2 full qn n ∧ ExistsPart zd.1 zd.2.1 zd.2.2 full qn n) := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h), followedChain_nil qn⟩
  obtain ⟨W, L', hB', hout, -⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  obtain ⟨hrules, hprov, htar, hqn, -, haa⟩ := hout full hfa hfr hfaa
  intro zd hzd
  have hg := hI.good
  exact rules_of_visits (dataOf MI s).zones q full qn hq hqcl ([] ++ W) hqn htar hrules hprov zd hzd
    (hg.zones zd hzd).1 (fun _ ⟨qn', hqn', hc, hcl⟩ => by
      rw [hq, List.mem_singleton] at hqn'; subst hqn'
      rw [hfaa]; exact haa rfl ⟨zd, hzd, hcl.symm, hc⟩)

/-- Every name reached along the answer is a visited name, as DNS compares
names: the question's name is visited and every CNAME of the answer points
at a visited name (QTYPE neither CNAME nor ANY). -/
theorem answerName_visited {qn : Dns.Question} {full : Dns.Message} {V : List Dns.Name}
    (hqn : ∃ v ∈ V, Dns.Name.Equiv v qn.qname)
    (hcn : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ full.answer,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V, Dns.Name.Equiv v t)
    {n : Dns.Name} (han : Dns.AnswerName qn full.answer qn.qclass n) : ∃ v ∈ V, Dns.Name.Equiv v n := by
  rcases answerName_cases han with hn | ⟨h5, h255, x, hx, hxc, hxt, t, hxd, htn⟩
  · obtain ⟨v, hv, hvq⟩ := hqn
    exact ⟨v, hv, eqv_trans' hvq (eqv_symm hn)⟩
  · obtain ⟨v, hv, hvt⟩ := hcn h5 h255 x hx hxc hxt t hxd
    exact ⟨v, hv, eqv_trans' hvt htn⟩

/-- The names a completed walk visited: every name reached along the answer
is one of them (`answerName_visited`), with the premises of `exact_group`. -/
theorem exact_visits (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) (full : Dns.Message) (hfa : full.answer = L.an) (hfr : full.rcode = rp'.rcode.val)
    (hfaa : full.header.aa = rp'.aa) :
    ∃ W : List Dns.Name, ∀ n, Dns.AnswerName qn full.answer qn.qclass n → ∃ v ∈ W, Dns.Name.Equiv v n := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h), followedChain_nil qn⟩
  obtain ⟨W, L', hB', hout, -⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  obtain ⟨-, -, htar, hqn, -, -⟩ := hout full hfa hfr hfaa
  exact ⟨[] ++ W, fun n han => answerName_visited hqn htar han⟩

/-! ## A DS query at a cut -/

/-- RFC 4035 3.1.4.1 (`Dns.Run.DsAtCutRules`, part of `Dns.Run.ServedZoneRules`
for `DnsResponderLookupContent`'s zones field): for a completed walk from the
question's name (`Follows` from `follow_follows`), in the reply `full` the
rows stand for, every served zone answers a DS query reaching one of its cuts:
NOERROR, AA, every DS RR it holds at the cut in the answer, and without one
its SOA in the authority section with the negative TTL. -/
theorem ds_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) (full : Dns.Message) (hfa : full.answer = L.an) (hfn : full.authority = L.ns)
    (hfr : full.rcode = rp'.rcode.val) (hfaa : full.header.aa = rp'.aa) :
    ∀ zd ∈ (dataOf MI s).zones, Dns.Run.DsAtCutRules zd.1 zd.2.1 zd.2.2 q full := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h), followedChain_nil qn⟩
  obtain ⟨W, L', hB', hout, hds⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  intro zd hzd qn' hqn' h43 hcl n han c hc hnc
  rw [hq, List.mem_singleton] at hqn'
  rw [hqn'] at h43 hcl han ⊢
  obtain ⟨-, -, htar, hqn, -, -⟩ := hout full hfa hfr hfaa
  rw [← hcl] at han
  obtain ⟨v, hv, hvn⟩ := answerName_visited hqn htar han
  exact hds.1 full hfa hfn hfr hfaa v hv h43 zd hzd hcl.symm c hc (eqv_trans' hvn hnc)

/-! ## A CNAME loop is not answered NOERROR -/

/-- RFC 1034 3.6.2 ("CNAME chains should be followed and CNAME loops
signalled as an error", `Dns.CnameLoopSignalledRecommended`): for a
completed walk from the question's name (`Follows` from `follow_follows`),
when the QTYPE is neither CNAME nor ANY and the answer holds a CNAME loop
from the question, the RCODE is not NOERROR. The walk answers SERVFAIL at
a name a CNAME of the answer owns; every other completing branch adds no
CNAME, and the followed CNAMEs then lead from the question's name through
names DNS tells apart. -/
theorem loop_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) :
    qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L.an →
      rp'.rcode ≠ responder.write.NOERROR := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h),
      followedChain_nil qn⟩
  obtain ⟨W, L', hB', -, -, hlp⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  exact hlp

end DnsResponderLookupChain

#print axioms DnsResponderLookupChain.exact_group
#print axioms DnsResponderLookupChain.walk
#print axioms DnsResponderLookupChain.exact_visits
#print axioms DnsResponderLookupChain.ds_group
#print axioms DnsResponderLookupChain.loop_group
