import DnsEngine.Effect.Responder.Store.ExistsAt
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Lemmas.Responder.Lookup.Referral.Rows
import DnsEngine.Lemmas.Responder.Lookup
import DnsEngine.Lemmas.Responder.Names.StrictlyBelow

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


variable {M Z R B O S X : Type}

/-! ## Names reached along the answer -/

theorem answerName_mono {qn : Dns.Question} {ans ans' : List Dns.RR} {cls : Fin (2 ^ 16)} {n : Dns.Name}
    (h : Dns.AnswerName qn ans cls n) (hs : ∀ x ∈ ans, x ∈ ans') : Dns.AnswerName qn ans' cls n := by
  induction h with
  | question n hn => exact .question n hn
  | cname r n hr hc ht hd _ h5 h255 ih => exact .cname r n (hs r hr) hc ht hd ih h5 h255
  | equiv m n _ he ih => exact .equiv m n ih he

/-- A CNAME `x` of the answer `ans`, of CLASS `cls`, whose target is `n`. -/
structure CnameTo (ans : List Dns.RR) (cls : Fin (2 ^ 16)) (n : Dns.Name) (x : Dns.RR) : Prop where
  mem : x ∈ ans
  rclass : x.rclass = cls
  kind : x.type.val = Dns.RRType.cname
  target : ∃ t, x.rdata = .cname t ∧ Dns.Name.Equiv t n

/-- How a name is reached along the answer: it is the question's name, or
the target of a CNAME of the answer when QTYPE is neither CNAME nor ANY. -/
inductive ReachedBy (qn : Dns.Question) (ans : List Dns.RR) (cls : Fin (2 ^ 16)) (n : Dns.Name) : Prop
  | question (eq : Dns.Name.Equiv n qn.qname)
  | cname (not_cname : qn.qtype.val ≠ Dns.RRType.cname) (not_any : qn.qtype.val ≠ Dns.RRType.any)
      (x : Dns.RR) (via : CnameTo ans cls n x)

/-- A reached name is the question's name or the target of a CNAME of the
answer (RFC 1034 4.3.2 step 3a), the latter only when QTYPE is neither CNAME
nor ANY. -/
theorem answerName_cases {qn : Dns.Question} {ans : List Dns.RR} {cls : Fin (2 ^ 16)} {n : Dns.Name}
    (h : Dns.AnswerName qn ans cls n) : ReachedBy qn ans cls n := by
  induction h with
  | question n hn => exact .question hn
  | cname r n hr hc ht hd _ h5 h255 ih =>
    exact .cname h5 h255 r { mem := hr, rclass := hc, kind := ht, target := ⟨n, hd, rfl⟩ }
  | equiv m n _ he ih =>
    cases ih with
    | question hm => exact .question (Eq.trans (Eq.symm he) hm)
    | cname h5 h255 x hx =>
      obtain ⟨t, hd, htm⟩ := hx.target
      exact .cname h5 h255 x
        { mem := hx.mem, rclass := hx.rclass, kind := hx.kind, target := ⟨t, hd, Eq.trans htm he⟩ }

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
structure NameRules (z : Dns.Zone) (cls : Fin (2 ^ 16)) (cfg : List Dns.RR) (qn : Dns.Question) (full : Dns.Message)
    (v : Dns.Name) (minimalAny : Bool := false) : Prop where
  exists_ne_nxdomain : z.NameExists cls cfg v →
    (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
      (¬ ∃ c ∈ cfg, c.rclass = cls ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∨
      Dns.BesideCnameAnswers cls cfg qn.qtype.val v) →
    full.rcode ≠ Dns.Rcode.nxDomain
  cname_copied : (full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain) →
    qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
    ∀ c ∈ cfg, c.rclass = cls → Dns.Name.Equiv c.name v → c.type.val = Dns.RRType.cname →
      ¬ Dns.BesideCnameAnswers cls cfg qn.qtype.val v →
      ∃ x ∈ full.answer, Dns.SameRR x c
  noerror_selected : full.rcode = Dns.Rcode.noError →
    (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
      (¬ ∃ c ∈ cfg, c.rclass = cls ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∨
      Dns.BesideCnameAnswers cls cfg qn.qtype.val v) →
    if minimalAny && qn.qtype.val == Dns.RRType.any then
      (∃ a ∈ cfg, a.rclass = cls ∧ Dns.Name.Equiv a.name v ∧
        Dns.QuestionSelectsType qn.qtype.val a.type.val) →
      ∃ t, (∃ a ∈ cfg, a.rclass = cls ∧ Dns.Name.Equiv a.name v ∧ a.type.val = t) ∧
        ∀ a ∈ cfg, a.rclass = cls → Dns.Name.Equiv a.name v → a.type.val = t →
          ∃ x ∈ full.answer, Dns.SameRR x a
    else
      ∀ a ∈ cfg, a.rclass = cls → Dns.Name.Equiv a.name v →
        Dns.QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ full.answer, Dns.SameRR x a
  beside_no_cname : (full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain) →
    Dns.BesideCnameAnswers cls cfg qn.qtype.val v →
    ∀ x ∈ full.answer, x.rclass = cls → Dns.Name.Equiv x.name v → x.type.val ≠ Dns.RRType.cname
  dname_part : DnamePart z cls cfg full qn v

theorem NameRules.of_full {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {qn : Dns.Question}
    {full : Dns.Message} {v : Dns.Name} (minimalAny : Bool) (hr : NameRules z cls cfg qn full v false) :
    NameRules z cls cfg qn full v minimalAny := by
  cases minimalAny with
  | false => exact hr
  | true =>
    refine { hr with noerror_selected := ?_ }
    intro hrc hpre
    have hfull := hr.noerror_selected hrc hpre
    by_cases hany : qn.qtype.val = Dns.RRType.any
    · simp only [Bool.true_and, beq_iff_eq, hany, ↓reduceIte]
      rintro ⟨a, ha, hal, han, _⟩
      refine ⟨a.type.val, ⟨a, ha, hal, han, rfl⟩, fun b hb hbl hbn hbt => ?_⟩
      exact hfull b hb hbl hbn (by rw [hany]; exact Or.inr (Or.inl rfl))
    · simp only [Bool.true_and, beq_iff_eq, hany, ↓reduceIte]
      exact hfull

theorem eqv_trans' {a b c : Dns.Name} (h1 : Dns.Name.Equiv a b) (h2 : Dns.Name.Equiv b c) :
    Dns.Name.Equiv a c := Eq.trans h1 h2

theorem nameRules_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {qn : Dns.Question}
    {full : Dns.Message} {v n : Dns.Name} {minimalAny : Bool}
    (h : Dns.Name.Equiv v n) (hr : NameRules z cls cfg qn full v minimalAny) :
    NameRules z cls cfg qn full n minimalAny := by
  have hs := eqv_symm h
  have h1 := hr.exists_ne_nxdomain; have h2 := hr.cname_copied; have h3 := hr.noerror_selected
  have hb4 := hr.beside_no_cname; have h4 := hr.dname_part
  refine {
    exists_ne_nxdomain := fun he hc => h1 (DnsResponderLookupNegative.nameExists_congr hs he) ?_
    cname_copied := fun hr h5 h255 c hc hcl hcn ht hnb =>
      h2 hr h5 h255 c hc hcl (eqv_trans' hcn hs) ht (fun hB => hnb (DnsResponderLookupNegative.beside_congr h hB))
    noerror_selected := fun hr hc => ?_
    beside_no_cname := fun hr hB x hx hxc hxn => hb4 hr (DnsResponderLookupNegative.beside_congr hs hB) x hx hxc (eqv_trans' hxn hs)
    dname_part := ?_
  }
  · rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · refine Or.inr (Or.inr (Or.inl fun hx => hc (DnsResponderSpec.cnameRow_exists_iff.mpr ?_)))
      obtain ⟨c, hcr⟩ := DnsResponderSpec.cnameRow_exists_iff.mp hx
      exact ⟨c, { mem := hcr.mem, rclass := hcr.rclass, owner := eqv_trans' hcr.owner h, type := hcr.type }⟩
    · exact Or.inr (Or.inr (Or.inr (DnsResponderLookupNegative.beside_congr hs hc)))
  · have hc' : qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
        (¬ ∃ c ∈ cfg, c.rclass = cls ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∨
        Dns.BesideCnameAnswers cls cfg qn.qtype.val v := by
      rcases hc with hc | hc | hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · refine Or.inr (Or.inr (Or.inl fun hx => hc (DnsResponderSpec.cnameRow_exists_iff.mpr ?_)))
        obtain ⟨c, hcr⟩ := DnsResponderSpec.cnameRow_exists_iff.mp hx
        exact ⟨c, { mem := hcr.mem, rclass := hcr.rclass, owner := eqv_trans' hcr.owner h, type := hcr.type }⟩
      · exact Or.inr (Or.inr (Or.inr (DnsResponderLookupNegative.beside_congr hs hc)))
    have h3' := h3 hr hc'
    split
    · rename_i hm
      simp only [hm, ↓reduceIte] at h3'
      rintro ⟨a, ha, hal, han, hsel⟩
      obtain ⟨t, ⟨a0, ha0, ha0l, ha0n, ha0t⟩, hall⟩ := h3' ⟨a, ha, hal, eqv_trans' han hs, hsel⟩
      exact ⟨t, ⟨a0, ha0, ha0l, eqv_trans' ha0n h, ha0t⟩,
        fun b hb hbl hbn hbt => hall b hb hbl (eqv_trans' hbn hs) hbt⟩
    · rename_i hm
      simp only [hm] at h3'
      intro a ha hal han hsel
      exact h3' a ha hal (eqv_trans' han hs) hsel
  · intro hne d hd hdc hdt hdo hnb hnq target htg
    have hvb : Dns.Name.AtOrBelow v d.name := below_congr hs (eqv_refl _) hnb
    have hvq : ¬ Dns.Name.Equiv v d.name := fun he => hnq (eqv_trans' hs he)
    obtain ⟨hyx, hred⟩ := subst_yx_congr (o := d.name) (t := target) h hvb hvq
    have hk := h4 (fun he => hne (DnsResponderLookupNegative.nameExists_congr h he)) d hd hdc hdt hdo hvb hvq
      target htg
    refine ⟨fun hy => hk.1 (hyx.mpr hy), fun n' hn' => ?_⟩
    obtain ⟨r, hr⟩ := hred.mpr ⟨n', hn'⟩
    have hrd := hk.2 r hr
    obtain ⟨c, hc⟩ := hrd.synth
    exact { rcode := hrd.rcode, aa := hrd.aa, dname_in := hrd.dname_in,
            synth := ⟨c, { mem := hc.mem, owner := eqv_trans' hc.owner h, synth := hc.synth, ttl := hc.ttl }⟩ }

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

/-- What the DNAME `d` with target `target` did to `v`: redirected it, with
`d` and the CNAME it makes for `v` in `A`. -/
structure DnameMoved (A : List Dns.RR) (v : Dns.Name) (d : Dns.RR) (target : Dns.Name) : Prop where
  redirected : ∃ r, v.dnameSubstitute d.name target = .redirected r
  dname_in : ∃ x ∈ A, Dns.SameRR x d
  synth : ∃ c, DnsResponderLookupExact.SynthIn A v d c

/-- Every DNAME of zone `zd` above `v` redirected `v`, its RR and the CNAME
it makes for `v` in the answer `A` (RFC 6672 3.2 step 3c). -/
def DnameDone (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (v : Dns.Name) (A : List Dns.RR) : Prop :=
  ∀ d ∈ zd.2.2, d.rclass = zd.2.1 → d.type.val = 39 → Dns.Name.AtOrBelow d.name zd.1.origin →
    Dns.Name.AtOrBelow v d.name → ¬ Dns.Name.Equiv v d.name →
    ∀ target, d.rdata = .fields [] [target] [] → DnameMoved A v d target


/-- `v` is an alias in zone `zd`: QTYPE is neither CNAME nor ANY, the zone
holds a CNAME at `v` and nothing beside it that answers, and every CNAME of
the zone at `v` is in `A`. -/
structure AliasIn (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (qn : Dns.Question) (A : List Dns.RR)
    (v : Dns.Name) : Prop where
  not_cname : qn.qtype.val ≠ Dns.RRType.cname
  not_any : qn.qtype.val ≠ Dns.RRType.any
  cname : ∃ c, DnsResponderSpec.CnameRow zd.2.1 zd.2.2 v c
  not_beside : ¬ Dns.BesideCnameAnswers zd.2.1 zd.2.2 qn.qtype.val v
  copied : ∀ c ∈ zd.2.2, c.rclass = zd.2.1 → Dns.Name.Equiv c.name v → c.type.val = Dns.RRType.cname →
    ∃ x ∈ A, Dns.SameRR x c

/-- How the lookup went on from `v` in zone `zd`: as an alias, or from a
name the zone does not hold, redirected by its DNAME if any. -/
inductive SettledIn (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (qn : Dns.Question) (A : List Dns.RR)
    (v : Dns.Name) : Prop
  | aliased (h : AliasIn zd qn A v)
  | absent (not_exists : ¬ zd.1.NameExists zd.2.1 zd.2.2 v) (dnames : DnameDone zd v A)

/-- A name the lookup went on from, with the answer `A` so far: in its zone,
an alias whose CNAMEs are all in `A` (QTYPE neither CNAME nor ANY), or a name
the zone does not hold, redirected by its DNAME if any. -/
def Settled (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q : Dns.Message) (qn : Dns.Question)
    (A : List Dns.RR) (v : Dns.Name) : Prop :=
  ∀ zd, InZ Zs q qn zd v → SettledIn zd qn A v

theorem settled_mono {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {q : Dns.Message} {qn : Dns.Question}
    {A A' : List Dns.RR} {v : Dns.Name} (h : Settled Zs q qn A v) (hA : ∀ x ∈ A, x ∈ A') :
    Settled Zs q qn A' v := by
  intro zd hz
  cases h zd hz with
  | aliased ha =>
    exact .aliased {
      not_cname := ha.not_cname, not_any := ha.not_any, cname := ha.cname,
      not_beside := ha.not_beside,
      copied := fun c hc hcl hn ht => let ⟨x, hx, hs⟩ := ha.copied c hc hcl hn ht; ⟨x, hA x hx, hs⟩ }
  | absent hne hdd =>
    refine .absent hne fun d hd hdc hdt hdo hvb hvq target htg => ?_
    have hm := hdd d hd hdc hdt hdo hvb hvq target htg
    obtain ⟨x, hx, hs⟩ := hm.dname_in
    obtain ⟨c, hc⟩ := hm.synth
    exact { redirected := hm.redirected, dname_in := ⟨x, hA x hx, hs⟩,
            synth := ⟨c, { mem := hA c hc.mem, owner := hc.owner, synth := hc.synth, ttl := hc.ttl }⟩ }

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
  obtain ⟨hzm, hcl, -⟩ := hin
  have hZ' := hZ zd hzm
  obtain ⟨z, cls, cfg⟩ := zd
  simp only at hcl hs hZ' ⊢
  subst hcl
  cases hs with
  | aliased ha =>
    have h5 := ha.not_cname; have h255 := ha.not_any; have hnb := ha.not_beside; have hcp := ha.copied
    have hpre : ¬ (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
        (¬ ∃ c ∈ cfg, c.rclass = qn.qclass ∧ Dns.Name.Equiv c.name v ∧ c.type.val = Dns.RRType.cname) ∨
        Dns.BesideCnameAnswers qn.qclass cfg qn.qtype.val v) := by
      rintro (h | h | h | h)
      · exact h5 h
      · exact h255 h
      · exact h (DnsResponderSpec.cnameRow_exists_iff.mpr ha.cname)
      · exact hnb h
    obtain ⟨c0, hc0⟩ := ha.cname
    refine {
      exists_ne_nxdomain := fun _ hp => absurd hp hpre
      cname_copied := fun _ _ _ c hc hcl hn ht _ => let ⟨x, hx, hs⟩ := hcp c hc hcl hn ht; ⟨x, hA x hx, hs⟩
      noerror_selected := fun _ hp => absurd hp hpre
      beside_no_cname := fun _ hB => absurd hB hnb
      dname_part := fun hne => ?_
    }
    exact absurd (DnsResponderSpec.nameExists_iff.mpr ⟨c0, {
      mem := hc0.mem, rclass := hc0.rclass,
      in_zone := (hZ' c0 hc0.mem).2, below := below_of_eqv hc0.owner }⟩) hne
  | absent hne hdd =>
    have hrow : ∀ a ∈ cfg, a.rclass = qn.qclass → Dns.Name.Equiv a.name v → False := fun a ha hal han =>
      hne (DnsResponderSpec.nameExists_iff.mpr ⟨a, {
        mem := ha, rclass := hal,
        in_zone := (hZ' a ha).2, below := below_of_eqv han }⟩)
    refine {
      exists_ne_nxdomain := fun he => absurd he hne
      cname_copied := fun _ _ _ c hc hcl hn _ _ => (hrow c hc hcl hn).elim
      noerror_selected := fun _ _ a ha hal han _ => (hrow a ha hal han).elim
      beside_no_cname := fun _ hB => by
        obtain ⟨a, har⟩ := (DnsResponderSpec.besideCnameAnswers_iff.mp hB).row
        exact (hrow a har.mem har.rclass har.owner).elim
      dname_part := ?_
    }
    intro _ d hd hdc hdt hdo hvb hvq target htg
    have hm := hdd d hd hdc hdt hdo hvb hvq target htg
    obtain ⟨r, hr⟩ := hm.redirected
    obtain ⟨x, hx, hxs⟩ := hm.dname_in
    obtain ⟨c, hc⟩ := hm.synth
    refine ⟨fun hy => (by rw [hr] at hy; cases hy), fun n' _ =>
      { rcode := hrc, aa := haa, dname_in := ⟨x, hA x hx, hxs⟩,
        synth := ⟨c, { mem := hA c hc.mem, owner := hc.owner, synth := hc.synth, ttl := hc.ttl }⟩ }⟩

/-! ## The zone rules from the visited names -/

/-- `Dns.ZoneWildcardRules` with the origin skipped for `parentDs`, from its
three parts at every reached name of the zone but that origin. -/
theorem zoneWildcardRules_of_parts' (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR)
    (q full : Dns.Message) (pd : Prop) (minimalAny : Bool := false)
    (hd : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      (z.Contains n ∧ ¬ (pd ∧ Dns.Name.Equiv n z.origin)) → DnamePart z cls configured full qn n)
    (ha : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      (z.Contains n ∧ ¬ (pd ∧ Dns.Name.Equiv n z.origin)) → AbsentPart z cls configured full qn n minimalAny)
    (he : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      (z.Contains n ∧ ¬ (pd ∧ Dns.Name.Equiv n z.origin)) → ExistsPart z cls configured full qn n) :
    Dns.ZoneWildcardRules z cls configured q full pd minimalAny := fun qn hqn hc n han hz =>
  ⟨DnsResponderLookupExact.dnamePart_iff.mp (hd qn hqn hc n han hz), ha qn hqn hc n han hz,
    he qn hqn hc n han hz⟩

/-- The zone rules of every served zone at every reached name, from what
holds at the visited names `V`: the question's name is visited, every CNAME
of the answer points at a visited name (QTYPE neither CNAME nor ANY),
`NameRules` holds at each visited name in its zone, every answer RR comes
from its zone (`ProvE`). With AA and the zone structure, this is
`Dns.ZoneAnswerComplete`; with `AbsentPart`, `Dns.ZoneWildcardRules`. -/
theorem rules_of_visits (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q full : Dns.Message)
    (qn : Dns.Question) (hq : q.question = [qn]) (hqcl : qn.qclass.val ≠ Dns.RRClass.any) (V : List Dns.Name)
    (minimalAny : Bool := false)
    (hqn : ∃ v ∈ V, Dns.Name.Equiv v qn.qname)
    (hcn : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ full.answer,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V, Dns.Name.Equiv v t)
    (hv : ∀ v ∈ V, ∀ zd, InZ Zs q qn zd v → NameRules zd.1 zd.2.1 zd.2.2 qn full v minimalAny)
    (hp : ∀ x ∈ full.answer, ProvE Zs q x)
    (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (hzd : zd ∈ Zs)
    (hstr : Dns.ZoneStructure zd.1 zd.2.1 zd.2.2)
    (haa : (full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨
      full.rcode = Dns.Rcode.yxDomain) →
      (∃ qn ∈ q.question, zd.1.Contains qn.qname ∧ qn.qclass = zd.2.1) → full.header.aa = true) :
    Dns.ZoneAnswerComplete zd.1 zd.2.1 zd.2.2 q full (Dns.Run.ParentDsAt Zs q zd) minimalAny ∧
    (∀ qn ∈ q.question, qn.qclass = zd.2.1 → ∀ n, Dns.AnswerName qn full.answer zd.2.1 n →
      (zd.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt Zs q zd ∧ Dns.Name.Equiv n zd.1.origin)) →
      DnamePart zd.1 zd.2.1 zd.2.2 full qn n ∧ ExistsPart zd.1 zd.2.1 zd.2.2 full qn n) := by
  have hrules : ∀ qn' ∈ q.question, (qn'.qclass = zd.2.1 ∨ qn'.qclass.val = Dns.RRClass.any) →
      ∀ n, Dns.AnswerName qn' full.answer zd.2.1 n →
      (zd.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt Zs q zd ∧ Dns.Name.Equiv n zd.1.origin)) →
      qn' = qn ∧ NameRules zd.1 zd.2.1 zd.2.2 qn full n minimalAny := by
    intro qn' hqn' hcl n han hz
    rw [hq, List.mem_singleton] at hqn'
    subst hqn'
    have hcl' : qn'.qclass = zd.2.1 := by
      rcases hcl with h | h
      · exact h
      · exact absurd h hqcl
    obtain ⟨v, hvV, hvn⟩ : ∃ v ∈ V, Dns.Name.Equiv v n := by
      cases answerName_cases han with
      | question hn =>
        obtain ⟨v, hv, hvq⟩ := hqn
        exact ⟨v, hv, eqv_trans' hvq (eqv_symm hn)⟩
      | cname h5 h255 x hx =>
        obtain ⟨t, hxd, htn⟩ := hx.target
        obtain ⟨v, hv, hvt⟩ := hcn h5 h255 x hx.mem (hx.rclass.trans hcl'.symm) hx.kind t hxd
        exact ⟨v, hv, eqv_trans' hvt htn⟩
    have hin : InZ Zs q qn' zd v :=
      ⟨hzd, hcl'.symm, DnsResponderLookupNegative.contains_congr (eqv_symm hvn) hz.1,
        fun ⟨hpd, ho⟩ => hz.2 ⟨hpd, eqv_trans' (eqv_symm hvn) ho⟩⟩
    exact ⟨rfl, nameRules_congr hvn (hv v hvV zd hin)⟩
  refine ⟨DnsResponderSpec.zoneAnswerComplete_iff.mpr
    { structure_ := hstr, aa := haa, not_nx := ?_, cname := ?_, complete := ?_, beside := ?_ }, ?_⟩
  · intro qn' hqn' hcl n han hz hex hpre
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' (Or.inl hcl) n han hz
    exact hr.exists_ne_nxdomain hex hpre
  · intro hrc qn' hqn' hcl h5 h255 n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' hcl n han hz
    exact hr.cname_copied hrc h5 h255
  · intro hrc qn' hqn' hcl n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' hcl n han hz
    exact hr.noerror_selected hrc
  · intro hrc qn' hqn' hcl n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' hcl n han hz
    exact hr.beside_no_cname hrc
  · intro qn' hqn' hcl n han hz
    obtain ⟨rfl, hr⟩ := hrules qn' hqn' (Or.inl hcl) n han hz
    refine ⟨hr.dname_part, fun hex => ⟨fun hpre => hr.exists_ne_nxdomain hex hpre, fun x hx hxn hxc => ?_⟩⟩
    exact hp x hx zd hzd hxc.symm (DnsResponderLookupNegative.contains_congr (eqv_symm hxn) hz.1)
      (fun ⟨hpd, ho⟩ => hz.2 ⟨hpd, eqv_trans' (eqv_symm hxn) ho⟩)
      (DnsResponderLookupNegative.nameExists_congr (eqv_symm hxn) hex)

/-! ## The zone of a visited name -/

section Store

variable (MI : responder.Memory M Z R B O S X)

/-- `cut_of`'s walk answers none: no cut so far, and no record row from `i`
on is a cut candidate. -/
theorem cut_of_walk_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (origin origin_len : Usize) (on : Dns.Name)
    (hon : NameAt (octetsOf MI s) s.octets_len.val origin.val origin_len.val on)
    {i : Usize} {acc : DnsEffect.Responder.Store.CutOf.Acc} {r : Option Usize}
    (hw : DnsEffect.Responder.Store.CutOf MI s z x a origin i acc r) (hr : r = none) :
    acc.best = none ∧ ∀ j, i.val ≤ j → ¬ CutCand MI s z on n j := by
  have hlen := recordRows_length MI hg
  induction hw with
  | done ge => exact ⟨hr, fun j hj ⟨hj', _⟩ => by omega⟩
  | @next i i1 acc acc' r lt move succ _ ih =>
    obtain ⟨hb1, hlater⟩ := ih hr
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i lt
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    have hrest : ¬ CutCand MI s z on n i.val → ∀ j, i.val ≤ j → ¬ CutCand MI s z on n j := by
      intro hnc j hj
      by_cases hji : j = i.val
      · subst hji; exact hnc
      · exact hlater j (by omega)
    match move with
    | .other (read := read) (cond := cond) .. =>
      rw [hrec, ok.injEq] at read
      subst read
      refine ⟨hb1, hrest ?_⟩
      rintro ⟨hj, y', hcc⟩
      exact cond (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hcc.zone_eq, hcc.kind_ns⟩)
    | .notCut (read := read) (octets := octets) (strict := strict) (below := below) (notBoth := notBoth) .. =>
      rw [hrec, ok.injEq] at read
      subst read
      rw [hoc, ok.injEq] at octets
      subst octets
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc oc oc _ origin y.name on _ _
        hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n y.name rest _ hv hy.owner.1 hx
        (drop_of_nameAt oc hov hy.owner)
      rw [hsb, ok.injEq] at strict
      subst strict
      rw [hbb, ok.injEq] at below
      subst below
      refine ⟨hb1, hrest ?_⟩
      rintro ⟨hj, y', hcc⟩
      have hy' := hcc.rr
      rw [hy.rr, Option.some.injEq] at hy'
      subst hy'
      exact notBoth (by simp [hsbv.mpr ⟨hcc.below_origin, hcc.ne_origin⟩, hbbv.mpr hcc.above_name])
    | .lower (notBetter := notBetter) .. =>
      simp only [DnsEffect.Responder.Store.CutOf.better, hb1] at notBetter
      cases notBetter
    | .higher .. => cases hb1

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
  obtain ⟨zr, hzr', hw⟩ := (DnsEffect.Responder.Store.cut_of_effect MI s z x a none).mp h
  rw [hzr, ok.injEq] at hzr'
  subst hzr'
  obtain ⟨-, hno⟩ := cut_of_walk_none MI hlaw hgw z x a n rest hv hx _ _ _
    (DnsResponderLookupNegative.origin_at MI hg z.val hzl') hw rfl
  intro c hc hnc
  obtain ⟨r, hR⟩ := (DnsResponderStore.cutsOf_source _ _).source c hc
  have hr := hR.mem; have hns := hR.ns; have hro := hR.below; have hrne := hR.ne_origin
  have hrc := hR.name_eq; subst hrc
  obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val r).mp hr
  have hk : ((recordRows MI s)[j]'hj).kind = responder.store.NS := by
    obtain ⟨hty, -⟩ := DnsResponderStore.rrOf_fields hjr
    rw [DnsResponderStore.kind_eq_iff, DnsResponderStore.NS_val]
    have := congrArg Fin.val hty
    rw [DnsResponderStore.fin16_val] at this
    rw [← this]; exact hns
  exact hno j (Nat.zero_le _) ⟨hj, r, {
      rr := hjr,
      zone_eq := UScalar.eq_of_val_eq hjz,
      kind_ns := hk,
      below_origin := hro,
      ne_origin := hrne,
      above_name := hnc }⟩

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
  obtain ⟨hbl, hcls, hbelow, -⟩ := hbs best rfl
  have hz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hbl
  refine ⟨hbl, ?_, hbelow, cut_of_none MI hlaw hg best hz x a n rest hv hx hbl hcut⟩
  show (fin16 _).val = _
  rw [DnsResponderStore.fin16_val, hcls]

/-- `ds_zone`'s walk over the zones answers `best`, or a zone with a cut row
`at_cut` says the name owns. -/
theorem ds_zone_walk_cases {s : responder.Server M Z R B O S X} {best a : Usize} {stage : Slice U8}
    {cls : U16} {outer z : Usize} (w : DnsEffect.Responder.Resolve.DsZone.Walk MI s best a stage cls outer z) :
    z = best ∨ ∃ cut, responder.store.Server.cut_of MI s z stage a = ok (some cut) ∧
      responder.resolve.Server.at_cut MI s cut a = ok true := by
  induction w with
  | done => exact Or.inl rfl
  | self _ _ _ _ ih => exact ih
  | other _ _ _ _ _ ih => exact ih
  | found _ _ del =>
    match del with
    | .cut (cutOf := cutOf) (atCut := atCut) .. => exact Or.inr ⟨_, cutOf, atCut⟩

/-- `ds_zone` answers from the closest zone, or, for a DS query, from a zone
with a cut at the name. -/
theorem ds_zone_cases (s : responder.Server M Z R B O S X) (best : Usize) (qtype : U16) (a z : Usize)
    (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) :
    z = best ∨ (qtype = responder.store.DS ∧ ∃ st cut,
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      responder.store.Server.cut_of MI s z st a = ok (some cut) ∧
      responder.resolve.Server.at_cut MI s cut a = ok true) := by
  match (DnsEffect.Responder.Resolve.ds_zone_effect MI s best qtype a z).mp h with
  | .notDs .. => exact Or.inl rfl
  | .notOrigin .. => exact Or.inl rfl
  | .walked (isDs := isDs) (view := view) (walk := walk) .. =>
    rcases ds_zone_walk_cases MI walk with hb | ⟨cut, hc, ha⟩
    · exact Or.inl hb
    · exact Or.inr ⟨isDs, _, cut, view, hc, ha⟩

/-- `exists_at` true: a row of the zone is owned by the name. -/
theorem exists_at_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.exists_at MI s z x a = ok true) :
    ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.Equiv y.name n := by
  obtain ⟨o, ho, hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z x a none n rest hv hx
  rw [DnsEffect.Responder.Store.exists_at_eq MI s z x a ho, ok.injEq] at h
  cases o with
  | none => cases h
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
  rw [DnsEffect.Responder.Store.exists_at_eq MI s z x a ho, ok.injEq] at h
  cases o with
  | some c => cases h
  | none => exact fun j hj y hy hz => hiff.mp rfl j hj y hy hz (fun kk hk => by cases hk)


end Store

end DnsResponderLookupChain
