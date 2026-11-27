import DnsSatisfiable
import DnsRoles
import DnsLiveness

/-!
# Machine-checked positive and negative witnesses for DNS RFC audit fixes

Every Critical (`CRIT-01`..`CRIT-08`) and Moderate (`MOD-01`..`MOD-09`) rule
updated from the Round 1 adversarial RFC audit (`dns-round1.md`) has both:
1. A **positive witness** proving a valid RFC scenario satisfies the updated
   spec (no deadlock / unsatisfiability); and
2. A **negative witness** proving a concrete RFC-violating scenario is rejected
   (no vacuity).
-/

namespace Dns.AuditWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode
  isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers
  Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk
  RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb
  RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-- A CNAME or ANY QTYPE is not a TYPE that may be beside a CNAME. -/
theorem not_beside_of {qt : Nat} (h : qt = RRType.cname ∨ qt = RRType.any) : ¬ BesideCnameType qt := by
  rcases h with rfl | rfl <;> decide

/-! ## CRIT-01: Existing names, ENTs, and wildcards must not return NXDOMAIN; wildcard CNAME synthesis -/

@[simp] def entLeafN : Name := nm ["a", "b", "ex"]
@[simp] def entMidN : Name := nm ["b", "ex"]
@[simp] def wcCnameOwnerN : Name := [wildcardLabel] ++ nm ["w", "ex"]
@[simp] def wcQueryN : Name := nm ["foo", "w", "ex"]
@[simp] def targetN : Name := nm ["t", "ex"]

@[simp] def entLeafA : RR := ⟨entLeafN, 1, 1, 300, .a 0xC000025A⟩
@[simp] def wcCnameRR : RR := ⟨wcCnameOwnerN, 5, 1, 300, .cname targetN⟩
@[simp] def targetA : RR := ⟨targetN, 1, 1, 300, .a 0xC0000263⟩
@[simp] def wcSynthCname : RR := ⟨wcQueryN, 5, 1, 300, .cname targetN⟩

@[simp] def auditZoneData : List RR :=
  [soaRR, ns1RR, nsA, wwwA, entLeafA, wcCnameRR, targetA]

@[simp] def entQ : Question := ⟨entMidN, 1, 1⟩
@[simp] def wcQ : Question := ⟨wcQueryN, 1, 1⟩
@[simp] def qEnt : Message := ⟨hdr 101 false 0 false false 0, [entQ], [], [], []⟩
@[simp] def rEntOk : Message := ⟨hdr 101 true 0 true false 0, [entQ], [], [soaSent], []⟩
@[simp] def rEntNx : Message := ⟨hdr 101 true 0 true false 3, [entQ], [], [soaSent], []⟩
@[simp] def rWwwNx : Message := ⟨hdr 1 true 0 true false 3, [wwwQ], [], [soaSent], []⟩
@[simp] def qWc : Message := ⟨hdr 102 false 0 false false 0, [wcQ], [], [], []⟩
@[simp] def rWcOk : Message := ⟨hdr 102 true 0 true false 0, [wcQ], [wcSynthCname], [], []⟩
@[simp] def rWcNx : Message := ⟨hdr 102 true 0 true false 3, [wcQ], [], [soaSent], []⟩
@[simp] def rWcMissingCname : Message := ⟨hdr 102 true 0 true false 0, [wcQ], [], [soaSent], []⟩

theorem auditZoneStructure : ZoneStructure zone 1 auditZoneData := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [auditZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [auditZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [auditZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [auditZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-- CRIT-01 positive: ENT `b.ex.` answered with NOERROR + empty answer satisfies
`ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem crit01_pos_ent :
    ZoneAnswerComplete zone 1 auditZoneData qEnt rEntOk ∧
    ZoneWildcardRules zone 1 auditZoneData qEnt rEntOk := by
  have hnc : ∀ c ∈ auditZoneData, c.type.val = RRType.cname → Name.Equiv c.name wcCnameOwnerN := by
    intro c hc ht
    simp [auditZoneData] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    rfl
  have hnd : ∀ d ∈ auditZoneData, d.type.val ≠ 39 := by decide
  constructor
  · refine ⟨auditZoneStructure, by decide, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ x hx _ _ => by cases hx⟩
    · intro qn hqn _ n han _ _ _; simp at hqn; subst hqn; decide
    · intro _ qn hqn _ _ _ n han _ c hc _ hcn hct _
      simp at hqn; subst hqn
      have heq := answerName_nil han
      have hwc := hnc c hc hct
      have h1 : Name.Equiv wcCnameOwnerN entMidN := hwc.symm.trans (hcn.trans heq)
      exact absurd h1 (by decide)
    · intro _ qn hqn _ n han _ _ a ha hac hanm _
      simp at hqn; subst hqn
      have heq := answerName_nil han
      have h1 : Name.Equiv a.name entMidN := hanm.trans heq
      simp [auditZoneData] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_nil han
    have hex : zone.NameExists 1 auditZoneData n := (nameExists_congr heq).mpr (by decide)
    exact ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx => by cases hx⟩⟩

/-- CRIT-01 negative: returning NXDOMAIN for existing `www.ex.` or ENT `b.ex.`
fails `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem crit01_neg_existing_and_ent :
    ¬ ZoneAnswerComplete zone 1 auditZoneData q1 rWwwNx ∧
    ¬ ZoneAnswerComplete zone 1 auditZoneData qEnt rEntNx ∧
    ¬ ZoneWildcardRules zone 1 auditZoneData qEnt rEntNx := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h.2.2.1 wwwQ (by simp) rfl wwwN (.question _ rfl) (by decide) (by decide)
      (Or.inr (Or.inr (by decide))) rfl
  · intro h
    exact h.2.2.1 entQ (by simp) rfl entMidN (.question _ rfl) (by decide) (by decide)
      (Or.inr (Or.inr (by decide))) rfl
  · intro h
    exact ((h entQ (by simp) rfl entMidN (.question _ rfl) (by decide)).2.2 (by decide)).1
      (Or.inr (Or.inr (by decide))) rfl

/-- CRIT-01 positive: wildcard CNAME `*.w.ex.` queried with `foo.w.ex. IN A`
synthesizing `foo.w.ex. CNAME t.ex.` (and returning `targetA` for `t.ex.`)
satisfies both `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
@[simp] def rWcOkFull : Message :=
  ⟨hdr 102 true 0 true false 0, [wcQ], [wcSynthCname, targetA], [], []⟩

theorem answerName_wc : ∀ n, AnswerName wcQ rWcOkFull.answer 1 n →
    Name.Equiv n wcQueryN ∨ Name.Equiv n targetN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rWcOkFull] at hr
    rcases hr with rfl | rfl
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

theorem crit01_pos_wildcard_cname :
    ZoneWildcardRules zone 1 auditZoneData qWc rWcOkFull := by
  have hnd : ∀ d ∈ auditZoneData, d.type.val ≠ 39 := by decide
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  rcases answerName_wc n han with heq | heq
  · refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
      fun _ _ => ⟨fun _ => by decide, ?_, fun _ _ _ hb => absurd hb.1 (by decide),
        fun _ _ h => absurd h (by decide), fun hno => absurd ?_ hno⟩,
      fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    · intro src hsrc _ a ha hcls hnm _ _
      obtain ⟨-, -, k, -, hkl, -, -, rfl, w, hw, -, -, hab⟩ := hsrc
      have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
      simp [auditZoneData] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; revert hmem; decide)
        | (have hnc : Name.canon n = Name.canon wcQueryN := heq
           have hdrop : ∀ m, (Name.canon n).drop m = (Name.canon wcQueryN).drop m := fun m => by rw [hnc]
           have hk : k = 1 := by
             have hlen : n.length = 3 := by
               have := congrArg List.length hnc; simpa [Name.canon] using this
             have hsub : List.IsSuffix (Name.canon (wildcardLabel :: n.drop k)) (Name.canon wcCnameOwnerN) := hab
             have hlen2 : (wildcardLabel :: n.drop k).length ≤ wcCnameOwnerN.length := by
               have := hsub.length_le; simpa [Name.canon] using this
             have hdrop_eq : (Name.canon n).drop k = Name.canon (n.drop k) := by
               simp [Name.canon, List.map_drop]
             match k with
             | 0 => exfalso; simp at hlen2; omega
             | 1 => rfl
             | 2 =>
               exfalso
               have h2 : Name.canon (n.drop 2) = Name.canon (wcQueryN.drop 2) := by
                 unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 2) hnc
               have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 2))
                   (Name.canon wcCnameOwnerN) := by
                 rw [← h2]; exact hsub
               revert hsub'; decide
             | 3 =>
               exfalso
               have h3 : Name.canon (n.drop 3) = Name.canon (wcQueryN.drop 3) := by
                 unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 3) hnc
               have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 3))
                   (Name.canon wcCnameOwnerN) := by
                 rw [← h3]; exact hsub
               revert hsub'; decide
             | k + 4 =>
               exfalso; have := hkl; omega
           subst hk
           have hdrop1 : Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) := by
             unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
           have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) wcCnameOwnerN := by
             show Name.canon (wildcardLabel :: n.drop 1) = Name.canon wcCnameOwnerN
             show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
             rw [hdrop1]; decide
           have hnm' : Name.Equiv a.name wcCnameOwnerN := hnm.trans hsrc_eq
           simp [auditZoneData] at ha
           rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
           all_goals first
             | (exfalso; revert hnm'; decide)
             | exact ⟨wcSynthCname, by simp, ⟨⟨heq.symm, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩)
    · have hnc : Name.canon n = Name.canon wcQueryN := heq
      have hlen : n.length = 3 := by
        have := congrArg List.length hnc; simpa [Name.canon] using this
      have hdrop1 : Name.Equiv (n.drop 1) (wcQueryN.drop 1) := by
        show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1)
        unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
      have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) wcCnameOwnerN := by
        show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
        rw [show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) from hdrop1]; decide
      refine ⟨wildcardLabel :: n.drop 1,
        ⟨by unfold Name.AtOrBelow; rw [hnc]; decide, fun c hc => by simp at hc⟩,
        fun h => absurd ((nameExists_congr heq).mp h) (by decide),
        1, by decide, by omega, (nameExists_congr hdrop1).mpr (by decide),
        fun j hj1 hj2 => by omega, rfl, (nameExists_congr hsrc_eq).mpr (by decide)⟩
  · have hex : zone.NameExists 1 auditZoneData n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx hxn _ => ?_⟩⟩
    simp [rWcOkFull] at hx
    rcases hx with rfl | rfl
    · exact absurd (hxn.trans heq) (by decide)
    · exact Or.inl ⟨targetA, by simp, sameRR_refl _⟩

/-- CRIT-01 negative: NXDOMAIN for a wildcard-matched name or omitting wildcard
CNAME synthesis on `QTYPE = A` both fail `ZoneWildcardRules`. -/
theorem crit01_neg_wildcard :
    ¬ ZoneWildcardRules zone 1 auditZoneData qWc rWcNx ∧
    ¬ ZoneWildcardRules zone 1 auditZoneData qWc rWcMissingCname := by
  have hwc : WildcardSource zone 1 auditZoneData wcQueryN wcCnameOwnerN := by
    refine ⟨by decide, by decide, 1, by decide, by decide, by decide, ?_, rfl,
      ⟨wcCnameRR, by simp, rfl, by decide, by decide⟩⟩
    intro j hj1 hj2
    have : j = 0 := by omega
    subst this; decide
  have hnd : ¬ zone.DnameMatch 1 auditZoneData wcQueryN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [auditZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := ((h wcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) hnd).2.2.2.1 wcCnameOwnerN hwc rfl (by decide) (by decide)
      wcCnameRR (by simp) rfl rfl rfl
    cases hx
  · intro h
    obtain ⟨x, hx, -⟩ := ((h wcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) hnd).2.1 wcCnameOwnerN hwc rfl wcCnameRR (by simp) rfl rfl (Or.inr rfl)
      (fun _ hb => absurd hb.1 (by decide))
    cases hx

/-! ## CRIT-02 / N2: DNAME redirection constrains names below a DNAME -/

@[simp] def dnameOwnerN : Name := nm ["d", "ex"]
@[simp] def dnameSubN : Name := nm ["a", "d", "ex"]
@[simp] def dnameSynthTargetN : Name := nm ["a", "t", "ex"]
@[simp] def dnameRR : RR := ⟨dnameOwnerN, 39, 1, 300, .fields [] [targetN] []⟩
@[simp] def dnameSynthCname : RR := ⟨dnameSubN, 5, 1, 300, .cname dnameSynthTargetN⟩
@[simp] def dnameTargetA : RR := ⟨dnameSynthTargetN, 1, 1, 300, .a 0xC0000277⟩
@[simp] def dnameZoneData : List RR := [soaRR, ns1RR, nsA, dnameRR, dnameTargetA]
@[simp] def dnameQ : Question := ⟨dnameSubN, 1, 1⟩
@[simp] def qDname : Message := ⟨hdr 103 false 0 false false 0, [dnameQ], [], [], []⟩
@[simp] def rDnameOk : Message :=
  ⟨hdr 103 true 0 true false 0, [dnameQ], [dnameRR, dnameSynthCname, dnameTargetA], [], []⟩
@[simp] def rAbsentNoErr : Message :=
  ⟨hdr 2 true 0 true false 0, [nxQ], [], [soaSent], []⟩

theorem answerName_dname : ∀ n, AnswerName dnameQ rDnameOk.answer 1 n →
    Name.Equiv n dnameSubN ∨ Name.Equiv n dnameSynthTargetN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rDnameOk] at hr
    rcases hr with rfl | rfl | rfl
    · simp at ht
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- CRIT-02 / N2 positive: DNAME redirection for `a.d.ex.` with `RCODE = NOERROR`,
copying `dnameRR`, synthesizing `dnameSynthCname`, and following the in-zone
target `a.t.ex.` satisfies `ZoneWildcardRules` through the REAL DNAME branch! -/
theorem crit02_pos_dname : ZoneWildcardRules zone 1 dnameZoneData qDname rDnameOk := by
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  rcases answerName_dname n han with heq | heq
  · have hdm : zone.DnameMatch 1 dnameZoneData n := by
      refine ⟨dnameRR, by simp, rfl, rfl, by decide, ?_, ?_⟩
      · unfold Name.AtOrBelow; rw [show Name.canon n = Name.canon dnameSubN from heq]; decide
      · intro h; exact absurd (heq.symm.trans h) (by decide)
    refine ⟨?_, fun _ hnd => absurd hdm hnd, fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    intro _ d hd _ hdt _ _ _ tgt htg
    simp [dnameZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at hdt
    simp at htg; subst htg
    have hsub : n.dnameSubstitute dnameOwnerN targetN = .redirected (n.take 1 ++ targetN) := by
      have hnc : Name.canon n = Name.canon dnameSubN := heq
      have hlen : n.length = 3 := by
        have := congrArg List.length hnc; simpa [Name.canon] using this
      rcases n with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · have hc : [Label.canon l0, Label.canon l1, Label.canon l2] = [[97], [100], [101, 120]] :=
          hnc.trans (by decide)
        simp only [List.cons.injEq] at hc
        obtain ⟨hl0, hl1, hl2, -⟩ := hc
        have hl0len : l0.length = 1 := by
          have := congrArg List.length hl0; simpa [Label.canon] using this
        have hd1 : Label.canon [100] = [100] := by decide
        have hd2 : Label.canon [101, 120] = [101, 120] := by decide
        simp [Name.dnameSubstitute, Name.dnameReplacement, dnameOwnerN, targetN, nm, asciiLabel,
          Name.wireLength, Name.canon, hl1, hl2, hd1, hd2, hl0len]
      · simp at hlen
    change (n.dnameSubstitute dnameOwnerN targetN = .yxdomain → _) ∧
      (∀ n', n.dnameSubstitute dnameOwnerN targetN = .redirected n' → _)
    rw [hsub]
    refine ⟨(fun h => by cases h), fun n' hn' => ?_⟩
    cases hn'
    have hn'eq : Name.Equiv dnameSynthTargetN (n.take 1 ++ targetN) := by
      have hnc : Name.canon n = Name.canon dnameSubN := heq
      have htake1 : Name.canon (n.take 1) = Name.canon (dnameSubN.take 1) := by
        unfold Name.canon; rw [List.map_take, List.map_take]; exact congrArg (List.take 1) hnc
      show Name.canon dnameSynthTargetN = Name.canon (n.take 1 ++ targetN)
      have happ : Name.canon (n.take 1 ++ targetN) = Name.canon (n.take 1) ++ Name.canon targetN :=
        List.map_append ..
      rw [happ, htake1]; decide
    refine ⟨Or.inl rfl, rfl, ⟨dnameRR, by simp, sameRR_refl _⟩,
      ⟨dnameSynthCname, by simp, heq.symm, ⟨rfl, rfl, rfl, targetN, dnameSynthTargetN, rfl, rfl,
        dnameSynthTargetN, by decide, rfl⟩, rfl⟩⟩
  · have hex : zone.NameExists 1 dnameZoneData n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx hxn _ => ?_⟩⟩
    simp [rDnameOk] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd (hxn.trans heq) (by decide)
    · exact absurd (hxn.trans heq) (by decide)
    · exact Or.inl ⟨dnameTargetA, by simp, sameRR_refl _⟩

/-- CRIT-02 negative: non-DNAME absent name `nx.ex.` returning `NOERROR` still
fails `ZoneWildcardRules`. -/
theorem crit02_neg_absent_noerr : ¬ ZoneWildcardRules zone 1 configured q2 rAbsentNoErr := by
  intro h
  have hnd : ¬ zone.DnameMatch 1 configured nxN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [configured] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  have hnx := ((h nxQ (by simp) rfl nxN (.question _ rfl) (by decide)).2.1 (by decide) hnd).2.2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-! ## CRIT-03: Empty Non-Terminal (ENT) wildcard source of synthesis -/

@[simp] def entWcLeafN : Name := nm ["sub"] ++ [wildcardLabel] ++ nm ["ex"]
@[simp] def entWcSrcN : Name := [wildcardLabel] ++ nm ["ex"]
@[simp] def entWcQueryN : Name := nm ["foo", "ex"]
@[simp] def entWcLeafA : RR := ⟨entWcLeafN, 1, 1, 300, .a 0xC0000201⟩
@[simp] def entWcZoneData : List RR := [soaRR, ns1RR, nsA, entWcLeafA]
@[simp] def entWcQ : Question := ⟨entWcQueryN, 1, 1⟩
@[simp] def qEntWc : Message := ⟨hdr 104 false 0 false false 0, [entWcQ], [], [], []⟩
@[simp] def rEntWcNoData : Message := ⟨hdr 104 true 0 true false 0, [entWcQ], [], [soaSent], []⟩
@[simp] def rEntWcNx : Message := ⟨hdr 104 true 0 true false 3, [entWcQ], [], [soaSent], []⟩

theorem entWc_source : WildcardSource zone 1 entWcZoneData entWcQueryN entWcSrcN := by
  refine ⟨by decide, by decide, 1, by decide, by decide, by decide, ?_, rfl,
    ⟨entWcLeafA, by simp, rfl, by decide, by decide⟩⟩
  intro j hj1 hj2
  have : j = 0 := by omega
  subst this; decide

/-- CRIT-03 positive: ENT wildcard `*.ex.` (from `sub.*.ex.`) answered with
NOERROR (NODATA) satisfies `ZoneWildcardRules`. -/
theorem crit03_pos_ent_wildcard : ZoneWildcardRules zone 1 entWcZoneData qEntWc rEntWcNoData := by
  have hnd : ∀ d ∈ entWcZoneData, d.type.val ≠ 39 := by decide
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  have heq := answerName_nil han
  have hnc : Name.canon n = Name.canon entWcQueryN := heq
  have hlen : n.length = 2 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  have hdrop1 : Name.Equiv (n.drop 1) (entWcQueryN.drop 1) := by
    show Name.canon (n.drop 1) = Name.canon (entWcQueryN.drop 1)
    unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
  have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) entWcSrcN := by
    show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon entWcSrcN
    rw [show Name.canon (n.drop 1) = Name.canon (entWcQueryN.drop 1) from hdrop1]; decide
  have hwcN : WildcardSource zone 1 entWcZoneData n (wildcardLabel :: n.drop 1) :=
    ⟨⟨by unfold Name.AtOrBelow; rw [hnc]; decide, fun c hc => by simp at hc⟩,
      fun h => absurd ((nameExists_congr heq).mp h) (by decide),
      1, by decide, by omega, (nameExists_congr hdrop1).mpr (by decide),
      fun j hj1 hj2 => by omega, rfl, (nameExists_congr hsrc_eq).mpr (by decide)⟩
  refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
    fun _ _ => ⟨fun _ => by decide, ?_, fun _ _ _ hb => absurd hb.1 (by decide),
      fun _ _ h => absurd h (by decide), fun hno => absurd ⟨_, hwcN⟩ hno⟩,
    fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
  intro src hsrc _ a ha _ hnm _ _
  obtain ⟨-, -, k, hk0, hkl, -, -, rfl, w, hw, -, -, hab⟩ := hsrc
  have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
  simp [entWcZoneData] at hw
  rcases hw with rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; revert hmem; decide)
    | (have hk : k = 1 := by
         match k with
         | 0 => omega
         | 1 => rfl
         | 2 =>
           exfalso
           have hdrop2 : Name.canon (n.drop 2) = [] := by simp [List.drop_eq_nil_of_le (by omega : n.length ≤ 2), Name.canon]
           have hsub' : List.IsSuffix [Label.canon wildcardLabel] (Name.canon entWcLeafN) := by
             have h1 : Label.canon wildcardLabel :: Name.canon (n.drop 2) = [Label.canon wildcardLabel] := by rw [hdrop2]
             rw [← h1]; exact hab
           revert hsub'; decide
         | k + 3 => omega
       subst hk
       have hnm' : Name.Equiv a.name entWcSrcN := hnm.trans hsrc_eq
       simp [entWcZoneData] at ha
       rcases ha with rfl | rfl | rfl | rfl <;> exfalso <;> revert hnm' <;> decide)

/-- CRIT-03 negative: returning NXDOMAIN when an ENT wildcard matches fails
`ZoneWildcardRules`. -/
theorem crit03_neg_ent_wildcard_nx : ¬ ZoneWildcardRules zone 1 entWcZoneData qEntWc rEntWcNx := by
  intro h
  have hnd : ¬ zone.DnameMatch 1 entWcZoneData entWcQueryN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [entWcZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp at ht
  exact ((h entWcQ (by simp) rfl entWcQueryN (.question _ rfl) (by decide)).2.1
    (by decide) hnd).1 ⟨entWcSrcN, entWc_source, Or.inr (Or.inr (by decide))⟩ rfl

/-! ## CRIT-04: `ResolverResponseMatches` requires `QR=0` query and `QR=1` response -/

/-- CRIT-04 positive: normal query (`QR=0`) and response (`QR=1`) match. -/
theorem crit04_pos_qr :
    ResolverResponseMatches (client 40000) server server (client 40000) q1 r1 := by
  unfold ResolverResponseMatches; decide

/-- CRIT-04 negative: a reflected query (`QR=0`) with matching 4-tuple, ID, and
question is rejected by `ResolverResponseMatches`. -/
theorem crit04_neg_reflected_query :
    ¬ ResolverResponseMatches (client 40000) server server (client 40000) q1
      { r1 with header := { r1.header with qr := false } } := by
  intro h
  exact absurd h.2.1 (by decide)

/-! ## CRIT-05: DNSSEC authority records required when `DO=1` (enabling `TC=1`) -/

@[simp] def qNxDo1 : Message :=
  ⟨hdr 105 false 0 false false 0, [nxQ], [], [], [.opt ⟨512, 0, 0, true, 0, []⟩]⟩
@[simp] def qNxDo0 : Message :=
  ⟨hdr 105 false 0 false false 0, [nxQ], [], [], [.opt ⟨512, 0, 0, false, 0, []⟩]⟩
@[simp] def sampleNsec : RR := ⟨exN, 47, 1, 300, .fields [] [wwwN] [0, 1, 0x40]⟩
@[simp] def fullNxSigned : Message :=
  ⟨hdr 105 true 0 true false 3, [nxQ], [], [soaSent, sampleNsec], [.opt ⟨512, 0, 0, true, 0, []⟩]⟩

/-- CRIT-05 positive: when `DO=1`, an `NSEC` RR in the authority section of an
NXDOMAIN response satisfies `AuthorityRequired`, permitting `TC=1` truncation. -/
theorem crit05_pos_dnssec_authority : AuthorityRequired qNxDo1 fullNxSigned sampleNsec :=
  Or.inl ⟨Or.inr ⟨by decide, by decide⟩, Or.inl (by decide)⟩

/-- CRIT-05 negative: when `DO=0`, `NSEC` does not satisfy `AuthorityRequired`. -/
theorem crit05_neg_no_do : ¬ AuthorityRequired qNxDo0 fullNxSigned sampleNsec := by
  rintro (⟨h | ⟨hdo, -⟩, -⟩ | ⟨ht, -⟩)
  · exact absurd h (by decide)
  · exact absurd hdo (by decide)
  · exact absurd ht (by decide)

/-! ## CRIT-06: RFC 9619 `QDCOUNT > 1` requires `FORMERR` even without EDNS -/

@[simp] def qMultiNoEdns : Message :=
  ⟨hdr 106 false 0 false false 0, [wwwQ, nxQ], [], [], []⟩
@[simp] def rMultiFormErr : Message :=
  ⟨hdr 106 true 0 false false 1, [], [], [], []⟩
@[simp] def rMultiNoErr : Message :=
  ⟨hdr 106 true 0 false false 0, [], [], [], []⟩

theorem sr_rMultiFormErr : SenderRules rMultiFormErr := by sender_rules

/-- CRIT-06 positive: non-EDNS query with `QDCOUNT = 2` answered with `FORMERR`
satisfies `ResponseTo`. -/
theorem crit06_pos_non_edns_formerr : ResponseTo qMultiNoEdns rMultiFormErr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rMultiFormErr⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

/-- CRIT-06 negative: non-EDNS query with `QDCOUNT = 2` answered with `NOERROR`
fails `ResponseTo`, and staying silent fails `ServedOk`. -/
theorem crit06_neg_non_edns_noerr_and_silent :
    ¬ ResponseTo qMultiNoEdns rMultiNoErr ∧
    ¬ ServedOk responder ⟨.udp, other, server, b qMultiNoEdns, none, false⟩ := by
  constructor
  · intro h
    have hfe := h.2.2.2.2.2.2.1 (by decide)
    exact absurd hfe (by decide)
  · intro h
    have hd : decodeWith true (b qMultiNoEdns) = .ok qMultiNoEdns := of_okIs (by decide +kernel)
    have hsome := h.2.2.1 (fun _ hc => by cases hc) qMultiNoEdns hd rfl (by decide)
    cases hsome

/-! ## CRIT-07: `NegativeCacheServes` respects local TTL capping (`≤ e.expires - now`) -/

@[simp] def soaBigTtl : RR := { soaRR with ttlRaw := 86400 }
@[simp] def negCapped : NegativeEntry := ⟨nxN, 1, .nameError, soaBigTtl, [], [], 0, 3600⟩
@[simp] def rCappedOk : Message :=
  ⟨hdr 107 true 0 false false 3, [subQ], [], [{ soaBigTtl with ttlRaw := 100 }], []⟩
@[simp] def rCappedTooHigh : Message :=
  ⟨hdr 107 true 0 false false 3, [subQ], [], [{ soaBigTtl with ttlRaw := 101 }], []⟩

/-- CRIT-07 positive: serving a capped negative cache entry (`expires = 3600`)
at `now = 3500` with SOA TTL `100` satisfies `NegativeCacheServes`. -/
theorem crit07_pos_capped : NegativeCacheServes 3500 [negCapped] negCapped q11 rCappedOk := by
  refine ⟨List.mem_singleton_self _, by decide, by simp, ?_, rfl,
    ⟨{ soaBigTtl with ttlRaw := 100 }, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩,
      by decide⟩,
    fun h => by simp [Message.dnssecOk] at h, fun _ _ y hy => by simp at hy; subst hy; decide⟩
  intro qn hqn; simp at hqn; subst hqn
  exact ⟨rfl, show Name.AtOrBelow subN nxN by decide⟩

/-- CRIT-07 negative: serving SOA TTL `101` past remaining lifetime `100` fails
`NegativeCacheServes`. -/
theorem crit07_neg_exceeds_cap :
    ¬ NegativeCacheServes 3500 [negCapped] negCapped q11 rCappedTooHigh := by
  intro h
  obtain ⟨s, hs, -, hle⟩ := h.2.2.2.2.2.1
  simp at hs; subst hs
  exact absurd hle (by decide)

/-! ## CRIT-08: `LookupOk` binds `l.result` to `l.usedReply` and rejects empty lookups -/

/-- CRIT-08 positive: `l1` with matching `.data [wwwA]` satisfies `LookupOk`. -/
theorem crit08_pos_lookup : LookupOk requestor l1 := lookup_l1

/-- CRIT-08 negative: returning `.nameError` for a `NOERROR` answer or doing
nothing (`log = []`, `result = none`) both fail `LookupOk`. -/
theorem crit08_neg_inverted_and_empty :
    ¬ LookupOk requestor { l1 with result := some .nameError } ∧
    ¬ LookupOk requestor ⟨wwwQ, [], none, none, 0, ([], []), ([], []), 0, [], none, 0, false⟩ := by
  constructor
  · intro h
    have ha : ({ l1 with result := some .nameError } : Lookup).Answers true 1 0 q1 r1 :=
      answers_of (by decide +kernel)
    obtain ⟨res, hres, hgen⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 q1 r1 rfl ha
    cases hres
    obtain ⟨rs, hne, -⟩ := (hgen.2.2 rfl).1 ⟨wwwA, by simp, ⟨.question _ rfl, Or.inr rfl, Or.inl rfl⟩⟩
    cases hne
  · intro h
    rcases h.2.2.2.2.2.2.2.2.2.2.2.2.1 with ht | hr
    · exact absurd ht (by decide)
    · cases hr

/-! ## MOD-01: UDP size & AD rules on `FORMERR` in `ServedOk` / `NonEdnsServedOk` -/

@[simp] def r3WithAd : Message :=
  { r3 with header := { r3.header with z := 2 } }

/-- MOD-01 positive: compliant `FORMERR` replies (`s3` and `t2`) satisfy
`ServedOk` and `NonEdnsServedOk`. -/
theorem mod01_pos_formerr :
    ServedOk responder s3 ∧ NonEdnsServedOk Roles.plainResponder Roles.t2 :=
  ⟨served_s3, Roles.served_t2⟩

/-- MOD-01 negative: an oversized (>512 B) UDP `FORMERR` reply fails both
`ServedOk` and `NonEdnsServedOk`. -/
theorem mod01_neg_oversized_formerr :
    ¬ ServedOk responder { s3 with reply := some (server, other, List.replicate 600 0) } ∧
    ¬ NonEdnsServedOk Roles.plainResponder
        { Roles.t2 with reply := some (Roles.server3, other, List.replicate 600 0) } := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := decT_q3
    obtain ⟨-, -, -, hfe, -⟩ := h.2.2.2 server other (List.replicate 600 0) rfl
    obtain ⟨r, -, -, -, -, hlen, -⟩ := hfe e he
    have hrec : recoveredOpt true (b q3) = none := recOpt_q3
    change (List.replicate 600 (0 : UInt8)).length ≤
      match recoveredOpt true (b q3) with | some o => max 512 o.udpPayloadSize.val | none => 512 at hlen
    rw [hrec] at hlen
    exact absurd hlen (by decide)
  · intro h
    obtain ⟨-, -, -, hfe, -⟩ := h.2.2 Roles.server3 other (List.replicate 600 0) rfl
    obtain ⟨r, -, -, -, hlen, -⟩ := hfe (by rw [show Roles.plainResponder.opq = false from rfl,
      show Roles.t2.query = b q3 from rfl, Roles.count_q3']; decide)
    change (List.replicate 600 (0 : UInt8)).length ≤ 512 at hlen
    exact absurd hlen (by decide)

/-! ## MOD-02: Class-specific `rdataFormat` & `SenderRules` for PX/SRV/SVCB/HTTPS -/

@[simp] def chHttpsRR : RR := ⟨wwwN, 65, 3, 60, .unknown [0x42]⟩
@[simp] def inBadSrvRR : RR := ⟨wwwN, 33, 1, 60, .unknown [0x42]⟩
@[simp] def chHttpsMsg : Message := ⟨hdr 108 true 0 true false 0, [wwwQ], [chHttpsRR], [], []⟩
@[simp] def inBadSrvMsg : Message := ⟨hdr 108 true 0 true false 0, [wwwQ], [inBadSrvRR], [], []⟩

/-- MOD-02 positive: non-IN `HTTPS` (65, CH) is treated as `.unknown` and
permitted by `SenderRules`. -/
theorem mod02_pos_non_in_unknown :
    rdataFormat 65 3 = .unknown ∧ rdataFormat 33 3 = .unknown ∧
    rdataFormat 26 3 = .unknown ∧ SenderRules chHttpsMsg :=
  ⟨rfl, rfl, rfl, by sender_rules⟩

/-- MOD-02 negative: IN `HTTPS` is `.svcb` (not `.unknown`), and malformed IN
`SRV` fails `SenderRules`. -/
theorem mod02_neg_in_srv_and_https :
    rdataFormat 65 1 = .svcb ∧ ¬ SenderRules inBadSrvMsg := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨fixed, n, hfd, -⟩ := h.2.2.2.2.1 inBadSrvRR (by simp) rfl rfl
  cases hfd

/-! ## MOD-03: TSIG (`CLASS=ANY, TTL=0, additional only, Error=0 in query, NOTAUTH=9`), CAA flags, NSEC pseudo-types -/

@[simp] def validTsigRR : RR :=
  ⟨wwwN, 250, 255, 0, .fields [] [wwwN]
    [0, 0, 0, 0, 0, 1, 0, 300 % 256, 0, 0, 0, 1, 0, 0, 0, 0]⟩
@[simp] def badTsigQueryRR : RR :=
  ⟨wwwN, 250, 255, 0, .fields [] [wwwN]
    [0, 0, 0, 0, 0, 1, 0, 300 % 256, 0, 0, 0, 1, 0, 16, 0, 0]⟩
@[simp] def notAuthTsigResp : Message :=
  ⟨hdr 109 true 0 false false 9, [wwwQ], [], [], [.rr validTsigRR]⟩
@[simp] def tsigInAnswerResp : Message :=
  ⟨hdr 109 true 0 false false 0, [wwwQ], [validTsigRR], [], []⟩
@[simp] def badCaaResp : Message :=
  ⟨hdr 109 true 0 true false 0, [wwwQ],
    [⟨wwwN, 257, 1, 60, .fields [1] [] [5, 105, 115, 115, 117, 101]⟩], [], []⟩
@[simp] def badNsecResp : Message :=
  ⟨hdr 109 true 0 true false 0, [wwwQ],
    [⟨wwwN, 47, 1, 60, .fields [] [exN] [0, 6, 0, 0, 0, 0, 0, 0x40]⟩], [], []⟩
@[simp] def badTsigQuery : Message :=
  ⟨hdr 109 false 0 false false 0, [wwwQ], [], [], [.rr badTsigQueryRR]⟩

/-- MOD-03 positive: a TSIG response with `RCODE = NOTAUTH (9)` and valid
additional `TSIG` (`CLASS = ANY`, `TTL = 0`) satisfies `SenderRules`. -/
theorem mod03_pos_notauth_tsig : SenderRules notAuthTsigResp := by
  refine ⟨by decide, Or.inr (Or.inl ⟨rfl, by decide⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    tail_of_dropLast _ _ (by decide), ?_⟩
  all_goals simp +decide

/-- MOD-03 negative: TSIG in Answer fails `SenderRules`, CAA with reserved flag
bit set and NSEC with pseudo-type OPT (41) bit set fail `RDataOnLoad` (N17),
and query TSIG with nonzero Error fails `QuerySenderRules`. -/
theorem mod03_neg_tsig_caa_nsec :
    ¬ SenderRules tsigInAnswerResp ∧
    ¬ RDataOnLoad ⟨wwwN, 257, 1, 60, .fields [1, 5, 105, 115, 115, 117, 101] [] [97]⟩ ∧
    ¬ RDataOnLoad ⟨wwwN, 47, 1, 60, .fields [] [exN] [0, 6, 0, 0, 0, 0, 0x02, 0x40]⟩ ∧
    ¬ QuerySenderRules badTsigQuery := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro h; exact h.2.2.2.2.2.2.2.1 validTsigRR (by simp) rfl
  · intro h
    have herr := h.2.2.2.2 badTsigQueryRR (by simp) rfl _ _ _ rfl
    exact absurd herr (by decide)

/-! ## MOD-04: `AaCovers` out-of-bailiwick guard & `CacheUpdate` RRSIG (46) guard -/

@[simp] def bankRR : RR := ⟨nm ["bank", "com"], 1, 1, 300, .a 0x06060606⟩
@[simp] def poisonedResp : Message :=
  ⟨hdr 110 true 0 true false 0, [wwwQ], [bankRR, wwwA], [], []⟩
@[simp] def iqueryResp : Message :=
  ⟨hdr 110 true 1 true false 0, [], [wwwA], [], []⟩
@[simp] def rrsigRR : RR := ⟨wwwN, 46, 1, 300, .unknown [1, 2, 3]⟩
@[simp] def respAuthRrsig : Message :=
  ⟨hdr 110 true 0 true false 0, [wwwQ], [], [rrsigRR], []⟩
@[simp] def badRrsigEntry : CacheEntry := ⟨rrsigRR, .authAuthority, true, 1300⟩

/-- MOD-04 positive: `AaCovers` covers the queried name in standard queries and
the first answer owner when `question = []`. -/
theorem mod04_pos_aa_covers : AaCovers poisonedResp wwwA ∧ AaCovers iqueryResp wwwA := by
  exact ⟨⟨rfl, by simp, by simp [Name.Equiv]⟩, ⟨rfl, by simp, by simp [Name.Equiv]⟩⟩

/-- MOD-04 negative: an out-of-bailiwick record placed first in `answer` when
`question ≠ []` is NOT covered by `AaCovers`, and caching an authority `RRSIG`
(type 46) as `answerable = true` fails `CacheUpdate`. -/
theorem mod04_neg_bailiwick_and_rrsig :
    ¬ AaCovers poisonedResp bankRR ∧
    ¬ CacheUpdate false 1000 [] respAuthRrsig [badRrsigEntry] := by
  constructor
  · intro h
    obtain ⟨-, -, hq⟩ := h
    simp [poisonedResp] at hq
    exact absurd hq (by decide)
  · intro h
    have hsig := h.2.2.2.2.2.2.2.2.2 badRrsigEntry (by simp) rfl (Or.inr rfl)
    rcases hsig with ⟨o, ho, -⟩ | ⟨r, hr, -⟩
    · simp at ho
    · cases hr

/-! ## MOD-05: `NegativeSoaTtl` clamps `SOA.MINIMUM` MSB=1 to 0 -/

@[simp] def soaMsbMin : RR :=
  ⟨exN, 6, 1, 3600, .soa nsN hostmasterN 1 3600 600 86400 ⟨2 ^ 31 + 60, by decide⟩⟩
@[simp] def rMsbZero : Message :=
  ⟨hdr 2 true 0 true false 3, [nxQ], [], [{ soaMsbMin with ttlRaw := 0 }], []⟩
@[simp] def rMsbUnclamped : Message :=
  ⟨hdr 2 true 0 true false 3, [nxQ], [], [{ soaMsbMin with ttlRaw := 3600 }], []⟩

/-- MOD-05 positive: SOA with `MINIMUM` MSB=1 sent with TTL 0 satisfies `NegativeSoaTtl`. -/
theorem mod05_pos_msb_clamped : NegativeSoaTtl zone [soaMsbMin] q2 rMsbZero := by
  intro source hs _ _ _ _
  simp at hs; subst hs
  exact ⟨_, _, _, _, _, _, _, rfl, { soaMsbMin with ttlRaw := 0 }, by simp,
    ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩, by decide⟩

/-- MOD-05 negative: sending unclamped TTL 3600 when `SOA.MINIMUM` has MSB=1
fails `NegativeSoaTtl`. -/
theorem mod05_neg_msb_unclamped : ¬ NegativeSoaTtl zone [soaMsbMin] q2 rMsbUnclamped := by
  intro h
  obtain ⟨mn, rn, s, rf, rt, ex, mi, hso, sent, hsent, -, httl⟩ :=
    h soaMsbMin (by simp) rfl rfl (Or.inl rfl)
      ⟨nxQ, by simp, Or.inl rfl, nxN, .question _ rfl, by decide, fun ⟨c, hc, _⟩ => by cases hc⟩
  cases hso
  simp at hsent; subst hsent
  exact absurd httl (by decide)

/-! ## MOD-06: `ResponseTo` checks `q.header.qr = false`; `FormErrReply` preserves recovered `DO` -/

/-- Malformed query bytes: 1 question (`www.ex. A`), 0 answer, 0 authority, 2 additional:
first additional is a valid OPT with `DO = 1` (`0x8000`), second additional is truncated `[0]`. -/
def badQueryWithDo1 : Bytes :=
  [0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1,
   0, 0, 41, 4, 208, 0, 0, 128, 0, 0, 0,
   0]

@[simp] def rFormErrDo1 : Message :=
  ⟨hdr 7 true 0 false false 1, [wwwQ], [], [], [.opt ⟨1232, 0, 0, true, 0, []⟩]⟩
@[simp] def rFormErrDo0 : Message :=
  ⟨hdr 7 true 0 false false 1, [wwwQ], [], [], [.opt ⟨1232, 0, 0, false, 0, []⟩]⟩

theorem sr_rFormErrDo1 : SenderRules rFormErrDo1 := by sender_rules

/-- MOD-06 positive: `ResponseTo` accepts `QR=0` query (`rt_q1_r1`), and
`FormErrReply` accepts a reply that copies recovered `DO=1`. -/
theorem mod06_pos_qr_and_do :
    ResponseTo q1 r1 ∧ FormErrReply false badQueryWithDo1 rFormErrDo1 := by
  refine ⟨rt_q1_r1, by decide +kernel, by decide +kernel,
    of_isError (by decide +kernel), rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, ?_, ?_, ?_, ?_, sr_rFormErrDo1⟩
  · intro qs hqs
    have hrq : receivedQuestions badQueryWithDo1 = some [wwwQ] := by decide +kernel
    rw [hrq] at hqs; cases hqs; exact Or.inl (by decide)
  · intro _; exact ⟨⟨1232, 0, 0, true, 0, []⟩, by simp, rfl⟩
  · intro qo hqo
    have hro : recoveredOpt false badQueryWithDo1 = some ⟨1232, 0, 0, true, 0, []⟩ := by
      decide +kernel
    rw [hro] at hqo; cases hqo
    exact ⟨⟨1232, 0, 0, true, 0, []⟩, by simp, rfl⟩
  · intro hc
    have hsc : (optScan false badQueryWithDo1).count = 1 := by decide +kernel
    rw [hsc] at hc; cases hc

/-- MOD-06 negative: `ResponseTo` rejects `q.header.qr = true`, and
`FormErrReply` rejects clearing `DO=0` when the query carried a recoverable `DO=1` OPT. -/
theorem mod06_neg_qr_and_do :
    ¬ ResponseTo { q1 with header := { q1.header with qr := true } } r1 ∧
    ¬ FormErrReply false badQueryWithDo1 rFormErrDo0 := by
  constructor
  · intro h; exact absurd h.1 (by decide)
  · intro h
    have hro : recoveredOpt false badQueryWithDo1 = some ⟨1232, 0, 0, true, 0, []⟩ := by
      decide +kernel
    obtain ⟨ro, hro', hdo⟩ := h.2.2.2.2.2.2.2.2.2.2.1 _ hro
    simp at hro'; subst hro'
    exact absurd hdo (by decide)

/-! ## MOD-07: `GeneralLookupResultRecommended` class check, exact `rs`, and error RCODEs -/

@[simp] def rServFail : Message := ⟨hdr 111 true 0 false false 2, [wwwQ], [], [], []⟩
@[simp] def wwwChA : RR := ⟨wwwN, 1, 3, 300, .a 0xC0000250⟩
@[simp] def rChOnly : Message := ⟨hdr 111 true 0 true false 0, [wwwQ], [wwwChA], [], []⟩

/-- MOD-07 positive: `SERVFAIL` yields `.temporaryFailure`; `CH`-only answer to
an `IN` query (no NS in authority, so a valid NODATA denial) yields `.dataNotFound`. -/
theorem mod07_pos_lookup_result :
    GeneralLookupResultRecommended wwwQ rServFail .temporaryFailure ∧
    GeneralLookupResultRecommended wwwQ rChOnly .dataNotFound := by
  constructor
  · exact ⟨fun h => absurd h (by decide), fun _ _ => rfl, fun h => absurd h (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun h => absurd rfl h, fun _ => ⟨?_, fun _ => ⟨fun _ => rfl, fun hno => absurd ?_ hno⟩⟩⟩
    · rintro ⟨a, ha, -, hc, -⟩
      simp at ha; subst ha
      rcases hc with hc | hc <;> exact absurd hc (by decide)
    · refine ⟨wwwN, rfl, ?_, Or.inr (fun ⟨ns, hns, _⟩ => by cases hns),
        wwwQ, by simp, rfl, rfl, .question _ rfl, fun ⟨c, hc, _, hct⟩ => by simp at hc; subst hc; simp at hct⟩
      intro ht
      obtain ⟨r, hr, hc, -⟩ := ht wwwQ (by simp) (Or.inl rfl)
      simp at hr; subst hr; exact absurd hc (by decide)

/-- MOD-07 negative: `SERVFAIL` cannot return `.nameError`, and `.data` cannot
smuggle an extra forged RR not in `r.answer`. -/
theorem mod07_neg_lookup_result :
    ¬ GeneralLookupResultRecommended wwwQ rServFail .nameError ∧
    ¬ GeneralLookupResultRecommended wwwQ r1 (.data [wwwA, bankRR]) := by
  constructor
  · intro h
    exact absurd (h.2.1 (by decide) (by decide)) (by decide)
  · intro h
    obtain ⟨rs, hrs, hiff⟩ := (h.2.2 rfl).1
      ⟨wwwA, by simp, ⟨.question _ rfl, Or.inr rfl, Or.inl rfl⟩⟩
    cases hrs
    have hmem := (hiff bankRR).mp (by simp)
    simp at hmem

/-! ## MOD-08: `NoHistoryRttOk` allows local-LAN estimates; `AncestorRestartRecommended` allows multi-label cuts -/

/-- MOD-08 positive: 1 s local-LAN initial RTT satisfies `NoHistoryRttOk`, and
restarting 2 labels up (`a.b.ex.` -> `ex.`) satisfies `AncestorRestartRecommended`. -/
theorem mod08_pos_rtt_and_ancestor :
    NoHistoryRttOk .millisecond 1000 ∧
    AncestorRestartRecommended (nm ["a", "b", "ex"]) [nm ["ns", "a", "b", "ex"]]
      (fun _ => []) (some exN) := by
  refine ⟨by decide, fun _ _ => ⟨2, by decide, by decide, rfl⟩⟩

/-- MOD-08 negative: 0 ms and 11 s fail `NoHistoryRttOk`, and restarting at the
same zone (`k = 0`) fails `AncestorRestartRecommended`. -/
theorem mod08_neg_rtt_and_ancestor :
    ¬ NoHistoryRttOk .millisecond 0 ∧
    ¬ NoHistoryRttOk .millisecond 11000 ∧
    ¬ AncestorRestartRecommended (nm ["a", "b", "ex"]) [nm ["ns", "a", "b", "ex"]]
        (fun _ => []) (some (nm ["a", "b", "ex"])) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  obtain ⟨k, hk1, hk2, heq⟩ := h (by decide) (fun n hn => by simp at hn; subst hn; exact ⟨rfl, by decide⟩)
  have hlen := congrArg List.length (Option.some.inj heq)
  simp at hlen
  omega

/-! ## MOD-09: `Truncates` permits stripping EDNS0 options from OPT when truncating -/

@[simp] def padOpt : EdnsOption := ⟨12, [0, 0, 0, 0]⟩
@[simp] def fullWithPad : Message :=
  ⟨hdr 112 true 0 true false 0, [wwwQ], [wwwA], [], [.opt ⟨512, 0, 0, false, 0, [padOpt]⟩]⟩
@[simp] def sentStripped : Message :=
  ⟨hdr 112 true 0 true true 0, [wwwQ], [], [], [.opt ⟨512, 0, 0, false, 0, []⟩]⟩
@[simp] def sentFlippedDo : Message :=
  ⟨hdr 112 true 0 true true 0, [wwwQ], [], [], [.opt ⟨512, 0, 0, true, 0, []⟩]⟩

/-- MOD-09 positive: stripping an EDNS0 padding option from OPT when truncating
satisfies `Truncates`. -/
theorem mod09_pos_opt_strip : Truncates fullWithPad sentStripped := by
  refine ⟨rfl, by simp, by simp, by simp, ⟨by simp, ?_⟩⟩
  intro o ho; simp at ho; subst ho
  exact ⟨⟨512, 0, 0, false, 0, [padOpt]⟩, by simp, rfl, rfl, rfl, rfl, rfl, List.nil_sublist _⟩

/-- MOD-09 negative: flipping the OPT `DO` bit during truncation fails `Truncates`. -/
theorem mod09_neg_opt_flip_do : ¬ Truncates fullWithPad sentFlippedDo := by
  intro h
  obtain ⟨fo, hfo, -, -, -, hdo, -⟩ := h.2.2.2.2.2 ⟨512, 0, 0, true, 0, []⟩ (by simp)
  simp at hfo; subst hfo
  exact absurd hdo (by decide)

#print axioms crit01_pos_ent
#print axioms crit01_neg_existing_and_ent
#print axioms crit01_pos_wildcard_cname
#print axioms crit01_neg_wildcard
#print axioms crit02_pos_dname
#print axioms crit02_neg_absent_noerr
#print axioms crit03_pos_ent_wildcard
#print axioms crit03_neg_ent_wildcard_nx
#print axioms crit04_pos_qr
#print axioms crit04_neg_reflected_query
#print axioms crit05_pos_dnssec_authority
#print axioms crit05_neg_no_do
#print axioms crit06_pos_non_edns_formerr
#print axioms crit06_neg_non_edns_noerr_and_silent
#print axioms crit07_pos_capped
#print axioms crit07_neg_exceeds_cap
#print axioms crit08_pos_lookup
#print axioms crit08_neg_inverted_and_empty
#print axioms mod01_pos_formerr
#print axioms mod01_neg_oversized_formerr
#print axioms mod02_pos_non_in_unknown
#print axioms mod02_neg_in_srv_and_https
#print axioms mod03_pos_notauth_tsig
#print axioms mod03_neg_tsig_caa_nsec
#print axioms mod04_pos_aa_covers
#print axioms mod04_neg_bailiwick_and_rrsig
#print axioms mod05_pos_msb_clamped
#print axioms mod05_neg_msb_unclamped
#print axioms mod06_pos_qr_and_do
#print axioms mod06_neg_qr_and_do
#print axioms mod07_pos_lookup_result
#print axioms mod07_neg_lookup_result
#print axioms mod08_pos_rtt_and_ancestor
#print axioms mod08_neg_rtt_and_ancestor
#print axioms mod09_pos_opt_strip
#print axioms mod09_neg_opt_flip_do

/-! ## Claude Cross-Model Audit Witnesses (`N1`–`N13`, `N17`, `N18`)

Every Claude counterexample from `audit-claude-dhcp-dns-cx/` is converted into
a permanent machine-checked witness paired with a concrete non-trivial positive
witness exercising each fixed rule's real branch. -/

/-! ### N1 (resp-1): NXDOMAIN at the end of an in-zone CNAME chain -/

@[simp] def anN : Name := nm ["an", "ex"]
@[simp] def goneN : Name := nm ["gone", "ex"]
@[simp] def anCnameGone : RR := ⟨anN, 5, 1, 300, .cname goneN⟩
@[simp] def zdataGone : List RR := [soaRR, ns1RR, nsA, anCnameGone]
@[simp] def anQ : Question := ⟨anN, 1, 1⟩
@[simp] def qAn : Message := ⟨hdr 200 false 0 false false 0, [anQ], [], [], []⟩
@[simp] def rAnNx : Message := ⟨hdr 200 true 0 true false 3, [anQ], [anCnameGone], [soaSent], []⟩
@[simp] def rAnNoErr : Message := ⟨hdr 200 true 0 true false 0, [anQ], [anCnameGone], [soaSent], []⟩

theorem zsGone : ZoneStructure zone 1 zdataGone := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [zdataGone] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [zdataGone] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [zdataGone] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [zdataGone] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht

theorem answerName_anGone : ∀ n, AnswerName anQ [anCnameGone] 1 n →
    Name.Equiv n anN ∨ Name.Equiv n goneN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp at hr; subst hr; cases hrd; exact Or.inr rfl
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- N1 positive (from `resp-1`): RFC 2308 2.1 Type 2 NXDOMAIN after an in-zone
CNAME whose target `gone.ex.` does not exist satisfies both `ZoneAnswerComplete`
and `ZoneWildcardRules`. -/
theorem n1_pos_cname_nxdomain :
    ZoneAnswerComplete zone 1 zdataGone qAn rAnNx ∧
    ZoneWildcardRules zone 1 zdataGone qAn rAnNx := by
  have hnd : ∀ d ∈ zdataGone, d.type.val ≠ 39 := by decide
  have hnowc : ∀ n src, ¬ WildcardSource zone 1 zdataGone n src := by
    rintro n src ⟨-, -, k, -, -, -, -, rfl, w, hw, -, -, hab⟩
    have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
    simp [zdataGone] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> revert hmem <;> decide
  constructor
  · refine ⟨zsGone, by decide, ?_, ?_, fun h => absurd h (by decide),
      fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro qn hqn _ n han _ hex hterm
      simp at hqn; subst hqn
      rcases answerName_anGone n han with heq | heq
      · rcases hterm with h1 | h1 | hno | hb
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd ⟨anCnameGone, by simp, rfl, heq.symm, rfl⟩ hno
        · exact absurd hb.1 (by decide)
      · exact absurd ((nameExists_congr heq).mp hex) (by decide)
    · intro _ qn hqn _ _ _ n han _ c hc _ hcn hct _
      simp at hqn; subst hqn
      simp [zdataGone] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp at hct
      exact ⟨anCnameGone, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    rcases answerName_anGone n han with heq | heq
    · have hex : zone.NameExists 1 zdataGone n := (nameExists_congr heq).mpr (by decide)
      refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨?_, fun x hx _ _ => ?_⟩⟩
      · rintro (h1 | h1 | hno | hb)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd ⟨anCnameGone, by simp, rfl, heq.symm, rfl⟩ hno
        · exact absurd hb.1 (by decide)
      · simp at hx; subst hx; exact Or.inl ⟨anCnameGone, by simp, sameRR_refl _⟩
    · refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
        fun _ _ => ⟨fun ⟨src, hw, _⟩ => absurd hw (hnowc _ _),
          fun src hw => absurd hw (hnowc _ _),
          fun src hw => absurd hw (hnowc _ _),
          fun src hw => absurd hw (hnowc _ _),
          fun _ => ⟨rfl, rfl⟩⟩,
        fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩

/-- N1 negative: answering `an.ex. A` with `[anCnameGone]` and `NOERROR` when
`gone.ex.` does not exist fails `ZoneWildcardRules`. -/
theorem n1_neg_cname_absent_noerr :
    ¬ ZoneWildcardRules zone 1 zdataGone qAn rAnNoErr := by
  intro h
  have hgone : AnswerName anQ rAnNoErr.answer 1 goneN :=
    .cname anCnameGone goneN (by simp) rfl rfl rfl (.question _ rfl) (by decide) (by decide)
  have hnd : ¬ zone.DnameMatch 1 zdataGone goneN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [zdataGone] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp at ht
  have hnowc : ¬ ∃ src, WildcardSource zone 1 zdataGone goneN src := by
    rintro ⟨src, -, -, k, -, -, -, -, rfl, w, hw, -, -, hab⟩
    have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
    simp [zdataGone] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> revert hmem <;> decide
  have hnx := ((h anQ (by simp) rfl goneN hgone (by decide)).2.1 (by decide) hnd).2.2.2.2 hnowc
  exact absurd hnx.1 (by decide)

/-! ### N2 (resp-2): DNAME responses cannot omit DNAME/CNAME or return bare NXDOMAIN/NODATA -/

@[simp] def rDnameNx : Message := ⟨hdr 103 true 0 true false 3, [dnameQ], [], [soaSent], []⟩
@[simp] def rDnameNoData : Message := ⟨hdr 103 true 0 true false 0, [dnameQ], [], [soaSent], []⟩

/-- N2 negative (from `resp-2`): bare NXDOMAIN and bare NODATA below a DNAME
both fail `ZoneWildcardRules`. (Positive witness is `crit02_pos_dname` above,
which exercises the real DNAME branch.) -/
theorem n2_neg_dname_nx_and_nodata :
    ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNx ∧
    ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNoData := by
  constructor
  · intro h
    obtain ⟨-, hred⟩ := (h dnameQ (by simp) rfl dnameSubN (.question _ rfl) (by decide)).1
      (by decide) dnameRR (by simp) rfl rfl (by decide) (by decide) (by decide) targetN rfl
    obtain ⟨-, -, ⟨x, hx, -⟩, -⟩ := hred dnameSynthTargetN (by decide)
    cases hx
  · intro h
    obtain ⟨-, hred⟩ := (h dnameQ (by simp) rfl dnameSubN (.question _ rfl) (by decide)).1
      (by decide) dnameRR (by simp) rfl rfl (by decide) (by decide) (by decide) targetN rfl
    obtain ⟨-, -, ⟨x, hx, -⟩, -⟩ := hred dnameSynthTargetN (by decide)
    cases hx

/-! ### N3 (resp-4): `ServedOk` binds zone rules and `NotImpResponse` -/

@[simp] def rLie : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [], [], []⟩
@[simp] def rStatus : Message := ⟨hdr 8 true 2 false false 0, [wwwQ], [], [], []⟩
def sLie : Served := ⟨.udp, client 40007, server, b q7, some (server, client 40007, b rLie), false⟩
def sStatus : Served := ⟨.udp, other, server, b q8, some (server, other, b rStatus), false⟩

/-- N3 positive: `served_s1` (`www.ex. A`) and `served_s8` (STATUS -> NOTIMP)
satisfy `ServedOk responder` with full zone and opcode enforcement. -/
theorem n3_pos_served_ok : ServedOk responder s1 ∧ ServedOk responder s8 :=
  ⟨served_s1, served_s8⟩

/-- N3 negative (from `resp-4`): lying empty NOERROR for `www.ex. A` and
NOERROR for STATUS both fail `ServedOk responder`. -/
theorem n3_neg_lie_and_status :
    ¬ ServedOk responder sLie ∧ ¬ ServedOk responder sStatus := by
  have dec_rLie : decode (b rLie) = .ok rLie := of_okIs (by decide +kernel)
  have dec_rStatus : decode (b rStatus) = .ok rStatus := of_okIs (by decide +kernel)
  constructor
  · intro h
    obtain ⟨-, -, -, -, hdec⟩ := h.2.2.2 server (client 40007) (b rLie) rfl
    obtain ⟨full, fb, sent, htr, -, hfull⟩ := hdec q7 decT_q7
    -- `sent` decodes `b rLie` to `rLie`, so `sent.canon = rLie.canon` hence `sent.header.tc = false` and `sent.records = []`.
    obtain ⟨hresp, -, -, -, ⟨⟨act, hact, hcan⟩, -, -⟩, -, -, -, htrunc, htcIff, -⟩ := htr
    rw [dec_rLie, Except.ok.injEq] at hact
    subst hact
    have hstc : sent.header.tc = false := by
      have := congrArg (fun m : Message => m.header.tc) hcan
      simpa [Message.canon] using this.symm
    have hans0 : sent.answer = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg (fun m : Message => m.answer.length) hcan
      simpa [Message.canon, rLie] using this.symm)
    have hauth0 : sent.authority = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg (fun m : Message => m.authority.length) hcan
      simpa [Message.canon, rLie] using this.symm)
    have hadd0 : sent.additional = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg (fun m : Message => m.additional.length) hcan
      simpa [Message.canon, rLie] using this.symm)
    have hfopt : full.opt? = none := hresp.2.2.2.2.2.2.2.1 rfl
    have hhh : sent.header.rcode = full.header.rcode := by rw [htrunc.1]
    have hsr : sent.header.rcode = 0 := by
      have := congrArg (fun m : Message => m.header.rcode) hcan
      simpa [Message.canon, rLie] using this.symm
    have hrc : full.rcode = Rcode.noError := by
      unfold Message.rcode; rw [hfopt, ← hhh, hsr]; rfl
    have hza := (hfull.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp at ho)
      (fun ⟨⟨qn, hqn, h⟩, _⟩ => by simp at hqn; subst hqn; revert h; decide)
      (fun ⟨h, _⟩ => by rw [hrc] at h; exact absurd h (by decide)) (zone, 1, configured)
      (by simp [responder])).1
    obtain ⟨x, hx, -⟩ := hza.2.2.2.2.1 hrc wwwQ (by simp) (Or.inl rfl) wwwN (.question _ rfl)
      ⟨(by decide), fun h => absurd h.1 (Dns.Run.not_parentDsAt_of_type (by decide))⟩
      (Or.inr (Or.inr (by decide))) wwwA (by simp) rfl rfl (Or.inl rfl)
    have hnot : x ∉ sent.records := by simp [Message.records, Message.additionalRRs, hans0, hauth0, hadd0]
    have htc_t : sent.header.tc = true := htcIff.mpr ⟨x, by simp [Message.records, hx], Or.inl hx, hnot⟩
    rw [hstc] at htc_t; cases htc_t
  · intro h
    obtain ⟨-, -, -, -, hdec⟩ := h.2.2.2 server other (b rStatus) rfl
    obtain ⟨full, fb, sent, htr, -, hfull⟩ := hdec q8 decT_q8
    have hni := hfull.2.2.2.2.2.1 (by decide) (by decide)
    have hrc : full.rcode = Rcode.notImp := hni.2.2 (fun ⟨o, ho, _⟩ => by simp at ho)
    obtain ⟨hresp, -, -, -, ⟨⟨act, hact, hcan⟩, -, -⟩, -, -, -, htrunc, -, -⟩ := htr
    rw [dec_rStatus, Except.ok.injEq] at hact
    subst hact
    have hhdr : sent.header.rcode = full.header.rcode := by rw [htrunc.1]
    have hsr : sent.header.rcode = 0 := by
      have := congrArg (fun m : Message => m.header.rcode) hcan
      simpa [Message.canon, rStatus] using this.symm
    have hfopt : full.opt? = none := hresp.2.2.2.2.2.2.2.1 rfl
    unfold Message.rcode at hrc
    rw [hfopt, ← hhdr, hsr] at hrc
    exact absurd hrc (by decide)

/-! ### N4 (resp-3): CNAME at QNAME must be copied and in-zone target followed -/

@[simp] def anCnameWww : RR := ⟨anN, 5, 1, 300, .cname wwwN⟩
@[simp] def zdataAlias : List RR := [soaRR, ns1RR, nsA, wwwA, anCnameWww]
@[simp] def rAnNoData : Message := ⟨hdr 201 true 0 true false 0, [anQ], [], [soaSent], []⟩
@[simp] def rAnCnameOnly : Message := ⟨hdr 201 true 0 true false 0, [anQ], [anCnameWww], [], []⟩
@[simp] def rAnFull : Message := ⟨hdr 201 true 0 true false 0, [anQ], [anCnameWww, wwwA], [], []⟩

theorem zsAlias : ZoneStructure zone 1 zdataAlias := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [zdataAlias] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [zdataAlias] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [zdataAlias] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [zdataAlias] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht

theorem answerName_anWww : ∀ n, AnswerName anQ rAnFull.answer 1 n →
    Name.Equiv n anN ∨ Name.Equiv n wwwN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rAnFull] at hr
    rcases hr with rfl | rfl
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- N4 positive: answering `an.ex. A` with `[anCnameWww, wwwA]` satisfies
`ZoneAnswerComplete`. -/
theorem n4_pos_cname_followed : ZoneAnswerComplete zone 1 zdataAlias qAn rAnFull := by
  refine ⟨zsAlias, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
  · intro _ qn hqn _ _ _ n han _ c hc _ hcn hct _
    simp at hqn; subst hqn
    simp [zdataAlias] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp at hct
    exact ⟨anCnameWww, by simp, sameRR_refl _⟩
  · intro _ qn hqn _ n han _ hterm a ha _ hanm hsel
    simp at hqn; subst hqn
    rcases answerName_anWww n han with heq | heq
    · rcases hterm with h1 | h1 | hno | hb
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd ⟨anCnameWww, by simp, rfl, heq.symm, rfl⟩ hno
      · exact absurd hb.1 (by decide)
    · have h1 : Name.Equiv a.name wwwN := hanm.trans heq
      simp [zdataAlias] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨wwwA, by simp, sameRR_refl _⟩

/-- N4 negative (from `resp-3`): omitting the CNAME (`rAnNoData`) or omitting
the in-zone target `wwwA` (`rAnCnameOnly`) both fail `ZoneAnswerComplete`. -/
theorem n4_neg_alias_nodata :
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnNoData ∧
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnCnameOnly := by
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := h.2.2.2.1 (Or.inl rfl) anQ (by simp) (Or.inl rfl) (by decide) (by decide)
      anN (.question _ rfl) (by decide) anCnameWww (by simp) rfl rfl rfl (fun hb => absurd hb.1 (by decide))
    cases hx
  · intro h
    have hwww : AnswerName anQ rAnCnameOnly.answer 1 wwwN :=
      .cname anCnameWww wwwN (by simp) rfl rfl rfl (.question _ rfl) (by decide) (by decide)
    obtain ⟨x, hx, hsame⟩ := h.2.2.2.2.1 rfl anQ (by simp) (Or.inl rfl) wwwN hwww (by decide)
      (Or.inr (Or.inr (by decide))) wwwA (by simp) rfl rfl (Or.inl rfl)
    simp at hx; subst hx
    exact absurd hsame.1.2.2.1 (by decide)

/-! ### N5 (resp-5): Parent AA is allowed for DS/NSEC at a zone cut -/

@[simp] def cutSubZ : Name := nm ["sub", "ex"]
@[simp] def cutZone : Zone := ⟨exN, [cutSubZ]⟩
@[simp] def subDs : RR := ⟨cutSubZ, 43, 1, 3600, .unknown [0, 1, 8, 2, 0xAA, 0xBB]⟩
@[simp] def dsQ : Question := ⟨cutSubZ, 43, 1⟩
@[simp] def rDs : Message := ⟨hdr 300 true 0 true false 0, [dsQ], [subDs], [], []⟩
@[simp] def subNsQ : Question := ⟨cutSubZ, 2, 1⟩
@[simp] def rSubNsAa : Message := ⟨hdr 301 true 0 true false 0, [subNsQ], [], [], []⟩

/-- N5 positive (from `resp-5`): RFC 4035 2.6 parent DS at a zone cut with AA set
satisfies `AaOnlyForServedZones`. -/
theorem n5_pos_parent_cut_ds : AaOnlyForServedZones [(cutZone, 1)] rDs := by
  intro _
  refine ⟨fun q hq => ?_, fun a ha _ => ?_⟩
  · simp at hq; subst hq
    exact ⟨(cutZone, 1), by simp, Or.inr ⟨cutSubZ, by simp, rfl, Or.inl rfl⟩, rfl⟩
  · simp at ha; subst ha
    exact ⟨(cutZone, 1), by simp, Or.inr ⟨cutSubZ, by simp, rfl, Or.inl rfl⟩, rfl⟩

/-- N5 negative: AA set on a delegation NS query at a zone cut still fails
`AaOnlyForServedZones` (RFC 2181 6.1, 6.2). -/
theorem n5_neg_parent_cut_ns : ¬ AaOnlyForServedZones [(cutZone, 1)] rSubNsAa := by
  intro h
  obtain ⟨z, hz, hc | ⟨c, hcm, _, hty⟩, -⟩ := (h rfl).1 subNsQ (by simp)
  · simp at hz; subst hz; revert hc; decide
  · simp at hz; subst hz; revert hty; decide

/-! ### N6 (resp-6): `NonEdnsServedOk` forbids silence on `QDCOUNT > 1` -/

def sMultiNonEdns : Served :=
  ⟨.udp, other, Roles.server3, b qMultiNoEdns, some (Roles.server3, other, b rMultiFormErr), false⟩

theorem dec_rMultiFormErr : decode (b rMultiFormErr) = .ok rMultiFormErr := of_okIs (by decide +kernel)
theorem lit_rMultiFormErr : rMultiFormErr.literalSpelling (b rMultiFormErr) = true := by decide +kernel
theorem enc_rMultiFormErr : Encodes rMultiFormErr (b rMultiFormErr) :=
  ⟨⟨rMultiFormErr, dec_rMultiFormErr, rfl⟩, lit_rMultiFormErr, sr_rMultiFormErr⟩

/-- N6 positive: non-EDNS responder replying FORMERR to `QDCOUNT = 2` satisfies
`NonEdnsServedOk`. -/
theorem n6_pos_nonEdns_overflow : NonEdnsServedOk Roles.plainResponder sMultiNonEdns := by
  have hd : decodeWith false (b qMultiNoEdns) = .ok qMultiNoEdns := of_okIs (by decide +kernel)
  have hc : (optScan false (b qMultiNoEdns)).count = 0 := by decide +kernel
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [sMultiNonEdns, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, Roles.plainResponder]),
    (fun _ h => by cases h),
    (fun h => by simp only [Roles.plainResponder, sMultiNonEdns, hc] at h; omega), ?_⟩
  intro q hq _
  simp only [Roles.plainResponder, sMultiNonEdns, hd, Except.ok.injEq] at hq
  subst hq
  have hl : responderLimit Roles.plainResponder sMultiNonEdns.on qMultiNoEdns = 512 := by decide
  rw [hl]
  exact ⟨rMultiFormErr, some (b rMultiFormErr), rMultiFormErr,
    truncation_whole crit06_pos_non_edns_formerr (by decide) enc_rMultiFormErr (by decide +kernel),
    adResponseRule_of_ad_false _ rfl,
    rfl, ⟨false, by unfold RecursionResponseRules; decide⟩, (fun h => by cases h),
    ⟨by unfold AnswerRRSetsComplete; decide, axfrAnswerOk_of_not (by decide)⟩,
    (by unfold AdditionalAddresses; intro x hx; simp [rMultiFormErr] at hx),
    (fun h => by simp [Roles.plainResponder] at h),
    (fun _ hov => absurd (by decide) hov), cnameLoopSignalled_of_no_cname (by decide)⟩

/-- N6 negative (from `resp-6`): staying silent on `QDCOUNT = 2` fails
`NonEdnsServedOk`. -/
theorem n6_neg_nonEdns_silent :
    ¬ NonEdnsServedOk Roles.plainResponder ⟨.udp, other, Roles.server3, b qMultiNoEdns, none, false⟩ := by
  intro h
  have hd : decodeWith false (b qMultiNoEdns) = .ok qMultiNoEdns := of_okIs (by decide +kernel)
  have hsome := h.2.1 (fun _ hc => by cases hc) qMultiNoEdns hd rfl (by decide)
  cases hsome

/-! ### N7 (res-1): `LookupOk` rejects one-shot give-up and enforces retry backoff -/

/-- N7 positive: `l5` retransmits `1 + 3` times with valid exponential backoff
and satisfies `LookupOk`. -/
theorem n7_pos_retransmitted_lookup : LookupOk requestor l5 := lookup_l5

/-- N7 negative (from `res-1`): giving up after one UDP send (`finish deadPrefix`)
fails `LookupOk`, and retrying faster than `backoff` also fails `LookupOk`. -/
theorem n7_neg_one_shot_and_fast_retry :
    ¬ LookupOk requestor (Liveness.finish Liveness.deadPrefix) ∧
    ¬ LookupOk requestor
      { l5 with log := [.sent 1000 .udp (client 40003) server2 (b q9),
          .sent 1001 .udp (client 40003) server2 (b q9),
          .sent 1002 .udp (client 40003) server2 (b q9),
          .sent 1003 .udp (client 40003) server2 (b q9)] } := by
  constructor
  · intro h
    have hex := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl).2
    exact softError_none (by decide) (by decide) rfl
      (Or.inr ⟨server, by simp [Liveness.finish, Liveness.deadPrefix],
        replyAt_none_of (by simp [Liveness.finish, Liveness.deadPrefix])⟩) rfl rfl
      (fun t c src dst b hm => by simp [Liveness.finish, Liveness.deadPrefix] at hm) hex
  · intro h
    have hbo := h.2.2.2.2.2.1 server2 0 1000 1001 (by decide) (by decide)
      (fun _ _ _ _ ⟨_, _, _, ⟨_, _, _, _, hi⟩, _⟩ => by
        have := List.mem_of_getElem? hi
        simp at this)
    exact absurd hbo (by decide)

/-! ### N8 (res-5): A referral is not reported as `.dataNotFound` -/

@[simp] def refNs : RR := ⟨wwwN, 2, 1, 3600, .ns nsN⟩
@[simp] def rRef : Message := ⟨hdr 7 true 0 false false 0, [wwwQ], [], [refNs], [.rr nsA]⟩
@[simp] def rRealNoData : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [], [soaSent], []⟩
def lRef : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40000) server (b q7),
      .received 1000 .udp server (client 40000) (b rRef)],
    some 1, some .dataNotFound, 1000, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

/-- N8 positive: an unresolved referral maps to `.temporaryFailure`, while a
real NODATA (NOERROR, empty answer, SOA in authority) maps to `.dataNotFound`. -/
theorem n8_pos_referral_temp_fail_and_nodata :
    GeneralLookupResultRecommended wwwQ rRef .temporaryFailure ∧
    GeneralLookupResultRecommended wwwQ rRealNoData .dataNotFound := by
  constructor
  · refine ⟨fun h => absurd h (by decide), fun h => absurd rfl h, fun _ =>
      ⟨(fun ⟨a, ha, _⟩ => by cases ha), fun _ => ⟨fun ⟨n, hd⟩ => ?_, fun _ => rfl⟩⟩⟩
    rcases hd.2.2.1 with ⟨s, hs, hst, -⟩ | hns
    · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
    · exact absurd ⟨refNs, by simp, rfl, rfl⟩ hns
  · refine ⟨fun h => absurd h (by decide), fun h => absurd rfl h, fun _ =>
      ⟨(fun ⟨a, ha, _⟩ => by cases ha), fun _ => ⟨fun _ => rfl, fun hno => absurd ?_ hno⟩⟩⟩
    exact ⟨wwwN, rfl, (fun ht => by obtain ⟨r, hr, -⟩ := ht wwwQ (by simp) (Or.inl rfl); cases hr),
      Or.inl ⟨soaSent, by simp, rfl, rfl⟩, wwwQ, by simp, rfl, rfl, .question _ rfl,
      fun ⟨c, hc, _⟩ => by cases hc⟩

/-- N8 negative (from `res-5`): a referral cannot produce `.dataNotFound` under
`GeneralLookupResultRecommended` or `LookupOk`. -/
theorem n8_neg_referral_not_dataNotFound :
    ¬ GeneralLookupResultRecommended wwwQ rRef .dataNotFound ∧
    ¬ LookupOk requestor lRef := by
  have hnot : ¬ GeneralLookupResultRecommended wwwQ rRef .dataNotFound := by
    intro h
    have htf := ((h.2.2 rfl).2 (fun ⟨a, ha, _⟩ => by cases ha)).2 (by
      rintro ⟨n, -, -, hsoa, -⟩
      rcases hsoa with ⟨s, hs, hst, -⟩ | hns
      · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
      · exact hns ⟨refNs, by simp, rfl, rfl⟩)
    cases htf
  refine ⟨hnot, fun h => ?_⟩
  have ha : lRef.Answers true 1 0 q7 rRef := answers_of (by decide +kernel)
  obtain ⟨res, hres, hgen⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 q7 rRef rfl ha
  cases hres
  exact hnot hgen

/-! ### N9 (res-2): Failure and dead-server caches bounded from admission time -/

def longFail : FailureEntry := ⟨server2.addr, some wwwQ, 1000000, 1000300⟩

/-- N9 positive: admitting `dead` at time 1030 satisfies `FailureCacheAdmit`,
`DeadServerCacheUpdate`, and `dead.Applies 1030`. -/
theorem n9_pos_failure_cache :
    FailureCacheAdmit 1030 dead ∧
    DeadServerCacheUpdate (fun _ => False) 1030 [] [dead] ∧
    dead.Applies 1030 wwwQ server2.addr := by
  refine ⟨⟨rfl, by decide⟩, ⟨?_, ?_, ?_⟩, ⟨by decide, by decide, rfl, fun t ht => by cases ht; exact ⟨rfl, rfl, rfl⟩⟩⟩
  · intro e he; simp at he; subst he; exact ⟨by decide, fun h => by cases h⟩
  · intro e he; simp at he; subst he; exact ⟨by decide, by decide⟩
  · intro e he; simp at he; subst he; exact Or.inr ⟨rfl, by decide⟩

/-- N9 negative (from `res-2`): future-dated `longFail` (`cached = 1000000`)
neither applies at time 0 nor passes `FailureCacheAdmit 0` or `ServerFailureCacheUpdate 0`. -/
theorem n9_neg_future_cached :
    ¬ longFail.Applies 0 wwwQ server2.addr ∧
    ¬ FailureCacheAdmit 0 longFail ∧
    ¬ ServerFailureCacheUpdate 0 [] [longFail] := by
  refine ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide), fun h => ?_⟩
  exact absurd (h.2.1 longFail (by simp)).1 (by decide)

/-! ### N10 (res-8): `AnyTransmissionUsableRecommended` agrees with RFC 5452 9.1 -/

/-- N10 positive (from `res-8`): rejecting an off-path response (`other`) and
accepting an on-path response (`server`) both satisfy `AnyTransmissionUsableRecommended`
AND `ResolverResponseValid` simultaneously. -/
theorem n10_pos_compatible_with_5452 :
    (AnyTransmissionUsableRecommended [(client 40000, server, q1)] other (client 40000) r1 false ∧
      ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 false) ∧
    (AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 true ∧
      ResolverResponseValid false (client 40000) server server (client 40000) q1 r1 true) := by
  refine ⟨⟨?_, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => Or.inr (by unfold ResolverResponseMatches; decide)⟩⟩
  rintro ⟨q, hq, hm⟩
  simp at hq; subst hq
  exact absurd hm (by unfold ResolverResponseMatches; decide)

/-- N10 negative: rejecting a valid RFC 5452-matching reply fails
`AnyTransmissionUsableRecommended`. -/
theorem n10_neg_rejects_valid_match :
    ¬ AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 false := by
  intro h
  have h1 := h ⟨(client 40000, server, q1), by simp, by unfold ResolverResponseMatches; decide⟩
  cases h1

/-! ### N11 (res-6): `UnpredictableQueryIdentity` rejects a fixed source port -/

def fixedPortWeight : Unit → Fin (2 ^ 16) → Fin (2 ^ 16) → Nat :=
  fun _ _ port => if port.val = 53 then 1 else 0

/-- N11 positive: uniform distribution over all available `QueryPortRange` ports
satisfies `UnpredictableQueryIdentity`. -/
theorem n11_pos_full_range :
    UnpredictableQueryIdentity (History := List Message) (fun _ => False)
      (fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0) :=
  unpredictable

/-- N11 negative (from `res-6`): a fixed-port-53 resolver fails
`UnpredictableQueryIdentity` when other ports are available (`unavailable = False`). -/
theorem n11_neg_fixed_port :
    ¬ UnpredictableQueryIdentity (History := Unit) (fun _ => False) fixedPortWeight := by
  intro h
  obtain ⟨c, hc, hport⟩ := h ()
  have h1024 := (hport 0 1024).1 ⟨Or.inr (by decide), id⟩
  simp [fixedPortWeight] at h1024
  omega

/-! ### N12 (res-7): `NegativeCacheServes` requires the exact decremented SOA TTL -/

@[simp] def soaZero : RR := { soaSent with ttlRaw := 0 }
@[simp] def r11z : Message := ⟨hdr 11 true 0 false false 3, [subQ], [], [soaZero], []⟩

/-- N12 positive: serving `n1` at 1100 with exact decremented TTL 210 (`1310 - 1100`)
satisfies `NegativeCacheServes`. -/
theorem n12_pos_exact_decremented : NegativeCacheServes 1100 [n1] n1 q11 r11 := negServes

/-- N12 negative (from `res-7`): serving `n1` at 1100 with TTL 0 instead of 210
fails `NegativeCacheServes`. -/
theorem n12_neg_ttl_zero : ¬ NegativeCacheServes 1100 [n1] n1 q11 r11z := by
  intro h
  obtain ⟨s, hs, -, httl⟩ := h.2.2.2.2.2.1
  simp at hs; subst hs
  exact absurd httl (by decide)

/-! ### N13: Per-address retry limit across fresh IDs & RFC 7766 6.2.4 closed TCP session -/

@[simp] def q9Id (id : Fin (2 ^ 16)) : Message := ⟨hdr id false 0 false false 0, [wwwQ], [], [], []⟩

def l5FreshFlood : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server2 (b (q9Id 10)),
      .sent 8500 .udp (client 40003) server2 (b (q9Id 11)),
      .sent 23500 .udp (client 40003) server2 (b (q9Id 12)),
      .sent 53500 .udp (client 40003) server2 (b (q9Id 13)),
      .sent 113500 .udp (client 40003) server2 (b (q9Id 14))],
    none, some .temporaryFailure, 120000, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

/-- N13 positive: staying silent when a TCP session is closed/unavailable
satisfies `ServedOk`. -/
theorem n13_pos_closed_tcp_silent :
    ServedOk responder { s6 with reply := none, sessionUnavailable := true } :=
  ⟨fun h => absurd (h 1 rfl) (by decide),
    fun h => absurd (h 1 rfl) (by decide),
    fun h => absurd (h 1 rfl) (by decide),
    fun _ _ _ h => by cases h⟩

/-- N13 negative: 5 UDP retransmissions with distinct query IDs to one address
exceeds `1 + retries` (`sendsTo = 5 > 4`) and fails `LookupOk`, and sending a
reply on a closed TCP session fails `ServedOk`. -/
theorem n13_neg_fresh_id_flood_and_closed_tcp_reply :
    ¬ LookupOk requestor l5FreshFlood ∧
    ¬ ServedOk responder { s6 with sessionUnavailable := true } := by
  constructor
  · intro h
    have hle := h.2.2.2.2.2.2.2.2.2.2.2.1 .udp server2 wwwQ
    have h5 : l5FreshFlood.sendsTo .udp server2 wwwQ = 5 := by decide +kernel
    rw [h5] at hle
    exact absurd hle (by decide)
  · intro h
    obtain ⟨hrt, -⟩ := h.2.2.2 server (client 40100) (b r6) rfl
    exact absurd (hrt.2 1 rfl) (by decide)

/-! ### N17 (wire-2) & N18 (wire-1): Relaying CAA/NSEC vs provisioning load & TKEY bit -/

def nsecOpt : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] [0, 6, 0, 0, 0, 0, 0x02, 0x40]⟩
def caaRes : RR := ⟨wwwN, 257, 1, 60, .fields [1, 5, 105, 115, 115, 117, 101] [] [97]⟩
def upstreamRelay : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecOpt, caaRes], [], []⟩
def tkeyBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x40]
def nonMetaBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x80]
def nsecTkey : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] tkeyBitmap⟩
def nsecNonMeta : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] nonMetaBitmap⟩

/-- N17 positive (from `wire-2`): a resolver relaying upstream CAA (reserved flag
bit set) and NSEC (pseudo-type OPT bit set) satisfies `ResponseTo` and `SenderRules`. -/
theorem n17_pos_relay_upstream_caa_nsec : ResponseTo q7 upstreamRelay := by
  have hsr : SenderRules upstreamRelay := by
    refine ⟨by decide, Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      tail_of_dropLast _ _ (by decide), by decide⟩
    all_goals simp +decide [upstreamRelay, nsecOpt, caaRes, Message.records,
      Message.additionalRRs, Message.opt?]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsr⟩ <;>
    simp +decide [upstreamRelay, nsecOpt, caaRes, ResponseQuestions, ResponseRRSetRules,
      SameRRSet, SameRR]

/-- N17 negative: loading CAA with reserved flag bits or NSEC with OPT pseudo-type
bit at provisioning time fails `RDataOnLoad`. -/
theorem n17_neg_load_bad_caa_nsec : ¬ RDataOnLoad caaRes ∧ ¬ RDataOnLoad nsecOpt := by
  decide +kernel

/-- N18 positive: NSEC bitmap with non-meta type 248 (`0x80` in octet 31) passes
`typeBitmapsNoPseudo` and `RDataOnLoad`. -/
theorem n18_pos_non_pseudo_bitmap :
    typeBitmapsNoPseudo nonMetaBitmap = true ∧ RDataOnLoad nsecNonMeta := by
  decide +kernel

/-- N18 negative (from `wire-1`): NSEC bitmap with TKEY (249, `0x40` in octet 31)
fails `typeBitmapsNoPseudo` and `RDataOnLoad`. -/
theorem n18_neg_tkey_rejected :
    typeBitmapsNoPseudo tkeyBitmap = false ∧ ¬ RDataOnLoad nsecTkey := by
  decide +kernel

#print axioms n1_pos_cname_nxdomain
#print axioms n1_neg_cname_absent_noerr
#print axioms n2_neg_dname_nx_and_nodata
#print axioms n3_pos_served_ok
#print axioms n3_neg_lie_and_status
#print axioms n4_pos_cname_followed
#print axioms n4_neg_alias_nodata
#print axioms n5_pos_parent_cut_ds
#print axioms n5_neg_parent_cut_ns
#print axioms n6_pos_nonEdns_overflow
#print axioms n6_neg_nonEdns_silent
#print axioms n7_pos_retransmitted_lookup
#print axioms n7_neg_one_shot_and_fast_retry
#print axioms n8_pos_referral_temp_fail_and_nodata
#print axioms n8_neg_referral_not_dataNotFound
#print axioms n9_pos_failure_cache
#print axioms n9_neg_future_cached
#print axioms n10_pos_compatible_with_5452
#print axioms n10_neg_rejects_valid_match
#print axioms n11_pos_full_range
#print axioms n11_neg_fixed_port
#print axioms n12_pos_exact_decremented
#print axioms n12_neg_ttl_zero
#print axioms n13_pos_closed_tcp_silent
#print axioms n13_neg_fresh_id_flood_and_closed_tcp_reply
#print axioms n17_pos_relay_upstream_caa_nsec
#print axioms n17_neg_load_bad_caa_nsec
#print axioms n18_pos_non_pseudo_bitmap
#print axioms n18_neg_tkey_rejected

/-! ### Q1: a CNAME or ANY query ends at the name it asks about

RFC 1034 4.3.2 step 3a follows a CNAME only when "QTYPE doesn't match
CNAME"; otherwise the RRs matching QTYPE are copied and the lookup goes to
step 6. A CNAME query at an alias answers with the CNAME whatever its target
holds, and so does an ANY query at a node whose only RR is the CNAME. -/

/-- With QTYPE CNAME or `*`, the only name an answer reaches is the
question's. -/
theorem answerName_noFollow {qn : Question} {ans : List RR} {cls : Fin (2 ^ 16)} {n : Name}
    (hq : qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any) (h : AnswerName qn ans cls n) :
    Name.Equiv n qn.qname := by
  induction h with
  | question _ he => exact he
  | cname r _ _ _ _ _ _ h1 h2 _ => rcases hq with hq | hq <;> [exact absurd hq h1; exact absurd hq h2]
  | equiv _ _ _ he ih => exact he.symm.trans ih

@[simp] def anQCname : Question := ⟨anN, 5, 1⟩
@[simp] def anQAny : Question := ⟨anN, 255, 1⟩
@[simp] def qAnCname : Message := ⟨hdr 210 false 0 false false 0, [anQCname], [], [], []⟩
@[simp] def qAnAny : Message := ⟨hdr 211 false 0 false false 0, [anQAny], [], [], []⟩
@[simp] def rGoneCname : Message := ⟨hdr 210 true 0 true false 0, [anQCname], [anCnameGone], [], []⟩
@[simp] def rGoneCnameNx : Message := ⟨hdr 210 true 0 true false 3, [anQCname], [anCnameGone], [soaSent], []⟩
@[simp] def rWwwCname : Message := ⟨hdr 210 true 0 true false 0, [anQCname], [anCnameWww], [], []⟩
@[simp] def rWwwAny : Message := ⟨hdr 211 true 0 true false 0, [anQAny], [anCnameWww], [], []⟩
@[simp] def rWwwAnyNoData : Message := ⟨hdr 211 true 0 true false 0, [anQAny], [], [soaSent], []⟩

/-- Q1 positive: a CNAME query at `an.ex.` (CNAME to `gone.ex.`, which does
not exist) answered NOERROR with the CNAME, and a CNAME or ANY query at
`an.ex.` (CNAME to `www.ex.`, which holds an A RR) answered NOERROR with the
CNAME alone, meet `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem q1_pos_cname_any_stop :
    (ZoneAnswerComplete zone 1 zdataGone qAnCname rGoneCname ∧
      ZoneWildcardRules zone 1 zdataGone qAnCname rGoneCname) ∧
    (ZoneAnswerComplete zone 1 zdataAlias qAnCname rWwwCname ∧
      ZoneWildcardRules zone 1 zdataAlias qAnCname rWwwCname) ∧
    (ZoneAnswerComplete zone 1 zdataAlias qAnAny rWwwAny ∧
      ZoneWildcardRules zone 1 zdataAlias qAnAny rWwwAny) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨zsGone, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro _ qn hqn _ ht _ _ _ _ _ _ _ _ _; simp at hqn; subst hqn; exact absurd rfl ht
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have heq := answerName_noFollow (Or.inl rfl) han
      have h1 : Name.Equiv a.name anN := hanm.trans heq
      simp [zdataGone] at ha
      rcases ha with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨anCnameGone, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow (Or.inl rfl) han
    have hex : zone.NameExists 1 zdataGone n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anCnameGone, by simp, sameRR_refl _⟩
  · refine ⟨zsAlias, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro _ qn hqn _ ht _ _ _ _ _ _ _ _ _; simp at hqn; subst hqn; exact absurd rfl ht
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have heq := answerName_noFollow (Or.inl rfl) han
      have h1 : Name.Equiv a.name anN := hanm.trans heq
      simp [zdataAlias] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨anCnameWww, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow (Or.inl rfl) han
    have hex : zone.NameExists 1 zdataAlias n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anCnameWww, by simp, sameRR_refl _⟩
  · refine ⟨zsAlias, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro _ qn hqn _ _ ha _ _ _ _ _ _ _ _; simp at hqn; subst hqn; exact absurd rfl ha
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have heq := answerName_noFollow (Or.inr rfl) han
      have h1 : Name.Equiv a.name anN := hanm.trans heq
      simp [zdataAlias] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨anCnameWww, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow (Or.inr rfl) han
    have hex : zone.NameExists 1 zdataAlias n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anCnameWww, by simp, sameRR_refl _⟩

/-- Q1 negative: NXDOMAIN to the CNAME query at the alias `an.ex.` (which
exists), and NODATA to the ANY query there (leaving out the CNAME RR the
QTYPE selects), fail `ZoneAnswerComplete`. -/
theorem q1_neg_cname_nx_any_nodata :
    ¬ ZoneAnswerComplete zone 1 zdataGone qAnCname rGoneCnameNx ∧
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAnAny rWwwAnyNoData := by
  constructor
  · intro h
    exact h.2.2.1 anQCname (by simp) rfl anN (.question _ rfl) (by decide) (by decide) (Or.inl rfl) (by decide)
  · intro h
    obtain ⟨x, hx, -⟩ := h.2.2.2.2.1 rfl anQAny (by simp) (Or.inl rfl) anN (.question _ rfl) (by decide)
      (Or.inr (Or.inl rfl)) anCnameWww (by simp) rfl rfl (Or.inr (Or.inl rfl))
    cases hx

#print axioms answerName_noFollow
#print axioms q1_pos_cname_any_stop
#print axioms q1_neg_cname_nx_any_nodata


/-! ### Q1 at a wildcard owner: a CNAME or ANY query ends at the name it asks about

A name with no data that the wildcard `*.w.ex.` covers takes the
wildcard's CNAME with its own name as owner (RFC 4592 3.3.1, RFC 1034
4.3.3). A CNAME or ANY query there answers with that CNAME and does not
follow it (RFC 1034 4.3.2 step 3a), whether its target `gone.ex.` does not
exist or its target `t.ex.` holds an A RR. -/

/-- The only wildcard node `foo.w.ex.` can match, in a zone whose only
owners holding the label "*" are `*.w.ex.`, is `*.w.ex.`. -/
theorem wc_src_equiv {conf : List RR}
    (hconf : ∀ w ∈ conf, Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN)
    {n src : Name} (heq : Name.Equiv n wcQueryN) (hsrc : WildcardSource zone 1 conf n src) :
    Name.Equiv src wcCnameOwnerN := by
  obtain ⟨-, -, k, -, hkl, -, -, rfl, w, hw, -, -, hab⟩ := hsrc
  have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
  have hwn := hconf w hw hmem
  rw [hwn] at hab
  have hnc : Name.canon n = Name.canon wcQueryN := heq
  have hlen : n.length = 3 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  have hk : k = 1 := by
    have hsub : List.IsSuffix (Name.canon (wildcardLabel :: n.drop k)) (Name.canon wcCnameOwnerN) := hab
    have hlen2 : (wildcardLabel :: n.drop k).length ≤ wcCnameOwnerN.length := by
      have := hsub.length_le; simpa [Name.canon] using this
    match k with
    | 0 => exfalso; simp at hlen2; omega
    | 1 => rfl
    | 2 =>
      exfalso
      have h2 : Name.canon (n.drop 2) = Name.canon (wcQueryN.drop 2) := by
        unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 2) hnc
      have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 2))
          (Name.canon wcCnameOwnerN) := by
        rw [← h2]; exact hsub
      revert hsub'; decide
    | 3 =>
      exfalso
      have h3 : Name.canon (n.drop 3) = Name.canon (wcQueryN.drop 3) := by
        unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 3) hnc
      have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 3))
          (Name.canon wcCnameOwnerN) := by
        rw [← h3]; exact hsub
      revert hsub'; decide
    | k + 4 => exfalso; have := hkl; omega
  subst hk
  have hdrop1 : Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) := by
    unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
  show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
  rw [hdrop1]; decide

/-- `*.w.ex.` covers `foo.w.ex.` (and every name Equiv to it) in a zone of
`zone` where `foo.w.ex.` does not exist and `w.ex.` and `*.w.ex.` do. -/
theorem wc_src_of {conf : List RR} {n : Name} (heq : Name.Equiv n wcQueryN)
    (hne : ¬ zone.NameExists 1 conf wcQueryN)
    (hpar : zone.NameExists 1 conf (wcQueryN.drop 1)) (hwc : zone.NameExists 1 conf wcCnameOwnerN) :
    WildcardSource zone 1 conf n (wildcardLabel :: n.drop 1) := by
  have hnc : Name.canon n = Name.canon wcQueryN := heq
  have hlen : n.length = 3 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  have hdrop1 : Name.Equiv (n.drop 1) (wcQueryN.drop 1) := by
    show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1)
    unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
  have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) wcCnameOwnerN := by
    show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
    rw [show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) from hdrop1]; decide
  exact ⟨⟨by unfold Name.AtOrBelow; rw [hnc]; decide, fun c hc => by simp at hc⟩,
    fun h => hne ((nameExists_congr heq).mp h),
    1, by decide, by omega, (nameExists_congr hdrop1).mpr hpar,
    fun j hj1 hj2 => by omega, rfl, (nameExists_congr hsrc_eq).mpr hwc⟩

/-- A CNAME or ANY query for `foo.w.ex.` in a zone of `zone` whose only
wildcard is the CNAME `wc` at `*.w.ex.`, answered NOERROR (AA) with `wc`
alone, `foo.w.ex.` as its owner, meets `ZoneAnswerComplete` and
`ZoneWildcardRules`, whatever `wc`'s target holds. -/
theorem wc_stop {conf : List RR} {wc : RR} {qt : Fin (2 ^ 16)}
    (hzs : ZoneStructure zone 1 conf) (hqt : qt.val = RRType.cname ∨ qt.val = RRType.any)
    (hstar : ∀ w ∈ conf, Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN)
    (honly : ∀ a ∈ conf, Name.Equiv a.name wcCnameOwnerN → a = wc)
    (hnone : ∀ a ∈ conf, ¬ Name.Equiv a.name wcQueryN)
    (hnd : ∀ d ∈ conf, d.type.val ≠ 39)
    (hne : ¬ zone.NameExists 1 conf wcQueryN)
    (hpar : zone.NameExists 1 conf (wcQueryN.drop 1)) (hwcx : zone.NameExists 1 conf wcCnameOwnerN) :
    ZoneAnswerComplete zone 1 conf ⟨hdr 220 false 0 false false 0, [⟨wcQueryN, qt, 1⟩], [], [], []⟩
        ⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 conf ⟨hdr 220 false 0 false false 0, [⟨wcQueryN, qt, 1⟩], [], [], []⟩
        ⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ := by
  have hrc : (⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ :
      Message).rcode = Rcode.noError := rfl
  have hnx : (⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ :
      Message).rcode ≠ Rcode.nxDomain := by rw [hrc]; decide
  constructor
  · refine ⟨hzs, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => hnx, ?_, ?_,
      fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (not_beside_of hqt)⟩
    · intro _ qn hqn _ h1 h2 _ _ _ _ _ _ _ _
      simp at hqn; subst hqn
      rcases hqt with h | h
      · exact absurd h h1
      · exact absurd h h2
    · intro _ qn hqn _ n han _ _ a ha _ hanm _
      simp at hqn; subst hqn
      exact absurd (hanm.trans (answerName_noFollow hqt han)) (hnone a ha)
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow hqt han
    refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd), fun _ _ => ⟨fun _ => hnx,
      ?_, fun _ _ _ hb => absurd hb.1 (not_beside_of hqt), fun _ _ h => absurd h hnx,
      fun hno => absurd ⟨_, wc_src_of heq hne hpar hwcx⟩ hno⟩,
      fun hex => absurd ((nameExists_congr heq).mp hex) hne⟩
    intro src hsrc _ a ha _ hanm _ _
    have hae := honly a ha (hanm.trans (wc_src_equiv hstar heq hsrc))
    subst hae
    exact ⟨_, List.mem_singleton_self _, ⟨⟨heq.symm, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩

@[simp] def wcCnameGoneRR : RR := ⟨wcCnameOwnerN, 5, 1, 300, .cname goneN⟩
@[simp] def wcGoneData : List RR := [soaRR, ns1RR, nsA, wcCnameGoneRR]
@[simp] def wcQCname : Question := ⟨wcQueryN, 5, 1⟩
@[simp] def wcQAny : Question := ⟨wcQueryN, 255, 1⟩
@[simp] def qWcCname : Message := ⟨hdr 220 false 0 false false 0, [wcQCname], [], [], []⟩
@[simp] def qWcAny : Message := ⟨hdr 220 false 0 false false 0, [wcQAny], [], [], []⟩
@[simp] def rWcGoneCnameNx : Message :=
  ⟨hdr 220 true 0 true false 3, [wcQCname], [{ wcCnameGoneRR with name := wcQueryN }], [soaSent], []⟩
@[simp] def rWcTAnyNoData : Message := ⟨hdr 220 true 0 true false 0, [wcQAny], [], [soaSent], []⟩

theorem zsWcGone : ZoneStructure zone 1 wcGoneData := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [wcGoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [wcGoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [wcGoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [wcGoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht

theorem wcGone_star : ∀ w ∈ wcGoneData,
    Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN := by
  intro w hw hmem
  simp [wcGoneData] at hw
  rcases hw with rfl | rfl | rfl | rfl
  all_goals first | rfl | (revert hmem; decide)

theorem audit_star : ∀ w ∈ auditZoneData,
    Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN := by
  intro w hw hmem
  simp [auditZoneData] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (revert hmem; decide)

theorem wcGone_only : ∀ a ∈ wcGoneData, Name.Equiv a.name wcCnameOwnerN → a = wcCnameGoneRR := by
  intro a ha h
  simp [wcGoneData] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals first | rfl | exact absurd h (by decide)

theorem audit_only : ∀ a ∈ auditZoneData, Name.Equiv a.name wcCnameOwnerN → a = wcCnameRR := by
  intro a ha h
  simp [auditZoneData] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact absurd h (by decide)

/-- Q1 positive at a wildcard owner: CNAME and ANY queries for `foo.w.ex.`,
which `*.w.ex. CNAME gone.ex.` covers (`gone.ex.` does not exist), and
CNAME and ANY queries for `foo.w.ex.` with `*.w.ex. CNAME t.ex.` (`t.ex.`
holds an A RR), each answered NOERROR with the CNAME owned by `foo.w.ex.`
alone, meet `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem q1_pos_wildcard_cname_any_stop :
    (ZoneAnswerComplete zone 1 wcGoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 wcGoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩) ∧
    (ZoneAnswerComplete zone 1 wcGoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 wcGoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩) ∧
    (ZoneAnswerComplete zone 1 auditZoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 auditZoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameRR with name := wcQueryN }], [], []⟩) ∧
    (ZoneAnswerComplete zone 1 auditZoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 auditZoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameRR with name := wcQueryN }], [], []⟩) := by
  have hg1 : ∀ a ∈ wcGoneData, ¬ Name.Equiv a.name wcQueryN := by decide
  have hg2 : ∀ d ∈ wcGoneData, d.type.val ≠ 39 := by decide
  have ha1 : ∀ a ∈ auditZoneData, ¬ Name.Equiv a.name wcQueryN := by decide
  have ha2 : ∀ d ∈ auditZoneData, d.type.val ≠ 39 := by decide
  refine ⟨wc_stop zsWcGone (Or.inl rfl) wcGone_star wcGone_only hg1 hg2 (by decide) (by decide) (by decide),
    wc_stop zsWcGone (Or.inr rfl) wcGone_star wcGone_only hg1 hg2 (by decide) (by decide) (by decide),
    wc_stop auditZoneStructure (Or.inl rfl) audit_star audit_only ha1 ha2 (by decide) (by decide) (by decide),
    wc_stop auditZoneStructure (Or.inr rfl) audit_star audit_only ha1 ha2 (by decide) (by decide) (by decide)⟩

/-- Q1 negative at a wildcard owner: NXDOMAIN to the CNAME query for
`foo.w.ex.` under `*.w.ex. CNAME gone.ex.` (the wildcard covers the name, and
QTYPE CNAME takes the CNAME itself), and NODATA to the ANY query for
`foo.w.ex.` under `*.w.ex. CNAME t.ex.` (leaving out the synthesized CNAME
the QTYPE selects), fail `ZoneWildcardRules`. -/
theorem q1_neg_wildcard_cname_nx_any_nodata :
    ¬ ZoneWildcardRules zone 1 wcGoneData qWcCname rWcGoneCnameNx ∧
    ¬ ZoneWildcardRules zone 1 auditZoneData qWcAny rWcTAnyNoData := by
  constructor
  · intro h
    have hnd : ¬ zone.DnameMatch 1 wcGoneData wcQueryN := by
      rintro ⟨d, hd, -, ht, -⟩
      simp [wcGoneData] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp at ht
    exact ((h wcQCname (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1 (by decide) hnd).1
      ⟨_, wc_src_of rfl (by decide) (by decide) (by decide), Or.inl rfl⟩ (by decide)
  · intro h
    have hnd : ¬ zone.DnameMatch 1 auditZoneData wcQueryN := by
      rintro ⟨d, hd, -, ht, -⟩
      simp [auditZoneData] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    obtain ⟨x, hx, -⟩ := ((h wcQAny (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) hnd).2.1 _ (wc_src_of rfl (by decide) (by decide) (by decide)) rfl wcCnameRR (by simp) rfl
      (by decide) (Or.inr rfl) (fun _ hb => absurd hb.1 (by decide))
    cases hx

#print axioms wc_src_equiv
#print axioms wc_src_of
#print axioms wc_stop
#print axioms q1_pos_wildcard_cname_any_stop
#print axioms q1_neg_wildcard_cname_nx_any_nodata


/-! ### A later DNAME overflow gives the chain's RCODE

RFC 6672 2.2: a substitution longer than 255 octets gives YXDOMAIN. RFC
6604 3: the RCODE of a chain is that of its last name. When the name a
DNAME redirects reaches a second DNAME whose substitution overflows, the
earlier step keeps its DNAME and synthesized CNAME and the response is
YXDOMAIN; a YXDOMAIN with no such later DNAME still fails. -/

theorem wireLength_cons (l : Label) (ls : Name) : Name.wireLength (l :: ls) = l.length + 1 + Name.wireLength ls := rfl

theorem wireLength_canon : ∀ n : Name, Name.wireLength (Name.canon n) = Name.wireLength n
  | [] => rfl
  | l :: ls => by
    show (Label.canon l).length + 1 + Name.wireLength (Name.canon ls) = l.length + 1 + Name.wireLength ls
    rw [wireLength_canon ls]; simp [Label.canon]

theorem wireLength_congr {a b : Name} (h : Name.Equiv a b) : Name.wireLength a = Name.wireLength b := by
  rw [← wireLength_canon a, ← wireLength_canon b]; exact congrArg _ h

/-- Whether a substitution overflows does not depend on the case of the
name. -/
theorem dnameSubstitute_yx_congr {a b : Name} (o t : Name) (h : Name.Equiv a b) :
    a.dnameSubstitute o t = .yxdomain ↔ b.dnameSubstitute o t = .yxdomain := by
  have hc : a.map Label.canon = b.map Label.canon := h
  have hlen : a.length = b.length := by
    have := congrArg List.length hc; simpa using this
  have hdrop : ∀ k, Name.canon (a.drop k) = Name.canon (b.drop k) := fun k => by
    unfold Name.canon; rw [List.map_drop, List.map_drop, hc]
  have hwl : ∀ k, Name.wireLength (a.take k ++ t) = Name.wireLength (b.take k ++ t) := fun k => by
    apply wireLength_congr
    show Name.canon (a.take k ++ t) = Name.canon (b.take k ++ t)
    unfold Name.canon; rw [List.map_append, List.map_append, List.map_take, List.map_take, hc]
  rw [Name.dnameSubstitute_overflow, Name.dnameSubstitute_overflow]
  unfold Name.dnameReplacement
  simp only [hlen, hdrop]
  split
  · constructor
    · rintro ⟨x, hx, hl⟩; simp only [Option.some.injEq] at hx; subst hx
      exact ⟨_, rfl, by rw [← hwl]; exact hl⟩
    · rintro ⟨x, hx, hl⟩; simp only [Option.some.injEq] at hx; subst hx
      exact ⟨_, rfl, by rw [hwl]; exact hl⟩
  · simp

/-- A name of 255 octets: three labels of 63 octets and one of 61. -/
@[simp] def longN : Name :=
  nm ["aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"]
/-- `t.ex. DNAME` the long name. -/
@[simp] def dname2RR : RR := ⟨targetN, 39, 1, 300, .fields [] [longN] []⟩
@[simp] def yxZoneData : List RR := [soaRR, ns1RR, nsA, dnameRR, dname2RR]
/-- YXDOMAIN to `a.d.ex. A`: the DNAME `d.ex.`, the CNAME it gives
`a.d.ex. -> a.t.ex.`, and the DNAME `t.ex.` whose substitution of `a.t.ex.`
overflows. -/
@[simp] def rDnameYx2 : Message :=
  ⟨hdr 103 true 0 true false 6, [dnameQ], [dnameRR, dnameSynthCname, dname2RR], [], []⟩
/-- YXDOMAIN to `a.d.ex. A` with the redirect `a.d.ex. -> a.t.ex.` and no
DNAME that overflows. -/
@[simp] def rDnameYxBad : Message :=
  ⟨hdr 103 true 0 true false 6, [dnameQ], [dnameRR, dnameSynthCname, dnameTargetA], [], []⟩

theorem answerName_dnameYx2 : ∀ n, AnswerName dnameQ rDnameYx2.answer 1 n →
    Name.Equiv n dnameSubN ∨ Name.Equiv n dnameSynthTargetN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rDnameYx2] at hr
    rcases hr with rfl | rfl | rfl
    · simp at ht
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- `a.d.ex.` (and every name Equiv to it) is redirected by `d.ex. DNAME
t.ex.` to a name Equiv to `a.t.ex.`. -/
theorem dname_sub_redirect {n : Name} (heq : Name.Equiv n dnameSubN) :
    n.dnameSubstitute dnameOwnerN targetN = .redirected (n.take 1 ++ targetN) ∧
      Name.Equiv dnameSynthTargetN (n.take 1 ++ targetN) := by
  have hnc : Name.canon n = Name.canon dnameSubN := heq
  have hlen : n.length = 3 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  constructor
  · rcases n with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hc : [Label.canon l0, Label.canon l1, Label.canon l2] = [[97], [100], [101, 120]] :=
        hnc.trans (by decide)
      simp only [List.cons.injEq] at hc
      obtain ⟨hl0, hl1, hl2, -⟩ := hc
      have hl0len : l0.length = 1 := by
        have := congrArg List.length hl0; simpa [Label.canon] using this
      have hd1 : Label.canon [100] = [100] := by decide
      have hd2 : Label.canon [101, 120] = [101, 120] := by decide
      simp [Name.dnameSubstitute, Name.dnameReplacement, dnameOwnerN, targetN, nm, asciiLabel,
        Name.wireLength, Name.canon, hl1, hl2, hd1, hd2, hl0len]
    · simp at hlen
  · have htake1 : Name.canon (n.take 1) = Name.canon (dnameSubN.take 1) := by
      unfold Name.canon; rw [List.map_take, List.map_take]; exact congrArg (List.take 1) hnc
    show Name.canon dnameSynthTargetN = Name.canon (n.take 1 ++ targetN)
    have happ : Name.canon (n.take 1 ++ targetN) = Name.canon (n.take 1) ++ Name.canon targetN :=
      List.map_append ..
    rw [happ, htake1]; decide

/-- Q-yx positive: `a.d.ex. A` in the zone with `d.ex. DNAME t.ex.` and
`t.ex. DNAME` a 255-octet name: YXDOMAIN with both DNAMEs and the CNAME
`a.d.ex. -> a.t.ex.` meets `ZoneWildcardRules`. -/
theorem qyx_pos_two_hop : ZoneWildcardRules zone 1 yxZoneData qDname rDnameYx2 := by
  have hyx : dnameSynthTargetN.dnameSubstitute targetN longN = .yxdomain := by decide
  have hreach : AnswerName dnameQ rDnameYx2.answer 1 dnameSynthTargetN :=
    .cname dnameSynthCname dnameSynthTargetN (by simp) rfl rfl rfl (.question _ rfl) (by decide) (by decide)
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  rcases answerName_dnameYx2 n han with heq | heq
  · have hdm : zone.DnameMatch 1 yxZoneData n := by
      refine ⟨dnameRR, by simp, rfl, rfl, by decide, ?_, ?_⟩
      · unfold Name.AtOrBelow; rw [show Name.canon n = Name.canon dnameSubN from heq]; decide
      · intro h; exact absurd (heq.symm.trans h) (by decide)
    refine ⟨?_, fun _ hnd => absurd hdm hnd, fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    intro _ d hd _ hdt _ hnb _ tgt htg
    simp [yxZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at hdt
    · simp at htg; subst htg
      obtain ⟨hsub, hn'eq⟩ := dname_sub_redirect heq
      change (n.dnameSubstitute dnameOwnerN targetN = .yxdomain → _) ∧
        (∀ n', n.dnameSubstitute dnameOwnerN targetN = .redirected n' → _)
      rw [hsub]
      refine ⟨(fun h => by cases h), fun n' hn' => ?_⟩
      cases hn'
      refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, dname2RR, by simp, rfl, rfl, dnameSynthTargetN, hreach, by decide,
          by decide, longN, rfl, hyx⟩)), rfl, ⟨dnameRR, by simp, sameRR_refl _⟩,
        ⟨dnameSynthCname, by simp, heq.symm, ⟨rfl, rfl, rfl, targetN, dnameSynthTargetN, rfl, rfl,
          dnameSynthTargetN, by decide, rfl⟩, rfl⟩⟩
    · exfalso
      have : Name.AtOrBelow dnameSubN targetN := by
        unfold Name.AtOrBelow at hnb ⊢; rw [← show Name.canon n = Name.canon dnameSubN from heq]; exact hnb
      revert this; decide
  · have hdm : zone.DnameMatch 1 yxZoneData n := by
      refine ⟨dname2RR, by simp, rfl, rfl, by decide, ?_, ?_⟩
      · unfold Name.AtOrBelow; rw [show Name.canon n = Name.canon dnameSynthTargetN from heq]; decide
      · intro h; exact absurd (heq.symm.trans h) (by decide)
    refine ⟨?_, fun _ hnd => absurd hdm hnd, fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    intro _ d hd _ hdt _ hnb _ tgt htg
    simp [yxZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at hdt
    · exfalso
      have : Name.AtOrBelow dnameSynthTargetN dnameOwnerN := by
        unfold Name.AtOrBelow at hnb ⊢; rw [← show Name.canon n = Name.canon dnameSynthTargetN from heq]
        exact hnb
      revert this; decide
    · simp at htg; subst htg
      have hyxn : n.dnameSubstitute targetN longN = .yxdomain :=
        (dnameSubstitute_yx_congr targetN longN heq).mpr hyx
      refine ⟨fun _ => ⟨rfl, rfl, dname2RR, by simp, sameRR_refl _⟩, fun n' hn' => ?_⟩
      exact absurd (hyxn.symm.trans hn') (by simp)

/-- Q-yx negative: YXDOMAIN to `a.d.ex. A` in the zone with only `d.ex.
DNAME t.ex.`, whose redirect of `a.d.ex.` does not overflow, fails
`ZoneWildcardRules`, though the answer holds the DNAME, the synthesized CNAME
and `a.t.ex.`'s A RR. -/
theorem qyx_neg_unjustified : ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameYxBad := by
  intro h
  obtain ⟨hsub, -⟩ := dname_sub_redirect (n := dnameSubN) rfl
  have h1 := ((h dnameQ (by simp) rfl dnameSubN (.question _ rfl) (by decide)).1 (by decide)
    dnameRR (by simp) rfl rfl (by decide) (by decide) (by decide) targetN rfl).2 _ hsub
  rcases h1.1 with hr | hr | ⟨-, d2, hd2, ht2, -, n2, han2, hb2, -, t2, hr2, hy2⟩ | ⟨hr, -⟩
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  rotate_left
  · exact absurd hr (by decide)
  · simp [rDnameYxBad] at hd2
    rcases hd2 with rfl | rfl | rfl <;> simp at ht2
    simp at hr2; subst hr2
    have hreach : ∀ n, AnswerName dnameQ rDnameYxBad.answer 1 n →
        Name.Equiv n dnameSubN ∨ Name.Equiv n dnameSynthTargetN := answerName_dname
    rcases hreach n2 han2 with heq | heq
    · have := (dnameSubstitute_yx_congr dnameOwnerN targetN heq).mp hy2
      revert this; decide
    · have : Name.AtOrBelow dnameSynthTargetN dnameOwnerN := by
        unfold Name.AtOrBelow at hb2 ⊢; rw [← show Name.canon n2 = Name.canon dnameSynthTargetN from heq]
        exact hb2
      revert this; decide

#print axioms dnameSubstitute_yx_congr
#print axioms qyx_pos_two_hop
#print axioms qyx_neg_unjustified

end Dns.AuditWitnesses
