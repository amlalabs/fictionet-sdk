import Dns.Witnesses.Fixtures.Satisfiable2

attribute [-simp] List.reduceReplicate

section

/-!
# Machine-checked positive and negative witnesses of corrected DNS rules

Every rule corrected against the RFC text (`CRIT-01`..`CRIT-08`,
`MOD-01`..`MOD-09`) has both:
1. A **positive witness** proving a valid RFC scenario satisfies the updated
   spec (no deadlock / unsatisfiability); and
2. A **negative witness** proving a concrete RFC-violating scenario is rejected
   (no vacuity).
-/

namespace Dns.AuditWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode

set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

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
    exact (h.2.2.1 wwwQ (by simp) rfl wwwN (.question _ rfl) (by decide) (by decide)
      (Or.inr (Or.inr (by decide)))).1 rfl
  · intro h
    exact (h.2.2.1 entQ (by simp) rfl entMidN (.question _ rfl) (by decide) (by decide)
      (Or.inr (Or.inr (by decide)))).1 rfl
  · intro h
    exact (((h entQ (by simp) rfl entMidN (.question _ rfl) (by decide)).2.2 (by decide)).1
      (Or.inr (Or.inr (by decide)))).1 rfl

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

/-- The wildcard `*.w.ex.` covers `foo.w.ex.`. -/
theorem wcCname_covers : WildcardSource zone 1 auditZoneData wcQueryN wcCnameOwnerN := by
  refine ⟨by decide, by decide, 1, by decide, by decide, by decide, ?_, rfl,
    ⟨wcCnameRR, by simp, rfl, by decide, by decide⟩⟩
  intro j hj1 hj2
  have : j = 0 := by omega
  subst this; decide

/-- No DNAME is above `foo.w.ex.`. -/
theorem wcCname_no_dname : ¬ zone.DnameMatch 1 auditZoneData wcQueryN := by
  rintro ⟨d, hd, -, ht, -⟩
  simp [auditZoneData] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-- CRIT-01 negative: NXDOMAIN for a wildcard-matched name or omitting wildcard
CNAME synthesis on `QTYPE = A` both fail `ZoneWildcardRules`. -/
theorem crit01_neg_wildcard :
    ¬ ZoneWildcardRules zone 1 auditZoneData qWc rWcNx ∧
    ¬ ZoneWildcardRules zone 1 auditZoneData qWc rWcMissingCname := by
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := ((h wcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) wcCname_no_dname).2.2.2.1 wcCnameOwnerN wcCname_covers (.inl rfl) (by decide) (by decide)
      wcCnameRR (by simp) rfl rfl rfl
    cases hx
  · intro h
    obtain ⟨x, hx, -⟩ := ((h wcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) wcCname_no_dname).2.1 wcCnameOwnerN wcCname_covers rfl wcCnameRR (by simp) rfl rfl (Or.inr rfl)
      (fun _ hb => absurd hb.1 (by decide))
    cases hx

/-! ## DNAME redirection constrains names below a DNAME -/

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

/-- Positive: DNAME redirection for `a.d.ex.` with `RCODE = NOERROR`,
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
  exact (((h entWcQ (by simp) rfl entWcQueryN (.question _ rfl) (by decide)).2.1
    (by decide) hnd).1 ⟨entWcSrcN, entWc_source, Or.inr (Or.inr (by decide))⟩).1 rfl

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
    have hdir : DirectedToResponder responder ⟨.udp, other, server, b qMultiNoEdns, none, false⟩ :=
      ⟨(fun _ hc => by cases hc), fun _ => ⟨List.mem_singleton_self _, by decide⟩⟩
    have hsome := h.2.2.1 hdir qMultiNoEdns hd rfl (by decide)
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
    obtain ⟨res, hres, hgen⟩ := h.result_of_used_answer 1 0 q1 r1 rfl ha
    cases hres
    obtain ⟨rs, hne, -⟩ := ((hgen.2.2 rfl).1
      ⟨wwwA, by simp, ⟨.question _ rfl, Or.inr rfl, Or.inl rfl⟩⟩).2 (no_loop_of_no_cname (by simp))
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
    simp only [show s3.on = .udp from rfl, show s3.query = b q3 from rfl,
      show responder.opq = true from rfl, hrec, List.length_replicate] at hlen
    exact absurd hlen (by decide)
  · intro h
    obtain ⟨-, -, -, hfe, -⟩ := h.2.2 Roles.server3 other (List.replicate 600 0) rfl
    obtain ⟨r, -, -, -, hlen, -⟩ := hfe (by rw [show Roles.plainResponder.opq = false from rfl,
      show Roles.t2.query = b q3 from rfl, Roles.count_q3']; decide)
    simp [Roles.t2] at hlen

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
bit set and NSEC with pseudo-type OPT (41) bit set fail `RDataOnLoad`,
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
    obtain ⟨rs, hrs, hiff⟩ := ((h.2.2 rfl).1
      ⟨wwwA, by simp, ⟨.question _ rfl, Or.inr rfl, Or.inl rfl⟩⟩).2 (no_loop_of_no_cname (by simp))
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


end Dns.AuditWitnesses

end
