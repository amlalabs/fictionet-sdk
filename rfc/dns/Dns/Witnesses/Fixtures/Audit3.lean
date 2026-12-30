import Dns.Witnesses.Fixtures.Audit2

attribute [-simp] List.reduceReplicate

section

namespace Dns.AuditWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode

set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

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
    exact (h.2.2.1 anQCname (by simp) rfl anN (.question _ rfl) (by decide) (by decide) (Or.inl rfl)).1 (by decide)
  · intro h
    obtain ⟨x, hx, -⟩ := h.2.2.2.2.1 rfl anQAny (by simp) (Or.inl rfl) anN (.question _ rfl) (by decide)
      (Or.inr (Or.inl rfl)) anCnameWww (by simp) rfl rfl (Or.inr (Or.inl rfl))
    cases hx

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
      Message).rcode ≠ Rcode.nxDomain ∧ (⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩],
        [{ wc with name := wcQueryN }], [], []⟩ : Message).rcode ≠ Rcode.yxDomain := by rw [hrc]; decide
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
      ?_, fun _ _ _ hb => absurd hb.1 (not_beside_of hqt), fun _ _ h => absurd h (not_or.mpr hnx),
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
    exact (((h wcQCname (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1 (by decide) hnd).1
      ⟨_, wc_src_of rfl (by decide) (by decide) (by decide), Or.inl rfl⟩).1 (by decide)
  · intro h
    have hnd : ¬ zone.DnameMatch 1 auditZoneData wcQueryN := by
      rintro ⟨d, hd, -, ht, -⟩
      simp [auditZoneData] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    obtain ⟨x, hx, -⟩ := ((h wcQAny (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) hnd).2.1 _ (wc_src_of rfl (by decide) (by decide) (by decide)) rfl wcCnameRR (by simp) rfl
      (by decide) (Or.inr rfl) (fun _ hb => absurd hb.1 (by decide))
    cases hx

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

end Dns.AuditWitnesses

end
