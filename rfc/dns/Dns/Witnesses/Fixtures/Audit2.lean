import Dns.Witnesses.Fixtures.Audit1

attribute [-simp] List.reduceReplicate

section

namespace Dns.AuditWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode

set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-! ## Claude Cross-Model Audit Witnesses (`N1`–`N13`, `N17`, `N18`)

Every Claude counterexample from `audit-claude-dhcp-dns-cx/` is converted into
a permanent machine-checked witness paired with a concrete non-trivial positive
witness exercising each fixed rule's real branch. -/

/-! ### NXDOMAIN at the end of an in-zone CNAME chain -/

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

/-- Positive: RFC 2308 2.1 Type 2 NXDOMAIN after an in-zone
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

/-- Negative: answering `an.ex. A` with `[anCnameGone]` and `NOERROR` when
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

/-! ### DNAME responses cannot omit DNAME/CNAME or return bare NXDOMAIN/NODATA -/

@[simp] def rDnameNx : Message := ⟨hdr 103 true 0 true false 3, [dnameQ], [], [soaSent], []⟩
@[simp] def rDnameNoData : Message := ⟨hdr 103 true 0 true false 0, [dnameQ], [], [soaSent], []⟩

/-- Negative: bare NXDOMAIN and bare NODATA below a DNAME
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

/-! ### `ServedOk` binds zone rules and `NotImpResponse` -/

@[simp] def rLie : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [], [], []⟩
@[simp] def rStatus : Message := ⟨hdr 8 true 2 false false 0, [wwwQ], [], [], []⟩
def sLie : Served := ⟨.udp, client 40007, server, b q7, some (server, client 40007, b rLie), false⟩
def sStatus : Served := ⟨.udp, other, server, b q8, some (server, other, b rStatus), false⟩

/-- Positive: `served_s1` (`www.ex. A`) and `served_s8` (STATUS -> NOTIMP)
satisfy `ServedOk responder` with full zone and opcode enforcement. -/
theorem n3_pos_served_ok : ServedOk responder s1 ∧ ServedOk responder s8 :=
  ⟨served_s1, served_s8⟩

/-- Negative: lying empty NOERROR for `www.ex. A` and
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

/-! ### CNAME at QNAME must be copied and in-zone target followed -/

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

/-- Positive: answering `an.ex. A` with `[anCnameWww, wwwA]` satisfies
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

/-- Negative: omitting the CNAME (`rAnNoData`) or omitting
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

/-! ### Parent AA is allowed for DS/NSEC at a zone cut -/

@[simp] def cutSubZ : Name := nm ["sub", "ex"]
@[simp] def cutZone : Zone := ⟨exN, [cutSubZ]⟩
@[simp] def subDs : RR := ⟨cutSubZ, 43, 1, 3600, .unknown [0, 1, 8, 2, 0xAA, 0xBB]⟩
@[simp] def dsQ : Question := ⟨cutSubZ, 43, 1⟩
@[simp] def rDs : Message := ⟨hdr 300 true 0 true false 0, [dsQ], [subDs], [], []⟩
@[simp] def subNsQ : Question := ⟨cutSubZ, 2, 1⟩
@[simp] def rSubNsAa : Message := ⟨hdr 301 true 0 true false 0, [subNsQ], [], [], []⟩

/-- Positive: RFC 4035 2.6 parent DS at a zone cut with AA set
satisfies `AaOnlyForServedZones`. -/
theorem n5_pos_parent_cut_ds : AaOnlyForServedZones [(cutZone, 1)] rDs := by
  intro _
  refine ⟨fun q hq => ?_, fun a ha _ => ?_⟩
  · simp at hq; subst hq
    exact ⟨(cutZone, 1), by simp, Or.inr ⟨cutSubZ, by simp, rfl, Or.inl rfl⟩, rfl⟩
  · simp at ha; subst ha
    exact ⟨(cutZone, 1), by simp, Or.inr ⟨cutSubZ, by simp, rfl, Or.inl rfl⟩, rfl⟩

/-- Negative: AA set on a delegation NS query at a zone cut still fails
`AaOnlyForServedZones` (RFC 2181 6.1, 6.2). -/
theorem n5_neg_parent_cut_ns : ¬ AaOnlyForServedZones [(cutZone, 1)] rSubNsAa := by
  intro h
  obtain ⟨z, hz, hc | ⟨c, hcm, _, hty⟩, -⟩ := (h rfl).1 subNsQ (by simp)
  · simp at hz; subst hz; revert hc; decide
  · simp at hz; subst hz; revert hty; decide

/-! ### `NonEdnsServedOk` forbids silence on `QDCOUNT > 1` -/

def sMultiNonEdns : Served :=
  ⟨.udp, other, Roles.server3, b qMultiNoEdns, some (Roles.server3, other, b rMultiFormErr), false⟩

theorem dec_rMultiFormErr : decode (b rMultiFormErr) = .ok rMultiFormErr := of_okIs (by decide +kernel)
theorem lit_rMultiFormErr : rMultiFormErr.literalSpelling (b rMultiFormErr) = true := by decide +kernel
theorem enc_rMultiFormErr : Encodes rMultiFormErr (b rMultiFormErr) :=
  ⟨⟨rMultiFormErr, dec_rMultiFormErr, rfl⟩, lit_rMultiFormErr, sr_rMultiFormErr⟩

/-- Positive: non-EDNS responder replying FORMERR to `QDCOUNT = 2` satisfies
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

/-- Negative: staying silent on `QDCOUNT = 2` fails
`NonEdnsServedOk`. -/
theorem n6_neg_nonEdns_silent :
    ¬ NonEdnsServedOk Roles.plainResponder ⟨.udp, other, Roles.server3, b qMultiNoEdns, none, false⟩ := by
  intro h
  have hd : decodeWith false (b qMultiNoEdns) = .ok qMultiNoEdns := of_okIs (by decide +kernel)
  have hsome := h.2.1 (fun _ hc => by cases hc) qMultiNoEdns hd rfl (by decide)
  cases hsome

/-! ### `LookupOk` rejects one-shot give-up and enforces retry backoff -/

/-- Positive: `l5` retransmits `1 + 3` times with valid exponential backoff
and satisfies `LookupOk`. -/
theorem n7_pos_retransmitted_lookup : LookupOk requestor l5 := lookup_l5

/-- Negative: giving up after one UDP send (`finish deadPrefix`)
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

/-! ### A referral is not reported as `.dataNotFound` -/

@[simp] def refNs : RR := ⟨wwwN, 2, 1, 3600, .ns nsN⟩
@[simp] def rRef : Message := ⟨hdr 7 true 0 false false 0, [wwwQ], [], [refNs], [.rr nsA]⟩
@[simp] def rRealNoData : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [], [soaSent], []⟩
def lRef : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40000) server (b q7),
      .received 1000 .udp server (client 40000) (b rRef)],
    some 1, some .dataNotFound, 1000, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

/-- Positive: an unresolved referral maps to `.temporaryFailure`, while a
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

/-- Negative: a referral cannot produce `.dataNotFound` under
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
  obtain ⟨res, hres, hgen⟩ := h.result_of_used_answer 1 0 q7 rRef rfl ha
  cases hres
  exact hnot hgen

/-! ### Failure and dead-server caches bounded from admission time -/

def longFail : FailureEntry := ⟨server2.addr, some wwwQ, 1000000, 1000300⟩

/-- Positive: admitting `dead` at time 1030 satisfies `FailureCacheAdmit`,
`DeadServerCacheUpdate`, and `dead.Applies 1030`. -/
theorem n9_pos_failure_cache :
    FailureCacheAdmit 1030 dead ∧
    DeadServerCacheUpdate (fun _ => False) 1030 [] [dead] ∧
    dead.Applies 1030 wwwQ server2.addr := by
  refine ⟨⟨rfl, by decide⟩, ⟨?_, ?_, ?_⟩, ⟨by decide, by decide, rfl, fun t ht => by cases ht; exact ⟨rfl, rfl, rfl⟩⟩⟩
  · intro e he; simp at he; subst he; exact ⟨by decide, fun h => by cases h⟩
  · intro e he; simp at he; subst he; exact ⟨by decide, by decide⟩
  · intro e he; simp at he; subst he; exact Or.inr ⟨rfl, by decide⟩

/-- Negative: future-dated `longFail` (`cached = 1000000`)
neither applies at time 0 nor passes `FailureCacheAdmit 0` or `ServerFailureCacheUpdate 0`. -/
theorem n9_neg_future_cached :
    ¬ longFail.Applies 0 wwwQ server2.addr ∧
    ¬ FailureCacheAdmit 0 longFail ∧
    ¬ ServerFailureCacheUpdate 0 [] [longFail] := by
  refine ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide), fun h => ?_⟩
  exact absurd (h.2.1 longFail (by simp)).1 (by decide)

/-! ### `AnyTransmissionUsableRecommended` agrees with RFC 5452 9.1 -/

/-- Positive: rejecting an off-path response (`other`) and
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

/-- Negative: rejecting a valid RFC 5452-matching reply fails
`AnyTransmissionUsableRecommended`. -/
theorem n10_neg_rejects_valid_match :
    ¬ AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 false := by
  intro h
  have h1 := h ⟨(client 40000, server, q1), by simp, by unfold ResolverResponseMatches; decide⟩
  cases h1

/-! ### `UnpredictableQueryIdentity` rejects a fixed source port -/

def fixedPortWeight : Unit → Fin (2 ^ 16) → Fin (2 ^ 16) → Nat :=
  fun _ _ port => if port.val = 53 then 1 else 0

/-- Positive: uniform distribution over all available `QueryPortRange` ports
satisfies `UnpredictableQueryIdentity`. -/
theorem n11_pos_full_range :
    UnpredictableQueryIdentity (History := List Message) (fun _ => False)
      (fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0) :=
  unpredictable

/-- Negative: a fixed-port-53 resolver fails
`UnpredictableQueryIdentity` when other ports are available (`unavailable = False`). -/
theorem n11_neg_fixed_port :
    ¬ UnpredictableQueryIdentity (History := Unit) (fun _ => False) fixedPortWeight := by
  intro h
  obtain ⟨c, hc, hport⟩ := h ()
  have h1024 := (hport 0 1024).1 ⟨Or.inr (by decide), id⟩
  simp [fixedPortWeight] at h1024
  omega

/-! ### `NegativeCacheServes` requires the exact decremented SOA TTL -/

@[simp] def soaZero : RR := { soaSent with ttlRaw := 0 }
@[simp] def r11z : Message := ⟨hdr 11 true 0 false false 3, [subQ], [], [soaZero], []⟩

/-- Positive: serving `n1` at 1100 with exact decremented TTL 210 (`1310 - 1100`)
satisfies `NegativeCacheServes`. -/
theorem n12_pos_exact_decremented : NegativeCacheServes 1100 [n1] n1 q11 r11 := negServes

/-- Negative: serving `n1` at 1100 with TTL 0 instead of 210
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

/-- Positive: staying silent when a TCP session is closed/unavailable
satisfies `ServedOk`. -/
theorem n13_pos_closed_tcp_silent :
    ServedOk responder { s6 with reply := none, sessionUnavailable := true } :=
  ⟨fun h => absurd (h.1 1 rfl) (by decide),
    fun h => absurd (h.1 1 rfl) (by decide),
    fun h => absurd (h.1 1 rfl) (by decide),
    fun _ _ _ h => by cases h⟩

/-- Negative: 5 UDP retransmissions with distinct query IDs to one address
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

/-! ### Relaying CAA/NSEC vs provisioning load & TKEY bit -/

def nsecOpt : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] [0, 6, 0, 0, 0, 0, 0x02, 0x40]⟩
def caaRes : RR := ⟨wwwN, 257, 1, 60, .fields [1, 5, 105, 115, 115, 117, 101] [] [97]⟩
def upstreamRelay : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecOpt, caaRes], [], []⟩
def tkeyBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x40]
def nonMetaBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x80]
def nsecTkey : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] tkeyBitmap⟩
def nsecNonMeta : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] nonMetaBitmap⟩

/-- Positive: a resolver relaying upstream CAA (reserved flag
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

/-- Negative: loading CAA with reserved flag bits or NSEC with OPT pseudo-type
bit at provisioning time fails `RDataOnLoad`. -/
theorem n17_neg_load_bad_caa_nsec : ¬ RDataOnLoad caaRes ∧ ¬ RDataOnLoad nsecOpt := by
  decide +kernel

/-- Positive: NSEC bitmap with non-meta type 248 (`0x80` in octet 31) passes
`typeBitmapsNoPseudo` and `RDataOnLoad`. -/
theorem n18_pos_non_pseudo_bitmap :
    typeBitmapsNoPseudo nonMetaBitmap = true ∧ RDataOnLoad nsecNonMeta := by
  decide +kernel

/-- Negative: NSEC bitmap with TKEY (249, `0x40` in octet 31)
fails `typeBitmapsNoPseudo` and `RDataOnLoad`. -/
theorem n18_neg_tkey_rejected :
    typeBitmapsNoPseudo tkeyBitmap = false ∧ ¬ RDataOnLoad nsecTkey := by
  decide +kernel


end Dns.AuditWitnesses

end
