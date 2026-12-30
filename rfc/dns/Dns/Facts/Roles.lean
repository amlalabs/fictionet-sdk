import Dns.Facts.Satisfiable
import Dns.Spec.Roles

section

namespace Dns.Roles
open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode
set_option linter.unusedSimpArgs false
-- The big TXT record keeps its two character-strings as `List.replicate`:
-- simp does not write out their 510 octets.
attribute [-simp] List.reduceReplicate
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
theorem dec_qe : decode (b qe) = .ok qe := of_okIs (by decide +kernel)
theorem dec_re : decode (b re) = .ok re := of_okIs (by decide +kernel)
theorem lit_re : re.literalSpelling (b re) = true := by decide +kernel
theorem dec_re3 : decode (b re3) = .ok re3 := of_okIs (by decide +kernel)
theorem lit_re3 : re3.literalSpelling (b re3) = true := by decide +kernel
theorem dec_q3 : ∃ e, decode (b q3) = .error e := of_isError (by decide +kernel)
theorem count_qe : (optScan false (b qe)).count = 1 := by decide +kernel
theorem count_q3' : (optScan false (b q3)).count = 2 := by decide +kernel
theorem count_q2 : (optScan false (b q2)).count = 0 := by decide +kernel

theorem sr_re : SenderRules re := by sender_rules
theorem enc_re : Encodes re (b re) := ⟨⟨re, dec_re, rfl⟩, lit_re, sr_re⟩
theorem sr_re3 : SenderRules re3 := by sender_rules
theorem enc_re3 : Encodes re3 (b re3) := ⟨⟨re3, dec_re3, rfl⟩, lit_re3, sr_re3⟩

theorem nonEdns_qe_re : NonEdnsResponse qe re := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, sr_re⟩
  simp +decide [ResponseQuestions]

theorem served_t1 : NonEdnsServedOk plainResponder t1 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [t1, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, plainResponder]), (fun _ h => by cases h),
    fun _ => ⟨re, enc_re, by simp +decide [ResponseRRSetRules, SameRRSet, SameRR],
      adResponseRule_of_ad_false _ rfl, by show (b re).length ≤ 512; decide +kernel, ?_, ?_⟩, ?_⟩
  · intro q hq
    have : decodeWith false (b qe) = .ok qe := dec_qe
    simp only [plainResponder, t1, this, Except.ok.injEq] at hq
    subst hq
    exact nonEdns_qe_re
  · rintro ⟨e, he⟩
    have : decodeWith false (b qe) = .ok qe := dec_qe
    simp only [plainResponder, t1, this] at he
    cases he
  · intro q hq hn
    have : decodeWith false (b qe) = .ok qe := dec_qe
    simp only [plainResponder, t1, this, Except.ok.injEq] at hq
    subst hq
    cases hn

theorem served_t2 : NonEdnsServedOk plainResponder t2 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [t2, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨e, he⟩ := dec_q3
  have he' : decodeWith false (b q3) = .error e := he
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, plainResponder]), (fun _ h => by cases h),
    fun _ => ⟨re3, enc_re3, by simp +decide [ResponseRRSetRules, SameRRSet, SameRR],
      adResponseRule_of_ad_false _ rfl, by show (b re3).length ≤ 512; decide +kernel, ?_, fun _ => ?_⟩, ?_⟩
  · intro q hq
    simp only [plainResponder, t2, he'] at hq
    cases hq
  · refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, ?_⟩
    intro qs h
    rw [show t2.query = b q3 from rfl, rq_q3] at h
    cases h
    exact Or.inl (by decide)
  · intro q hq
    simp only [plainResponder, t2, he'] at hq
    cases hq

theorem served_t3 : NonEdnsServedOk plainResponder t3 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [t3, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, plainResponder]), (fun _ h => by cases h),
    (fun h => by simp only [plainResponder, t3, count_q2] at h; cases h), ?_⟩
  intro q hq _
  have : decodeWith false (b q2) = .ok q2 := dec_q2
  simp only [plainResponder, t3, this, Except.ok.injEq] at hq
  subst hq
  have hl : responderLimit plainResponder t3.on q2 = 512 := by decide
  rw [hl]
  exact ⟨r2, some (b r2), r2, tr_q2, adResponseRule_of_ad_false _ rfl,
    rfl, ⟨false, recursion_r2⟩, aaOnly_r2, ⟨complete_r2, axfrAnswerOk_of_not (by decide)⟩,
    additional_none (by decide) rfl,
    (fun h => by simp [plainResponder] at h),
    (fun _ _ _ _ _ z hz => by
      simp [plainResponder] at hz; subst hz
      exact servedZoneRules_of ⟨zoneAnswer_r2, wildcard_r2, negSoa_r2⟩ (dsAtCutRules_of_no_cuts rfl)
        (referralRules_of_no_cuts rfl)),
    cnameLoopSignalled_of_no_cname (by decide), lastName_r2⟩

/-- The responder without EDNS meets RFC 6891 7 over its whole run. -/
theorem plainRun_ok : NonEdnsResponderRunOk plainResponder plainRun := by
  refine ⟨?_, (fun _ _ h => by cases h), by decide, ?_⟩
  · intro s hs
    simp only [plainRun, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact served_t1
    · exact served_t2
    · exact served_t3
  · intro s hs c hc
    simp only [plainRun, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> cases hc

/-- Withholding the FORMERR from a query with an OPT record breaks RFC 6891
7's "MUST respond". -/
theorem plain_silent : ¬ NonEdnsServedOk plainResponder { t1 with reply := none } := by
  intro h
  have := h.1 (fun _ hc => by cases hc) (by decide +kernel) (by decide +kernel)
  cases this

/-- Answering it with an OPT record breaks "MUST NOT include an OPT record". -/
theorem plain_no_opt (r : Message) (ho : r.opt?.isSome) : ¬ NonEdnsResponse qe r := by
  intro h
  rw [h.2.2.2.2.2.2.2.1] at ho
  cases ho

theorem dec_qR : decode (b qR) = .ok qR := of_okIs (by decide +kernel)
theorem decT_qR : decodeWith true (b qR) = .ok qR := of_okIs (by decide +kernel)
theorem dec_rR : decode (b rR) = .ok rR := of_okIs (by decide +kernel)
theorem lit_rR : rR.literalSpelling (b rR) = true := by decide +kernel
theorem sr_rR : SenderRules rR := by sender_rules
theorem enc_rR : Encodes rR (b rR) := ⟨⟨rR, dec_rR, rfl⟩, lit_rR, sr_rR⟩

theorem rt_qR_rR : ResponseTo qR rR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rR⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

theorem tr_qR : Truncation 512 qR rR (some (b rR)) rR (b rR) :=
  truncation_whole rt_qR_rR (by decide) enc_rR (by decide +kernel)

/-- The referral is not a terminal answer in the question's class: it
answers nothing. -/
theorem not_terminal_rR : ¬ TerminalAnswer qR rR 1 := by
  intro h
  obtain ⟨r, hr, -⟩ := h wwwSubQ (List.mem_singleton_self _) (Or.inl rfl)
  cases hr

/-- RFC 2181 5.1 and 9 for the referral: its NS RRSet is required authority
data, and the referral is sent whole within 512 octets. -/
theorem referralTruncation_rR : ReferralTruncation 512 qR rR (some (b rR)) rR (b rR) := by
  refine ⟨rfl, ⟨nsSubRR, List.mem_singleton_self _, rfl, Or.inr ⟨rfl, rfl, not_terminal_rR, ?_⟩⟩,
    tr_qR⟩
  rintro ⟨s, hs, ht, -⟩
  simp at hs
  subst hs
  cases ht

theorem zoneStructureP : ZoneStructure zoneP 1 configuredP := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    ?_, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [configuredP] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro c hc
    simp at hc
    subst hc
    exact ⟨by decide, by decide, by decide, nsSubRR, by simp, by decide, rfl, rfl⟩
  · intro r hr _ ht hb hne
    simp [configuredP] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    · exact absurd (by decide) hne
    · exact ⟨subExN, by simp, by decide⟩
  · intro a ha ht
    simp [configuredP] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [configuredP] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-- A zone keeps its structure with more data that is no NS, SOA, NXT (30) or DS (43) RR. -/
theorem zoneStructure_append {z : Zone} {cls : Fin (2 ^ 16)} {conf extra : List RR}
    (h : ZoneStructure z cls conf) (plain : ∀ r ∈ extra, r.type.val ∉ [2, 6, 30, 43]) :
    ZoneStructure z cls (conf ++ extra) := by
  have old : ∀ r ∈ conf ++ extra, r.type.val ∈ [2, 6, 30, 43] → r ∈ conf := fun r hr ht =>
    (List.mem_append.mp hr).resolve_right fun hx => plain r hx ht
  have more : ∀ r ∈ conf, r ∈ conf ++ extra := fun _ => List.mem_append_left _
  obtain ⟨valid, ⟨n, hn, isNs⟩, ⟨s, hs, so, sc, st, one⟩, cuts, apart, below, nxt, ds⟩ := h
  exact ⟨valid, ⟨n, more n hn, isNs⟩,
    ⟨s, more s hs, so, sc, st, fun r hr hz hc ht => one r (old r hr (by simp [ht, RRType.soa])) hz hc ht⟩,
    fun c hc => have ⟨v, b, ne, r, hr, isCut⟩ := cuts c hc; ⟨v, b, ne, r, more r hr, isCut⟩, apart,
    fun r hr hc ht => below r (old r hr (by simp [ht, RRType.ns])) hc ht,
    fun a ha ht b hb hab => nxt a (old a ha (by simp [ht])) ht b
      (old b hb (by simp [← show a.type = b.type from hab.2.2, ht])) hab,
    fun r hr hc ht => ds r (old r hr (by simp [ht])) hc ht⟩

theorem cnameExclusiveP : CnameExclusive configuredP := by
  intro a ha ht
  simp [configuredP] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-- Both name servers the zone names have addresses: the apex's in the zone,
the delegation's as glue (RFC 1035 3.3.11; RFC 1034 4.2.1). -/
theorem nsMxTargetsHaveAddressesP : NsMxTargetsHaveAddresses configuredP := by
  intro a ha
  simp [configuredP] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun n hn => ?_, fun p n hn => ?_⟩ <;> simp at hn
  · subst hn
    exact ⟨nsA, by simp [configuredP], Or.inl rfl, rfl, rfl⟩
  · subst hn
    exact ⟨glueA, by simp [configuredP], Or.inl rfl, rfl, rfl⟩

/-- RFC 2181 6.1: of the data at or below the cut the parent uses only the
delegation's NS RRSet and the address of its target. -/
theorem zoneCutDataIgnoredP : ZoneCutDataIgnored zoneP configuredP configuredP := by
  refine ⟨fun _ h => h, fun r hr => ⟨fun _ => ?_, fun _ => hr⟩⟩
  simp [configuredP] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl ⟨subExN, by simp, by decide, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨Or.inl rfl, nsSubRR, by simp, nsSubN, rfl, ⟨subExN, by simp, by decide⟩,
      by decide, rfl⟩)

/-- A name an empty answer section reaches is the question's name. -/
theorem answerName_nil {qn : Question} {cls : Fin (2 ^ 16)} {n : Name}
    (h : AnswerName qn [] cls n) : Name.Equiv n qn.qname := by
  induction h with
  | question n hn => exact hn
  | cname r n hr => cases hr
  | equiv m n _ he ih => exact (he.symm.trans ih : Name.canon n = Name.canon qn.qname)

theorem not_contains_wwwSub {n : Name} (h : Name.Equiv n wwwSubN) : ¬ zoneP.Contains n := by
  intro hc
  have h' : Name.canon n = Name.canon wwwSubN := h
  have hc2 := hc.2 subExN (List.mem_singleton_self _)
  apply hc2
  unfold Name.AtOrBelow
  rw [h']
  decide

/-- The referral has the NS records of the cut (RFC 1034 4.3.2 step 3b). -/
theorem referral_rR {zones : List (Zone × Fin (2 ^ 16) × List RR)} : ReferralRules zones qR rR (zoneP, 1, configuredP) := by
  intro _ _ _ _ _ _ c hc _ _ _ r hr _ ns atCut
  obtain rfl := List.mem_singleton.mp hc
  simp [configuredP] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · cases ns
  · exact absurd atCut (by decide)
  · cases ns
  · exact ⟨nsSubRR, by simp, sameRR_refl _⟩
  · cases ns

theorem zoneAnswer_rR : ZoneAnswerComplete zoneP 1 configuredP qR rR := by
  refine ⟨zoneStructureP, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨qn, hqn, hz, -⟩
    simp at hqn
    subst hqn
    exact absurd hz (not_contains_wwwSub rfl)
  · intro qn hqn _ n han hz
    simp at hqn
    subst hqn
    exact absurd hz.1 (not_contains_wwwSub (answerName_nil han))
  · intro _ qn hqn _ _ _ n han hz
    simp at hqn
    subst hqn
    exact absurd hz.1 (not_contains_wwwSub (answerName_nil han))
  · intro _ qn hqn _ n han hz
    simp at hqn
    subst hqn
    exact absurd hz.1 (not_contains_wwwSub (answerName_nil han))
  · intro _ qn hqn _ n han hz
    simp at hqn
    subst hqn
    exact absurd hz.1 (not_contains_wwwSub (answerName_nil han))

theorem wildcard_rR : ZoneWildcardRules zoneP 1 configuredP qR rR := by
  intro qn hqn _ n han hz
  simp at hqn
  subst hqn
  exact absurd hz.1 (not_contains_wwwSub (answerName_nil han))

/-- The referral is not a negative answer from `ex.`: the name it reaches
lies below the cut (RFC 2308 3 binds the zone that holds the name). -/
theorem negSoa_rR : NegativeSoaTtl zoneP configuredP qR rR := by
  intro source _ _ _ _ ⟨qn, hqn, _, n, hn, hz, _⟩
  simp at hqn
  subst hqn
  exact absurd hz.1 (not_contains_wwwSub (answerName_nil hn))

/-- The glue is the only address the referral asks for, and the parent zone may
use it (RFC 2181 6.1). -/
theorem additional_rR : AdditionalAddresses (UsableData referralResponder.zones configuredP) rR ∧
    AdditionalLocal (UsableData referralResponder.zones configuredP) rR := by
  have held : glueA ∈ configuredP := by simp [configuredP]
  refine ⟨?_, fun r hr _ => ⟨glueA, ⟨held, fun _ => ⟨_, List.mem_singleton_self _, held,
    (zoneCutDataIgnoredP.2 _ held).mp held⟩⟩, by simp at hr; subst hr; exact sameRR_refl _⟩⟩
  rintro r hr n six ht a ⟨ha, -⟩ he hc hty
  simp at hr
  subst hr
  simp [additionalTarget] at ht
  obtain ⟨rfl, rfl⟩ := ht
  simp [configuredP] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd he (by decide)
    | exact ⟨glueA, by simp, sameRR_refl _⟩

theorem axfr_rR (on : Transport) : AxfrTransportOk qR on (some rR) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

/-- The glue is in-domain glue of the referral (RFC 9471 3.1), so needed data
(`NeededInResponse`). -/
theorem glue_needed : NeededInResponse qR rR glueA :=
  Or.inr (Or.inr ⟨by simp, Or.inl rfl, nsSubRR, List.mem_singleton_self _,
    Or.inr ⟨rfl, rfl, not_terminal_rR, by rintro ⟨s, hs, ht, -⟩; simp at hs; subst hs; cases ht⟩,
    rfl, rfl, nsSubN, rfl, rfl, by decide⟩)

theorem served_sR : ServedOk referralResponder sR := by
  refine ⟨fun _ _ => rfl, fun _ q hq _ ⟨o, ho, _⟩ => ?_, fun _ _ _ _ _ => rfl, ?_⟩
  · exfalso
    simp only [referralResponder, sR, decT_qR, Except.ok.injEq] at hq
    subst hq
    cases ho
  · intro rs rd rb h
    simp only [sR, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨rfl, fun _ h => by cases h⟩,
      (fun _ => by simp +decide [UdpReplyAddressing, referralResponder]),
      (fun _ h => by cases h),
      fun err h => (by simp only [referralResponder, sR, decT_qR] at h; cases h), ?_⟩
    intro q h
    simp only [referralResponder, sR, decT_qR, Except.ok.injEq] at h
    subst h
    have hl : responderLimit referralResponder sR.on qR = 512 := by decide
    rw [hl]
    exact ⟨rR, some (b rR), rR, tr_qR, adResponseRule_of_ad_false _ rfl,
      rfl, ⟨false, by unfold RecursionResponseRules; decide⟩, (fun h => by cases h),
      ⟨by unfold AnswerRRSetsComplete; decide, axfrAnswerOk_of_not (by decide)⟩, additional_rR,
      (fun h => by simp [referralResponder] at h),
      (fun _ _ _ _ _ z hz => by
        simp [referralResponder] at hz; subst hz
        exact servedZoneRules_of ⟨zoneAnswer_rR, wildcard_rR, negSoa_rR⟩ (dsAtCutRules_of_type (by decide)) referral_rR),
      cnameLoopSignalled_of_no_cname (by decide), rcodeOfLastName_of_not (by decide) (by decide)⟩

/-- Every rule the first world states for the answers of its server holds
for the referral, in the parent zone, together with `ReferralTruncation`,
the parent zone's structure and cut rules, and the referral server's
`ServedOk`. -/
theorem referral_rules :
    ZoneStructure zoneP 1 configuredP ∧ CnameExclusive configuredP ∧
    NsMxTargetsHaveAddresses configuredP ∧ ZoneCutDataIgnored zoneP configuredP configuredP ∧
    ZoneAnswerComplete zoneP 1 configuredP qR rR ∧ ZoneWildcardRules zoneP 1 configuredP qR rR ∧
    NegativeSoaTtl zoneP configuredP qR rR ∧ AaOnlyForServedZones [(zoneP, 1)] rR ∧
    AnswerRRSetsComplete configuredP qR rR ∧ AdditionalAddresses (UsableData referralResponder.zones configuredP) rR ∧
    ServerResponseRules (fun _ => False) qR rR ∧ RecursionResponseRules false false qR rR ∧
    StandardQuestionError qR rR ∧ CdCopied qR rR ∧ AxfrTransportOk qR .udp (some rR) ∧
    ReferralTruncation 512 qR rR (some (b rR)) rR (b rR) ∧ NeededInResponse qR rR glueA ∧
    ServedOk referralResponder sR :=
  ⟨zoneStructureP, cnameExclusiveP, nsMxTargetsHaveAddressesP, zoneCutDataIgnoredP, zoneAnswer_rR,
    wildcard_rR, negSoa_rR, (fun h => by cases h), (by unfold AnswerRRSetsComplete; decide),
    additional_rR.1, ⟨rt_qR_rR, adResponseRule_of_ad_false _ rfl⟩,
    (by unfold RecursionResponseRules; decide), (by unfold StandardQuestionError; decide),
    (by unfold CdCopied; decide), axfr_rR _, referralTruncation_rR, glue_needed, served_sR⟩

/-- A reply without the delegation's NS RRSet is no referral under
`ReferralTruncation`: the RRSet is required. -/
theorem referral_needs_ns (limit : Nat) (fb : Option Bytes) (sent : Message) (rb : Bytes) :
    ¬ ReferralTruncation limit qR { rR with authority := [] } fb sent rb := by
  rintro ⟨-, ⟨ns, hns, -⟩, -⟩
  cases hns

theorem dec_qf : decode (b qf) = .ok qf := of_okIs (by decide +kernel)
theorem dec_qf' : decode (b qf') = .ok qf' := of_okIs (by decide +kernel)
theorem decT_qf' : decodeWith true (b qf') = .ok qf' := of_okIs (by decide +kernel)
theorem lit_qf' : qf'.literalSpelling (b qf') = true := by decide +kernel
theorem dec_rf' : decode (b rf') = .ok rf' := of_okIs (by decide +kernel)
theorem decT_rf' : decodeWith true (b rf') = .ok rf' := of_okIs (by decide +kernel)
theorem lit_rf' : rf'.literalSpelling (b rf') = true := by decide +kernel
theorem dec_rf : decode (b rf) = .ok rf := of_okIs (by decide +kernel)
theorem lit_rf : rf.literalSpelling (b rf) = true := by decide +kernel

theorem sr_qf' : SenderRules qf' := by sender_rules
theorem enc_qf' : Encodes qf' (b qf') := ⟨⟨qf', dec_qf', rfl⟩, lit_qf', sr_qf'⟩
theorem qsr_qf' : QuerySenderRules qf' :=
  ⟨sr_qf', rfl, by decide, fun o h => by simp at h; subst h; rfl, fun r hr => by simp at hr⟩
theorem sr_rf' : SenderRules rf' := by sender_rules
theorem enc_rf' : Encodes rf' (b rf') := ⟨⟨rf', dec_rf', rfl⟩, lit_rf', sr_rf'⟩
theorem sr_rf : SenderRules rf := by sender_rules
theorem enc_rf : Encodes rf (b rf) := ⟨⟨rf, dec_rf, rfl⟩, lit_rf, sr_rf⟩

theorem rt_qf'_rf' : ResponseTo qf' rf' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rf'⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_qf_rf : ResponseTo qf rf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rf⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

theorem tr_qf' : Truncation 4096 qf' rf' (some (b rf')) rf' (b rf') :=
  truncation_whole rt_qf'_rf' (by decide) enc_rf' (by decide +kernel)
theorem tr_qf : Truncation 1232 qf rf (some (b rf)) rf (b rf) :=
  truncation_whole rt_qf_rf (by decide) enc_rf (by decide +kernel)

theorem served_f1 : ServedOk fwdResponder f1 := by
  have hd : decodeWith false (b qf) = .ok qf := dec_qf
  refine ⟨fun _ _ => rfl, fun _ q hq _ ⟨o, ho, hv⟩ => ?_, fun _ _ _ _ _ => rfl, ?_⟩
  · exfalso
    simp only [fwdResponder, f1, hd, Except.ok.injEq] at hq
    subst hq
    simp at ho
    subst ho
    exact hv rfl
  · intro rs rd rb h
    simp only [f1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨rfl, fun _ h => by cases h⟩,
      (fun _ => by simp +decide [UdpReplyAddressing, fwdResponder]), (fun _ h => by cases h),
      fun err h => (by simp only [fwdResponder, f1, hd] at h; cases h), ?_⟩
    intro q h
    simp only [fwdResponder, f1, hd, Except.ok.injEq] at h
    subst h
    have hl : responderLimit fwdResponder f1.on qf = 1232 := by decide
    rw [hl]
    exact ⟨rf, some (b rf), rf, tr_qf, adResponseRule_of_ad_false _ rfl,
      rfl, ⟨false, by unfold RecursionResponseRules; decide⟩, (fun h => by cases h),
      ⟨by unfold AnswerRRSetsComplete; decide, axfrAnswerOk_of_not (by decide)⟩,
      additional_none (by decide) rfl,
      (fun h => by simp [fwdResponder] at h), (fun _ _ _ _ _ z hz => by simp [fwdResponder] at hz),
      cnameLoopSignalled_of_no_cname (by decide), rcodeOfLastName_of_not (by decide) (by decide)⟩

theorem served_f2 : ServedOk responder f2 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [f2, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, f2, decT_qf'] at h; cases h), ?_⟩
  intro q h
  simp only [responder, f2, decT_qf', Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder f2.on qf' = 4096 := by decide
  rw [hl]
  exact ⟨rf', some (b rf'), rf', tr_qf', adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl (by unfold RecursionResponseRules; decide)
      (aaOnly_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete; decide)
        (axfrAnswerOk_of_not (by decide))
      (additional_none (by decide) rfl) (fun h => by simp [responder] at h)
      (zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide))
      (wildcard_of rfl (by decide) (by decide) (by decide) (by decide))
      (negSoa_of_not (by decide)
        (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c)))
      (by decide) (rcodeOfLastName_of_not (by decide) (by decide))⟩

/-- RFC 6891 6.2.6 and 6.1.1 for both hops: the forwarder's query and its
answer carry its own OPT (payload 4096, VERSION 0), and each changed message
is its own transaction (the client's is 1, the server's is 2). -/
theorem forwarder_rules :
    OptNotForwarded 4096 qf' ∧ OptNotForwarded 4096 rf ∧
    ForwarderTransactions qf qf' 1 2 ∧ ForwarderTransactions rf' rf 2 1 ∧
    QuerySenderRules qf' ∧ Encodes qf' (b qf') ∧ ResponseMatches qf' rf' ∧
    ServedOk fwdResponder f1 ∧ ServedOk responder f2 := by
  refine ⟨?_, ?_, fun _ => by decide, fun _ => by decide, qsr_qf', enc_qf', ?_, served_f1,
    served_f2⟩
  · intro o ho
    simp at ho
    subst ho
    exact ⟨rfl, rfl⟩
  · intro o ho
    simp at ho
    subst ho
    exact ⟨rfl, rfl⟩
  · refine ⟨rfl, rfl, fun _ => ?_⟩
    simp +decide [Pairwise₂, QuestionMatches]

/-- Passing the client's OPT record on breaks `OptNotForwarded`: the hop's OPT
is the forwarder's own. -/
theorem copied_opt : ¬ OptNotForwarded 4096 { qf' with additional := qf.additional } := by
  intro h
  have := (h ⟨1232, 0, 0, false, 0, []⟩ (by simp)).1
  revert this
  decide

/-- Two different messages in one transaction break `ForwarderTransactions`. -/
theorem one_transaction : ¬ ForwarderTransactions qf qf' 1 1 := by
  intro h
  exact h (by decide) rfl

end Dns.Roles

end
