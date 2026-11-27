import DnsAuditWitnesses

/-!
# Claude Audit-3 Counterexample Witnesses (DNS)

Machine-checked witnesses under the exact theorem names from
`audit-claude-dhcp-dns-cx/{resp,res,wire}-*.lean`, verifying every fixed DNS
spec rule (`N1`–`N18`) in `rfc/dns`.

Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/

namespace Dns.AuditClaudeWitnesses

open Dns Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode Dns.AuditWitnesses

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode
  isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers
  Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk
  RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb
  RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-! ## `resp-1.lean` (N1): NXDOMAIN after an in-zone CNAME to an absent target -/

theorem gone_absent : ¬ zone.NameExists 1 zdataGone goneN := by decide

theorem rejected_by_zoneAnswerComplete :
    ZoneAnswerComplete zone 1 zdataGone qAn rAnNx ∧
    ¬ ZoneAnswerComplete zone 1 zdataGone qAn { rAnNx with answer := [] } := by
  refine ⟨n1_pos_cname_nxdomain.1, fun h => ?_⟩
  obtain ⟨x, hx, -⟩ := h.2.2.2.1 (Or.inr rfl) anQ (by simp) (Or.inl rfl) (by decide) (by decide)
    anN (.question _ rfl) (by decide) anCnameGone (by simp) rfl rfl rfl (fun hb => absurd hb.1 (by decide))
  cases hx

theorem rejected_by_zoneWildcardRules :
    ZoneWildcardRules zone 1 zdataGone qAn rAnNx ∧
    ¬ ZoneWildcardRules zone 1 zdataGone qAn rAnNoErr :=
  ⟨n1_pos_cname_nxdomain.2, n1_neg_cname_absent_noerr⟩

theorem soa_required : AuthorityRequired qAn rAnNx soaSent :=
  Or.inl ⟨Or.inl (by decide), Or.inl (by decide)⟩

/-! ## `resp-2.lean` (N2): DNAME redirection enforces DNAME/CNAME and forbids NXDOMAIN/NODATA -/

theorem dnameZoneStructure : ZoneStructure zone 1 dnameZoneData := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [dnameZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [dnameZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [dnameZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [dnameZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht

theorem dname_match : zone.DnameMatch 1 dnameZoneData dnameSubN :=
  ⟨dnameRR, by simp, rfl, rfl, by decide, by decide, by decide⟩

theorem nx_accepted : ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNx :=
  n2_neg_dname_nx_and_nodata.1

theorem nodata_accepted : ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNoData :=
  n2_neg_dname_nx_and_nodata.2

theorem no_dname_no_cname :
    (∀ x ∈ rDnameNx.answer, x.type.val ≠ 39 ∧ x.type.val ≠ 5) ∧ rDnameNx.rcode = 3 := by
  decide

/-! ## `resp-3.lean` (N4): Alias NODATA omitting CNAME is rejected by `ZoneAnswerComplete` -/

theorem zs : ZoneStructure zone 1 zdataAlias := zsAlias

theorem alias_nodata_accepted :
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnNoData ∧
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnCnameOnly :=
  n4_neg_alias_nodata

theorem cname_missing : anCnameWww ∈ zdataAlias ∧ anCnameWww ∉ rAnNoData.answer := by decide

/-! ## `resp-4.lean` (N3): `ServedOk` rejects lying empty NOERROR and STATUS NOERROR -/

theorem dec_rLie : decode (b rLie) = .ok rLie := of_okIs (by decide +kernel)
theorem lit_rLie : rLie.literalSpelling (b rLie) = true := by decide +kernel
theorem sr_rLie : SenderRules rLie := by sender_rules
theorem enc_rLie : Encodes rLie (b rLie) := ⟨⟨rLie, dec_rLie, rfl⟩, lit_rLie, sr_rLie⟩
theorem rt_rLie : ResponseTo q7 rLie := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rLie⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

theorem dec_rStatus : decode (b rStatus) = .ok rStatus := of_okIs (by decide +kernel)
theorem lit_rStatus : rStatus.literalSpelling (b rStatus) = true := by decide +kernel
theorem sr_rStatus : SenderRules rStatus := by sender_rules
theorem enc_rStatus : Encodes rStatus (b rStatus) := ⟨⟨rStatus, dec_rStatus, rfl⟩, lit_rStatus, sr_rStatus⟩
theorem rt_rStatus : ResponseTo q8 rStatus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rStatus⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

theorem served_lie : ¬ ServedOk responder sLie := n3_neg_lie_and_status.1
theorem served_status : ¬ ServedOk responder sStatus := n3_neg_lie_and_status.2

theorem lie_breaks_zone_rules :
    ¬ ZoneAnswerComplete zone 1 configured q7 rLie ∧ ¬ NotImpResponse q8 rStatus := by
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := h.2.2.2.2.1 rfl wwwQ (by simp) (Or.inl rfl) wwwN (.question _ rfl) (by decide)
      (Or.inr (Or.inr (by decide))) wwwA (by simp) rfl rfl (Or.inl rfl)
    cases hx
  · intro h
    exact absurd (h.2.2 (fun ⟨o, ho, _⟩ => by simp at ho)) (by decide)

/-! ## `resp-5.lean` (N5): Parent DS at a zone cut is usable with AA=1; delegation NS with AA=1 is rejected -/

private def nsSubN : Name := nm ["ns", "sub", "ex"]
private def subNs : RR := ⟨cutSubZ, 2, 1, 3600, .ns nsSubN⟩
private def cutZdata : List RR := [soaRR, ns1RR, nsA, subNs, subDs]

theorem ds_usable : CutDataUsable cutZone cutZdata subDs :=
  Or.inl ⟨cutSubZ, by simp, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

theorem aa_forbidden :
    AaOnlyForServedZones [(cutZone, 1)] rDs ∧
    ¬ AaOnlyForServedZones [(cutZone, 1)] rSubNsAa :=
  ⟨n5_pos_parent_cut_ds, n5_neg_parent_cut_ns⟩

/-! ## `resp-6.lean` (N6, N15, N16): `ClientSessionIdle`, `StandardQuestionError`, `NonEdnsServedOk` -/

theorem clientSessionIdle_literal :
    ¬ ClientSessionIdle [q7] [] ∧ ¬ ClientSessionIdle [] [q7] := by
  simp [ClientSessionIdle]

theorem standardQuestionError_trivial : ¬ StandardQuestionError qMultiNoEdns rMultiNoErr := by
  intro h
  have hfe := h (by decide)
  exact absurd hfe (by decide)

theorem nonEdns_silent_on_overflow :
    ¬ NonEdnsServedOk Roles.plainResponder ⟨.udp, other, Roles.server3, b qMultiNoEdns, none, false⟩ :=
  n6_neg_nonEdns_silent

/-! ## `res-1.lean` (N7): `LookupOk` rejects one-shot give-up -/

theorem one_shot_lookup_ok : ¬ LookupOk requestor (Liveness.finish Liveness.deadPrefix) :=
  n7_neg_one_shot_and_fast_retry.1

/-! ## `res-2.lean` (N9): Future-dated failure cache entries are rejected -/

theorem failure_cached_for_a_million_seconds :
    ¬ longFail.Applies 0 wwwQ server2.addr ∧
    ¬ FailureCacheAdmit 0 longFail ∧
    ¬ ServerFailureCacheUpdate 0 [] [longFail] ∧
    ¬ DeadServerCacheUpdate (fun _ => False) 0 [] [longFail] :=
  ⟨n9_neg_future_cached.1, n9_neg_future_cached.2.1, n9_neg_future_cached.2.2,
    fun h => absurd (h.2.1 longFail (by simp)).1 (by decide)⟩

/-! ## `res-3.lean` (N15): `TemporaryFailureNotAbsence` and `RetryExhaustionOk` rejections -/

theorem tfna_closed :
    ¬ TemporaryFailureNotAbsence none .dataNotFound ∧
    ¬ TemporaryFailureNotAbsence none .nameError :=
  ⟨fun h => (h rfl).2 rfl, fun h => (h rfl).1 rfl⟩

private def lim42 : RequestLimits := ⟨4, 2, by decide, by decide⟩

theorem retryExhaustion_is_just_stopped :
    ¬ RetryExhaustionOk lim42 4 2 false false false ∧
    ¬ RetryExhaustionOk lim42 4 2 false true true ∧
    ¬ RetryExhaustionOk lim42 5 2 false false true :=
  ⟨fun h => absurd (h.2.2 rfl (Or.inl rfl)).2 (by decide),
    fun h => absurd (h.2.2 rfl (Or.inl rfl)).1 (by decide),
    fun h => absurd h.1 (by decide)⟩

/-! ## `res-4.lean` (N14): `ResolverResponseMatches` and `ResponseMatches` reject mismatches -/

theorem udp_conjunct_engine_free :
    (∀ a b c d q r, q.question.length = 1 → r.question = [] → ¬ ResolverResponseMatches a b c d q r) ∧
    ¬ ResolverResponseMatches (client 40000) server server (client 40000) q1
      { r1 with question := [nxQ] } := by
  constructor
  · intro a b c d q r hq1 hr0 h
    obtain ⟨-, -, -, -, -, -, hp⟩ := h
    rw [hr0] at hp
    match hq : q.question, hp with
    | [], _ => simp [hq] at hq1
    | _ :: _, hp' => exact hp'
  · intro h
    exact absurd h.2.2.2.2.2.2 (by decide)

theorem tcp_conjunct_engine_free :
    ¬ ResponseMatches q1 { r1 with header := { r1.header with qr := false } } ∧
    ¬ ResponseMatches q1 { r1 with question := [nxQ] } := by
  constructor
  · intro h; exact absurd h.1 (by decide)
  · intro h; exact absurd (h.2.2 (by decide)) (by decide)

/-! ## `res-5.lean` (N8): Referral is not `.dataNotFound` and forces `.temporaryFailure` -/

theorem decT_rRef : decodeWith true (b rRef) = .ok rRef := of_okIs (by decide +kernel)

theorem referral_not_nodata (n : Name) (t : Fin (2 ^ 16)) : ¬ Denies q7 rRef n 1 (.noData t) := by
  rintro ⟨-, -, hsoa, -⟩
  rcases hsoa with ⟨s, hs, hst, -⟩ | hns
  · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
  · exact hns ⟨refNs, by simp, rfl, rfl⟩

theorem referral_forces_dataNotFound :
    (∀ res : Dns.Resolver.Result, GeneralLookupResultRecommended wwwQ rRef res ↔ res = .temporaryFailure) ∧
    ¬ GeneralLookupResultRecommended wwwQ rRef .dataNotFound := by
  refine ⟨fun res => ⟨fun h => ?_, fun h => ?_⟩, n8_neg_referral_not_dataNotFound.1⟩
  · refine ((h.2.2 rfl).2 (fun ⟨a, ha, _⟩ => by cases ha)).2 ?_
    rintro ⟨n, -, -, hsoa, -⟩
    rcases hsoa with ⟨s, hs, hst, -⟩ | hns
    · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
    · exact hns ⟨refNs, by simp, rfl, rfl⟩
  · subst h
    exact n8_pos_referral_temp_fail_and_nodata.1

theorem tab_lRef : ∀ i < 2, ∀ j < 2,
    answersB true lRef i j = if i = 1 ∧ j = 0 then some (q7, rRef) else none := by
  decide +kernel

theorem lookup_referral_dataNotFound : ¬ LookupOk requestor lRef :=
  n8_neg_referral_not_dataNotFound.2

/-! ## `res-6.lean` (N11): Fixed source port 53 fails `UnpredictableQueryIdentity` -/

theorem fixed_port_is_unpredictable :
    ¬ UnpredictableQueryIdentity (History := Unit) (fun _ => False) fixedPortWeight :=
  n11_neg_fixed_port

/-! ## `res-7.lean` (N12): `NegativeCacheServes` rejects decremented TTL 0 -/

theorem negServes_ttl_zero :
    ¬ NegativeCacheServes 1100 [n1] n1 q11 r11z ∧
    n1.soa.ttl - (1100 - n1.cached) = 210 :=
  ⟨n12_neg_ttl_zero, by decide⟩

/-! ## `res-8.lean` (N10): `AnyTransmissionUsableRecommended` agrees with RFC 5452 §9.1 -/

theorem recommended_contradicts_5452 :
    (AnyTransmissionUsableRecommended [(client 40000, server, q1)] other (client 40000) r1 false ∧
     ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 false) ∧
    ¬ ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 true ∧
    ¬ AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 false := by
  refine ⟨n10_pos_compatible_with_5452.1, fun h => ?_, n10_neg_rejects_valid_match⟩
  rcases h rfl with h1 | h1
  · cases h1
  · exact absurd h1 (by unfold ResolverResponseMatches; decide)

/-! ## `wire-1.lean` (N18): NSEC TKEY (249) bit rejected by `typeBitmapsNoPseudo` and `RDataOnLoad` -/

private def tsigBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x20]
private def respTkey : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecTkey], [], []⟩

theorem tkey_passes_tsig_fails :
    typeBitmapsNoPseudo tkeyBitmap = false ∧ typeBitmapsNoPseudo tsigBitmap = false := by
  decide +kernel

theorem decode_nsec_tkey : decode (b respTkey) = .ok respTkey := of_okIs (by decide +kernel)

theorem senderRules_nsec_tkey : SenderRules respTkey ∧ ¬ RDataOnLoad nsecTkey := by
  refine ⟨?_, n18_neg_tkey_rejected.2⟩
  refine ⟨by decide, Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    tail_of_dropLast _ _ (by decide), by decide⟩
  all_goals simp +decide [respTkey, nsecTkey, Message.records, Message.additionalRRs, Message.opt?]

theorem encodes_nsec_tkey : Encodes respTkey (b respTkey) ∧ ¬ RDataOnLoad nsecTkey :=
  ⟨encodes_of decode_nsec_tkey (by decide +kernel) senderRules_nsec_tkey.1,
   n18_neg_tkey_rejected.2⟩

/-! ## `wire-2.lean` (N17): Relaying upstream CAA/NSEC passes `ResponseTo`; provisioning fails `RDataOnLoad` -/

theorem decode_upstream : decode (b upstreamRelay) = .ok upstreamRelay := of_okIs (by decide +kernel)

theorem relay_forbidden :
    ResponseTo q7 upstreamRelay ∧ ¬ RDataOnLoad caaRes ∧ ¬ RDataOnLoad nsecOpt :=
  ⟨n17_pos_relay_upstream_caa_nsec, n17_neg_load_bad_caa_nsec.1, n17_neg_load_bad_caa_nsec.2⟩

theorem relay_nsec_forbidden :
    ResponseTo q7 ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecOpt], [], []⟩ ∧
    ¬ RDataOnLoad nsecOpt := by
  refine ⟨?_, n17_neg_load_bad_caa_nsec.2⟩
  have hsr : SenderRules ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecOpt], [], []⟩ := by
    refine ⟨by decide, Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      tail_of_dropLast _ _ (by decide), by decide⟩
    all_goals simp +decide [nsecOpt, Message.records, Message.additionalRRs, Message.opt?]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsr⟩ <;>
    simp +decide [nsecOpt, ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

/-! ## `wire-3.lean` (N14, N15): `Message.rcode < 4096`, `StandardQuestionError`, `ResolverResponseMatches`, `ResponseMatches` -/

theorem rcode_lt (r : Message) : r.rcode < 4096 := by
  unfold Message.rcode
  have h1 := r.header.rcode.isLt
  split
  · rename_i o _
    have h2 := o.extendedRcode.isLt
    simp at h1 h2
    omega
  · simp at h1; omega

theorem overflow_conclusion_vacuous : ¬ StandardQuestionError qMultiNoEdns rMultiNoErr :=
  standardQuestionError_trivial

theorem udp_branch_fixed :
    (∀ a b c d q r, q.question.length = 1 → r.question = [] → ¬ ResolverResponseMatches a b c d q r) ∧
    ¬ ResolverResponseMatches (client 40000) server server (client 40000) q1
      { r1 with header := { r1.header with id := 999 } } :=
  ⟨udp_conjunct_engine_free.1, fun h => absurd h.2.2.2.2.2.1 (by decide)⟩

theorem tcp_branch_fixed :
    ¬ ResponseMatches q1 { r1 with header := { r1.header with id := 999 } } ∧
    ¬ ResponseMatches q1 { r1 with question := [nxQ] } :=
  ⟨fun h => absurd h.2.1 (by decide), tcp_conjunct_engine_free.2⟩

#print axioms gone_absent
#print axioms rejected_by_zoneAnswerComplete
#print axioms rejected_by_zoneWildcardRules
#print axioms soa_required
#print axioms dnameZoneStructure
#print axioms dname_match
#print axioms nx_accepted
#print axioms nodata_accepted
#print axioms no_dname_no_cname
#print axioms zs
#print axioms alias_nodata_accepted
#print axioms cname_missing
#print axioms dec_rLie
#print axioms lit_rLie
#print axioms sr_rLie
#print axioms enc_rLie
#print axioms rt_rLie
#print axioms dec_rStatus
#print axioms lit_rStatus
#print axioms sr_rStatus
#print axioms enc_rStatus
#print axioms rt_rStatus
#print axioms served_lie
#print axioms served_status
#print axioms lie_breaks_zone_rules
#print axioms ds_usable
#print axioms aa_forbidden
#print axioms clientSessionIdle_literal
#print axioms standardQuestionError_trivial
#print axioms nonEdns_silent_on_overflow
#print axioms one_shot_lookup_ok
#print axioms failure_cached_for_a_million_seconds
#print axioms tfna_closed
#print axioms retryExhaustion_is_just_stopped
#print axioms udp_conjunct_engine_free
#print axioms tcp_conjunct_engine_free
#print axioms decT_rRef
#print axioms referral_not_nodata
#print axioms referral_forces_dataNotFound
#print axioms tab_lRef
#print axioms lookup_referral_dataNotFound
#print axioms fixed_port_is_unpredictable
#print axioms negServes_ttl_zero
#print axioms recommended_contradicts_5452
#print axioms tkey_passes_tsig_fails
#print axioms decode_nsec_tkey
#print axioms senderRules_nsec_tkey
#print axioms encodes_nsec_tkey
#print axioms decode_upstream
#print axioms relay_forbidden
#print axioms relay_nsec_forbidden
#print axioms rcode_lt
#print axioms overflow_conclusion_vacuous
#print axioms udp_branch_fixed
#print axioms tcp_branch_fixed

end Dns.AuditClaudeWitnesses
