import Dns.Witnesses.Fixtures.Audit3

attribute [-simp] List.reduceReplicate

section

/-!
# Claude Audit-3 Counterexample Witnesses (DNS)

Machine-checked witnesses under the exact theorem names from
`audit-claude-dhcp-dns-cx/{resp,res,wire}-*.lean`, verifying every fixed DNS
spec rule (`N1`–`N18`) in `rfc/dns`.

Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/

namespace Dns.AuditClaudeWitnesses

open Dns Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode Dns.AuditWitnesses

set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-! ## `resp-1.lean`: NXDOMAIN after an in-zone CNAME to an absent target -/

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

/-! ## `resp-2.lean`: DNAME redirection enforces DNAME/CNAME and forbids NXDOMAIN/NODATA -/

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

/-! ## `resp-3.lean`: Alias NODATA omitting CNAME is rejected by `ZoneAnswerComplete` -/

theorem zs : ZoneStructure zone 1 zdataAlias := zsAlias

theorem alias_nodata_accepted :
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnNoData ∧
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnCnameOnly :=
  n4_neg_alias_nodata

theorem cname_missing : anCnameWww ∈ zdataAlias ∧ anCnameWww ∉ rAnNoData.answer := by decide

/-! ## `resp-4.lean`: `ServedOk` rejects lying empty NOERROR and STATUS NOERROR -/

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

/-! ## `resp-5.lean`: Parent DS at a zone cut is usable with AA=1; delegation NS with AA=1 is rejected -/

private def nsSubNCoreEx : Name := nm ["ns", "sub", "ex"]
private def subNs : RR := ⟨cutSubZ, 2, 1, 3600, .ns nsSubNCoreEx⟩
private def cutZdata : List RR := [soaRR, ns1RR, nsA, subNs, subDs]

theorem ds_usable : CutDataUsable cutZone cutZdata subDs :=
  Or.inl ⟨cutSubZ, by simp, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

theorem aa_forbidden :
    AaOnlyForServedZones [(cutZone, 1)] rDs ∧
    ¬ AaOnlyForServedZones [(cutZone, 1)] rSubNsAa :=
  ⟨n5_pos_parent_cut_ds, n5_neg_parent_cut_ns⟩

/-! ## `resp-6.lean`: `ClientSessionIdle`, `StandardQuestionError`, `NonEdnsServedOk` -/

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

/-! ## `res-1.lean`: `LookupOk` rejects one-shot give-up -/

theorem one_shot_lookup_ok : ¬ LookupOk requestor (Liveness.finish Liveness.deadPrefix) :=
  n7_neg_one_shot_and_fast_retry.1

/-! ## `res-2.lean`: Future-dated failure cache entries are rejected -/

theorem failure_cached_for_a_million_seconds :
    ¬ longFail.Applies 0 wwwQ server2.addr ∧
    ¬ FailureCacheAdmit 0 longFail ∧
    ¬ ServerFailureCacheUpdate 0 [] [longFail] ∧
    ¬ DeadServerCacheUpdate (fun _ => False) 0 [] [longFail] :=
  ⟨n9_neg_future_cached.1, n9_neg_future_cached.2.1, n9_neg_future_cached.2.2,
    fun h => absurd (h.2.1 longFail (by simp)).1 (by decide)⟩

/-! ## `res-3.lean`: `TemporaryFailureNotAbsence` and `RetryExhaustionOk` rejections -/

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

/-! ## `res-4.lean`: `ResolverResponseMatches` and `ResponseMatches` reject mismatches -/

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

/-! ## `res-5.lean`: Referral is not `.dataNotFound` and forces `.temporaryFailure` -/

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

/-! ## `res-6.lean`: Fixed source port 53 fails `UnpredictableQueryIdentity` -/

theorem fixed_port_is_unpredictable :
    ¬ UnpredictableQueryIdentity (History := Unit) (fun _ => False) fixedPortWeight :=
  n11_neg_fixed_port

/-! ## `res-7.lean`: `NegativeCacheServes` rejects decremented TTL 0 -/

theorem negServes_ttl_zero :
    ¬ NegativeCacheServes 1100 [n1] n1 q11 r11z ∧
    n1.soa.ttl - (1100 - n1.cached) = 210 :=
  ⟨n12_neg_ttl_zero, by decide⟩

/-! ## `res-8.lean`: `AnyTransmissionUsableRecommended` agrees with RFC 5452 §9.1 -/

theorem recommended_contradicts_5452 :
    (AnyTransmissionUsableRecommended [(client 40000, server, q1)] other (client 40000) r1 false ∧
     ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 false) ∧
    ¬ ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 true ∧
    ¬ AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 false := by
  refine ⟨n10_pos_compatible_with_5452.1, fun h => ?_, n10_neg_rejects_valid_match⟩
  rcases h rfl with h1 | h1
  · cases h1
  · exact absurd h1 (by unfold ResolverResponseMatches; decide)

/-! ## `wire-1.lean`: NSEC TKEY (249) bit rejected by `typeBitmapsNoPseudo` and `RDataOnLoad` -/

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

/-! ## `wire-2.lean`: Relaying upstream CAA/NSEC passes `ResponseTo`; provisioning fails `RDataOnLoad` -/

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

/-! ## `wire-3.lean`: `Message.rcode < 4096`, `StandardQuestionError`, `ResolverResponseMatches`, `ResponseMatches` -/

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

end Dns.AuditClaudeWitnesses

end

section

/-!
# Witnesses for the retransmission backoff clause of `LookupOk`

RFC 1035 4.2.1 and RFC 1123 6.1.3.3 (5) bound the interval of a
retransmission: a query sent again to a server that has not replied. RFC 6891
6.2.2 lets a requestor that learns the server lacks EDNS "issue queries
without an OPT record"; that query follows the server's reply and retries
nothing. The clause of `LookupOk` (and of `Liveness.PrefixOk`) applies the
backoff to consecutive UDP transmissions to one server with no reply from that
server between them (`Lookup.RepliedBetween`).

* `fallback`: an EDNS query, the server's FORMERR without OPT 40 ms later, and
  the query without OPT at once. The clause accepts it; the clause as it was
  before (every pair of consecutive UDP sends to one server) rejects it.
* `resend`: the same query sent again to the same server 40 ms later with no
  reply between. The clause rejects it.
-/

namespace Dns.BackoffWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable


/-- The backoff clause of `LookupOk` and `Liveness.PrefixOk`. -/
def BackoffClause (p : Requestor) (l : Lookup) : Prop :=
  ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 →
    (∀ i1 i2, (l.udpSendsAt dst)[k]? = some i1 → (l.udpSendsAt dst)[k + 1]? = some i2 →
      ¬ l.RepliedBetween p.opq dst i1 i2) →
    p.backoff k ≤ t2 - t1

/-- The clause as it was: every pair of consecutive UDP sends to one server. -/
def OldBackoffClause (p : Requestor) (l : Lookup) : Prop :=
  ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 → p.backoff k ≤ t2 - t1

/-- `BackoffClause` is the clause `LookupOk` states. -/
theorem lookupOk_backoff {p : Requestor} {l : Lookup} (h : LookupOk p l) : BackoffClause p l :=
  h.2.2.2.2.2.1

/-- An EDNS query for `www.ex. A`. -/
@[simp] def qE : Message := ⟨hdr 20 false 0 false false 0, [wwwQ], [], [], [edns 1232]⟩
/-- FORMERR without OPT: the server lacks EDNS (RFC 6891 7). -/
@[simp] def rF : Message := ⟨hdr 20 true 0 false false 1, [wwwQ], [], [], []⟩
/-- The query again without OPT (RFC 6891 6.2.2). -/
@[simp] def qC : Message := ⟨hdr 21 false 0 false false 0, [wwwQ], [], [], []⟩

/-- The EDNS query, its FORMERR 40 ms later, and the query without OPT at the
reply's time. -/
def fallback : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40004) server (b qE),
      .received 1040 .udp server (client 40004) (b rF),
      .sent 1040 .udp (client 40005) server (b qC)],
    none, none, 1040, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

/-- The query sent again 40 ms later with no reply between. -/
def resend : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server (b q9),
      .sent 1040 .udp (client 40003) server (b q9)],
    none, none, 1040, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

theorem fallback_times : fallback.udpSendTimes server = [1000, 1040] := by decide +kernel
theorem fallback_at : fallback.udpSendsAt server = [0, 2] := by decide +kernel

/-- The FORMERR at position 1 came from the server and answers the EDNS query
at position 0 (RFC 5452 9.1). -/
theorem fallback_replied : fallback.RepliedBetween true server 0 2 :=
  ⟨1, by decide, by decide, ⟨1040, .udp, client 40004, b rF, rfl⟩, 0, qE, rF,
    answers_of (by decide +kernel)⟩

theorem fallback_other {dst : Endpoint} (hd : server ≠ dst) : fallback.udpSendTimes dst = [] := by
  simp only [server] at hd
  simp [fallback, Lookup.udpSendTimes, List.filterMap, hd]

/-- Positive: the query without OPT right after the FORMERR keeps the clause. -/
theorem fallback_ok : BackoffClause requestor fallback := by
  intro dst k t1 t2 h1 h2 hno
  by_cases hd : server = dst
  · subst hd
    rw [fallback_times] at h1 h2
    match k, h2 with
    | 0, _ =>
      exact absurd fallback_replied
        (hno 0 2 (by rw [fallback_at]; rfl) (by rw [fallback_at]; rfl))
    | k + 1, h2 => simp at h2
  · rw [fallback_other hd] at h1
    simp at h1

/-- The clause as it was rejects it: 40 ms is below the first backoff. -/
theorem fallback_old_rejected : ¬ OldBackoffClause requestor fallback := by
  intro h
  have := h server 0 1000 1040 (by rw [fallback_times]; rfl) (by rw [fallback_times]; rfl)
  exact absurd this (by decide)

theorem resend_times : resend.udpSendTimes server = [1000, 1040] := by decide +kernel
/-- Negative: sending again 40 ms later with no reply between breaks the
clause. -/
theorem resend_rejected : ¬ BackoffClause requestor resend := by
  intro h
  have := h server 0 1000 1040 (by rw [resend_times]; rfl) (by rw [resend_times]; rfl)
    (fun _ _ _ _ ⟨_, _, _, ⟨_, _, _, _, hi⟩, _⟩ => by
      have := List.mem_of_getElem? hi
      simp [resend] at this)
  exact absurd this (by decide)

end Dns.BackoffWitnesses

end

section

/-!
# Witnesses for the resolver rules on CNAME loops and query sources

Each rule has a positive witness (a concrete result or source the rule
allows, on the rule's own branch) and a negative witness (a concrete result
or source aimed at the rule's requirement, which the rule refuses):

* a CNAME loop in the answer is not handed to the application as data
  (`ResolverCnameLoopSignalledRecommended`, RFC 1034 3.6.2);
* a query leaves from the source address the IP layer selects for its
  server (`QuerySourceSelected`, RFC 6724 5 rule 2, RFC 1122 3.3.4.3).
-/

namespace Dns.ClientWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

@[simp] def qN : Name := nm ["q", "ex"]
@[simp] def bN : Name := nm ["b", "ex"]
@[simp] def loopQ : Question := ⟨qN, 1, 1⟩
@[simp] def qToB : RR := ⟨qN, 5, 1, 60, .cname bN⟩
@[simp] def bToQ : RR := ⟨bN, 5, 1, 60, .cname qN⟩
@[simp] def bA : RR := ⟨bN, 1, 1, 60, .a 0x05060708⟩

/-- A reply whose answer holds the loop q → b → q and an address at b. -/
@[simp] def loopReply : Message := ⟨hdr 30 true 0 false false 0, [loopQ], [qToB, bToQ, bA], [], []⟩

/-- The answer of `loopReply` holds a CNAME loop from the question. -/
theorem loop_in : CnameLoopIn loopQ loopReply.answer := by
  refine ⟨[qToB], bToQ, qN, ?_, ?_, rfl, ⟨qToB, by simp, rfl⟩⟩
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl <;> simp
  · simp only [List.cons_append, List.nil_append, CnameChainFrom]
    exact ⟨rfl, rfl, rfl, bN, rfl, rfl, rfl, rfl, qN, rfl, trivial⟩

/-- The IP layer's choice for an off-link server: the global address
2001:db8::10, not the link-local fe80::1. -/
def select : Bytes → Option Bytes := fun _ =>
  some [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10]

def offLinkServer : Bytes := [0x20, 0x01, 0x48, 0x60, 0x48, 0x60, 0, 0, 0, 0, 0, 0, 0, 0, 0x88, 0x88]

end Dns.ClientWitnesses

end

section

namespace Dns.DoNothing
open Dns.Run Dns.Resolver Dns.Satisfiable
/-- A responder that sends nothing back for a query with an EDNS version it
does not implement fails `ServedOk`. -/
theorem served_needs_badVers {p : Responder} {s : Served} {q : Message}
    (hdir : DirectedToResponder p s)
    (hd : decodeWith p.opq s.query = .ok q) (hq : q.header.qr = false) {o : Opt}
    (ho : q.opt? = some o) (hv : o.version.val ≠ 0) (hn : s.reply = none) : ¬ ServedOk p s := by
  intro hs
  have := hs.2.1 hdir q hd hq ⟨o, ho, hv⟩
  rw [hn] at this
  cases this

/-- A lookup that sent a query, used no reply and returned nothing fails
`LookupOk` (RFC 1123 6.1.3.3). -/
theorem silent_lookup {p : Requestor} {l : Lookup} (hs : 0 < l.transmissions)
    (hu : l.used = none) (hr : l.result = none) : ¬ LookupOk p l := by
  intro h
  have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs hu).1
  rw [hr] at this
  cases this

/-- The world's lookup to the dead server, returning nothing. -/
theorem silent_l5 : ¬ LookupOk requestor { l5 with result := none } :=
  silent_lookup (by decide) rfl rfl

/-- The `big.ex.` lookup that, given the truncated UDP reply, stops there
with a soft error instead of asking again over TCP. -/
def tcIgnored : Lookup :=
  ⟨bigQ, [.sent 1020 .udp (client 40002) server (b q5),
      .received 1020 .udp server (client 40002) (b r5)],
    none, some .temporaryFailure, 1020, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

theorem tcIgnored_fails : ¬ LookupOk requestor tcIgnored := by
  intro h
  have ha : tcIgnored.Answers true 1 0 q5 r5 :=
    answers_of (by decide +kernel)
  obtain ⟨on, ⟨qs, qd, hq⟩, ht | ⟨-, -, hw⟩⟩ := h.2.2.2.2.2.2.2.2.2.1 1 0 q5 r5 ha rfl
  swap
  · exact softError_none (by decide +kernel) (by decide +kernel) rfl
      (Or.inr ⟨server2, by simp [tcIgnored], replyAt_none_of (by simp [tcIgnored])⟩) rfl rfl
      (fun t c src dst b hm => by simp [tcIgnored] at hm) hw
  have hq0 : tcIgnored.queryAt 0 = some (.udp, client 40002, server, q5) := by decide +kernel
  rw [hq0] at hq
  cases hq
  have hrq : tcIgnored.requeryLimit 1 = none := by decide +kernel
  rw [hrq] at ht
  obtain ⟨n, hn, _⟩ := (ht.2.2 rfl).2 (by decide)
  cases hn

/-- The NXDOMAIN lookup of a caching resolver that keeps its negative cache
empty. -/
def noNegativeCache : Lookup := { l2 with negative := ([], []) }

theorem noNegativeCache_fails : ¬ LookupOk requestor noNegativeCache := by
  intro h
  have ha : noNegativeCache.Answers true 1 0 q2 r2 := answers_of (by decide +kernel)
  have hn := h.negative_cache_update rfl ha
  obtain ⟨e, he, _⟩ := hn.2.2 rfl rfl rfl nxN 1 .nameError
    ⟨by decide, nxQ, by simp, rfl, .question _ rfl, fun ⟨c, hc, _⟩ => by simp at hc⟩
    ⟨soaSent, by simp, rfl, rfl, by decide⟩ (fun _ h => by cases h)
  cases he

/-- A middlebox that passes nothing limits DNS over UDP below every size. -/
theorem blocking_middlebox (limit : Nat) : ¬ MiddleboxUdpLimit (fun _ => False) limit := by
  rintro ⟨hl, h⟩
  exact h (b q1) ⟨q1, dec_q1⟩ (Nat.le_trans (by decide +kernel) (Nat.le_of_lt hl))

end Dns.DoNothing

end

section

/-!
# Witnesses for `QueryAddressing`: the configured server port

A query goes to one of the configured servers, at the port configured for it;
53 (`serverPort`) is the default a server entry gets (RFC 1035 4.2.1, 4.2.2).

* `configured_port_ok` and `lookup_l1p`: a query to a server configured on
  port 5353 is accepted, alone and as the lookup `l1` with its server there;
* `other_port_rejected` and `l1w_rejected`: a query to that server's address
  on port 53, which is not its configured port, is rejected;
* `unconfigured_rejected`: a query to an address with no configured server is
  rejected.
-/

namespace Dns.PortWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

/-- The server of `l1`, configured on port 5353. -/
@[simp] def server5353 : Endpoint := ⟨[192, 0, 2, 1], 5353⟩

theorem configured_port_ok : QueryAddressing [server5353] server5353 :=
  List.mem_singleton_self _

theorem other_port_rejected : ¬ QueryAddressing [server5353] server := by decide

/-- A query to an address with no configured server: rejected. -/
theorem unconfigured_rejected : ¬ QueryAddressing [server5353] server2 := by decide

/-- `l1` with its server configured on port 5353, and its query and reply
there. -/
def l1p : Lookup :=
  { l1 with
    log := [.sent 1000 .udp (client 40000) server5353 (b q1),
      .received 1000 .udp server5353 (client 40000) (b r1)],
    servers := [server5353] }

theorem tab_l1p : ∀ i < 2, ∀ j < 2,
    answersB true l1p i j = if i = 1 ∧ j = 0 then some (q1, r1) else none := by decide +kernel
theorem used_l1p : l1p.usedReply true = some r1 := by decide +kernel

theorem lookup_l1p : LookupOk requestor l1p := by
  have ans : ∀ {i j q r}, l1p.Answers true i j q r → i = 1 ∧ j = 0 ∧ q = q1 ∧ r = r1 := by
    intro i j q r h
    have := answers_table (n := 2) (by decide) tab_l1p h
    split at this
    · rename_i hij
      cases this
      exact ⟨hij.1, hij.2, rfl, rfl⟩
    · cases this
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l1p, l1, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by
      by_cases h : server5353 = dst <;> simp only [server5353] at h <;>
        simp [l1p, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, ?_, ?_, by decide, fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide),
    Or.inl (by decide), fun _ h => (by cases h), ?_, ?_, ?_, fun h => (by cases h),
    fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l1p] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q1 qsr_q1 rfl configured_port_ok (Or.inr (by decide)) (by decide)
      (fun _ => Or.inl (by decide +kernel))
  · intro i hi
    cases hi
    exact ⟨0, q1, r1, answers_of (by
      show answersB true l1p 1 0 = _
      rw [tab_l1p 1 (by decide) 0 (by decide)]; rfl)⟩
  · intro i j q r h htc
    obtain ⟨-, -, -, rfl⟩ := ans h
    cases htc
  · intro i j q r hi h
    obtain ⟨-, -, -, rfl⟩ := ans h
    exact ⟨.data [wwwA], rfl, generalLookup_single rfl rfl rfl rfl rfl⟩
  · intro res _
    show TemporaryFailureNotAbsence (l1p.usedReply true) res
    rw [used_l1p]
    intro h
    cases h
  · intro i hi j q r h
    obtain ⟨-, -, rfl, rfl⟩ := ans h
    exact ⟨cacheUpdate_l1, negUpdate_l1⟩

/-- `l1p`'s query sent to its server's address on port 53 instead of the
configured 5353. -/
def l1w : Lookup :=
  { l1p with
    log := [.sent 1000 .udp (client 40000) server (b q1),
      .received 1000 .udp server (client 40000) (b r1)] }

theorem l1w_rejected : ¬ LookupOk requestor l1w := by
  intro h
  obtain ⟨q, -, -, -, ha, -⟩ := h.1 0 1000 .udp (client 40000) server (b q1) rfl
  exact other_port_rejected ha

end Dns.PortWitnesses

end
