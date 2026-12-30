import Dns.Witnesses.Fixtures.Satisfiable1

section

attribute [-simp] List.reduceReplicate

namespace Dns.Satisfiable
open Dns.Encode Dns.Run Dns.Resolver
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-! ## The other rules, one by one -/

theorem udpTr_q1 : UdpTruncation q1 r1 (some (b r1)) r1 (b r1) := by
  have : udpResponseLimit q1 = 1232 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q1

theorem udpTr_q4 : UdpTruncation q4 r4 (some (b r4)) r4 (b r4) := by
  have : udpResponseLimit q4 = 1232 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q4

theorem udpTr_q2 : UdpTruncation q2 r2 (some (b r2)) r2 (b r2) := by
  have : udpResponseLimit q2 = 512 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q2

theorem udpTr_q5 : UdpTruncation q5 full5 (some (b full5)) r5 (b r5) := by
  have : udpResponseLimit q5 = 512 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q5

theorem udpTr_q8 : UdpTruncation q8 r8 (some (b r8)) r8 (b r8) := by
  have : udpResponseLimit q8 = 512 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q8

theorem negTr_q2 : NegativeTruncation 512 q2 r2 (some (b r2)) r2 (b r2) :=
  ⟨⟨soaSent, by simp, rfl, Or.inl ⟨Or.inl rfl, Or.inl (by decide)⟩⟩, tr_q2⟩

theorem interval_backoff : BackoffOk 7500 250000 interval := by
  refine ⟨by decide, fun k => ⟨?_, Nat.min_le_right _ _⟩, 2, 1, by decide, by decide, fun k => ?_⟩
  · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [interval]
    omega
  · simp only [interval]
    rw [Nat.pow_succ]
    omega

theorem unpredictable : UnpredictableQueryIdentity (History := List Message) (fun _ => False)
    (fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0) := by
  intro _
  refine ⟨1, by decide, fun id port => ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩⟩
  · simp only [QueryPortRange] at h
    simp [h]
  · simp only [QueryPortRange, not_false_eq_true, and_true] at h
    simp [h]

theorem tcpStep : TcpResponseStep [q6, q7] r7 (some q7) [q6] ∧ TcpResponseStep [q6] r6 (some q6) [] :=
  ⟨Or.inl ⟨q7, rfl, ⟨by simp, by unfold ResponseMatches; decide⟩, by decide⟩,
    Or.inl ⟨q6, rfl, ⟨by simp, by unfold ResponseMatches; decide⟩, by decide⟩⟩

theorem negAdmit_l2 : NegativeCacheAdmit 1010 q2 r2 n1 := by
  have h := negUpdate_l2.2.1 n1 (List.mem_singleton_self _)
  rcases h with h | ⟨_, h⟩
  · cases h
  · exact h

theorem negServes : NegativeCacheServes 1100 [n1] n1 q11 r11 := by
  refine ⟨List.mem_singleton_self _, by decide, by simp, ?_, by simp [n1],
    ⟨soaCached, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩, by decide⟩,
    fun h => by simp [Message.dnssecOk] at h, fun _ _ y hy => by simp at hy; subst hy; decide⟩
  intro qn hqn
  simp at hqn
  subst hqn
  exact ⟨rfl, show Name.AtOrBelow subN nxN by decide⟩

theorem cacheServes : CacheServes 1100 [e1] true wwwCached :=
  ⟨e1, List.mem_singleton_self _, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩, by decide, by decide,
    fun _ => rfl⟩

theorem cacheComplete : CacheAnswerComplete 1100 [e1] q10 r10 := by
  intro _ qn hqn e he _ _ _ _ _
  simp at hqn he
  subst hqn he
  exact ⟨wwwCached, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩

theorem lowest : LowestTtlFrom configured wwwA := by
  refine ⟨wwwA, by simp [configured], sameRRSet_refl _, rfl, ?_⟩
  intro y hy h
  simp [configured] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Nat.le_refl _ | exact absurd h.2.2.1 (by decide) | exact absurd h.1 (by decide)

/-! ## Every rule at once -/

/-- Every mandatory rule of `DnsProtoSpec`, `DnsResolver` and `DnsRun`,
applied to this world: the zone as provisioned, every exchange the server
had, every lookup of the resolver, its caches, its timers and the middlebox.
The recommendations (`...Recommended`) are not obligations and are left
out; so are the roles nobody in this world plays: a responder without EDNS
(`NonEdnsResponse`, `NonEdnsResponderRunOk`), an intelligent forwarder that
rewrites messages (`OptNotForwarded`, `ForwarderTransactions`), a referral
(`ReferralTruncation`; the zone has no delegation). `DnsRoles` plays each of
them in the same names. -/
structure WorldRules : Prop where
  -- The zone (RFC 1034 4.1, RFC 1035 3.3, RFC 2181 5.2, 6, 7.3, 10, 11).
  zoneStructure : ZoneStructure zone 1 configured
  cnameExclusive : CnameExclusive configured
  targetsNotAliases : TargetsNotAliases configured
  nsMxTargetsHaveAddresses : NsMxTargetsHaveAddresses configured
  srvTargetsValid : SrvTargetsValid configured
  targetRules : TargetRules configured []
  externalTargetsValid : ExternalTargetsValid held configured []
  zoneTtlsUniform : ZoneTtlsUniform configured
  zoneCutDataIgnored : ZoneCutDataIgnored zone configured configured
  soaMnameRule : SoaMnameRule zone nsN configured
  rdataOnLoad : ∀ r ∈ configured, RDataOnLoad r
  a6PadsOnLoad : ∀ r ∈ configured, A6PadsOnLoad r
  wireValid : ∀ r ∈ configured, r.WireValid
  availableOnTwoServers : ZoneAvailableOnTwoServers
    (fun (s : Endpoint) o c => s ∈ [server, server2] ∧ Name.Equiv o exN ∧ c = 1) exN 1
  conflictingZoneLoad : ConflictingZoneLoad false true false
  binaryLabelLoadPolicy : BinaryLabelLoadPolicy false false
  authenticByPolicy : AuthenticByPolicy (fun _ => False) (· ∈ configured) False False (fun _ => False)
  -- The responder's run (RFC 6891 6.1.1, 6.1.3, 7; RFC 7766 6.2.1.1).
  responderRunOk : ResponderRunOk responder responderRun
  -- Each answer the server built (RFC 1034 4.3.2, 4.3.3; RFC 2181 5, 6.1, 9;
  -- RFC 2308 3; RFC 3596 3; RFC 4035 3.2.2).
  answers : ∀ x ∈ [(q1, r1), (q2, r2), (q4, r4), (q5, full5), (q6, r6), (q7, r7), (q8, r8)],
    ZoneAnswerComplete zone 1 configured x.1 x.2 ∧ ZoneWildcardRules zone 1 configured x.1 x.2 ∧
    NegativeSoaTtl zone configured x.1 x.2 ∧ AaOnlyForServedZones [(zone, 1)] x.2 ∧
    AnswerRRSetsComplete configured x.1 x.2 ∧ AdditionalAddresses (· ∈ configured) x.2 ∧
    ServerResponseRules (fun _ => False) x.1 x.2 ∧ RecursionResponseRules false false x.1 x.2 ∧
    StandardQuestionError x.1 x.2 ∧ CdCopied x.1 x.2 ∧ AxfrTransportOk x.1 .udp (some x.2)
  truncatedSent : AaOnlyForServedZones [(zone, 1)] r5 ∧ ServerResponseRules (fun _ => False) q5 r5
  responseTtls : ∀ r ∈ [wwwA, bigTxt], ZoneResponseTtl zone configured r r
  udpTruncation : UdpTruncation q1 r1 (some (b r1)) r1 (b r1) ∧
    UdpTruncation q2 r2 (some (b r2)) r2 (b r2) ∧ UdpTruncation q4 r4 (some (b r4)) r4 (b r4) ∧
    UdpTruncation q5 full5 (some (b full5)) r5 (b r5) ∧ UdpTruncation q8 r8 (some (b r8)) r8 (b r8)
  negativeTruncation : NegativeTruncation 512 q2 r2 (some (b r2)) r2 (b r2)
  tcpTruncation : TcpTruncation q6 r6 (some (b r6)) r6 (tcpFrame (b r6)) ∧
    TcpTruncation q7 r7 (some (b r7)) r7 (tcpFrame (b r7))
  udpResponseFits : UdpResponseFits q1 (b r1) ∧ UdpResponseFits q5 (b r5)
  formErr : MustReplyFormErr true (b q3) ∧ FormErrReply true (b q3) r3
  notImp : NotImpResponse q8 r8
  requestorPayloadState : RequestorPayloadState [(1, q1)] [(1, 1232)]
  optProcessing : OptProcessing (fun _ => false)
    (fun o : Opt => (o.payloadSize, o.extendedRcode, o.version, o.dnssecOk))
  receiverDecodes : ∀ s ∈ responderRun.served, ReceiverDecodes true s.query (decodeWith true s.query)
  -- Transport (RFC 1035 4.2; RFC 2181 4; RFC 5452 9; RFC 7766).
  pipelined : PipelinedQueriesHandled stream [b q6, b q7]
  tcpEncodes : TcpEncodes q6 (tcpFrame (b q6)) ∧ TcpEncodes q7 (tcpFrame (b q7))
  supportsBothTransports : SupportsBothTransports ⟨true, true⟩
  tcpCloseAllowed : TcpCloseAllowed .other
  responseTransportOk : ResponseTransportOk .udp .udp false ∧
    ResponseTransportOk (.tcp 1) (.tcp 1) (SessionUnavailable false false)
  endpointsValid : ∀ e ∈ [server, server2, client 40000, client 40001, client 40002, client 40003,
    client 40100, other], e.Valid ∧ Endpoint.SameFamily e server
  queryAddressing : QueryAddressing [server, server2] server ∧
    QueryAddressing [server, server2] server2
  udpRequestFits : UdpRequestFits none (b q1) ∧ UdpRequestFits none (b q5)
  queryPortRange : ∀ p ∈ [40000, 40001, 40002, 40003, 40100], QueryPortRange p
  portExclusions : PortExclusionsUnavailable [] (fun _ => False)
  outstandingPortsDiffer :
    OutstandingPortsDiffer [client 40000, client 40001, client 40002, client 40003]
  unpredictable : UnpredictableQueryIdentity (History := List Message) (fun _ => False)
    (fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0)
  -- The resolver's lookups (RFC 1123 6.1.3.3, RFC 2181 9, RFC 2308 8, RFC 5452 9.1).
  lookups : ∀ l ∈ [l1, l2, l3, l4, l5], LookupOk requestor l
  resolverResponseValid :
    ResolverResponseValid false (client 40000) server server (client 40000) q1 r1 true ∧
    ResolverResponseValid false (client 40100) server server (client 40100) q7 r7 true
  responseMatches : ResponseMatches q1 r1 ∧ ResponseMatches q5 r5 ∧ ResponseMatches q6 r6 ∧
    ResponseMatches q7 r7
  mayIssue : MayIssueOnConnection [] q6 ∧ MayIssueOnConnection [q6] q7
  matchOnConnection : MatchOnConnection [q6, q7] r7 q7
  tcpResponseStep : TcpResponseStep [q6, q7] r7 (some q7) [q6] ∧ TcpResponseStep [q6] r6 (some q6) []
  tcReplyHandling : TcReplyHandling r5 512 false (some tcpMessageLimit)
  adCdDisregarded : AdCdDisregarded false (fun m : Message => m.answer)
  rrsetTtl : RRSetTtl false r1 wwwA (some 300)
  lowestTtlFrom : LowestTtlFrom configured wwwA
  ttlReading : RR.TtlReadingAllowed wwwA 300
  reacquire : ReacquireRejectedRRSet false r1 [wwwA] [wwwQ]
  selectGlue : SelectGlue [(true, [nsA])] [nsA]
  -- Caches (RFC 1035 3.2.1, 7.4; RFC 2181 5.4, 8; RFC 2308 5-7; RFC 8020 2).
  cacheCurrent : CacheCurrent 1000 [e1]
  cacheUpdate : CacheUpdate false 1000 [] r1 [e1]
  cacheServes : CacheServes 1100 [e1] true wwwCached
  cacheAnswerComplete : CacheAnswerComplete 1100 [e1] q10 r10
  rdataTransparent : RDataTransparent wwwA wwwCached
  negativeCacheAdmit : NegativeCacheAdmit 1010 q2 r2 n1
  negativeCacheUpdate : NegativeCacheUpdate true 1010 [] q2 r2 [n1]
  negativeCacheServes : NegativeCacheServes 1100 [n1] n1 q11 r11
  serverFailureCache : ServerFailureCache []
  deadServerIndication : DeadServerIndication 120 false
  deadServerCache : DeadServerCache (fun _ => False) [dead]
  deadApplies : dead.Applies 1100 wwwQ server2.addr
  -- Retransmission and limits (RFC 1035 4.2.1, 7.1-7.3; RFC 1123 6.1.3.3; RFC 1034 5.2.3).
  temporaryFailure : TemporaryFailureNotAbsence none .temporaryFailure
  rttSample : RttSampleOk [1000] none 1005 (some 5)
  retryExhaustion : RetryExhaustionOk limits 4 3 false false true
  minInterval : MinIntervalOk .millisecond 5000
  noHistoryRtt : NoHistoryRttOk .millisecond 5000
  timeout : TimeoutOk 5000 5000 (interval 0)
  backoff : BackoffOk 7500 250000 interval
  upperBound : UpperBoundOk .millisecond 0 250000
  defaultInterval : DefaultIntervalOk .millisecond (interval 0)
  -- The middlebox (RFC 6891 5, 6.2.6).
  pureForwarder : PureForwarder id
  middleboxUdpLimit : MiddleboxUdpLimit Valid 4096
  forwarderNoBinaryLabels : ForwarderNoBinaryLabels Valid


/-- The whole world meets every rule at once. -/
theorem satisfiable : WorldRules where
  zoneStructure := zoneStructure
  cnameExclusive := cnameExclusive
  targetsNotAliases := targetsNotAliases
  nsMxTargetsHaveAddresses := nsMxTargetsHaveAddresses
  srvTargetsValid := srvTargetsValid
  targetRules := targetRules
  externalTargetsValid := externalTargetsValid
  zoneTtlsUniform := zoneTtlsUniform
  zoneCutDataIgnored := zoneCutDataIgnored
  soaMnameRule := soaMnameRule
  rdataOnLoad := rdataOnLoad
  a6PadsOnLoad := a6PadsOnLoad
  wireValid := wireValid
  availableOnTwoServers := ⟨server, server2, by decide, ⟨by simp, rfl, rfl⟩, ⟨by simp, rfl, rfl⟩⟩
  conflictingZoneLoad := fun h => by cases h
  binaryLabelLoadPolicy := fun _ => rfl
  authenticByPolicy := fun _ h => h.elim
  responderRunOk := responderRun_ok
  answers := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨zoneAnswer_r1, wildcard_r1, negSoa_r1, aaOnly_r1, complete_r1, (additional_none (by decide) rfl).1,
        ⟨rt_q1_r1, adResponseRule_of_ad_false _ rfl⟩, recursion_r1, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r1 _⟩
    · exact ⟨zoneAnswer_r2, wildcard_r2, negSoa_r2, aaOnly_r2, complete_r2, (additional_none (by decide) rfl).1,
        ⟨rt_q2_r2, adResponseRule_of_ad_false _ rfl⟩, recursion_r2, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r2 _⟩
    · exact ⟨zoneAnswer_r4, wildcard_r4, negSoa_r4, aaOnly_r4, complete_r4, (additional_none (by decide) rfl).1,
        ⟨rt_q4_r4, adResponseRule_of_ad_false _ rfl⟩, recursion_r4, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r4 _⟩
    · exact ⟨zoneAnswer_full5, wildcard_full5, negSoa_full5, aaOnly_full5, complete_full5,
        (additional_none (by decide) rfl).1, ⟨rt_q5_full5, adResponseRule_of_ad_false _ rfl⟩, recursion_full5,
        by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_full5 _⟩
    · exact ⟨zoneAnswer_r6, wildcard_r6, negSoa_r6, aaOnly_r6, complete_r6, (additional_none (by decide) rfl).1,
        ⟨rt_q6_r6, adResponseRule_of_ad_false _ rfl⟩, recursion_r6, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r6 _⟩
    · exact ⟨zoneAnswer_r7, wildcard_r7, negSoa_r7, aaOnly_r7, complete_r7, (additional_none (by decide) rfl).1,
        ⟨rt_q7_r7, adResponseRule_of_ad_false _ rfl⟩, recursion_r7, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r7 _⟩
    · exact ⟨zoneAnswer_r8, wildcard_r8, negSoa_r8, aaOnly_r8, complete_r8, (additional_none (by decide) rfl).1,
        ⟨rt_q8_r8, adResponseRule_of_ad_false _ rfl⟩, recursion_r8, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r8 _⟩
  truncatedSent := ⟨aaOnly_of (by decide) (by decide), rt_q5_r5, adResponseRule_of_ad_false _ rfl⟩
  responseTtls := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by simp [configured], by decide, sameRR_refl _, rfl, by decide⟩
    · exact ⟨by simp [configured], by decide, sameRR_refl _, rfl, by decide⟩
  udpTruncation := ⟨udpTr_q1, udpTr_q2, udpTr_q4, udpTr_q5, udpTr_q8⟩
  negativeTruncation := negTr_q2
  tcpTruncation := ⟨⟨b r6, tr_q6, rfl⟩, ⟨b r7, tr_q7, rfl⟩⟩
  udpResponseFits := ⟨by unfold UdpResponseFits; decide +kernel, by unfold UdpResponseFits; decide +kernel⟩
  formErr := ⟨mustReply_q3, formErr_q3⟩
  notImp := notImp_q8
  requestorPayloadState :=
    ⟨by simp, fun e he => by
      simp at he
      subst he
      exact ⟨q1, ⟨1232, 0, 0, false, 0, []⟩, by simp, by simp, rfl⟩⟩
  optProcessing := fun a b h1 h2 h3 h4 _ => by simp [h1, h2, h3, h4]
  receiverDecodes := fun _ _ => rfl
  pipelined := pipelined
  tcpEncodes := ⟨⟨b q6, enc_q6, by decide +kernel, rfl⟩, ⟨b q7, enc_q7, by decide +kernel, rfl⟩⟩
  supportsBothTransports := ⟨rfl, rfl⟩
  tcpCloseAllowed := by unfold TcpCloseAllowed; decide
  responseTransportOk := ⟨⟨rfl, fun _ h => by cases h⟩, ⟨rfl, fun _ _ => rfl⟩⟩
  endpointsValid := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨Or.inl rfl, by decide⟩, rfl⟩
  queryAddressing := ⟨by decide, by decide⟩
  udpRequestFits := ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩
  queryPortRange := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)
  portExclusions := fun _ h => absurd h List.not_mem_nil
  outstandingPortsDiffer := by unfold OutstandingPortsDiffer; decide
  unpredictable := unpredictable
  lookups := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact lookup_l1
    · exact lookup_l2
    · exact lookup_l3
    · exact lookup_l4
    · exact lookup_l5
  resolverResponseValid :=
    ⟨fun _ => Or.inr (by unfold ResolverResponseMatches; decide),
      fun _ => Or.inr (by unfold ResolverResponseMatches; decide)⟩
  responseMatches := by unfold ResponseMatches; decide
  mayIssue := by unfold MayIssueOnConnection; decide
  matchOnConnection := ⟨by simp, by unfold ResponseMatches; decide⟩
  tcpResponseStep := tcpStep
  tcReplyHandling :=
    ⟨by decide, fun n h => by cases h; decide, fun _ => ⟨rfl, fun _ => ⟨_, rfl, by decide⟩⟩⟩
  adCdDisregarded := fun _ _ => rfl
  rrsetTtl := rrsetTtl_of (by decide)
  lowestTtlFrom := lowest
  ttlReading := by unfold RR.TtlReadingAllowed; decide
  reacquire := fun a ha _ hd => by simp at ha; subst ha; exact absurd hd (by decide)
  selectGlue := ⟨true, by simp, fun _ => rfl⟩
  cacheCurrent := by unfold CacheCurrent; decide
  cacheUpdate := cacheUpdate_l1
  cacheServes := cacheServes
  cacheAnswerComplete := cacheComplete
  rdataTransparent := rfl
  negativeCacheAdmit := negAdmit_l2
  negativeCacheUpdate := negUpdate_l2
  negativeCacheServes := negServes
  serverFailureCache := fun _ h => absurd h List.not_mem_nil
  deadServerIndication := Or.inr (by decide)
  deadServerCache := by
    intro e he
    simp at he
    subst he
    exact ⟨by decide, fun h => by cases h⟩
  deadApplies := ⟨by decide, by decide, rfl, fun t h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
  temporaryFailure := fun _ => ⟨by decide, by decide⟩
  rttSample := fun s hs => by cases hs; exact Or.inr ⟨1000, rfl, rfl⟩
  retryExhaustion := by decide
  minInterval := by decide
  noHistoryRtt := by decide
  timeout := by decide
  backoff := interval_backoff
  upperBound := by decide
  defaultInterval := by decide
  pureForwarder := fun _ => rfl
  middleboxUdpLimit := ⟨by decide, fun _ hv _ => hv⟩
  forwarderNoBinaryLabels := fun _ => placesBinaryLabel_eq_false_of_valid

end Dns.Satisfiable

end
