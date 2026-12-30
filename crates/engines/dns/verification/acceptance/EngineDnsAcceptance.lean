import RfcAcceptance
import DnsEngine.Top.Acceptance.Helpers
import DnsEngine.Lemmas.Names.NameValid
import DnsEngine.Lemmas.Names.Zones
import DnsEngine.Lemmas.Responder.Names.Limit
import DnsEngine.Lemmas.Responder.Names.Selects
import DnsEngine.Lemmas.Responder.Names.StrictlyBelow
import DnsEngine.Lemmas.Responder.Udp
import DnsEngine.Top.Resolver.QueryWire
import DnsEngine.Top.Resolver.Servers
import DnsEngine.Top.Responder.Overflow

/-! # DNS engine: the RFC acceptance test

Every top theorem of `crates/engines/dns/verification` checked by `#rfc_acceptance`
against `rfc/dns` (`Dns.Spec.ProtoSpec` and `Dns.Spec.Resolver`), each with a concrete
satisfiability witness and a real behavioral mutant of the translated engine
function that fails the RFC rule. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineAcceptance

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false


/-! ## Section 1: Domain names and zone hierarchy (`DnsEngineNames`) -/

#rfc_acceptance DnsEngineNames.name_valid_rfc
  (witness := ⟨rootNm, trivial⟩)
  (mutant names.Name.valid := fun nm => ok (nm.len > 0#u8))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h badExtNm
    rw [ok.injEq] at hr; subst hr
    obtain ⟨n, hvalid, hflat⟩ := hiff.mp (by decide)
    have hhead : (List.map (fun b : U8 => UInt8.ofBitVec b.bv)
        (List.take badExtNm.len.val badExtNm.wire.val)).head? = some (64 : UInt8) := by
      simp only [badExtNm, Array.make_val, show (2#u8).val = 2 from rfl,
        List.take_succ_cons, List.map_cons, List.head?_cons]
      rfl
    have h0 := congrArg List.head? hflat
    rw [hhead] at h0
    cases n with
    | nil =>
      simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append,
        List.head?_cons, Option.some.injEq] at h0
      exact absurd h0 (by decide)
    | cons l ls =>
      have hl := hvalid.1 l (List.mem_cons_self ..)
      simp only [Dns.Name.flat, List.map_cons, List.flatten_cons, List.cons_append,
        List.head?_cons, Option.some.injEq] at h0
      have hlt256 : l.length < 256 := by have := hl.2; omega
      have hmod : (64 : UInt8).toNat = l.length.toUInt8.toNat := congrArg UInt8.toNat h0
      have h64 : (64 : UInt8).toNat = 64 := rfl
      have hlmod : l.length.toUInt8.toNat = l.length := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
      rw [h64, hlmod] at hmod
      have := hl.2; omega)
  (pin := 4660994074262164047)

#rfc_acceptance DnsEngineNames.zones_same_name_rfc
  (witness := ⟨exLowerSl, exUpperSl, 0#usize, 0#usize, exLowerN, exUpperN, [], [],
    exLowerN_valid, exUpperN_valid, by decide, by decide, trivial⟩)
  (mutant zones.same_name := fun x _ y _ => ok (x.val == y.val))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h exLowerSl exUpperSl 0#usize 0#usize exLowerN exUpperN [] []
      exLowerN_valid exUpperN_valid (by decide) (by decide)
    rw [ok.injEq] at hr; subst hr
    have heq : Dns.Name.Equiv exLowerN exUpperN := by unfold Dns.Name.Equiv; decide
    exact absurd (hiff.mpr heq) (by decide))
  (pin := 4838699482607642961)

#rfc_acceptance DnsEngineNames.zones_below_rfc
  (witness := ⟨wwwExSl, exLowerSl, 0#usize, 0#usize, wwwExN, exLowerN, [], [],
    wwwExN_valid, exLowerN_valid, by decide, by decide, trivial⟩)
  (mutant zones.below := fun x a y b => zones.same_name x a y b)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h wwwExSl exLowerSl 0#usize 0#usize wwwExN exLowerN [] []
      wwwExN_valid exLowerN_valid (by decide) (by decide)
    dsimp only at hr
    have hneq : zones.same_name wwwExSl 0#usize exLowerSl 0#usize = ok false := by
      obtain ⟨r', hr', hiff'⟩ := DnsEngineNames.zones_same_name_rfc wwwExSl exLowerSl 0#usize 0#usize
        wwwExN exLowerN [] [] wwwExN_valid exLowerN_valid (by decide) (by decide)
      cases r' with
      | false => exact hr'
      | true => exact absurd (hiff'.mp rfl) (by unfold Dns.Name.Equiv; decide)
    rw [hneq, ok.injEq] at hr; subst hr
    have hab : Dns.Name.AtOrBelow wwwExN exLowerN := by unfold Dns.Name.AtOrBelow; decide
    exact absurd (hiff.mpr hab) (by decide))
  (pin := 14955830057178122034)

/-! ## Section 2: The responder's names, QTYPE selection and reply limit (`DnsResponderNames`) -/

#rfc_acceptance DnsResponderNames.strictly_below_rfc
  (witness := ⟨wwwExSl, exLowerSl, 0#usize, 0#usize, wwwExN, exLowerN, [], [],
    wwwExN_valid, exLowerN_valid, by decide, by decide, trivial⟩)
  (mutant responder.names.strictly_below := fun _ _ _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h exLowerSl exLowerSl 0#usize 0#usize exLowerN exLowerN [] []
      exLowerN_valid exLowerN_valid (by decide) (by decide)
    rw [ok.injEq] at hr; subst hr
    exact (hiff.mp rfl).2 (by unfold Dns.Name.Equiv; decide))
  (pin := 4045319223050033604)

#rfc_acceptance DnsResponderNames.selects_rfc
  (witness := ⟨1#u16, 1#u16, trivial⟩)
  (mutant responder.resolve.selects := fun _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h 1#u16 28#u16
    rw [ok.injEq] at hr; subst hr
    exact absurd (hiff.mp rfl) (by decide))
  (pin := 9830438562282127776)

#rfc_acceptance DnsResponderNames.limit_rfc
  (witness := ⟨.Tcp, ⟨false, 0#u16, 0#u16, 0#u16, 0#usize, none, 0#usize, none, false⟩, 1232#u16,
    1232#u16, trivial⟩)
  (mutant responder.write.limit := fun _ _ _ _ => ok 512#usize)
  (refutes := by
    intro h
    obtain ⟨l, hl, hv⟩ := h .Tcp ⟨false, 0#u16, 0#u16, 0#u16, 0#usize, none, 0#usize, none, false⟩
      1232#u16 1232#u16
    rw [ok.injEq] at hl; subst hl
    exact absurd hv (by decide))
  (pin := 9552215066979500374)

/-! ## Section 3: Where the responder sends a UDP reply (`DnsResponderUdp`) -/

-- The mutant is the reply the server sent before: from whatever address the
-- query came to, a broadcast address included.
#rfc_acceptance DnsResponderUdp.udp_reply_rfc
  (witness := ⟨epBcast, ep1, ownSl, trivial⟩)
  (mutant responder.udp.udp_reply := fun l r _ => ok (some ⟨l, r⟩))
  (refutes := by
    intro h
    obtain ⟨res, hres, hok, -⟩ := h epBcast ep1 ownSl
    rw [ok.injEq] at hres; subst hres
    obtain ⟨-, hperm, -⟩ := hok _ rfl
    revert hperm
    decide)
  (pin := 3851476215111711046)

/-! ## Section 4: The client's query octets (`DnsQueryWire`) -/

-- The mutant claims 600 octets of a 600-octet buffer: more than a UDP request
-- without a learned payload size may carry.
#rfc_acceptance DnsQueryWire.query_wire_fits_rfc
  (witness := ⟨0#u16, rootQuestion, none, emptyScratch, zeros600, by rw [zeros600_len]; omega,
    zeros600_max, trivial⟩)
  (mutant query.query_wire := fun _ _ _ sc out => ok (some 600#usize, sc, out))
  (refutes := by
    intro h
    obtain ⟨res, sc', out', hq, hsome, -⟩ := h 0#u16 rootQuestion none emptyScratch zeros600
      (by rw [zeros600_len]; omega) zeros600_max
    simp only [ok.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, -, rfl⟩ := hq
    exact zeros600_not_fits (hsome 600#usize rfl).1)
  (pin := 3231879740228105826)

/-! ## Section 5: The servers a lookup names (`DnsResolver`) -/

-- The mutant takes a lookup without servers.
#rfc_acceptance DnsResolver.servers_rfc
  (witness := ⟨sl [], 1#usize, trivial⟩)
  (mutant resolver.servers_sound := fun _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h (sl []) 1#usize
    rw [ok.injEq] at hr; subst hr
    exact (hiff.mp rfl).1 (sl_val _ _))
  (pin := 2715497195772576599)

-- The mutant finds no address of this host for a server of the same family.
#rfc_acceptance DnsResolver.local_rfc
  (witness := ⟨ownSl, { remote := ep1, «local» := none }, trivial⟩)
  (mutant resolver.local_for := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, none_⟩ := h ownSl { remote := ep1, «local» := none }
    rw [ok.injEq] at hr; subst hr
    exact none_ addr192 (by simp [ownSl]) ⟨fun _ => by simp [Dns.Endpoint.SameFamily, ep1], nofun⟩)
  (pin := 6901599729803257771)

/-! ## Section 6: A standard query with several questions (`DnsResponderOverflow`) -/

-- The mutant drops such a query instead of answering FORMERR.
#rfc_acceptance DnsResponderOverflow.answer_overflow_rfc
  (witness := ⟨Unit, Slice responder.ZoneRow, Slice responder.RecordRow, Slice responder.BlockedRow,
    Slice U8, Slice U8, Slice fictionet_proto_dns.dns_message.Record,
    DnsBuild.sliceMemory, sliceServer, .Udp, multiQdSl, zeros600, .Never, multiQdMsg,
    ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.zones), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.records),
      (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.blocked),
      ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.octets), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.stage),
        (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.sections)⟩⟩, sliceServer_stage, sliceServer_sections,
    by rw [zeros600_len]; omega, zeros600_max, multiQdSl_max, multiQd_decode, multiQdMsg_qr,
    multiQdMsg_overflow, trivial⟩)
  (mutant responder.resolve.Server.answer := fun _ self _ _ out _ => ok (.Dropped, self, out))
  (refutes := by
    intro h
    obtain ⟨length, self', out', hans, -⟩ := h DnsBuild.sliceMemory sliceServer .Udp
      multiQdSl zeros600 .Never multiQdMsg
      ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.zones), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.records),
        (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.blocked),
        ⟨(DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.octets), (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.stage),
          (DnsResponderArena.lawful_iff_spelled.mp DnsResponderArena.sliceMemory_lawful.sections)⟩⟩ sliceServer_stage
      sliceServer_sections (by rw [zeros600_len]; omega) zeros600_max multiQdSl_max multiQd_decode
      multiQdMsg_qr multiQdMsg_overflow
    simp only [ok.injEq, Prod.mk.injEq] at hans
    cases hans.1)
  (pin := 11492059107197208566)

/-! ## Coverage (`Dns.Spec.ProtoSpec`, `Dns.Spec.ZoneCutData` and `Dns.Spec.Resolver`) -/

#rfc_coverage (spec := Dns.Spec.ProtoSpec, Dns.Spec.ZoneCutData, Dns.Spec.Resolver)
  -- Covered by `crates/engines/dns/verification`:
  Dns.Endpoint.Valid => DnsResolver.servers_rfc
  Dns.Endpoint.SameFamily => DnsResolver.local_rfc
  Dns.Name.Valid => DnsEngineNames.name_valid_rfc
  Dns.Label.Valid => DnsEngineNames.name_valid_rfc
  Dns.Name.Equiv => DnsEngineNames.zones_same_name_rfc
  Dns.Name.AtOrBelow => DnsEngineNames.zones_below_rfc
  -- A theorem about the resolver's tables or its runs has the rule. `#rfc_acceptance` takes no such statement, so
  -- `Required/DnsResolver.lean` checks it. Each line names the theorem, of the namespace `DnsResolver`:
  Dns.QueryPortRange => not covered -- `udp_rfc`
  Dns.PortExclusionsUnavailable => not covered -- `udp_rfc`
  Dns.TcReplyHandling => not covered -- `reply_rfc`
  Dns.EdnsFallbackRecommended => not covered -- `reply_rfc`
  Dns.ResponseMatches => not covered -- `answered_rfc`
  Dns.ResolverResponseMatches => not covered -- `answered_rfc`
  Dns.Pairwise₂ => not covered -- `answered_rfc`
  Dns.QuestionMatches => not covered -- `answered_rfc`
  Dns.AxfrQueryTransportOk => not covered -- `lookup_rfc`
  Dns.ClientSessionIdle => not covered -- `close_rfc`
  Dns.Resolver.TimeoutOk => not covered -- `udp_rfc`
  Dns.Resolver.MinIntervalOk => not covered -- `built_rfc`
  Dns.Resolver.NoHistoryRttOk => not covered -- `built_rfc`
  Dns.Resolver.NextAddressRecommended => not covered -- `next_rfc`
  Dns.Resolver.RttSampleOk => not covered -- `reply_rfc`
  Dns.Resolver.PruneRecommended => not covered -- `reply_rfc`
  Dns.Resolver.RetryExhaustionOk => not covered -- `over_rfc`
  Dns.Resolver.TemporaryFailureNotAbsence => not covered -- `over_rfc`
  Dns.Resolver.ResolverCnameLoopSignalledRecommended => not covered -- `resolver_rfc`
  Dns.Resolver.GeneralLookupResultRecommended => not covered -- `resolver_rfc`
  Dns.Resolver.QuestionMatchesRR => not covered -- `resolver_rfc`
  Dns.CnameChainFrom => not covered -- `found_rfc`
  Dns.CnameLoopIn => not covered -- `found_rfc`
  Dns.Encodes => not covered -- `resolver_rfc`
  Dns.PayloadAdvertisementRecommended => not covered -- `resolver_rfc`
  Dns.QuerySenderRules => not covered -- `resolver_rfc`
  -- Remaining `Dns.Spec.Resolver` rules:
  Dns.Resolver.AncestorRestartRecommended => not covered
  Dns.Resolver.QuerySourceSelected => not covered
  Dns.Resolver.AnyTransmissionUsableRecommended => not covered
  Dns.Resolver.BackoffOk => not covered
  Dns.Resolver.DefaultIntervalOk => not covered
  Dns.Resolver.DelegationReinitializesRecommended => not covered
  Dns.Resolver.SpawnedCounterRecommended => not covered
  Dns.Resolver.UpperBoundOk => not covered
  -- Remaining `Dns.Spec.ProtoSpec` and `Dns.Spec.ZoneCutData` rules (wire codec covered in `crates/protocols/dns/verification/acceptance/ProtoDnsAcceptance.lean`):
  Dns.A6PadsOnLoad => not covered
  Dns.AaCovers => not covered
  Dns.AaOnlyForServedZones => not covered
  Dns.AdCdDisregarded => not covered
  Dns.AdResponseRule => not covered
  Dns.AdditionalAddresses => not covered
  Dns.AdditionalLocal => not covered
  Dns.AnswerRRSetsComplete => not covered
  Dns.AuthenticByPolicy => not covered
  Dns.AuthoritativeSource => not covered
  Dns.AuthorityRequired => not covered
  Dns.AxfrTransportOk => not covered
  Dns.BinaryLabelLoadPolicy => not covered
  Dns.CacheAnswerComplete => not covered
  Dns.CacheBelowAuthorityRecommended => not covered
  Dns.CacheCurrent => not covered
  Dns.CacheServes => not covered
  Dns.CacheSkipRecommended => not covered
  Dns.CacheUpdate => not covered
  Dns.CdCopied => not covered
  Dns.ClientIdleCloseRecommended => not covered
  Dns.CnameExclusive => not covered
  Dns.CnameLoopSignalledRecommended => not covered
  Dns.CnameSynthesizable => not covered
  Dns.ConcurrentConnectionsRecommended => not covered
  Dns.ConflictingZoneLoad => not covered
  Dns.ConnectionReuseRecommended => not covered
  Dns.CountsFit => not covered
  Dns.CutDataUsable => not covered
  Dns.DeadServerCache => not covered
  Dns.DeadServerCacheUpdate => not covered
  Dns.DeadServerIndication => not covered
  Dns.DeniedName => not covered
  Dns.Denies => not covered
  Dns.Exceeds => not covered
  Dns.ExternalTargetsValid => not covered
  Dns.FailureCacheAdmit => not covered
  Dns.FormErrReply => not covered
  Dns.ForwarderNoBinaryLabels => not covered
  Dns.ForwarderTransactions => not covered
  Dns.FullEncoding => not covered
  Dns.IdleTimerResetRecommended => not covered
  Dns.ServerIdleTimeoutRecommended => not covered
  Dns.InDomainGlue => not covered
  Dns.LowestTtlFrom => not covered
  Dns.MatchOnConnection => not covered
  Dns.MayIssueOnConnection => not covered
  Dns.MiddleboxUdpLimit => not covered
  Dns.MustReplyFormErr => not covered
  Dns.NeededInResponse => not covered
  Dns.NegativeCacheAdmit => not covered
  Dns.NegativeCacheServes => not covered
  Dns.NegativeCacheServesRecommended => not covered
  Dns.NegativeCacheUpdate => not covered
  Dns.NegativeSoaTtl => not covered
  Dns.NegativeTruncation => not covered
  Dns.NonEdnsResponse => not covered
  Dns.NotImpResponse => not covered
  Dns.NsMxTargetsHaveAddresses => not covered
  Dns.NxDomainCutRecommended => not covered
  Dns.OptNotForwarded => not covered
  Dns.OptProcessing => not covered
  Dns.OutstandingPortsDiffer => not covered
  Dns.PipelinedQueriesAnsweredRecommended => not covered
  Dns.PipelinedQueriesHandled => not covered
  Dns.PipeliningRecommended => not covered
  Dns.PureForwarder => not covered
  Dns.QueryAddressing => not covered
  Dns.QuestionSelectsType => DnsResponderNames.selects_rfc
  Dns.RDataOnLoad => not covered
  Dns.RDataTransparent => not covered
  Dns.RRSetTtl => not covered
  Dns.ReacquireRejectedRRSet => not covered
  Dns.ReceiverDecodes => not covered
  Dns.ReceiverDecompressionRecommended => not covered
  Dns.RecursionResponseRules => not covered
  Dns.ReferralTruncation => not covered
  Dns.RequestorPayloadState => not covered
  Dns.ResolverResponseValid => not covered
  Dns.ResponseQuestions => not covered
  Dns.ResponseRRSetRules => not covered
  Dns.ResponseTo => not covered
  Dns.ResponseTransportOk => not covered
  Dns.RetryAfterCloseRecommended => not covered
  Dns.SameData => not covered
  Dns.SameOwnerType => not covered
  Dns.SameRR => not covered
  Dns.SameRRSet => not covered
  Dns.SelectGlue => not covered
  Dns.SenderRules => not covered
  Dns.ServerFailureCache => not covered
  Dns.ServerFailureCacheUpdate => not covered
  Dns.ServerResponseRules => not covered
  Dns.SoaMnameRule => not covered
  Dns.SourceAddressUnpredictableRecommended => not covered
  Dns.SrvTargetsValid => not covered
  Dns.StandardQuestionError => DnsResponderOverflow.answer_overflow_rfc
  Dns.StandardQuestionOverflow => DnsResponderOverflow.answer_overflow_rfc
  Dns.SupportsBothTransports => not covered
  Dns.TargetRules => not covered
  Dns.TargetsNotAliases => not covered
  Dns.TcpCloseAllowed => not covered
  Dns.TcpCloseRecommended => not covered
  Dns.TcpEncodes => not covered
  Dns.TcpResponseStep => not covered
  Dns.TcpServerSchedulingRecommended => not covered
  Dns.TcpTruncation => not covered
  Dns.TcpWritesRecommended => not covered
  Dns.TerminalAnswer => not covered
  Dns.Truncates => not covered
  Dns.Truncation => not covered
  Dns.UdpReplyAddressing => DnsResponderUdp.udp_reply_rfc
  Dns.UdpRequestFits => DnsQueryWire.query_wire_fits_rfc
  Dns.UdpResponseFits => not covered
  Dns.UdpTruncation => not covered
  Dns.UnpredictableQueryIdentity => not covered
  Dns.UnsupportedQuestionError => not covered
  Dns.UsableData => not covered
  Dns.Valid => not covered
  Dns.WildcardSource => not covered
  Dns.ZoneAnswerComplete => not covered
  Dns.ZoneAvailableOnTwoServers => not covered
  Dns.ZoneCutDataIgnored => not covered
  Dns.ZoneDataUsable => not covered
  Dns.ZoneNxtUnique => not covered
  Dns.ZoneResponseTtl => not covered
  Dns.ZoneStructure => not covered
  Dns.ZoneTtlsUniform => not covered
  Dns.ZoneWildcardRules => not covered
  Dns.hasAddress => not covered
  Dns.isAlias => not covered
  Dns.serialLt => not covered
  Dns.FailureEntry.Applies => not covered
  Dns.NegativeEntry.Covers => not covered
  Dns.Opt.SameMeaning => not covered
  Dns.RR.RDataValid => not covered
  Dns.RR.Recased => not covered
  Dns.RR.TtlReadingAllowed => not covered
  Dns.RR.WireValid => not covered
  Dns.Zone.Contains => not covered
  Dns.Zone.DnameMatch => not covered
  Dns.Zone.NameExists => not covered

end DnsEngineAcceptance
