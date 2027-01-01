import RfcAcceptance
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Top.Rfc.AcquisitionCompletionMeets
import LayerIpAcceptance.HostFixture
import LayerIpAcceptance.MessagesLost
import LayerIpAcceptance.Runs.Answers
import LayerIpAcceptance.Runs.GroupMessages
import LayerIpAcceptance.Runs.OnLink6
import LayerIpAcceptance.SendFixture
import LayerIpAcceptanceRoutes
import LayerIpAcceptanceReassembly

/-! # RFC acceptance: the whole IP layer

The ECN fragment-combination check (`IpLayerReassemble.ecn_rfc`) and the
whole-host IP layer check (`IpLayerTop.ip_meets_rfc_with_acquisition`, `#stack_shape`, and
`#stack_shape_report`). Routing/send checks live in `LayerIpAcceptanceRoutes`
and reassembly delivery checks in `LayerIpAcceptanceReassembly`. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

-- RFC 3168 section 5.3. The witness: one fragment, Not-ECT. The mutant
-- keeps the offset-zero fragment's codepoint even when another fragment
-- carried CE; the claim refutes it on ECT(0) and CE, where RFC 3168
-- requires CE.
#rfc_acceptance IpLayerReassemble.ecn_rfc
  (witness := ⟨[0], 1#u8, 0#u8, by decide, by decide, by decide, trivial⟩)
  (mutant reasm.ecn_of := fun _ first => ok (first &&& 3#u8))
  (refutes := fun claim => by
    obtain ⟨r, hr, _, ce, _⟩ := claim [2, 3] 12#u8 2#u8 (by decide) (by decide) (by decide)
    have h := (ce (by decide)).2
    rw [Result.ok.injEq] at hr
    subst hr
    revert h
    decide)
  (pin := 11064355756790669552)

/-! ## Whole-host IP layer acceptance (`IpLayerTop.ip_meets_rfc_with_acquisition`)

Concrete slice-backed memory witness (`mtu = 1280`, `hop_limit = 64`,
`192.0.2.1/24`, `2001:db8::1/64`, 2-slot × 1280-byte ICMP queue, 0 reassembly
slots, empty static routing tables, `any_ip = false`, built by `Ip.build`).
The mutant makes `Ip.wrap` return the caller's buffer untouched; the claim
refutes it on a concrete IPv4 UDP send (`192.0.2.1 -> 192.0.2.2`, 8-byte
payload) where an all-zero 28-byte buffer violates `Ipv4Encodes` / `ipv4Meaning`
(`v4Ihl = 0 < 5`). -/

private theorem runs_step_of_mem {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {es : List E} {q : Q} (hrun : Machines.Rfc.Runs init step es q) :
    ∀ e ∈ es, ∃ q1 q2, step q1 e q2 := by
  induction hrun with
  | nil _ => intro _ hm; cases hm
  | snoc _ hstep ih =>
    intro e hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | rfl
    · exact ih e h1
    · exact ⟨_, _, hstep⟩

#rfc_acceptance IpLayerTop.ip_meets_rfc_with_acquisition
  (witness :=
    let s₀ := Classical.choose ip_starts_net_default
    let hs₀ := Classical.choose_spec ip_starts_net_default
    ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
     Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8, Slice PathMtu4, Slice Pmtu6,
     testMem, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
     testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
     testMem_slice_lawful, testMem_slice_lawful, ⟨false, rfl, nofun⟩, testMem_slice_lawful,
     testMem_slice_lawful, hostCfg, hostLimits, hostArenas, hostAddrs4, hostAddrs6, emptyG4, emptyG6,
     s₀, hs₀, trivial⟩)
  (mutant Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused :=
    fun {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} mem =>
      { Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem with
        LayerInst :=
          { Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal mem with
            wrap := fun s _ _ out => ok (s, out) } })
  (refutes := fun claim => by
    obtain ⟨s₀, hs₀⟩ := ip_starts_net_default
    obtain ⟨Rel, hrel0, -, hmeets⟩ :=
      claim testMem testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful ⟨false, rfl, nofun⟩ testMem_slice_lawful
        testMem_slice_lawful hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ hs₀
    obtain ⟨o, prepared, ho, _, _, hnow, _, _⟩ := hmeets.header testRq hrel0
    dsimp only at ho
    rw [testRq_header s₀ hs₀, ok.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    unfold fixtureHeader at hnow
    obtain ⟨_, _, hwrap, _⟩ := hnow _ rfl
    obtain ⟨s', out', es, hweq, _, _, _, hrel', _, _⟩ :=
      hwrap 0#u64 zeroBuf (by simp [zeroBuf, Slice.length]) (by simp [zeroBuf, Slice.length, testRq])
    simp only [ok.injEq, Prod.mk.injEq] at hweq
    obtain ⟨_, rfl⟩ := hweq
    have hk := hmeets.kept hrel'
    obtain ⟨-, q', hrun⟩ := hk.allowed
    have hdwn := hk.down
    simp only [List.nil_append, Machines.Calls.downs, List.filterMap_cons, List.filterMap_nil,
      Machines.Calls.Ev.asDown, Machines.Calls.pad_of_le (show (0#usize).val ≤ zeroBuf.val.length from Nat.zero_le _),
      Machines.Rfc.madeDown] at hdwn
    rw [List.forall₂_cons_left_iff] at hdwn
    obtain ⟨d0, ds, hf, _, hflat_eq⟩ := hdwn
    -- `d0` is `.frame f` with `f.bytes = ipWire zeroBuf.val` (28 zero bytes)
    have hmem_d : d0 ∈ es.flatMap (FictionetSpec.Ip.Host.Whole.whole
        (RfcFormIpReading.ipHostsOf hostCfg.gateway4 hostCfg.gateway6 hostCfg.hop_limit hostCfg.mtu
          hostCfg.reassembly_timeout_ms hostCfg.loopback
          (hostAddrs4.val.map fun e => (e.address, e.«prefix»))
          (hostAddrs6.val.map fun e => (e.address, e.«prefix»))
          emptyG4.val emptyG6.val hostLimits.slots.val (testMem.MESSAGE_BYTES_GROW = ok true))
        RfcFormIpReading.ipHostChoices).down :=
      by
        have first : d0 ∈ d0 :: ds := List.mem_cons_self
        rw [← hflat_eq] at first
        exact first
    rw [List.mem_flatMap] at hmem_d
    obtain ⟨e, he_in, hd0_in⟩ := hmem_d
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, hstep, -⟩, -⟩ := runs_step_of_mem hrun e he_in
    cases d0 with
    | request _ _ _ => exact hf.elim
    | frame f =>
      have hf_bytes : f.bytes = List.replicate 28 (0 : UInt8) := by
        rw [congrArg StackBoundary.Frame.bytes hf]; simp [zeroBuf, RfcFormIpReading.ipWire]
      cases e with
      | send4 _ _ _ res frames _ =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_map] at hd0_in
        obtain ⟨f', hf'_in, hfeq⟩ := hd0_in
        injection hfeq with hfeq; subst hfeq
        obtain ⟨_, _, _, hhands, _⟩ := hstep
        cases res with
        | refused | localError => rw [hhands] at hf'_in; cases hf'_in
        | sent _ dgs =>
          obtain ⟨hlen_zip, hzip⟩ := hhands
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hf'_in
          have hi_d : i < dgs.length := by omega
          have hmem_z : (dgs[i], frames[i]) ∈ dgs.zip frames := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by rw [List.length_zip, hlen_zip, Nat.min_self]; exact hi_d, by simp⟩
          have henc := (hzip _ hmem_z).2.1
          rw [hget] at henc
          have htot := henc.2.1
          rw [hf_bytes] at htot
          revert htot; decide
      | send6 _ req _ _ =>
        have habv := hk.above
        rw [List.nil_append] at habv
        have hmem_a : FictionetSpec.Ip.Host.Whole.FromTransport.send req ∈
            Machines.Calls.tookAbove RfcFormIpReading.ipReadingWithCompletion []
              ([] ++ [.above (.unit testRq (zeroBuf.val.drop (20#usize).val)),
                .down (.unit
                  { next_hop := .V4 (core.num.U32.to_be_bytes 3221225986#u32), bytes := 28#u32, tos := 0#u8 }
                  (Machines.Calls.pad (0#usize).val zeroBuf.val))]) :=
          habv ▸ List.mem_flatMap.mpr ⟨_, he_in, by
            simp [RfcFormIpReading.ipRfcWithCompletion, FictionetSpec.Ip.Host.Whole.wholeExceptIds4,
              FictionetSpec.Ip.Host.Whole.wholeWithIds4, FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps]⟩
        simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReadingWithCompletion, RfcFormIpReading.ipReading] at hmem_a
        have hv6_t : req.ipv6 = true := hstep.1
        rw [hmem_a] at hv6_t
        simp [RfcFormIpReading.ipSendOf, testRq] at hv6_t
      | out _ f' =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          FictionetSpec.Ip.Host.Whole.Down.frame.injEq] at hd0_in
        subst hd0_in
        obtain ⟨_, _, _, _, _, _, _, _, hbr⟩ := hstep
        rw [hf_bytes] at hbr
        have hnot6 : decide ((List.replicate 28 (0 : UInt8)).length ≥ 40 ∧
            FictionetSpec.Ip.byteAt (List.replicate 28 (0 : UInt8)) 0 / 16 = 6) = false := by decide
        rw [hnot6] at hbr
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        obtain ⟨d, hd_mean, _⟩ := hbr
        have hnone : ∀ b, FictionetSpec.Ip.ipv4Meaning (List.replicate 28 (0 : UInt8)) false b = none := by decide
        rw [hnone] at hd_mean; cases hd_mean
      | _ =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          List.not_mem_nil, reduceCtorEq] at hd0_in)
  (pin := 13739674049229914665)


#rfc_coverage (spec := Ip.Spec.ProtoSpec, Ip.Spec.Routing)
  FictionetSpec.Ip.EcnReassembly => IpLayerReassemble.ecn_rfc
  FictionetSpec.Ip.Ipv4Fragmentation => IpLayerSend.ipv4_send_current_path_rfc
  FictionetSpec.Ip.Ipv4Reassembly => IpLayerTop.reasm4_delivers_rfc
  FictionetSpec.Ip.Ipv4FragmentsComplete => not covered
  FictionetSpec.Ip.Ipv4ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4TimedReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport => not covered
  FictionetSpec.Ip.Ipv6Reassembly => IpLayerTop.reasm6_delivers_rfc
  FictionetSpec.Ip.Ipv6Overlap => not covered
  FictionetSpec.Ip.Ipv6ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv6ReassemblyReport => not covered
  -- Covered inside `FictionetSpec.Ip.Host.Whole.whole` by `IpLayerTop.ip_meets_rfc`:
  FictionetSpec.Ip.Icmp6RateLimited => not covered
  FictionetSpec.Ip.Icmp6ErrorForbidden => not covered
  FictionetSpec.Ip.Ipv6HasError => not covered
  FictionetSpec.Ip.Icmp6ChecksumVerifies => not covered
  FictionetSpec.Ip.ChecksumVerifies => not covered
  FictionetSpec.Ip.Host.WellFormed4 => not covered
  FictionetSpec.Ip.Host.Clean4 => not covered
  FictionetSpec.Ip.Host.Whole4 => not covered
  FictionetSpec.Ip.Host.IcmpAccepted4 => not covered
  FictionetSpec.Ip.Host.Addressed6 => not covered
  FictionetSpec.Ip.Host.Accepted6 => not covered
  FictionetSpec.Ip.Host.FirstHop => not covered
  FictionetSpec.Ip.LongestPrefixRoute4 => IpLayerRoutes.lookup4_rfc
  FictionetSpec.Ip.LongestPrefixRoute6 => IpLayerRoutes.lookup6_rfc
  FictionetSpec.Ip.AnyIpAccepts4 => IpLayerRoutes.any_ip_ours4_rfc
  FictionetSpec.Ip.AnyIpAccepts6 => IpLayerRoutes.any_ip_ours6_rfc
  FictionetSpec.Ip.Rfc6724SourceSelect6 => IpLayerRoutes.select_source6_rfc
  FictionetSpec.Ip.SourceSelect4 => IpLayerRoutes.select_source4_rfc
  FictionetSpec.Ip.routeMatches4 => not covered
  FictionetSpec.Ip.routeMatches6 => not covered
  FictionetSpec.Ip.validUnicast4 => not covered
  FictionetSpec.Ip.validUnicast6 => not covered
  FictionetSpec.Ip.rfc6724CandidateValid6 => not covered
  FictionetSpec.Ip.Rfc6724Prefer6 => not covered
  FictionetSpec.Ip.ip4PrefixMatches => not covered
  -- Moved here from the codec's list (`crates/protocols/ip/verification/acceptance/ProtoIpAcceptance.lean`):
  -- host, router and layer rules of `Ip.Spec.ProtoSpec`, which relate octets to a
  -- node's state, configuration, clock or choices. A trailing note, where there is one, names the step
  -- of `FictionetSpec.Ip.Host.Whole.whole` through which `IpLayerTop.ip_meets_rfc` reaches the rule;
  -- the rows without one have not been traced to a step of the layer's top theorem yet.
  FictionetSpec.Ip.EchoReplyFor => not covered
  FictionetSpec.Ip.Icmp4AllowedAction => not covered
  FictionetSpec.Ip.Icmp4ErrorFor => not covered
  FictionetSpec.Ip.Icmp4ErrorForbidden => not covered
  FictionetSpec.Ip.Icmp4ErrorResponse => not covered
  FictionetSpec.Ip.Icmp4ErrorSuppressed => not covered
  FictionetSpec.Ip.Icmp4Quote => not covered
  FictionetSpec.Ip.Icmp6AllowedAction => not covered
  FictionetSpec.Ip.Icmp6EchoReplyFor => not covered
  FictionetSpec.Ip.Icmp6ErrorFor => not covered
  FictionetSpec.Ip.Icmp6ErrorResponse => not covered
  FictionetSpec.Ip.Icmp6ForwardReport => not covered
  FictionetSpec.Ip.Icmp6MessageAction => not covered
  FictionetSpec.Ip.Icmp6NotForCongestion => not covered
  FictionetSpec.Ip.Icmp6Quote => not covered
  FictionetSpec.Ip.Icmp6RejectionReport => not covered
  FictionetSpec.Ip.Icmp6ReportFor => not covered
  FictionetSpec.Ip.Icmp6SourceAddress => not covered
  FictionetSpec.Ip.Ipv4DeadlineTrace => not covered
  FictionetSpec.Ip.Ipv4DestinationOptions => not covered
  FictionetSpec.Ip.Ipv4DestinedForHost => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) through Host.Whole.whole's recv4 -> Recv4 -> Accepted4 -> Addressed4, with the bridge FictionetSpec.Ip.Host.addressed4_iff (rfc/ip/Ip/Spec/HostRules.lean). RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram that is not destined for the host."
  FictionetSpec.Ip.Ipv4DfDiscardReport => not covered
  FictionetSpec.Ip.Ipv4ForwardedOptions => not covered
  FictionetSpec.Ip.Ipv4HostAccepts => not covered
  FictionetSpec.Ip.Ipv4HostDelivery => not covered
  FictionetSpec.Ip.Ipv4HostMaySend => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) through Host.Whole.whole's send4 -> Ipv4Send -> Ipv4Sendable -> Ipv4Built, on the ipSendOk request domain; the layer never sends to a link-layer broadcast, so the 3.3.6 clause does not bind. RFC 1122 3.2.1.7: "A host MUST NOT send a datagram with a Time-to-Live (TTL) value of zero"; RFC 1122 3.2.1.3: "the IP source address MUST be one of its own IP addresses (but not a broadcast or multicast address)".
  FictionetSpec.Ip.Ipv4IdentificationUnique => not covered -- Ipv4IdentificationUniqueEach (below) with one lifetime for every datagram.
  FictionetSpec.Ip.Ipv4IdentificationUniqueEach => not covered -- Not met: the layer repeats an Identification once the counter it draws from wraps (rfc/ip/DEVIATIONS.md). IpLayerTop.ip_meets_rfc_with_acquisition is stated over Host.Whole.wholeExceptIds4, where Ipv4IdentificationCounted, over the counters the host itself picks, takes this rule's place at the send4 and out steps. RFC 6864 4.3: "Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID values within one MDL for a given source address/destination address/protocol tuple."
  FictionetSpec.Ip.Ipv4IncompleteRouteAllowed => not covered
  FictionetSpec.Ip.Ipv4MustNotFragment => not covered
  FictionetSpec.Ip.Ipv4OriginatedOptions => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutRecommended => not covered
  FictionetSpec.Ip.Ipv4RouterAlertAction => not covered
  FictionetSpec.Ip.Ipv4SourceInvalid => not covered
  FictionetSpec.Ip.Ipv4TtlExpires => not covered
  FictionetSpec.Ip.Ipv4TtlForward => not covered
  FictionetSpec.Ip.Ipv4WholeProcessing => not covered
  FictionetSpec.Ip.Ipv4WithinTimeout => not covered
  FictionetSpec.Ip.Ipv6AtomicProcessing => not covered
  FictionetSpec.Ip.Ipv6DestinedForNode => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) through Host.Whole.whole's Accepted6 -> Addressed6, with the bridge FictionetSpec.Ip.Host.addressed6_iff (rfc/ip/Ip/Spec/HostRules.lean, under cfg.Valid). RFC 4291 2.5.3: "A packet received on an interface with a destination address of loopback must be dropped"; RFC 4291 2.8: "A host is required to recognize the following addresses as identifying itself".
  FictionetSpec.Ip.Ipv6Forward => not covered
  FictionetSpec.Ip.Ipv6Fragmentation => not covered
  FictionetSpec.Ip.Ipv6FragmenterContract => not covered
  FictionetSpec.Ip.Ipv6HostDelivery => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) through Host.Whole.whole's Recv6 -> Accepted6 -> Addressed6, with the bridges FictionetSpec.Ip.Host.addressed6_iff and hostDelivery6 (rfc/ip/Ip/Spec/HostRules.lean). RFC 8200 4: "Extension headers (except for the Hop-by-Hop Options header) are not processed, inserted, or deleted by any node along a packet's delivery path, until the packet reaches the node ... identified in the Destination Address field".
  FictionetSpec.Ip.Ipv6IdentificationUnique => not covered -- Layer rule, required by Host.Whole.whole's send6 and Answer6 steps, which IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) refines, as `Ipv6IdentificationCounted`: the source uses an Identification of a pair again only after 2^32 packets went in fragments (rfc/ip/DEVIATIONS.md). RFC 8200 4.5: "The Identification must be different than that of any other fragmented packet sent recently* with the same Source Address and Destination Address."
  FictionetSpec.Ip.Ipv6MustNotForward => not covered
  FictionetSpec.Ip.Ipv6NodeMaySend => not covered
  FictionetSpec.Ip.Ipv6PacketPaddingPreferred => not covered
  FictionetSpec.Ip.Ipv6PaddingPreferred => not covered
  FictionetSpec.Ip.Ipv6PointToPointLoop => not covered
  FictionetSpec.Ip.Ipv6RecommendedOrder => not covered
  FictionetSpec.Ip.Ipv6ResponseRouting => not covered
  FictionetSpec.Ip.Ipv6RouterAlertAction => not covered
  FictionetSpec.Ip.Ipv6SourceInvalid => not covered
  FictionetSpec.Ip.Ipv6Split => not covered
  FictionetSpec.Ip.Ipv6UdpDefaultChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpDefaultSendChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpReceiveChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpSendChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpZeroChecksumTo => not covered
  FictionetSpec.Ip.Ipv6UpperPayloadFits => not covered
  FictionetSpec.Ip.JumboTcpMssReceived => not covered
  FictionetSpec.Ip.JumboTcpMssSent => not covered
  FictionetSpec.Ip.JumboTcpUrgentSend => not covered
  FictionetSpec.Ip.OriginatedRecordRoute => not covered
  FictionetSpec.Ip.OriginatedSourceRoute => not covered
  FictionetSpec.Ip.OriginatedTimestamp => not covered
  FictionetSpec.Ip.RecordRouteStep => not covered
  FictionetSpec.Ip.ReturnRouteRule => not covered
  FictionetSpec.Ip.ReturnSourceRoute => not covered
  FictionetSpec.Ip.SourceRouteStep => not covered
  FictionetSpec.Ip.StandardTime => not covered
  FictionetSpec.Ip.StandardTimestamp => not covered
  FictionetSpec.Ip.StrictNextHopReachable => not covered
  FictionetSpec.Ip.TimestampReplyFor => not covered
  FictionetSpec.Ip.TimestampStamped => not covered
  FictionetSpec.Ip.TimestampStep => not covered
  FictionetSpec.Ip.TimestampValue => not covered
  FictionetSpec.Ip.TunnelIngress => not covered
  FictionetSpec.Ip.v4ReplyTargetForbidden => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.arrivalNetwork => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.requiredOptionAbsent => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.srcIsBroadcast => not covered
  FictionetSpec.Ip.Ipv4Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv4HostConfig.directedBroadcast => not covered
  FictionetSpec.Ip.Ipv4HostConfig.memberOf => not covered
  FictionetSpec.Ip.Ipv4HostConfig.ownAddress => not covered -- Layer configuration, used through Ipv4DestinedForHost: proved by IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean), where hostAddresses sets ownAddress to the configured local4 addresses, with the bridge addressed4_iff (rfc/ip/Ip/Spec/HostRules.lean). RFC 1122 3.2.1.3: "An incoming datagram is destined for the host if the datagram's destination address field is: (1) (one of) the host's IP address(es)".
  FictionetSpec.Ip.Ipv6Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.loopback => not covered -- Layer configuration, read by Ipv6DestinedForNode: whether the interface the packet arrived on is a loopback one. nodeAddresses (rfc/ip/Ip/Spec/HostRules.lean) sets it to HostConfig.loopback. RFC 4291 section 2.7 restricts interface-local scope to one interface. Verified erratum 3480 adds "Packets with interface-local scope received from another node must be discarded."
  FictionetSpec.Ip.Ipv6NodeAddresses.memberOf => not covered -- Layer configuration, used through Ipv6DestinedForNode: proved by IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) via Addressed6 and addressed6_iff (rfc/ip/Ip/Spec/HostRules.lean), only for the fixed groups6 of ipHostOf (the all-nodes groups and each address's solicited-node group; the layer cannot join others). RFC 4291 2.8: a host recognizes as itself the "Multicast addresses of all other groups to which the node belongs".
  FictionetSpec.Ip.Ipv6NodeAddresses.ownAnycast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicastOnIface => not covered -- Layer configuration, used by Ipv6DestinedForNode and Icmp6EchoReplyFor: reached in IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) through Host.Whole.whole's Answer6 -> Icmp6AllowedAction; nodeAddresses sets it to all of own6, so the arrival-interface restriction is not represented. RFC 4443 4.2: the Echo Reply source "MUST be a unicast address belonging to the interface on which the Echo Request message was received".
  FictionetSpec.Ip.Ipv6NodeAddresses.unicastDst => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) through Host.Whole.whole's reject6 -> Reject6 -> Icmp6RejectionReport -> Icmp6ReportFor -> Icmp6ErrorResponse -> Icmp6SourceAddress. RFC 4443 2.2 (a): "If the message is a response to a message sent to one of the node's unicast addresses, the Source Address of the reply MUST be that same address."

end IpLayerAcceptance

/-! The shape of the top theorem (`#stack_shape`): accepted. -/

/--
info: #stack_shape IpLayerTop.ip_meets_rfc_with_acquisition: accepted
constructor: start, fictionet_layer_ip.Ip.build on [mem, config, limits, arenas, addrs4, addrs6, groups4, groups6] builds s₀
form: Machines.Calls.MeetsRfc
clause: Ip.Calls.LossesRefused
storage: hA4, Machines.Storage.SliceLawful
storage: hA6, Machines.Storage.SliceLawful
storage: hR4, Machines.Storage.SliceLawful
storage: hR6, Machines.Storage.SliceLawful
storage: hSl, Machines.Storage.SliceLawful
storage: hRe, Machines.Storage.SliceLawful
storage: hMs, Machines.Storage.SliceLawful
storage: hMb, Machines.Storage.SliceLawful
storage: hGrow, Machines.Storage.GrowsLawful
storage: hP4, Machines.Storage.SliceLawful
storage: hP6, Machines.Storage.SliceLawful
starts: IpLayerAcceptance.ip_starts_net_default
-/
#guard_msgs in
#stack_shape IpLayerTop.ip_meets_rfc_with_acquisition (starts := IpLayerAcceptance.ip_starts_net_default)

/-! The report of checks C5, C6, C7 and of the readings' configuration (B3, E):
`#stack_shape_report` (`RfcAcceptance.lean`, "The shape report").
Report only: it prints what it reads and fails no build, so it has no
`#guard_msgs`. -/
#stack_shape_report IpLayerTop.ip_meets_rfc_with_acquisition
