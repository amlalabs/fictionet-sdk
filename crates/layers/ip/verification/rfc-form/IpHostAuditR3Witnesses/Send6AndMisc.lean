import IpHostAuditR3Witnesses.Shared
import IpHostAuditR3Witnesses.Reassembly
import IpHostAuditR3Witnesses.FragIcmp
import IpHostAuditR3Witnesses.Answer4

/-! # `Step.send6`, `Step.icmp6` PTB, `Step.recv4` timestamps, `Step.outUnsent`, and held-key witnesses -/

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines.Rfc

/-! ## `Step.send6` with `dontFragment = true` (bad args, no route, `cfg.mtu6 < len ≤ pmtu`) -/

def dfBadArgsReq6 : Send where
  ipv6 := true
  source := hostIp6
  destination := unspecIp6
  protocol := 17
  tos := 0
  hopLimit := some 64
  dfMode := .Do
  options := []
  payload := [1, 2, 3, 4, 5, 6, 7, 8]

def dfNoRouteReq6 : Send where
  ipv6 := true
  source := hostIp6
  destination := offLink6
  protocol := 17
  tos := 0
  hopLimit := some 64
  dfMode := .Do
  options := []
  payload := [1, 2, 3, 4, 5, 6, 7, 8]

def dfOversizeReq6 : Send where
  ipv6 := true
  source := hostIp6
  destination := peerIp6
  protocol := 17
  tos := 0
  hopLimit := some 64
  dfMode := .Do
  options := []
  payload := List.replicate 1360 0

def cached1500Paths : HostPaths :=
  ⟨[], [], [], [⟨sendKey dfOversizeReq6, 1500, none, none, false⟩]⟩

def cached1500State : State := { initState with paths := cached1500Paths }

def oversizeHdr6 : List UInt8 :=
  [0x60, 0, 0, 0, 0x05, 0x50, 17, 64] ++ hostIp6 ++ peerIp6

def oversizeBytes6 : List UInt8 := oversizeHdr6 ++ List.replicate 1360 0

def oversizeFrame6 : StackBoundary.Frame := ⟨peerIp6, oversizeBytes6, 0⟩

/-- Positive witness 1: `Step.send6` cleanly refuses `dontFragment = true`
with invalid destination `::` via `.refused .arguments` and `frames = []`. -/
theorem r3_c5_positive_send6_df_bad_args :
    Step testCfg testCh initState (.send6 0 dfBadArgsReq6 [] (.refused .arguments)) initState := by
  refine ⟨rfl, (fun h => nomatch h),
    Or.inr ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩,
    (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (fun _ _ _ hm => nomatch hm),
    initPaths, [], Or.inl ⟨rfl, rfl, rfl⟩, by simp [initState]⟩
  rintro ⟨f, _, _, _, _, pk, off, _, hmay, _, _, _, _, hdst, _, _, _, _⟩
  have h0 : pk.header.dst.toNat = 0 := by rw [hdst]; decide
  exact hmay.2.2.1 h0

/-- Positive witness 2: `Step.send6` cleanly refuses `dontFragment = true`
with no route (`gateways6 = []`, off-link dst) via `.refused .noRoute` and `frames = []`. -/
theorem r3_c5_positive_send6_df_no_route :
    Step testCfg testCh initState (.send6 0 dfNoRouteReq6 [] (.refused .noRoute)) initState := by
  refine ⟨rfl, (fun h => nomatch h),
    Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩,
    (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    (fun _ _ _ hm => nomatch hm),
    initPaths, [], Or.inl ⟨rfl, rfl, rfl⟩, by simp [initState]⟩
  rintro ⟨hop, hfh⟩
  cases hfh with
  | onLink here =>
    revert here
    unfold direct sendKey dfNoRouteReq6 testCfg offLink6 hostIp6; decide +kernel
  | cached e _ found _ =>
    simp [HostPaths.route, initState, initPaths] at found
  | byDefault g _ _ listed _ =>
    simp [defaultGateways, sendKey, dfNoRouteReq6, testCfg, State.cfg6, HostConfig.withLinkMtu6,
      initState] at listed

/-- Positive witness 3: with `cfg.mtu6 = 1280` and cached `pmtu = 1500`
(`sendLimit = 1500`), a 1400-byte `dontFragment = true` packet succeeds via
`Step.send6` with `u = .refused .tooLarge` and `frames = []`. -/
theorem r3_c5_positive_send6_df_mtu6_below_pmtu :
    cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6) = 1500 ∧
    Step testCfg testCh cached1500State (.send6 0 dfOversizeReq6 [] (.refused .tooLarge))
      cached1500State := by
  have hlim : cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6) = 1500 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers cached1500Paths
      testCfg
    simp
  refine ⟨hlim, rfl, (fun h => nomatch h),
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨?_, ?_⟩, ?_⟩))⟩,
    (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    (fun _ _ _ hm => nomatch hm),
    cached1500Paths, [], Or.inl ⟨rfl, rfl, rfl⟩, by simp [cached1500State, initState]⟩
  · refine ⟨oversizeFrame6, rfl, rfl, rfl, (fun h => by revert h; decide), ?_⟩
    have hhdrLen : oversizeHdr6.length = 40 := by unfold oversizeHdr6 hostIp6 peerIp6; decide +kernel
    have hbyte : ∀ i, i < 40 → byteAt oversizeBytes6 i = byteAt oversizeHdr6 i := by
      intro i hi; unfold oversizeBytes6 byteAt; rw [List.getElem?_append_left (by omega)]
    have hlen : oversizeBytes6.length = 1400 := by
      simp only [oversizeBytes6, List.length_append, hhdrLen, List.length_replicate]
    have hv6 : v6Version oversizeBytes6 = 6 := by
      unfold v6Version; rw [hbyte 0 (by omega)]; unfold oversizeHdr6; decide +kernel
    have hpl : v6PayloadLength oversizeBytes6 = 1360 := by
      unfold v6PayloadLength be16 oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 4 2 (by omega)]
      unfold oversizeHdr6; decide +kernel
    have hnh : v6NextHeader oversizeBytes6 = 17 := by
      unfold v6NextHeader; rw [hbyte 6 (by omega)]; unfold oversizeHdr6; decide +kernel
    have hppl : v6PacketPayloadLength oversizeBytes6 = 1360 := by
      unfold v6PacketPayloadLength; simp [hpl]
    have hwalk : ipv6Walk (protocolConfig6 testCfg).withIpsec oversizeBytes6 =
        { exts := [], soft := [], result := .ok (.upper 17 40) } := by
      unfold ipv6Walk
      simp only [hpl, hnh, Nat.reduceEqDiff, false_and, ↓reduceIte]
      unfold walkChain
      simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6,
        Ipv6Config.withIpsec, protocolConfig6, testCfg]
    have hbody : slice oversizeBytes6 40 1360 = List.replicate 1360 0 := by
      unfold slice oversizeBytes6
      rw [List.drop_left' hhdrLen,
        List.take_of_length_le (by simp only [List.length_replicate]; exact Nat.le_refl _)]
    have hsrc : v6Src oversizeBytes6 = (addr6 hostIp6).toNat := by
      unfold v6Src oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 8 16 (by omega)]
      unfold oversizeHdr6 addr6 hostIp6 peerIp6; decide +kernel
    have hdst : v6Dst oversizeBytes6 = (addr6 peerIp6).toNat := by
      unfold v6Dst oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 24 16 (by omega)]
      unfold oversizeHdr6 addr6 hostIp6 peerIp6; decide +kernel
    have htc : v6TrafficClass oversizeBytes6 = 0 := by
      unfold v6TrafficClass be16 oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 0 2 (by omega)]
      unfold oversizeHdr6; decide +kernel
    have hfl : v6FlowLabel oversizeBytes6 = 0 := by
      unfold v6FlowLabel be32 oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 0 4 (by omega)]
      unfold oversizeHdr6; decide +kernel
    have hhl : v6HopLimit oversizeBytes6 = 64 := by
      unfold v6HopLimit; rw [hbyte 7 (by omega)]; unfold oversizeHdr6; decide +kernel
    let hdr : Ipv6Header :=
      { trafficClass := 0#8, flowLabel := 0#20, payloadLength := 1360#16,
        nextHeader := 17#8, hopLimit := 64#8, src := addr6 hostIp6, dst := addr6 peerIp6 }
    let pk : Ipv6Packet := ⟨hdr, [], .upper 17 40, List.replicate 1360 0⟩
    have hpk : ipv6Meaning (protocolConfig6 testCfg).withIpsec oversizeBytes6 = some pk := by
      unfold ipv6Meaning
      simp only [hlen, hppl, hv6, hwalk, htc, hfl, hpl, hnh, hhl, hsrc, hdst, Ipv6Tail.offset,
        hbody, Option.some.injEq, ge_iff_le, Nat.reduceAdd, Nat.reduceLeDiff, and_self, ↓reduceIte]
      have h1 : BitVec.ofNat 128 (addr6 hostIp6).toNat = addr6 hostIp6 := by
        unfold addr6 hostIp6; decide +kernel
      have h2 : BitVec.ofNat 128 (addr6 peerIp6).toNat = addr6 peerIp6 := by
        unfold addr6 peerIp6; decide +kernel
      simp only [pk, hdr, h1, h2]
    have hslice40 : slice oversizeFrame6.bytes 40 (40 - 40) = dfOversizeReq6.options := by
      simp only [Nat.sub_self, slice, List.take_zero, dfOversizeReq6]
    refine ⟨pk, 40, ?_, ?_, rfl, hslice40,
      (fun _ => ⟨rfl, rfl⟩), rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ipv6Encodes_plain (protocolConfig6 testCfg) pk oversizeBytes6 17
        (ipv6Valid_plain (protocolConfig6 testCfg).withIpsec oversizeBytes6 17
          (by rw [hlen, hppl]) hv6 (by omega) hwalk)
        (by rw [hlen, hppl]) hpk rfl rfl (by omega) (by decide)
    · dsimp only [Ipv6NodeMaySend, pk, hdr]
      unfold nodeAddresses testCfg addr6 hostIp6 peerIp6 v6Unspecified v6Loopback v6IsMulticast
        v6MulticastScope
      decide +kernel
  · intro f hf
    replace hf : Ipv6Built testCfg dfOversizeReq6 f := hf
    change min testCfg.mtu6 (cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6)) <
      f.bytes.length
    rw [hlim]
    obtain ⟨_, _, _, _, pk, off, henc, _, htail, _, hnoext, _, _, _, _, hbody, _⟩ := hf
    have hoff : off = 40 := (hnoext rfl).2
    have hmean := henc.2.2.1
    have hbl := henc.2.1
    have hlen40 : f.bytes.length ≥ 40 := by
      unfold ipv6Meaning at hmean
      by_contra hc; simp [hc] at hmean
    have hlen_body : pk.body.length = 1360 := by
      rw [hbody]; exact List.length_replicate
    have hbody_eq : pk.body = slice f.bytes off (40 + v6PacketPayloadLength f.bytes - off) := by
      unfold ipv6Meaning at hmean
      split_ifs at hmean with hc
      cases hw : (ipv6Walk (protocolConfig6 testCfg).withIpsec f.bytes).result with
      | error e => simp [hw] at hmean
      | ok t =>
        simp only [hw, Option.some.injEq] at hmean
        have ht : t = .upper 17 off := (congrArg Ipv6Packet.tail hmean).trans htail
        have hb := (congrArg Ipv6Packet.body hmean).symm
        simpa [ht, Ipv6Tail.offset] using hb
    have hle : pk.body.length ≤ 40 + v6PacketPayloadLength f.bytes - off := by
      rw [hbody_eq, slice]; exact List.length_take_le _ _
    have hmtu : testCfg.mtu6 = 1280 := rfl
    omega
  · refine ⟨peerIp6, FirstHop.onLink ?_⟩
    unfold direct sendKey dfOversizeReq6 testCfg hostIp6 peerIp6; decide +kernel

def fragmentedFrame6 : StackBoundary.Frame :=
  ⟨peerIp6, [0x60, 0, 0, 0, 0, 16, 44, 64] ++ hostIp6 ++ peerIp6 ++
    [17, 0, 0, 1, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8], 0⟩

/-- Negative witness: `Step.send6` REJECTS emitting a frame with a Fragment
Header (`Next Header = 44`) and `u = .sent` when `req.dontFragment = true`. -/
theorem r3_c5_negative_send6_df_fragmented_rejected :
    ¬ ∃ q', Step testCfg testCh cached1500State
      (.send6 0 dfOversizeReq6 [fragmentedFrame6] .sent) q' := by
  rintro ⟨q', _, _, _, hdf, _⟩
  have h1 := hdf rfl rfl
  rcases h1 with ⟨_, _, hall⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · have hcf := hall fragmentedFrame6 List.mem_cons_self
    revert hcf
    unfold fragmentedFrame6 chainHasFragment v6NextHeader v6Payload hostIp6 peerIp6 byteAt
    decide +kernel
  all_goals cases hc


/-! ## `Step.icmp6` discards invalid (`MTU < 1280`) / spoofed Packet Too Big -/

/-- Quoted 40-byte IPv6 + 20-byte TCP header (protocol = 6). -/
def quotedTcp6 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 20, 6, 64] ++ hostIp6 ++ peerIp6 ++
    [0x30, 0x39, 0x00, 0x50, 0, 0, 0, 1, 0, 0, 0, 0, 0x50, 0x02, 0x10, 0x00, 0, 0, 0, 0]

/-- ICMPv6 Packet Too Big reporting `MTU = 500 < 1280` quoting `quotedTcp6`. -/
def ptb500Msg : List UInt8 :=
  withIcmp6Checksum peerIp6 hostIp6 ([2, 0, 0, 0, 0, 0, 1, 0xF4] ++ quotedTcp6)

def ptb500Pkt : List UInt8 :=
  [0x60, 0, 0, 0, 0, 68, 58, 64] ++ peerIp6 ++ hostIp6 ++ ptb500Msg

/-- Positive witness: an ICMPv6 PTB reporting `MTU = 500 < 1280` succeeds
via `Step.icmp6` with `act = .discard`, `out = .none`, and `owe = []`. -/
theorem r3_c8_positive_ptb500_discard :
    Step testCfg testCh initState (.icmp6 10 ptb500Pkt false .none .discard []) initState := by
  have hacc : Accepted6 testCfg ptb500Pkt 58 40 := by
    unfold Accepted6 WellFormed6 Addressed6 testCfg ptb500Pkt ptb500Msg quotedTcp6
      withIcmp6Checksum peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6
    decide +kernel
  have hnoerr : ∀ e, ¬ Icmp6HasError (addr6 (source6 ptb500Pkt)) (addr6 (destination6 ptb500Pkt))
      (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) e := by
    intro e
    cases e <;> (
      unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies ptb500Pkt ptb500Msg quotedTcp6
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel)
  have hm : icmp6Meaning (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) =
      some (.packetTooBig 500#32 quotedTcp6) := by
    unfold ptb500Pkt ptb500Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  refine ⟨rfl, 40, initPaths, [], hacc, ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoerr e)⟩,
    by simp [initState]⟩
  refine ⟨.packetTooBig 500#32 quotedTcp6, true, hm,
    (fun _ => ⟨500#32, quotedTcp6, rfl, Or.inl (by decide)⟩), ?_, rfl, rfl, rfl⟩
  unfold Icmp6AllowedAction
  simp only [ipv6MinMtu, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT,
    true_or, ↓reduceIte]
  exact ⟨hm, trivial⟩

/-- Negative witness: on the same `MTU = 500` PTB, delivering
`out = .error 6 e` via `Step.icmp6` is REJECTED. -/
theorem r3_c8_negative_ptb500_deliver_rejected :
    ¬ ∃ e act owe q',
      Step testCfg testCh initState (.icmp6 10 ptb500Pkt false (.error 6 e) act owe) q' := by
  rintro ⟨e, act, owe, q', hout, pos, _, _, hacc, hans, _⟩
  have hpos : pos = 40 := by
    have hw := hacc.2.2
    have h40 : walkFrom testCfg ptb500Pkt (limit6 ptb500Pkt) (byteAt ptb500Pkt 6) 40 6 true =
        .upper 58 40 := by
      unfold testCfg ptb500Pkt ptb500Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    rw [h40] at hw; cases hw; rfl
  subst hpos
  have hnoerr : ∀ err, ¬ Icmp6HasError (addr6 (source6 ptb500Pkt)) (addr6 (destination6 ptb500Pkt))
      (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) err := by
    intro err
    cases err <;> (
      unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies ptb500Pkt ptb500Msg quotedTcp6
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel)
  obtain ⟨x, refused, hx, _, hact, _⟩ := hans.1 hnoerr
  have hxEq : x = .packetTooBig 500#32 quotedTcp6 := by
    have hm : icmp6Meaning (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) =
        some (.packetTooBig 500#32 quotedTcp6) := by
      unfold ptb500Pkt ptb500Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    rw [hm] at hx; cases hx; rfl
  subst hxEq
  unfold Icmp6AllowedAction at hact
  simp only [ipv6MinMtu, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT,
    true_or, ↓reduceIte] at hact
  have hdisc : act = .discard := hact.2
  subst hdisc
  cases hout

/-! ## `Step.recv4` with `ch.timestamps = false` / `timestampOption = false` -/

/-- Valid IPv4 UDP datagram carrying an IP Timestamp option with `overflow = 15`. -/
def tsOverflowDatagram4 : List UInt8 :=
  let hdr := withChecksum
    [0x47, 0, 0, 36, 0, 7, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
     68, 8, 9, 0xF0, 0, 0, 0, 0] 10
  hdr ++ [0x13, 0x88, 0x00, 0x35, 0x00, 0x08, 0x00, 0x00]

/-- Positive witness: with `testCh.timestamps = false` (`timestampOption = false`),
a valid IPv4 UDP datagram with a Timestamp option (`overflow = 15`) succeeds via
`Step.recv4` with `out = .transport 17 d`. -/
theorem r3_m2_positive_recv4_ts_false :
    testCh.timestampOption = false ∧
    ∃ d, Step testCfg testCh initState
      (.recv4 tsOverflowDatagram4 .unicast (.transport 17 d)) initState := by
  have hacc : Accepted4 testCfg tsOverflowDatagram4 .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh tsOverflowDatagram4 hostIp4 dirBcast4
    decide +kernel
  have hproto : v4Protocol tsOverflowDatagram4 = 17 := by
    unfold tsOverflowDatagram4; decide +kernel
  have hdst : destination4 tsOverflowDatagram4 = hostIp4 := by
    unfold tsOverflowDatagram4 hostIp4; decide +kernel
  refine ⟨rfl, received4 testCfg tsOverflowDatagram4 .unicast (some hostIp4) [hostIp4],
    Or.inl ⟨trivial,
      Or.inl ⟨hacc, by omega, by omega, by simp [testCfg], some hostIp4, [hostIp4],
        by rw [hdst]; exact specDest_hostIp4, ifaceAddrs4, rfl⟩,
      (fun h => by omega),
      (fun h => absurd hacc.right.left h.right.right.right)⟩,
    rfl⟩

/-- Negative witness: with the same `testCh` (`timestampOption = false`),
silently dropping that datagram (`out = .none`) is REJECTED by `Step.recv4`. -/
theorem r3_m2_negative_recv4_ts_false_drop_rejected :
    ¬ Step testCfg testCh initState (.recv4 tsOverflowDatagram4 .unicast .none) initState := by
  intro step
  rcases step.left with ⟨_, hrecv, _, _⟩ | ⟨forbidden, _⟩
  · have hacc : Accepted4 testCfg tsOverflowDatagram4 .unicast testCh.timestampOption := by
      unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
        ChecksumVerifies testCfg testCh tsOverflowDatagram4 hostIp4 dirBcast4
      decide +kernel
    exact hrecv.left ⟨hacc, by unfold tsOverflowDatagram4; decide +kernel,
      by unfold testCfg tsOverflowDatagram4; decide +kernel⟩
  · exact forbidden trivial

/-! ## `Step.outUnsent` checks `FirstHop` (while accepting any link `SendRefusal`) -/

def validOwedBytes4 : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 10, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    [1, 2, 3, 4, 5, 6, 7, 8]

def validOwedFrame4 : StackBoundary.Frame := ⟨peerIp4, validOwedBytes4, 0⟩
def bogusHopFrame4 : StackBoundary.Frame := ⟨[], validOwedBytes4, 0⟩

/-- Positive witness: `Step.outUnsent` succeeds with a valid `FirstHop`. -/
theorem r3_m4_positive_outUnsent_valid :
    Step testCfg testCh { initState with owed := [validOwedFrame4] }
      (.outUnsent validOwedFrame4 .localNetwork) initState := by
  have hnot6 : decide (validOwedFrame4.bytes.length ≥ 40 ∧
      FictionetSpec.Ip.byteAt validOwedFrame4.bytes 0 / 16 = 6) = false := by
    unfold validOwedFrame4 validOwedBytes4; decide +kernel
  have hk : Whole.key4 validOwedBytes4 = kOutHP := by
    unfold Whole.key4 kOutHP validOwedBytes4 hostIp4 peerIp4; decide +kernel
  refine ⟨[], rfl, ?_, rfl⟩
  rw [show laterFragment validOwedFrame4 = false by unfold validOwedFrame4 validOwedBytes4; decide +kernel, hnot6]
  simp only [Bool.false_eq_true, ↓reduceIte, validOwedFrame4, hk]
  exact FirstHop.onLink (by unfold direct kOutHP testCfg hostIp4 peerIp4; decide +kernel)

/-- Negative witness: `Step.outUnsent` REJECTS a frame with bogus `f.nextHop = []`. -/
theorem r3_m4_negative_outUnsent_bad_hop_rejected :
    ¬ ∃ q', Step testCfg testCh { initState with owed := [bogusHopFrame4] }
      (.outUnsent bogusHopFrame4 .localNetwork) q' := by
  rintro ⟨q', _, _, hfh, _⟩
  rw [show laterFragment bogusHopFrame4 = false by unfold bogusHopFrame4 validOwedBytes4; decide +kernel] at hfh
  have hnot6 : decide (bogusHopFrame4.bytes.length ≥ 40 ∧
      FictionetSpec.Ip.byteAt bogusHopFrame4.bytes 0 / 16 = 6) = false := by
    unfold bogusHopFrame4 validOwedBytes4; decide +kernel
  have hk : Whole.key4 validOwedBytes4 = kOutHP := by
    unfold Whole.key4 kOutHP validOwedBytes4 hostIp4 peerIp4; decide +kernel
  rw [hnot6] at hfh
  simp only [Bool.false_eq_true, ↓reduceIte, bogusHopFrame4, hk] at hfh
  have hdir : direct testCfg kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
    unfold direct kOutHP testCfg hostIp4 peerIp4; decide +kernel
  change FirstHop testCfg initPaths kOutHP [] at hfh
  generalize none_ : ([] : List UInt8) = hop at hfh
  cases hfh with
  | onLink _ => exact absurd none_ (by unfold kOutHP peerIp4; decide)
  | cached _ remote _ _ =>
    rw [hdir] at remote; cases remote
  | byDefault _ remote _ _ _ =>
    rw [hdir] at remote; cases remote

/-! ## Held-key binding and upper-release gating on `Ev.releaseHeld` -/

/-- Positive witness (`releaseHeld`): a completing IPv4 fragment may mark its
key `held := some k`, after which `.releaseHeld t k` clears both `reasm` and
`held` while consuming `FromTransport.releaseHeld` on the upper side (an IPv4
datagram leaves the paths as they are). -/
theorem hole_positive_frag4_held_and_releaseHeld :
    Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast)
      { q4abInit with held := some (Host.key4 frag4a) } ∧
    Step testCfg testCh { q4abInit with held := some (Host.key4 frag4a) }
      (.releaseHeld 10 (Host.key4 frag4a)) initState ∧
    (whole testHosts testCh).above (.releaseHeld 10 (Host.key4 frag4a)) = [.releaseHeld] := by
  have hzero4a : zeroIf4 testCfg frag4a .unicast (piece4 frag4a) =
      some (zero4of testCfg frag4a .unicast) := by
    have hs0 : (piece4 frag4a).start = 0 := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    simp [zeroIf4, hs0]
  have hfin : Finished r4ab 16 (zero4of testCfg frag4a .unicast) := by
    refine ⟨rfl, ?_, hzero4a⟩
    exact complete_two_8 (piece4 frag4a) (piece4 frag4b)
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel)
  have hwf : WellFormed4 frag4b := by
    unfold WellFormed4 ChecksumVerifies frag4b frag4bHdr udp16Payload; decide +kernel
  have hcl : Clean4 frag4b testCh.timestampOption := by
    unfold Clean4 optionsFault4 routeOpen4 testCh frag4b frag4bHdr udp16Payload; decide +kernel
  have had : Addressed4 testCfg frag4b .unicast := by
    unfold Addressed4 testCfg frag4b frag4bHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  have hnw : ¬ Whole4 frag4b := by
    unfold Whole4 frag4b frag4bHdr udp16Payload; decide +kernel
  have hal : Aligned (piece4 frag4b) ∧ (piece4 frag4b).bytes ≠ [] := by
    unfold Aligned piece4 frag4b frag4bHdr udp16Payload; decide +kernel
  have hkeq : Host.key4 frag4b = Host.key4 frag4a := by
    unfold Host.key4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload; decide +kernel
  have hm : (piece4 frag4b).more = false := by
    unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel
  have hf : (piece4 frag4b).finish = 16 := by
    unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel
  refine ⟨⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, r4ab, Or.inr ⟨r4a, by simp [q4aInit, hkeq],
    by decide +kernel, by simp [testCh], by simp [r4ab, r4a, hm, hf, hzero4a]⟩,
    Or.inr ⟨⟨16, zero4of testCfg frag4a .unicast, hfin⟩,
    by simp [q4abInit, q4aInit, hkeq, State.keep]⟩⟩,
    ⟨rfl, r4ab, 16, zero4of testCfg frag4a .unicast, initPaths, initState.pmtu4, by simp [q4abInit], hfin,
      by simp [HeldReleased, Host.key4, q4abInit, initState],
      by
        constructor
        · decide +kernel
        · rfl,
      by simp [q4abInit, initState]⟩, rfl⟩

/-- Negative witness (a) (`releaseHeld` without upper release): `.releaseHeld t k`
is NOT a silent/own event — `whole.above (.releaseHeld t k) = [.releaseHeld]`, so
no log with empty upper inputs (`l.flatMap (whole cfg ch).above = []`) can
contain `.releaseHeld t k` (a completed deliverable datagram can never be dropped
silently without an upper `.released` event). -/
theorem hole_negative_releaseHeld_without_upper_release_rejected
    (t : Nat) (k : Key) (l₁ l₂ : List Ev) :
    (l₁ ++ [Ev.releaseHeld t k] ++ l₂).flatMap (whole testHosts testCh).above ≠ [] ∧
    ¬ (whole testHosts testCh).Own (Ev.releaseHeld t k) := by
  refine ⟨?_, ?_⟩
  · simp [whole, Machines.Rfc.ofSteps]
  · intro hown
    have hab := hown.2
    simp [whole, Machines.Rfc.ofSteps] at hab

/-- Negative witness (b) (`releaseHeld` key binding): when TWO finished
reassembly slots `k1 ≠ k2` are both present in `q.reasm` and `q.held = some k1`,
`.releaseHeld k2` is REFUSED because `Step` requires `q.held = some k2` (one
upper `.released` can never drop a different completed slot). Likewise, when
`q.held = none`, `.releaseHeld k1` is REFUSED. -/
theorem hole_negative_releaseHeld_wrong_key_rejected :
    let k1 := Host.key4 frag4a
    let k2 := Host.key4 icmp4Frag0
    let qTwoHeld : State := { initState with reasm := [(k1, r4ab), (k2, rIcmp4ab)], held := some k1 }
    k1 ≠ k2 ∧
    (¬ ∃ q', Step testCfg testCh qTwoHeld (.releaseHeld 0 k2) q') ∧
    (¬ ∃ q', Step testCfg testCh q4abInit (.releaseHeld 0 k1) q') := by
  have hne : Host.key4 frag4a ≠ Host.key4 icmp4Frag0 := by
    unfold Host.key4 frag4a frag4aHdr icmp4Frag0 icmp4Frag0Hdr udp16Payload icmp4EchoReqMsg
    decide +kernel
  refine ⟨hne, ?_, ?_⟩
  · rintro ⟨q', hheld, _⟩
    simp only [Option.some.injEq] at hheld
    exact hne hheld
  · rintro ⟨q', hheld, _⟩
    cases hheld


end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
