import Router.Witnesses.Fixtures

section

namespace FictionetSpec.Router.AuditR3Witnesses
open FictionetSpec.Ip
theorem r3Cfg_valid : r3Cfg.Valid where
  ports_nonempty := by simp [r3Cfg]
  routes4_ok := by simp [r3Cfg]
  routes6_ok := by decide
  mtu_ok := by decide
  storage_ok := by decide
  routerId_ok := by
    simp only [r3Cfg, v4IsThisNetwork, v4IsLimitedBroadcast, v4IsMulticast, v4IsLoopback,
      v4IsClassE]
    decide
  address6_ok := by
    simp only [r3Cfg, routerGlobal, v6Unspecified, v6Loopback, v6IsMulticast, v6IsLinkLocal]
    decide
  linkLocal_ok := by simp only [r3Cfg, ll0, v6IsLinkLocal]; decide
  groups4_ok := by simp [r3Cfg]
  groups6_ok := by simp [r3Cfg]
  ttl_ok := by decide
  burst_ok := by decide
  interval_ok := by decide
  lifetime_ok := by decide

/-- **Positive witness (`Arrives`):** the full router arrival step accepts the
Echo Request to `fe80::1` and queues the Echo Reply (`src = fe80::1`,
`dst = 2001:db8:1::10`) on port 0. -/
theorem r3_c7_echo_reply_arrives :
    Arrives r3Cfg r3St0 echoToLLArrival echoRepDec r3StEcho ∧
    BitVec.ofNat 128 (v6Src echoRepPkt) = ll0 ∧
    BitVec.ofNat 128 (v6Dst echoRepPkt) = hostGlobal := by
  refine ⟨?_, echoRepPkt_addrs.1, echoRepPkt_addrs.2⟩
  refine ⟨by decide, by simp [r3St0, State.initial], by simp [r3St0, State.initial],
    by simp [r3St0, State.initial], ⟨0, [], Or.inl ⟨by simp [echoRepDec], ?_⟩,
    by simp [echoRepDec]⟩, by decide, ?_, by simp [echoRepDec], rfl, ?_, rfl, rfl, rfl⟩
  · have n4 : ¬ (echoToLLArrival.octets ≠ [] ∧ v4Version echoToLLArrival.octets = 4) := by
      decide +kernel
    have b6 : (echoToLLArrival.octets ≠ [] ∧ v6Version echoToLLArrival.octets = 6) := by
      decide +kernel
    unfold Decides
    intro b
    split
    · rename_i h; exact absurd h n4
    · right; left
      refine ⟨by decide +kernel, ?_, r3_c7_echo_reply_local6⟩
      rw [show echoToLLArrival.octets = echoReqPkt from rfl, echoReqPkt_addrs.2]
      unfold Ipv6DestinedForNode
      refine ⟨by unfold v6Unspecified; decide +kernel,
        by simp only [ll0, v6Loopback]; decide,
        by simp only [ll0, v6IsMulticast, v6MulticastScope]; decide,
        fun ⟨_, _, group, _⟩ => by revert group; simp only [ll0, v6IsMulticast]; decide,
        Or.inl (Or.inr ⟨⟨1500, 4, none, ll0⟩, by simp [r3Cfg], rfl⟩)⟩
  · intro p hp
    match p, hp with
    | 0, _ =>
      exact ⟨_, rfl, by simp [onPort, echoRepDec], by simp [onPort, echoRepDec], by decide +kernel⟩
  · intro p hp
    match p, hp with
    | 0, _ => decide +kernel

/-- **Negative witness 1:** silently dropping the unicast Echo Request sent from
`2001:db8:1::10` to `fe80::1` is rejected by `Local6`. -/
theorem r3_c7_silent_echo_drop_refused :
    ¬ Local6 r3Cfg r3St0 echoToLLArrival echoDropDec := by
  intro h
  unfold Local6 at h
  dsimp only [echoDropDec, echoToLLArrival] at h
  obtain ⟨-, -, hreply, -⟩ := h
  have hecho : ∃ p, ipv6Meaning r3Cfg.v6 echoReqPkt = some p ∧ (∃ off, p.tail = .upper nhIcmpv6 off) ∧
      Icmp6ChecksumVerifies (BitVec.ofNat 128 (v6Src echoReqPkt))
        (BitVec.ofNat 128 (v6Dst echoReqPkt)) p.body ∧
      ∃ c id sq data, icmp6Meaning p.body = some (.echoRequest c id sq data) := by
    refine ⟨echoReqPacket, echoReqPkt_meaning r3Cfg.v6, ⟨40, rfl⟩, ?_,
      0, 1, 1, [0x68, 0x69], by decide +kernel⟩
    rw [echoReqPkt_addrs.1, echoReqPkt_addrs.2]
    unfold Icmp6ChecksumVerifies ChecksumVerifies
    decide +kernel
  rcases hreply hecho with ⟨_, _, _, _, hnil, _⟩ | ⟨-, -, hmc | hno⟩
  · cases hnil
  · rw [echoReqPkt_addrs.2] at hmc
    exact absurd hmc (by simp only [ll0, v6IsMulticast]; decide)
  · apply hno
    refine ⟨.reply6 echoRepPkt none, [(0, echoRepPkt)],
      ⟨echoReqPacket, echoRepPkt, none, echoReqPkt_meaning r3Cfg.v6, rfl, ?_, echoRepPkt_sends6⟩,
      echoRepPkt_fits⟩
    rw [echoReqPkt_addrs.1, echoReqPkt_addrs.2]
    exact echoRepPkt_echoReplyFor

/-- **Negative witness 2:** RFC 4291 §2.5.6 forbids using a link-local address
(`fe80::99`) as the router's global IPv6 address `cfg.address6`. -/
theorem r3_c7_link_local_address6_refused : ¬ badLinkLocalCfg.Valid := by
  intro hv
  exact absurd hv.address6_ok.2.2.2 (by simp only [badLinkLocalCfg, v6IsLinkLocal]; decide)

/-- **Negative witness 3:** originating a packet with `src = pc.linkLocal6`
(`fe80::1`) to global destination `2001:db8:1::10` when the arrival was addressed to
`cfg.address6` (`2001:db8::1`, not `pc.linkLocal6`) is rejected by `Sends6`. -/
theorem r3_c7_link_local_src_for_global_dst_arrival_refused
    (ident : Option (BitVec 32)) (wires : List (Nat × Bytes)) :
    ¬ Sends6 r3Cfg r3St0 echoToGlobalArrival echoRepPkt ident wires := by
  rintro ⟨-, p, pc, hpc, -, hsrc, -⟩
  have hll : v6IsLinkLocal (BitVec.ofNat 128 (v6Dst echoRepPkt)).toNat = false := by
    rw [echoRepPkt_addrs.2]; simp only [hostGlobal, v6IsLinkLocal]; decide
  rw [ite_eq_right_iff.mpr (by intro h; rw [hll] at h; cases h)] at hsrc
  have hpc0 : p = 0 ∧ pc = ⟨1500, 4, none, ll0⟩ := by
    cases p with
    | zero => simp only [r3Cfg, Config.port] at hpc; cases hpc; exact ⟨rfl, rfl⟩
    | succ n => simp [r3Cfg, Config.port] at hpc
  obtain ⟨rfl, rfl⟩ := hpc0
  rcases hsrc with hglob | ⟨-, hdst, -⟩
  · rw [echoRepPkt_addrs.1] at hglob
    exact absurd hglob (by simp only [r3Cfg, ll0, routerGlobal]; decide)
  · have : v6Dst echoToGlobalArrival.octets = routerGlobal.toNat := by decide +kernel
    rw [this] at hdst
    exact absurd hdst (by simp only [routerGlobal, ll0]; decide)

/-- Silence about that option is not allowed: its action is `10`, and a Pointer can name octet 42. -/
private theorem mcHbh_not_silent : ¬ Ipv6Error.AllowedReport (v6IsMulticast (v6Dst mcHbhArrival.octets))
    (.optionUnrecognized 42 2) .silent := by
  rintro (⟨-, _, _, same, far⟩ | hs)
  · obtain ⟨-, rfl⟩ : 2 = _ ∧ 42 = _ := by simpa [Ipv6Error.report] using same
    exact absurd far (by decide)
  · cases hs

/-- **Positive witness:** on a router with `inspectHopByHop = true`, a packet
addressed to non-joined multicast group `ff0e::1234` (scope `0xE ≠ 0`) with a
Hop-by-Hop unrecognized option `0x9F` (action `10`) satisfies `Forward6` with
`dec.fate = .discard .header` and an originated ICMPv6 Parameter Problem Code 2,
Pointer 42. -/
theorem r3_m1_mc_hbh_param_problem_forward6 :
    Forward6 r3Cfg r3St0 mcHbhArrival mcParamProbDec 0 [] := by
  unfold Forward6
  dsimp only [mcHbhArrival]
  rw [ite_eq_right_iff.mpr (fun h => absurd h mcHbhPkt_not_bad_dst)]
  have hne : ipv6TransitErrors r3Cfg.v6 r3Cfg.inspectHopByHop mcHbhPkt ≠ [] := by
    rw [show r3Cfg.inspectHopByHop = true from rfl, mcHbhPkt_transitErrors]; simp
  rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
  refine ⟨rfl, .optionUnrecognized 42 2, by
    rw [show r3Cfg.inspectHopByHop = true from rfl, mcHbhPkt_transitErrors]; simp, ?_⟩
  unfold HeaderReport6
  dsimp only
  refine ⟨fun h => absurd h mcHbh_not_silent, fun _ => ⟨Or.inr paramProbPkt_error6, (fun h => by cases h)⟩⟩

/-- **Negative witness 1:** silently dropping that multicast packet with
`dec.fate = .discard .address` and no originated error is rejected by `Forward6`. -/
theorem r3_m1_mc_hbh_silent_discard_address_refused (p : Nat) (wires : List (Nat × Bytes)) :
    ¬ Forward6 r3Cfg r3St0 mcHbhArrival mcSilentAddrDec p wires := by
  intro h
  unfold Forward6 at h
  dsimp only [mcHbhArrival] at h
  rw [ite_eq_right_iff.mpr (fun hb => absurd hb mcHbhPkt_not_bad_dst)] at h
  have hne : ipv6TransitErrors r3Cfg.v6 r3Cfg.inspectHopByHop mcHbhPkt ≠ [] := by
    rw [show r3Cfg.inspectHopByHop = true from rfl, mcHbhPkt_transitErrors]; simp
  rw [ite_eq_left_iff.mpr (fun hb => absurd hne hb)] at h
  cases h.1

/-- **Negative witness 2:** silently dropping that multicast packet with
`dec.fate = .discard .header` and no originated error is also rejected by `Forward6`. -/
theorem r3_m1_mc_hbh_silent_discard_header_refused (p : Nat) (wires : List (Nat × Bytes)) :
    ¬ Forward6 r3Cfg r3St0 mcHbhArrival mcSilentHdrDec p wires := by
  intro h
  unfold Forward6 at h
  dsimp only [mcHbhArrival] at h
  rw [ite_eq_right_iff.mpr (fun hb => absurd hb mcHbhPkt_not_bad_dst)] at h
  have hne : ipv6TransitErrors r3Cfg.v6 r3Cfg.inspectHopByHop mcHbhPkt ≠ [] := by
    rw [show r3Cfg.inspectHopByHop = true from rfl, mcHbhPkt_transitErrors]; simp
  rw [ite_eq_left_iff.mpr (fun hb => absurd hne hb)] at h
  obtain ⟨-, e, he, hrep⟩ := h
  rw [show r3Cfg.inspectHopByHop = true from rfl, mcHbhPkt_transitErrors] at he
  simp only [List.mem_singleton] at he
  subst he
  have hmust := hrep.2 mcHbh_not_silent
  exact hmust.2 rfl ⟨.error6 paramProbPkt, [(0, paramProbPkt)], paramProbPkt_error6,
    paramProbPkt_fits⟩

end FictionetSpec.Router.AuditR3Witnesses

end

section

namespace FictionetSpec.Router.Satisfiable
open FictionetSpec.Ip FictionetSpec.Ip.RfcExamples
/- RFC text (verbatim):
RFC 1812 5.2.4.3:
           For example, if a packet's IP Destination Address is
           10.144.2.5 and there are network prefixes 10.144.1.0/24,
           10.144.2.0/24, and 10.144.3.0/24, this rule would keep only
           10.144.2.0/24; it is the only route whose prefix has the same
           value as the corresponding bits in the IP Destination Address
           of the packet.
-/
/-- Basic Match keeps only 10.144.2.0/24 (port 2). -/
theorem basic_match_example :
    routed4 { cfg with routes4 := [⟨addr 10 144 1 0, 24, 1⟩, ⟨addr 10 144 2 0, 24, 2⟩,
      ⟨addr 10 144 3 0, 24, 3⟩] } (addr 10 144 2 5) = [2] := by decide

/- RFC text (verbatim):
RFC 1812 5.2.4.3:
           For example, if a packet's IP Destination Address is
           10.144.2.5 and there are network prefixes 10.144.2.0/24,
           10.144.0.0/16, and 10.0.0.0/8, then this rule would keep only
           the first (10.144.2.0/24) because its prefix length is
           longest.
-/
/-- Longest Match keeps only 10.144.2.0/24 (port 1). -/
theorem longest_match_example :
    routed4 { cfg with routes4 := [⟨addr 10 144 2 0, 24, 1⟩, ⟨addr 10 144 0 0, 16, 2⟩,
      ⟨addr 10 0 0 0, 8, 3⟩] } (addr 10 144 2 5) = [1] := by decide

/- RFC text (verbatim):
RFC 1812 5.2.4.3:
     (5) Default Route: This is a route to all networks for which there
          are no explicit routes.  It is by definition the route whose
          prefix length is zero.
-/
/-- A default route matches what no other route does, and loses to any
other match. -/
theorem default_route_example :
    let c := { cfg with routes4 := [⟨0, 0, 0⟩, ⟨addr 10 144 0 0, 16, 1⟩] }
    routed4 c (addr 10 144 2 5) = [1] ∧ routed4 c (addr 8 8 8 8) = [0] := by decide

/-- Two longest matches: either port may be used. -/
theorem two_longest_example :
    routed4 { cfg with routes4 := [⟨addr 10 0 0 0, 8, 0⟩, ⟨addr 10 0 0 0, 8, 1⟩] }
      (addr 10 1 2 3) = [0, 1] := by decide

/-- RFC 1812 5.2.2: the same octets may not be forwarded. -/
theorem bad_checksum_forward_refused (st : State) (dec : Decision) (p : Nat)
    (w : List (Nat × Bytes)) (hf : dec.fate = .forward) : ¬ Ipv4Rules cfg st a3 dec p w := by
  rintro (⟨h, -⟩ | ⟨nb, -⟩)
  · rw [hf] at h; cases h
  · exact nb (Or.inl badck_fails)

/-! ## The run, and rejection checks -/

/-- The rules can all be met at once: a valid configuration and a run of a
forward, its handover, a Time Exceeded, a silent discard and an IPv6
forward, each step allowed. -/
theorem satisfiable :
    cfg.Valid ∧ Arrives cfg st0 a1 dec1 st1 ∧ Hands cfg st1 1 (udp 63) st2 ∧
      Arrives cfg st2 a2 dec2 st3 ∧ Arrives cfg st3 a3 dec3 st3 ∧ Arrives cfg st3 a4 dec4 st4 :=
  ⟨cfg_valid, forward_allowed, handover_allowed, ttl_expired_allowed, bad_checksum_allowed,
    forward6_allowed⟩

/-- RFC 1812 5.3.1: a datagram whose TTL expires may not be forwarded. -/
theorem forward_expired_refused (st : State) (dst : BitVec 32) (dec : Decision) (p : Nat)
    (w : List (Nat × Bytes)) (hf : dec.fate = .forward) :
    ¬ Forward4 cfg st a2 (udpMeaning 1 0xcd2b) dst none false dec p w := by
  unfold Forward4
  rw [hf]
  rintro ⟨-, -, -, -, -, -, -, expired, -⟩
  exact expired (by simp only [Ipv4TtlExpires, udpMeaning]; decide)

/-- RFC 1812 5.3.1 and 791 3.2: the forwarded datagram must have a TTL at
least one lower. -/
theorem ttl_unchanged_refused (dec : Decision) (dst : BitVec 32) :
    ¬ Forwarded4 cfg dec (udpMeaning 64 0x8e2b) dst none (udpMeaning 64 0x8e2b) := by
  rintro ⟨h, -⟩
  revert h
  simp only [Ipv4TtlForward, udpMeaning]
  decide

/-- RFC 1812 5.3.6: with room in the storage, a forwardable datagram may not be
discarded for congestion. -/
theorem congestion_with_room_refused (st' : State) :
    ¬ Arrives cfg st0 a1 { dec1 with fate := .discard .congestion, forwarded := [] } st' := by
  rintro ⟨-, -, -, -, ⟨p, wires, h, -⟩, -⟩
  rcases h with ⟨hne, -⟩ | ⟨-, hdec, -, -, pc, hpc, hfull⟩
  · exact hne rfl
  have hp : p < 2 ∧ pc.mtu = 1500 ∧ pc.storage = 4 := by
    match p, hpc with
    | 0, hpc => simp only [cfg, Config.port] at hpc; cases hpc; decide
    | 1, hpc => simp only [cfg, Config.port] at hpc; cases hpc; decide
    | n + 2, hpc => simp [cfg, Config.port] at hpc
  have b4 : (a1.octets ≠ [] ∧ v4Version a1.octets = 4) := by decide +kernel
  unfold Decides at hdec
  simp only [b4, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hdec
  rcases hdec with ⟨hfate, -⟩ | ⟨-, d, hd, hcases⟩
  · cases hfate
  rw [show a1.octets = udp 64 from rfl, udp64_meaning] at hd
  cases hd
  rcases hcases with ⟨-, hl⟩ | ⟨dst, sr, fr, -, hfw⟩ | ⟨-, hfate, -⟩
  · unfold Local4 at hl; exact hl
  · unfold Forward4 at hfw
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, d', ⟨-, -, -, hhdr⟩, pc', hpc', hout⟩ := hfw
    rw [hpc] at hpc'
    cases hpc'
    have tl : d'.header.totalLength.toNat = 28 := by rw [hhdr]; rfl
    rw [tl, hp.2.1] at hout
    simp only [show (28 : Nat) ≤ 1500 from by decide, ↓reduceIte] at hout
    obtain ⟨w, rfl, -⟩ := hout
    rw [hp.2.2] at hfull
    have : (st0.waiting p).length = 0 := by
      match p, hp.1 with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [this] at hfull
    simp at hfull
  · cases hfate

/-- RFC 1812 5.2.7.2: with unnumbered interfaces no Redirect is allowed. -/
theorem redirect_refused (a : Arrival) (c : Nat) (g : BitVec 32) (out : Ipv4Datagram)
    (x : Icmp4Message) : ¬ RouterIcmp4 cfg a (.rfc (.redirect c g)) out x := by
  intro h
  exact h.2.2.2.2.2.2.2.2.2.2.2.1.2.1

/-- RFC 4443 2.4(f): a burst of eleven errors at one tick breaks a bucket of
ten. -/
theorem rate_limit_refused : ¬ Conforms 10 100 (List.replicate 11 5) := by
  unfold Conforms; decide

/-- RFC 4443 2.4(f): after the burst, one more error waits one interval. -/
theorem rate_limit_refills :
    ¬ Conforms 10 100 (List.replicate 10 5 ++ [104]) ∧ Conforms 10 100 (List.replicate 10 5 ++ [105]) := by
  unfold Conforms; decide

end FictionetSpec.Router.Satisfiable

end

section

/-!
# A router that does nothing breaks the rules

Where the RFCs require the router to act, the router that takes the packet
and does nothing with it fails `Arrives`. Shown on the router of
`RouterSatisfiable`, where the router that acts meets every rule:

* a datagram it can forward must be forwarded (RFC 1812 5.2.1.2, 5.2.4.3):
  every allowed decision for it forwards it and puts it on storage
  (`forwardable_must_forward`), so discarding it, for any reason, is refused
  (`dropped_refused`);
* a datagram whose TTL expires must be answered with Time Exceeded when the
  restrictions, the rate limit and the storage allow one (RFC 1812 5.3.1,
  5.2.7.3: "MUST send"); discarding it silently is refused
  (`silent_ttl_refused`).
-/

namespace FictionetSpec.Router.DoNothing

open FictionetSpec.Ip FictionetSpec.Ip.RfcExamples FictionetSpec.Router.Satisfiable

/-- RFC 1812 5.3.1: "If the TTL is reduced to zero (or less), the packet MUST
be discarded, and if the destination is not a multicast address the router
MUST send an ICMP Time Exceeded message". The router that discards the
TTL-1 datagram and sends nothing, with an empty bucket and room on port 0,
is refused. -/
theorem silent_ttl_refused (st' : State) :
    ¬ Arrives cfg st2 a2 ⟨.discard .ttl, [], .nothing, [], [], none, 0⟩ st' := by
  rintro ⟨-, -, -, -, ⟨p, wires, h, -⟩, -⟩
  rcases h with ⟨-, hdec⟩ | ⟨hc, -⟩
  · have b4 : (a2.octets ≠ [] ∧ v4Version a2.octets = 4) := by decide +kernel
    unfold Decides at hdec
    simp only [b4, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hdec
    rcases hdec with ⟨hfate, -⟩ | ⟨-, d, hd, hcases⟩
    · cases hfate
    rw [show a2.octets = udp 1 from rfl, udp1_meaning] at hd
    cases hd
    rcases hcases with ⟨-, hl⟩ | ⟨dst, sr, fr, -, hfw⟩ | ⟨-, hfate, -⟩
    · unfold Local4 at hl; exact hl
    · unfold Forward4 at hfw
      obtain ⟨-, -, -, -, -, -, must⟩ := hfw
      exact must rfl ⟨_, _, te_error st2 ⟨rfl, rfl⟩, te_fits⟩
    · cases hfate
  · cases hc

/-- Discarding the forwardable datagram, for any reason, is refused. -/
theorem dropped_refused (why : Discard) (dec : Decision) (st' : State)
    (hf : dec.fate = .discard why) : ¬ Arrives cfg st0 a1 dec st' := by
  intro h
  have := (forwardable_must_forward dec st' h).1
  rw [hf] at this
  cases this

end FictionetSpec.Router.DoNothing

end
