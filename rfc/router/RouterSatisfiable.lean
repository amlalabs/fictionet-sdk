import RouterSpec

/-!
# The router rules can be met

A router with two ports: 192.0.2.0/24 and 2001:db8:a::/48 through port 0,
198.51.100.0/24 and 2001:db8:b::/48 through port 1 (documentation
addresses), router-id 203.0.113.1, the RFC defaults for every switch. For
it:

* the next-hop examples of RFC 1812 5.2.4.3 (`basic_match_example`,
  `longest_match_example`);
* a UDP datagram from 192.0.2.1 to 198.51.100.2 with TTL 64 is forwarded on
  port 1 with TTL 63 and a new checksum, and handed to the neighbor
  (`forward_allowed`, `handover_allowed`);
* the same datagram with TTL 1 is discarded and answered with Time Exceeded
  code 0 on port 0 (`ttl_expired_allowed`);
* the datagram with its checksum broken is discarded silently
  (`bad_checksum_allowed`);
* an IPv6 packet from 2001:db8:a::1 to 2001:db8:b::2 is forwarded with its
  Hop Limit decremented (`forward6_allowed`);
* a run of these arrivals and handovers (`satisfiable`).

Rejection checks: the outcomes the rules forbid are refused (`*_refused`).
-/

namespace FictionetSpec.Router.Satisfiable

open FictionetSpec.Ip FictionetSpec.Ip.RfcExamples

set_option maxRecDepth 8192

/-! ## The router -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def ll0 : BitVec 128 := BitVec.ofNat 128 (0xfe80 * 2 ^ 112 + 1)
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def ll1 : BitVec 128 := BitVec.ofNat 128 (0xfe80 * 2 ^ 112 + 2)
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def v6net (b c : Nat) : BitVec 128 :=
  BitVec.ofNat 128 (0x2001 * 2 ^ 112 + 0xdb8 * 2 ^ 96 + b * 2 ^ 80 + c)

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
/-- The IPv6 layer recognizes no option, UDP and ICMPv6 above it. -/
def v6cfg : Ipv6Config := ⟨fun _ => false, fun n => n == 17 || n == 58, fun _ => 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def cfg : Config where
  ports := [⟨1500, 4, none, ll0⟩, ⟨1500, 4, none, ll1⟩]
  routes4 := [⟨BitVec.ofNat 32 0xc0000200, 24, 0⟩, ⟨BitVec.ofNat 32 0xc6336400, 24, 1⟩]
  routes6 := [⟨v6net 0xa 0, 48, 0⟩, ⟨v6net 0xb 0, 48, 1⟩]
  routerId := BitVec.ofNat 32 0xcb007101
  address6 := v6net 0 1
  groups4 := []
  groups6 := []
  ttl := 64
  burst := 10
  interval := 100
  lifetime := 1000
  v6 := v6cfg
  inspectHopByHop := false
  switches := Switches.rfcDefaults

theorem cfg_valid : cfg.Valid where
  ports_nonempty := by simp [cfg]
  routes4_ok := by decide
  routes6_ok := by decide
  mtu_ok := by decide
  storage_ok := by decide
  routerId_ok := by
    simp only [cfg, v4IsThisNetwork, v4IsLimitedBroadcast, v4IsMulticast, v4IsLoopback, v4IsClassE]
    decide
  address6_ok := by simp only [cfg, v6net, v6Unspecified, v6Loopback, v6IsMulticast, v6IsLinkLocal]; decide
  linkLocal_ok := by simp only [cfg, ll0, ll1, v6IsLinkLocal]; decide
  groups4_ok := by simp [cfg]
  groups6_ok := by simp [cfg]
  ttl_ok := by decide
  burst_ok := by decide
  interval_ok := by decide
  lifetime_ok := by decide

/-! ## The next-hop examples of RFC 1812 5.2.4.3 -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def addr (a b c d : Nat) : BitVec 32 := BitVec.ofNat 32 (((a * 256 + b) * 256 + c) * 256 + d)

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

/-! ## A forwarded datagram -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
/-- UDP from 192.0.2.1 to 198.51.100.2 with TTL `ttl` (`rfc/ip`'s example
header), eight octets of UDP header. -/
def udp (ttl : Nat) : Bytes := header 5 28 0 ttl 17 ++ List.replicate 8 0

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def udpMeaning (ttl : Nat) (checksum : Nat) : Ipv4Datagram :=
  ⟨⟨5, 0, 28, 111, false, false, false, 0, BitVec.ofNat 8 ttl, 17, BitVec.ofNat 16 checksum,
    0xc0000201, 0xc6336402, []⟩, List.replicate 8 0⟩

theorem udp64_meaning : ipv4Meaning (udp 64) = some (udpMeaning 64 0x8e2b) := by decide +kernel
theorem udp63_meaning : ipv4Meaning (udp 63) = some (udpMeaning 63 0x8f2b) := by decide +kernel

theorem udp_valid64 : Ipv4Valid (udp 64) := by
  have empty (e : Ipv4Error) : ¬ Ipv4OptionsError [] e := by
    simp [Ipv4OptionsError, frameIpv4Options]
  have area : slice (udp 64) 20 (v4HeaderLen (udp 64) - 20) = [] := by decide +kernel
  intro e
  cases e <;>
    simp only [Ipv4HasError, area, empty, and_false, not_false_eq_true,
      V4HeaderTrusted, ChecksumVerifies] <;>
    decide +kernel

theorem udp_passes64 : Passes5 (udp 64) := by
  unfold Passes5 V4HeaderTrusted ChecksumVerifies
  decide +kernel

/-- A datagram that passes the five tests, arrived whole, breaks no rule and
has a meaning is not one the router must discard. -/
theorem not_bad_of_valid {b : Bytes} (hv : Ipv4Valid b) (hp : Passes5 b)
    (ht : ¬ b.length < v4TotalLength b) (hm : ipv4Meaning b ≠ none) : ¬ Header4Bad b := by
  rintro (h | ⟨-, h⟩ | ⟨e, he, -⟩ | h)
  · exact h hp
  · exact ht h
  · exact hv e he
  · exact hm h

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def st0 : State := State.initial cfg

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def a1 : Arrival := ⟨0, 0, udp 64, .unicast, true⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def dec1 : Decision := ⟨.forward, [(1, udp 63)], .nothing, [], [], none, 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def st1 : State := ⟨[[], [udp 63]], [], [], []⟩

theorem forward4_dec1 :
    Forward4 cfg st0 a1 (udpMeaning 64 0x8e2b) (BitVec.ofNat 32 0xc6336402) none false dec1 1
      [(1, udp 63)] := by
  unfold Forward4
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, by unfold NextHop4; decide, ?_⟩
  · simp [cfg, Switches.rfcDefaults]
  · simp only [v4IsLimitedBroadcast, v4IsZeroBroadcast, v4IsMulticast]; decide
  · simp only [cfg, Switches.rfcDefaults, Martian4, udpMeaning, v4IsThisNetwork, v4IsLoopback,
      v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]
    decide
  · simp [cfg, Switches.rfcDefaults]
  · simp
  · decide
  · simp only [Ipv4TtlExpires, udpMeaning]; decide
  · simp [TimestampOverflows, udpMeaning]
  · refine ⟨udpMeaning 63 0x8f2b, ⟨?_, ⟨rfl, by simp [udpMeaning]⟩, rfl, rfl⟩, ?_⟩
    · simp only [Ipv4TtlForward, udpMeaning]; decide
    · refine ⟨_, rfl, ?_⟩
      split
      · exact ⟨udp 63, rfl, udp63_meaning, by decide +kernel, by decide +kernel⟩
      · rename_i h; exact absurd (by decide) h

theorem classify_a1 :
    Classify4 cfg (udpMeaning 64 0x8e2b) (.forward (BitVec.ofNat 32 0xc6336402) none false) := by
  left
  simp only [cfg, udpMeaning, firstSourceRoute, v4IsLimitedBroadcast, v4IsZeroBroadcast,
    v4IsMulticast]
  decide

/-- RFC 1812 5.2.1.2: the datagram is forwarded on port 1, the port of
198.51.100.0/24, with TTL 63 and its checksum recomputed. -/
theorem forward_allowed : Arrives cfg st0 a1 dec1 st1 := by
  refine ⟨by decide, by simp [st0, State.initial], by simp [st0, State.initial],
    by simp [st0, State.initial], ⟨1, [(1, udp 63)], Or.inl ⟨by simp [dec1], ?_⟩,
    by simp [dec1]⟩, by decide, ?_, by simp [dec1], rfl, ?_, rfl, rfl, rfl⟩
  · have b4 : (a1.octets ≠ [] ∧ v4Version a1.octets = 4) := by decide +kernel
    unfold Decides
    intro b
    split
    · right
      refine ⟨not_bad_of_valid udp_valid64 udp_passes64 (by decide +kernel)
        (by rw [show a1.octets = udp 64 from rfl, udp64_meaning]; simp), udpMeaning 64 0x8e2b,
        udp64_meaning, Or.inr (Or.inl ⟨_, _, _, classify_a1, forward4_dec1⟩)⟩
    · rename_i h; exact absurd b4 h
  · intro p hp
    match p, hp with
    | 0, _ => exact ⟨_, rfl, by simp [onPort, dec1], by simp [onPort, dec1], by decide⟩
    | 1, _ => exact ⟨_, rfl, by simp [onPort, dec1], by simp [onPort, dec1], by decide⟩
  · intro p hp
    match p, hp with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def st2 : State := ⟨[[], []], [], [], []⟩

/-- The neighbor on port 1 takes the forwarded datagram. -/
theorem handover_allowed : Hands cfg st1 1 (udp 63) st2 := by
  refine ⟨by decide, by decide +kernel, rfl, ?_, rfl, rfl, rfl⟩
  intro q hq
  match q, hq with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel

/-! ## An expired TTL, answered with Time Exceeded -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
/-- Time Exceeded code 0 quoting the whole TTL-1 datagram. -/
def icmpTe : Bytes := withChecksum ([11, 0, 0, 0, 0, 0, 0, 0] ++ udp 1) 2

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
/-- Its IP header: from the router-id to 192.0.2.1, TTL 64, protocol 1. -/
def teHdr : Bytes :=
  withChecksum [0x45, 0, 0, 56, 0, 1, 0, 0, 64, 1, 0, 0, 203, 0, 113, 1, 192, 0, 2, 1] 10

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def te : Ipv4Datagram :=
  ⟨⟨5, 0, 56, 1, false, false, false, 0, 64, 1, 0x7cc1, 0xcb007101, 0xc0000201, []⟩, icmpTe⟩

theorem te_valid : Ipv4Valid (teHdr ++ icmpTe) true := by
  have empty (e : Ipv4Error) : ¬ Ipv4OptionsError [] e true := by
    simp [Ipv4OptionsError, frameIpv4Options]
  have area : slice (teHdr ++ icmpTe) 20 (v4HeaderLen (teHdr ++ icmpTe) - 20) = [] := by
    decide +kernel
  intro e
  cases e <;>
    simp only [Ipv4HasError, area, empty, and_false, not_false_eq_true,
      V4HeaderTrusted, ChecksumVerifies] <;>
    decide +kernel

theorem te_encodes : Ipv4Encodes te (teHdr ++ icmpTe) :=
  ⟨te_valid, by decide +kernel, by decide +kernel, by simp [te], by decide +kernel⟩

theorem icmpTe_encodes : Icmp4Encodes (.timeExceeded 0 (udp 1)) icmpTe := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro e
    cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel
  · intro k hk
    have : icmp4UnusedOctets (icmpType icmpTe) (icmpCode icmpTe) = [4, 5, 6, 7] := by
      decide +kernel
    rw [this] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide +kernel
  · show (udp 1).length ≥ 20 ∧ v4Version (udp 1) = 4 ∧ v4Ihl (udp 1) ≥ 5 ∧
      (udp 1).length ≥ v4HeaderLen (udp 1)
    decide +kernel
  · decide

/-- A datagram list with one entry repeats no Identification. -/
theorem identification_one (lifetime t : Nat) (d : Ipv4Datagram) (h : 0 < lifetime) :
    Ipv4IdentificationUnique lifetime [(t, d)] := by
  unfold Ipv4IdentificationUnique
  refine ⟨h, ?_⟩
  intro i j t1 t2 d1 d2 hij hi hj
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd rfl hij
    | succ j => simp at hj
  | succ i => simp at hi

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def a2 : Arrival := ⟨0, 10, udp 1, .unicast, true⟩

theorem arr4_a2 : (arr4 a2).octets = udp 1 := by decide +kernel

/-- RFC 1812 5.3.1, 4.3.2: the Time Exceeded for `a2` is an ICMP error the
router may send. -/
theorem te_error (st : State) (hst : st.errors = [] ∧ st.sent4 = []) :
    Error4 cfg st a2 (fun c => ∃ k, c = .rfc (.ttlExpired k)) (.error4 te)
      [(0, teHdr ++ icmpTe)] := by
  refine ⟨.rfc (.ttlExpired 1), te, .timeExceeded 0 (udp 1), rfl, ⟨1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · show Icmp4ErrorResponse (ctx4 cfg) (arr4 a2) (.ttlExpired 1) te (.timeExceeded 0 (udp 1))
    unfold Icmp4ErrorResponse
    rw [arr4_a2]
    refine ⟨Or.inl ?_, ?_, ?_, id, rfl, ?_, ⟨rfl, rfl⟩, ⟨_, te_encodes⟩, rfl, by decide, icmpTe_encodes,
      ?_, ?_⟩
    · unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
    · intro _ h; exact absurd h (by decide +kernel)
    · have : (arr4 a2) = ⟨udp 1, .unicast, false⟩ := by
        simp only [arr4]; rw [show a2.octets.take _ = udp 1 from arr4_a2]; rfl
      rw [this]
      simp only [Icmp4ErrorSuppressed, Icmp4ErrorForbidden, v4IsMulticast, v4IsLimitedBroadcast,
        v4IsLoopback, v4IsClassE, v4IsThisNetwork, Ipv4Arrival.linkLayerBroadcast,
        Ipv4Arrival.linkLayerMulticast, ctx4]
      decide +kernel
    · simp only [Ipv4HostMaySend, ctx4, host4, te, cfg, v4IsThisNetwork, v4IsLimitedBroadcast,
        v4IsMulticast, v4IsLoopback]
      decide
    · exact ⟨le_refl 1, by decide +kernel, _, rfl⟩
    · exact ⟨List.prefix_refl _, by decide +kernel⟩
  · right; decide
  · refine ⟨rfl, rfl, rfl, by decide, by rw [hst.2]; exact identification_one _ _ _ (by decide), 0, _,
      by unfold NextHop4; decide, rfl, ?_⟩
    split
    · exact ⟨_, te_encodes, rfl⟩
    · rename_i h; exact absurd (by decide) h
  · rw [hst.1]; unfold RateAllows Conforms; decide

theorem udp_valid1 : Ipv4Valid (udp 1) := by
  have empty (e : Ipv4Error) : ¬ Ipv4OptionsError [] e := by
    simp [Ipv4OptionsError, frameIpv4Options]
  have area : slice (udp 1) 20 (v4HeaderLen (udp 1) - 20) = [] := by decide +kernel
  intro e
  cases e <;>
    simp only [Ipv4HasError, area, empty, and_false, not_false_eq_true,
      V4HeaderTrusted, ChecksumVerifies] <;>
    decide +kernel

theorem udp_passes1 : Passes5 (udp 1) := by
  unfold Passes5 V4HeaderTrusted ChecksumVerifies
  decide +kernel

theorem udp1_meaning : ipv4Meaning (udp 1) = some (udpMeaning 1 0xcd2b) := by decide +kernel

theorem classify_a2 :
    Classify4 cfg (udpMeaning 1 0xcd2b) (.forward (BitVec.ofNat 32 0xc6336402) none false) := by
  left
  simp only [cfg, udpMeaning, firstSourceRoute, v4IsLimitedBroadcast, v4IsZeroBroadcast,
    v4IsMulticast]
  decide

/-- The Time Exceeded fits port 0's empty storage. -/
theorem te_fits : Fits cfg st2 [(0, teHdr ++ icmpTe)] := by
  intro p hp pc hpc
  match p, hp with
  | 0, _ => simp only [cfg, Config.port] at hpc; cases hpc; decide +kernel
  | 1, _ => simp only [cfg, Config.port] at hpc; cases hpc; decide +kernel

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def dec2 : Decision := ⟨.discard .ttl, [], .error4 te, [(0, teHdr ++ icmpTe)], [], none, 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def st3 : State := ⟨[[teHdr ++ icmpTe], []], [10], [(10, te)], []⟩

/-- RFC 1812 5.3.1 and 5.2.7.3: TTL 1 expires when forwarded; the datagram is
discarded and Time Exceeded code 0 goes to its source, by port 0. -/
theorem ttl_expired_allowed : Arrives cfg st2 a2 dec2 st3 := by
  refine ⟨by decide, by simp [st2], by simp [st2], by simp [st2],
    ⟨0, [], Or.inl ⟨by simp [dec2], ?_⟩, by simp [dec2]⟩,
    by decide, ?_, by simp [dec2], rfl, ?_, rfl, rfl, rfl⟩
  · have b4 : (a2.octets ≠ [] ∧ v4Version a2.octets = 4) := by decide +kernel
    unfold Decides
    intro b
    split
    · right
      refine ⟨not_bad_of_valid udp_valid1 udp_passes1 (by decide +kernel)
        (by rw [show a2.octets = udp 1 from rfl, udp1_meaning]; simp), udpMeaning 1 0xcd2b,
        udp1_meaning, Or.inr (Or.inl ⟨_, _, _, classify_a2, ?_⟩)⟩
      unfold Forward4
      refine ⟨by decide, by simp [cfg, Switches.rfcDefaults],
        by simp only [v4IsLimitedBroadcast, v4IsZeroBroadcast, v4IsMulticast]; decide,
        by simp only [cfg, Switches.rfcDefaults, Martian4, udpMeaning, v4IsThisNetwork, v4IsLoopback,
             v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]; decide,
        by simp only [Ipv4TtlExpires, udpMeaning]; decide, ?_⟩
      refine ⟨Or.inr (te_error st2 ⟨rfl, rfl⟩), ?_⟩
      intro h; cases h
    · rename_i h; exact absurd b4 h
  · intro p hp
    match p, hp with
    | 0, _ => exact ⟨_, rfl, by simp [onPort, dec2], by simp [onPort, dec2], by decide +kernel⟩
    | 1, _ => exact ⟨_, rfl, by simp [onPort, dec2], by simp [onPort, dec2], by decide +kernel⟩
  · intro p hp
    match p, hp with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel

/-! ## A header that fails validation -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
/-- The TTL-64 datagram with one checksum octet changed. -/
def badck : Bytes := (udp 64).set 10 0

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def a3 : Arrival := ⟨0, 20, badck, .unicast, true⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def dec3 : Decision := ⟨.discard .header, [], .nothing, [], [], none, 0⟩

theorem badck_fails : ¬ Passes5 badck := by
  unfold Passes5 V4HeaderTrusted ChecksumVerifies
  decide +kernel

/-- RFC 1812 5.2.2: a bad checksum is discarded silently. -/
theorem bad_checksum_allowed : Arrives cfg st3 a3 dec3 st3 := by
  refine ⟨by decide, by simp [st3, a3], by simp [st3, a3], by simp [st3, a3],
    ⟨0, [], Or.inl ⟨by simp [dec3], ?_⟩, by simp [dec3]⟩,
    by simp [dec3, Decision.outputs], ?_, by simp [dec3], rfl, ?_, rfl, rfl, rfl⟩
  · have b4 : (a3.octets ≠ [] ∧ v4Version a3.octets = 4) := by decide +kernel
    unfold Decides
    intro b
    split
    · left
      refine ⟨rfl, Or.inl (Or.inl badck_fails), fun h => absurd h.1 badck_fails,
        fun _ => Or.inl ⟨rfl, rfl⟩⟩
    · rename_i h; exact absurd b4 h
  · intro p hp
    match p, hp with
    | 0, _ => exact ⟨_, rfl, by simp [onPort, dec3], by simp [onPort, dec3], by decide +kernel⟩
    | 1, _ => exact ⟨_, rfl, by simp [onPort, dec3], by simp [onPort, dec3], by decide +kernel⟩
  · intro p hp
    match p, hp with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel

/-- RFC 1812 5.2.2: the same octets may not be forwarded. -/
theorem bad_checksum_forward_refused (st : State) (dec : Decision) (p : Nat)
    (w : List (Nat × Bytes)) (hf : dec.fate = .forward) : ¬ Ipv4Rules cfg st a3 dec p w := by
  rintro (⟨h, -⟩ | ⟨nb, -⟩)
  · rw [hf] at h; cases h
  · exact nb (Or.inl badck_fails)

/-! ## IPv6 forwarding -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
/-- An IPv6 header alone, No Next Header, from 2001:db8:a::1 to
2001:db8:b::2, with Hop Limit `hop`. -/
def v6pkt (hop : Nat) : Bytes :=
  [0x60, 0, 0, 0, 0, 0, 59, UInt8.ofNat hop] ++ natBytes 16 (v6net 0xa 1).toNat ++
    natBytes 16 (v6net 0xb 2).toNat

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def a4 : Arrival := ⟨0, 30, v6pkt 64, .unicast, true⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def dec4 : Decision := ⟨.forward, [(1, v6pkt 63)], .nothing, [], [], none, 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the examples).
-/
def st4 : State := ⟨[[teHdr ++ icmpTe], [v6pkt 63]], [10], [(10, te)], []⟩

theorem v6_not_mine : ¬ Ipv6DestinedForNode (nodeAddrs cfg 0) true (BitVec.ofNat 128 (v6Dst (v6pkt 64))) := by
  have hd : BitVec.ofNat 128 (v6Dst (v6pkt 64)) = v6net 0xb 2 := by decide +kernel
  rw [hd]
  simp only [Ipv6DestinedForNode, nodeAddrs]
  rintro ⟨-, -, -, (h | ⟨pc, hpc, h⟩) | h | ⟨h, -⟩⟩
  · revert h; simp only [cfg, v6net]; decide
  · simp only [cfg, List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl <;> revert h <;> simp only [ll0, ll1, v6net] <;> decide
  · revert h; simp only [v6net, v6Loopback]; decide
  · revert h; simp only [v6net, v6IsMulticast]; decide

/-- RFC 8200 3: the packet goes out port 1 with its Hop Limit decremented by one
and every other octet unchanged. -/
theorem forward6_allowed : Arrives cfg st3 a4 dec4 st4 := by
  refine ⟨by decide, by simp [st3, a4], by simp [st3, a4], by simp [st3, a4],
    ⟨1, [(1, v6pkt 63)], Or.inl ⟨by simp [dec4], ?_⟩,
    by simp [dec4]⟩, by decide, ?_, by simp [dec4], rfl, ?_, rfl, rfl, rfl⟩
  · have n4 : ¬ (a4.octets ≠ [] ∧ v4Version a4.octets = 4) := by decide +kernel
    have b6 : (a4.octets ≠ [] ∧ v6Version a4.octets = 6) := by decide +kernel
    unfold Decides
    intro b
    split
    · rename_i h; exact absurd h n4
    · right; right
      refine ⟨by decide +kernel, v6_not_mine, ?_⟩
      unfold Forward6
      intro b' dst none' transitErrs
      have hbad : ¬ (dst.toNat = v6Unspecified ∨ dst.toNat = v6Loopback ∨
          (v6IsMulticast dst.toNat = true ∧ v6MulticastScope dst.toNat = 0)) := by
        simp only [v6Unspecified, v6Loopback, v6IsMulticast, v6MulticastScope]; decide +kernel
      have hte : transitErrs = [] := by decide +kernel
      have hmcll : ¬ (v6IsMulticast dst.toNat = true ∨ v6IsLinkLocal dst.toNat = true) := by
        simp only [v6IsMulticast, v6IsLinkLocal]; decide +kernel
      have hr : nextHops6 cfg dst = [0, 1].drop 1 := by decide +kernel
      rw [ite_eq_right_iff.mpr (fun h => absurd h hbad),
          ite_eq_right_iff.mpr (fun h => absurd hte h),
          ite_eq_right_iff.mpr (fun h => absurd h hmcll),
          ite_eq_right_iff.mpr (by intro h; rw [hr] at h; cases h)]
      refine ⟨by rw [hr]; decide, _, rfl, ⟨v6pkt 63, ?_, rfl, rfl, rfl⟩⟩
      unfold Ipv6Forward
      intro scop0 errors
      have he : errors = [] := by decide +kernel
      refine ⟨by decide, ?_, ?_⟩
      · intro e hmem; rw [he] at hmem; cases hmem
      · refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
        simp only [Ipv6MustNotForward, Ipv6PointToPointLoop, outLink6, v6Unspecified, v6Loopback,
          v6IsLinkLocal, v6IsMulticast, v6MulticastScope]
        decide +kernel
  · intro p hp
    match p, hp with
    | 0, _ => exact ⟨_, rfl, by simp [onPort, dec4], by simp [onPort, dec4], by decide +kernel⟩
    | 1, _ => exact ⟨_, rfl, by simp [onPort, dec4], by simp [onPort, dec4], by decide +kernel⟩
  · intro p hp
    match p, hp with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel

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
