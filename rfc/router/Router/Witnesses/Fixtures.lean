import Router.Facts.Spec

section

/-!
# Round-3 audit witnesses for `RouterSpec` (R3-C7 and R3-M1)

Positive and negative concrete witnesses for both Round-3 findings in `rfc/router/`:

* **R3-C7 (RFC 4443 §2.2(a), §4.2; RFC 4291 §2.5.6):**
  * Positive: on a valid router (`r3Cfg_valid`) with port 0 `linkLocal6 = fe80::1`,
    global `address6 = 2001:db8::1`, and route `2001:db8:1::/64` on port 0, an on-link
    host `2001:db8:1::10` sends an ICMPv6 Echo Request to `fe80::1` on port 0. Both
    `Local6` (`r3_c7_echo_reply_local6`) and `Arrives` (`r3_c7_echo_reply_arrives`)
    accept the Echo Reply with `src = fe80::1` and `dst = 2001:db8:1::10` leaving on
    port 0.
  * Negative 1 (`r3_c7_silent_echo_drop_refused`): silently dropping that unicast Echo
    Request is rejected by `Local6`.
  * Negative 2 (`r3_c7_link_local_address6_refused`): a router configuration whose
    global `address6` is link-local (`fe80::99`) is rejected by `Config.Valid`.
  * Negative 3 (`r3_c7_link_local_src_for_global_dst_arrival_refused`): originating a
    packet with `src = pc.linkLocal6` to global destination `2001:db8:1::10` when the
    arrival was addressed to `cfg.address6` (not `pc.linkLocal6`) is rejected by
    `Sends6`.

* **R3-M1 (RFC 8200 §4.2 action `10`; RFC 4443 §2.4(e.3)):**
  * Positive (`r3_m1_mc_hbh_param_problem_forward6`): with `inspectHopByHop = true`, a
    non-joined multicast packet to `ff0e::1234` (scope `0xE ≠ 0`, source
    `2001:db8:1::10`, Hop Limit 64) carrying a Hop-by-Hop Options header with
    unrecognized option type `0x9F` (top 2 bits `10`) satisfies `Forward6` with
    `dec.fate = .discard .header` and an originated ICMPv6 Parameter Problem Code 2,
    Pointer 42.
  * Negative (`r3_m1_mc_hbh_silent_discard_address_refused`,
    `r3_m1_mc_hbh_silent_discard_header_refused`): silently discarding that packet with
    either `.discard .address` or `.discard .header` and no originated error is
    rejected by `Forward6`.
-/

namespace FictionetSpec.Router.AuditR3Witnesses

open FictionetSpec.Ip

set_option maxRecDepth 8192

/-! ## Concrete router configuration -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def ll0 : BitVec 128 := BitVec.ofNat 128 (0xfe80 * 2 ^ 112 + 1)

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def routerGlobal : BitVec 128 :=
  BitVec.ofNat 128 (0x2001 * 2 ^ 112 + 0xdb8 * 2 ^ 96 + 1)

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def hostPrefix : BitVec 128 :=
  BitVec.ofNat 128 (0x2001 * 2 ^ 112 + 0xdb8 * 2 ^ 96 + 1 * 2 ^ 80)

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def hostGlobal : BitVec 128 :=
  BitVec.ofNat 128 (0x2001 * 2 ^ 112 + 0xdb8 * 2 ^ 96 + 1 * 2 ^ 80 + 0x10)

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def mcDst : BitVec 128 := BitVec.ofNat 128 (0xff0e * 2 ^ 112 + 0x1234)

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def r3V6Cfg : Ipv6Config := ⟨fun _ => false, fun n => n == 17 || n == 58, fun _ => 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def r3Cfg : Config where
  ports := [⟨1500, 4, none, ll0⟩]
  routes4 := []
  routes6 := [⟨hostPrefix, 64, 0⟩]
  routerId := BitVec.ofNat 32 0xcb007101
  address6 := routerGlobal
  groups4 := []
  groups6 := []
  ttl := 64
  burst := 10
  interval := 100
  lifetime := 1000
  v6 := r3V6Cfg
  inspectHopByHop := true
  switches := Switches.rfcDefaults

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def r3St0 : State := State.initial r3Cfg

/-! ## R3-C7: Echo Request from global host `2001:db8:1::10` to `fe80::1` -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoReqMsg : Bytes :=
  (withChecksum (pseudoHeader6 hostGlobal ll0 10 nhIcmpv6 ++
    [128, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69]) 42).drop 40

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoReqPkt : Bytes :=
  [0x60, 0, 0, 0, 0, 10, 58, 64] ++ natBytes 16 hostGlobal.toNat ++
    natBytes 16 ll0.toNat ++ echoReqMsg

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoRepMsg : Bytes :=
  (withChecksum (pseudoHeader6 ll0 hostGlobal 10 nhIcmpv6 ++
    [129, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69]) 42).drop 40

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoRepPkt : Bytes :=
  [0x60, 0, 0, 0, 0, 10, 58, 64] ++ natBytes 16 ll0.toNat ++
    natBytes 16 hostGlobal.toNat ++ echoRepMsg

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoToLLArrival : Arrival := ⟨0, 0, echoReqPkt, .unicast, true⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoRepDec : Decision :=
  ⟨.deliver, [], .reply6 echoRepPkt none, [(0, echoRepPkt)], [], none, 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoDropDec : Decision :=
  ⟨.deliver, [], .nothing, [], [], none, 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def r3StEcho : State := ⟨[[echoRepPkt]], [], [], []⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoReqPacket : Ipv6Packet :=
  { header := { trafficClass := BitVec.ofNat 8 (v6TrafficClass echoReqPkt)
                flowLabel := BitVec.ofNat 20 (v6FlowLabel echoReqPkt)
                payloadLength := BitVec.ofNat 16 (v6PayloadLength echoReqPkt)
                nextHeader := BitVec.ofNat 8 (v6NextHeader echoReqPkt)
                hopLimit := BitVec.ofNat 8 (v6HopLimit echoReqPkt)
                src := BitVec.ofNat 128 (v6Src echoReqPkt)
                dst := BitVec.ofNat 128 (v6Dst echoReqPkt) }
    exts := []
    tail := .upper 58 40
    body := slice echoReqPkt 40 10 }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoRepPacket : Ipv6Packet :=
  { header := { trafficClass := BitVec.ofNat 8 (v6TrafficClass echoRepPkt)
                flowLabel := BitVec.ofNat 20 (v6FlowLabel echoRepPkt)
                payloadLength := BitVec.ofNat 16 (v6PayloadLength echoRepPkt)
                nextHeader := BitVec.ofNat 8 (v6NextHeader echoRepPkt)
                hopLimit := BitVec.ofNat 8 (v6HopLimit echoRepPkt)
                src := BitVec.ofNat 128 (v6Src echoRepPkt)
                dst := BitVec.ofNat 128 (v6Dst echoRepPkt) }
    exts := []
    tail := .upper 58 40
    body := slice echoRepPkt 40 10 }

private theorem echoReqPkt_walk (cfg : Ipv6Config) :
    ipv6Walk cfg echoReqPkt = { exts := [], soft := [], result := .ok (.upper 58 40) } := by
  have pl : v6PayloadLength echoReqPkt = 10 := by decide +kernel
  have nh : v6NextHeader echoReqPkt = 58 := by decide +kernel
  have ppl : v6PacketPayloadLength echoReqPkt = 10 := by decide +kernel
  unfold ipv6Walk
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [pl]; omega)), ppl, nh, pl,
    walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]

private theorem echoReqPkt_early (cfg : Ipv6Config) : v6EarlyHbhError cfg echoReqPkt = none := by
  have pl : v6PayloadLength echoReqPkt = 10 := by decide +kernel
  unfold v6EarlyHbhError; simp [pl]

private theorem echoReqPkt_valid (cfg : Ipv6Config) : Ipv6Valid cfg echoReqPkt := by
  intro e he
  have ppl : v6PacketPayloadLength echoReqPkt = 10 := by decide +kernel
  have len : echoReqPkt.length = 50 := by decide +kernel
  have ver : v6Version echoReqPkt = 6 := by decide +kernel
  cases e with
  | truncated => simp only [Ipv6HasError, ppl, len] at he; omega
  | badVersion => exact he.2 ver
  | _ =>
    obtain ⟨-, -, early | ⟨-, soft | ⟨es, err, -⟩⟩⟩ := he
    · rw [echoReqPkt_early] at early; cases early
    · rw [echoReqPkt_walk] at soft; simp at soft
    · rw [echoReqPkt_walk] at err; cases err

theorem echoReqPkt_meaning (cfg : Ipv6Config) :
    ipv6Meaning cfg echoReqPkt = some echoReqPacket := by
  unfold ipv6Meaning
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩),
    echoReqPkt_walk]
  have ppl : v6PacketPayloadLength echoReqPkt = 10 := by decide +kernel
  simp only [echoReqPacket, Ipv6Tail.offset, ppl]

private theorem echoRepPkt_walk (cfg : Ipv6Config) :
    ipv6Walk cfg echoRepPkt = { exts := [], soft := [], result := .ok (.upper 58 40) } := by
  have pl : v6PayloadLength echoRepPkt = 10 := by decide +kernel
  have nh : v6NextHeader echoRepPkt = 58 := by decide +kernel
  have ppl : v6PacketPayloadLength echoRepPkt = 10 := by decide +kernel
  unfold ipv6Walk
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [pl]; omega)), ppl, nh, pl,
    walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]

private theorem echoRepPkt_early (cfg : Ipv6Config) : v6EarlyHbhError cfg echoRepPkt = none := by
  have pl : v6PayloadLength echoRepPkt = 10 := by decide +kernel
  unfold v6EarlyHbhError; simp [pl]

private theorem echoRepPkt_valid (cfg : Ipv6Config) : Ipv6Valid cfg echoRepPkt := by
  intro e he
  have ppl : v6PacketPayloadLength echoRepPkt = 10 := by decide +kernel
  have len : echoRepPkt.length = 50 := by decide +kernel
  have ver : v6Version echoRepPkt = 6 := by decide +kernel
  cases e with
  | truncated => simp only [Ipv6HasError, ppl, len] at he; omega
  | badVersion => exact he.2 ver
  | _ =>
    obtain ⟨-, -, early | ⟨-, soft | ⟨es, err, -⟩⟩⟩ := he
    · rw [echoRepPkt_early] at early; cases early
    · rw [echoRepPkt_walk] at soft; simp at soft
    · rw [echoRepPkt_walk] at err; cases err

private theorem echoRepPkt_meaning (cfg : Ipv6Config) :
    ipv6Meaning cfg echoRepPkt = some echoRepPacket := by
  unfold ipv6Meaning
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩),
    echoRepPkt_walk]
  have ppl : v6PacketPayloadLength echoRepPkt = 10 := by decide +kernel
  simp only [echoRepPacket, Ipv6Tail.offset, ppl]

private theorem echoRepPkt_encodes (cfg : Ipv6Config) :
    Ipv6Encodes cfg echoRepPacket echoRepPkt := by
  refine ⟨echoRepPkt_valid cfg, by decide +kernel, echoRepPkt_meaning cfg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (by decide +kernel : v6JumboField echoRepPkt = none) h
  · intro off h; cases h
  · intro e he; cases he
  · intro off h; cases h
  · intro off h; cases h
  · intro e he; cases he

theorem echoRepPkt_addrs :
    BitVec.ofNat 128 (v6Src echoRepPkt) = ll0 ∧
    BitVec.ofNat 128 (v6Dst echoRepPkt) = hostGlobal := by
  constructor <;> decide +kernel

theorem echoReqPkt_addrs :
    BitVec.ofNat 128 (v6Src echoReqPkt) = hostGlobal ∧
    BitVec.ofNat 128 (v6Dst echoReqPkt) = ll0 := by
  constructor <;> decide +kernel

theorem echoRepPkt_echoReplyFor :
    Icmp6EchoReplyFor r3Cfg.v6 (nodeAddrs r3Cfg 0) hostGlobal ll0
      echoReqPacket.body echoRepPkt := by
  have hsrc : BitVec.ofNat 128 (v6Src echoRepPkt) = ll0 := echoRepPkt_addrs.1
  have hbody : echoReqPacket.body = echoReqMsg := by decide +kernel
  rw [hbody]
  refine ⟨by unfold v6Unspecified; decide +kernel, by decide +kernel,
    fun _ => by unfold v6Loopback; decide +kernel, 0, 1, 1, [0x68, 0x69], by decide +kernel, ?_⟩
  dsimp only
  refine ⟨⟨echoRepPacket, 40, echoRepPkt_encodes r3Cfg.v6, ?_, rfl, ?_⟩, echoRepPkt_addrs.2,
    fun h => ?_, fun _ => hsrc⟩
  · unfold Ipv6NodeMaySend
    have hpsrc : echoRepPacket.header.src = ll0 := by decide +kernel
    have hpdst : echoRepPacket.header.dst = hostGlobal := by decide +kernel
    rw [hpsrc, hpdst]
    refine ⟨Or.inl (Or.inr ⟨⟨1500, 4, none, ll0⟩, by simp [r3Cfg], rfl⟩),
      by decide +kernel, by unfold v6Unspecified; decide +kernel,
      by simp only [v6IsMulticast, v6MulticastScope]; decide +kernel,
      fun _ => ⟨by unfold v6Loopback; decide +kernel, by unfold v6Loopback; decide +kernel⟩⟩
  · rw [hsrc]
    have hrbody : echoRepPacket.body = echoRepMsg := by decide +kernel
    rw [hrbody]
    refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro e; cases e <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;>
          decide +kernel)
      | (intro h; revert h; decide +kernel)
  · rcases h with mc | any
    · exact absurd mc (by simp only [ll0, v6IsMulticast]; decide)
    · exact absurd any id

theorem echoRepPkt_sends6 :
    Sends6 r3Cfg r3St0 echoToLLArrival echoRepPkt none [(0, echoRepPkt)] := by
  unfold Sends6
  refine ⟨rfl, 0, ⟨1500, 4, none, ll0⟩, rfl, ?_, ?_, by decide +kernel, rfl⟩
  · have hll : v6IsLinkLocal (BitVec.ofNat 128 (v6Dst echoRepPkt)).toNat = false := by
      rw [echoRepPkt_addrs.2]; simp only [hostGlobal, v6IsLinkLocal]; decide
    rw [ite_eq_right_iff.mpr (by intro h; rw [hll] at h; cases h)]
    rw [echoRepPkt_addrs.2]
    decide
  · have hll : v6IsLinkLocal (BitVec.ofNat 128 (v6Dst echoRepPkt)).toNat = false := by
      rw [echoRepPkt_addrs.2]; simp only [hostGlobal, v6IsLinkLocal]; decide
    rw [ite_eq_right_iff.mpr (by intro h; rw [hll] at h; cases h)]
    right
    exact ⟨rfl, by decide +kernel, echoRepPkt_addrs.1⟩

theorem echoRepPkt_fits : Fits r3Cfg r3St0 [(0, echoRepPkt)] := by
  intro p hp pc hpc
  match p, hp with
  | 0, _ => simp only [r3Cfg, Config.port] at hpc; cases hpc; decide +kernel

/-- **R3-C7 positive witness (`Local6`):** an on-link host `2001:db8:1::10` sends an
ICMPv6 Echo Request to port 0's link-local address `fe80::1`. `Local6` allows the
mandatory RFC 4443 §2.2(a) / §4.2 Echo Reply with `src = fe80::1` and
`dst = 2001:db8:1::10` leaving on port 0. -/
theorem r3_c7_echo_reply_local6 :
    Local6 r3Cfg r3St0 echoToLLArrival echoRepDec := by
  unfold Local6
  dsimp only [echoRepDec, echoToLLArrival]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨e, he, -⟩; exact echoReqPkt_valid r3Cfg.v6 e he
  · rw [echoReqPkt_addrs.1]
    simp only [Ipv6SourceInvalid, v6Loopback, v6IsMulticast, hostGlobal]
    decide
  · intro _
    left
    refine ⟨echoReqPacket, echoRepPkt, none, echoReqPkt_meaning r3Cfg.v6, rfl, ?_, echoRepPkt_sends6⟩
    rw [echoReqPkt_addrs.1, echoReqPkt_addrs.2]
    exact echoRepPkt_echoReplyFor
  · intro hne
    exfalso
    apply hne
    refine ⟨echoReqPacket, echoReqPkt_meaning r3Cfg.v6, ⟨40, rfl⟩, ?_,
      0, 1, 1, [0x68, 0x69], by decide +kernel⟩
    rw [echoReqPkt_addrs.1, echoReqPkt_addrs.2]
    unfold Icmp6ChecksumVerifies ChecksumVerifies
    decide +kernel

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def badLinkLocalCfg : Config :=
  { r3Cfg with address6 := BitVec.ofNat 128 (0xfe80 * 2 ^ 112 + 0x99) }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoToGlobalPkt : Bytes :=
  [0x60, 0, 0, 0, 0, 10, 58, 64] ++ natBytes 16 hostGlobal.toNat ++
    natBytes 16 routerGlobal.toNat ++ echoReqMsg

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def echoToGlobalArrival : Arrival := ⟨0, 0, echoToGlobalPkt, .unicast, true⟩

/-! ## R3-M1: Multicast packet (`ff0e::1234`) with HBH unrecognized option `0x9F` -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
/-- IPv6 packet from `2001:db8:1::10` to non-joined multicast group `ff0e::1234`
(scope `0xE ≠ 0`, Hop Limit 64) with an 8-byte Hop-by-Hop Options header carrying
unrecognized option type `0x9F` (top 2 bits `10`) at offset 42, followed by PadN. -/
def mcHbhPkt : Bytes :=
  [0x60, 0, 0, 0, 0, 8, 0, 64] ++ natBytes 16 hostGlobal.toNat ++
    natBytes 16 mcDst.toNat ++ [59, 0, 0x9F, 0, 1, 2, 0, 0]

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def paramProbMsg : Bytes :=
  (withChecksum (pseudoHeader6 routerGlobal hostGlobal 56 nhIcmpv6 ++
    [4, 2, 0, 0, 0, 0, 0, 42] ++ mcHbhPkt) 42).drop 40

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def paramProbPkt : Bytes :=
  [0x60, 0, 0, 0, 0, 56, 58, 64] ++ natBytes 16 routerGlobal.toNat ++
    natBytes 16 hostGlobal.toNat ++ paramProbMsg

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def paramProbX : Icmp6Message := .parameterProblem 2 42 mcHbhPkt

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def paramProbPacket : Ipv6Packet :=
  { header := { trafficClass := BitVec.ofNat 8 (v6TrafficClass paramProbPkt)
                flowLabel := BitVec.ofNat 20 (v6FlowLabel paramProbPkt)
                payloadLength := BitVec.ofNat 16 (v6PayloadLength paramProbPkt)
                nextHeader := BitVec.ofNat 8 (v6NextHeader paramProbPkt)
                hopLimit := BitVec.ofNat 8 (v6HopLimit paramProbPkt)
                src := BitVec.ofNat 128 (v6Src paramProbPkt)
                dst := BitVec.ofNat 128 (v6Dst paramProbPkt) }
    exts := []
    tail := .upper 58 40
    body := slice paramProbPkt 40 56 }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def mcHbhArrival : Arrival := ⟨0, 0, mcHbhPkt, .multicast, true⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def mcParamProbDec : Decision :=
  ⟨.discard .header, [], .error6 paramProbPkt, [(0, paramProbPkt)], [], none, 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def mcSilentAddrDec : Decision :=
  ⟨.discard .address, [], .nothing, [], [], none, 0⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def mcSilentHdrDec : Decision :=
  ⟨.discard .header, [], .nothing, [], [], none, 0⟩

theorem mcHbhPkt_transitErrors :
    ipv6TransitErrors r3Cfg.v6 true mcHbhPkt = [.optionUnrecognized 42 2] := by
  decide +kernel

private theorem mcHbhPkt_hasError :
    Ipv6HasError r3Cfg.v6 mcHbhPkt (.optionUnrecognized 42 2) := by
  unfold Ipv6HasError
  refine ⟨by decide +kernel, by decide +kernel, Or.inr ⟨by decide +kernel, Or.inr ?_⟩⟩
  refine ⟨[.optionUnrecognized 42 2], by decide +kernel, by simp⟩

private theorem paramProbPkt_walk (cfg : Ipv6Config) :
    ipv6Walk cfg paramProbPkt = { exts := [], soft := [], result := .ok (.upper 58 40) } := by
  have pl : v6PayloadLength paramProbPkt = 56 := by decide +kernel
  have nh : v6NextHeader paramProbPkt = 58 := by decide +kernel
  have ppl : v6PacketPayloadLength paramProbPkt = 56 := by decide +kernel
  unfold ipv6Walk
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [pl]; omega)), ppl, nh, pl,
    walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]

private theorem paramProbPkt_early (cfg : Ipv6Config) :
    v6EarlyHbhError cfg paramProbPkt = none := by
  have pl : v6PayloadLength paramProbPkt = 56 := by decide +kernel
  unfold v6EarlyHbhError; simp [pl]

private theorem paramProbPkt_valid (cfg : Ipv6Config) : Ipv6Valid cfg paramProbPkt := by
  intro e he
  have ppl : v6PacketPayloadLength paramProbPkt = 56 := by decide +kernel
  have len : paramProbPkt.length = 96 := by decide +kernel
  have ver : v6Version paramProbPkt = 6 := by decide +kernel
  cases e with
  | truncated => simp only [Ipv6HasError, ppl, len] at he; omega
  | badVersion => exact he.2 ver
  | _ =>
    obtain ⟨-, -, early | ⟨-, soft | ⟨es, err, -⟩⟩⟩ := he
    · rw [paramProbPkt_early] at early; cases early
    · rw [paramProbPkt_walk] at soft; simp at soft
    · rw [paramProbPkt_walk] at err; cases err

private theorem paramProbPkt_meaning (cfg : Ipv6Config) :
    ipv6Meaning cfg paramProbPkt = some paramProbPacket := by
  unfold ipv6Meaning
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩),
    paramProbPkt_walk]
  have ppl : v6PacketPayloadLength paramProbPkt = 56 := by decide +kernel
  simp only [paramProbPacket, Ipv6Tail.offset, ppl]

private theorem paramProbPkt_encodes (cfg : Ipv6Config) :
    Ipv6Encodes cfg paramProbPacket paramProbPkt := by
  refine ⟨paramProbPkt_valid cfg, by decide +kernel, paramProbPkt_meaning cfg,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (by decide +kernel : v6JumboField paramProbPkt = none) h
  · intro off h; cases h
  · intro e he; cases he
  · intro off h; cases h
  · intro off h; cases h
  · intro e he; cases he

private theorem paramProbPkt_addrs :
    BitVec.ofNat 128 (v6Src paramProbPkt) = routerGlobal ∧
    BitVec.ofNat 128 (v6Dst paramProbPkt) = hostGlobal := by
  constructor <;> decide +kernel

private theorem mcHbhArrival_not_forbidden :
    ¬ Icmp6ErrorForbidden (arr6 mcHbhArrival) true := by
  have upper : chainUpperAt (v6NextHeader mcHbhPkt) 40
      (slice mcHbhPkt 40 (v6ErrorInspectLength mcHbhPkt - 40)) = none := by
    decide +kernel
  unfold Icmp6ErrorForbidden carriesIcmp6ErrorOrRedirect
  simp only [arr6, mcHbhArrival, upper]
  rintro (⟨off, h, -⟩ | rest)
  · cases h
  · revert rest
    simp only [v6IsMulticast, v6MulticastScope, v6Loopback, Bool.false_eq_true, false_or]
    decide +kernel

theorem paramProbPkt_error6 :
    Error6 r3Cfg r3St0 mcHbhArrival (· = .headerError (.optionUnrecognized 42 2))
      (.error6 paramProbPkt) [(0, paramProbPkt)] := by
  refine ⟨.headerError (.optionUnrecognized 42 2), paramProbPkt, paramProbX, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Icmp6ErrorResponse
    have hex :
        decide ((2 : BitVec 8).toNat = 2 ∧
          optionAction (byteAt (arr6 mcHbhArrival).packet (42 : BitVec 32).toNat) = 2) = true := by
      decide +kernel
    dsimp only [paramProbX]
    rw [hex]
    dsimp only [arr6, mcHbhArrival]
    refine ⟨by decide +kernel, by decide +kernel, mcHbhArrival_not_forbidden,
      (fun h => by cases h), ⟨mcHbhPkt_hasError, ⟨mcHbhPkt, rfl⟩⟩,
      ⟨paramProbPacket, 40, paramProbPkt_encodes r3Cfg.v6, ?_, rfl, ?_, ?_⟩,
      by decide +kernel, ?_⟩
    · unfold Ipv6NodeMaySend
      have hpsrc : paramProbPacket.header.src = routerGlobal := by decide +kernel
      have hpdst : paramProbPacket.header.dst = hostGlobal := by decide +kernel
      rw [hpsrc, hpdst]
      refine ⟨Or.inl (Or.inl rfl), by decide +kernel, by unfold v6Unspecified; decide +kernel,
        by simp only [v6IsMulticast, v6MulticastScope]; decide +kernel,
        fun _ => ⟨by unfold v6Loopback; decide +kernel, by unfold v6Loopback; decide +kernel⟩⟩
    · rw [paramProbPkt_addrs.1, paramProbPkt_addrs.2]
      have hpbody : paramProbPacket.body = paramProbMsg := by decide +kernel
      rw [hpbody]
      refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (intro e; cases e <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;>
            decide +kernel)
        | (intro h; revert h; decide +kernel)
    · show Icmp6Quote (40 - 40) (mcHbhPkt.take (v6ErrorInspectLength mcHbhPkt)) mcHbhPkt
      exact ⟨by decide, by decide +kernel⟩
    · rw [paramProbPkt_addrs.1]
      have hdst : BitVec.ofNat 128 (v6Dst mcHbhPkt) = mcDst := by decide +kernel
      rw [hdst]
      refine ⟨by simp only [routerGlobal]; decide, by simp only [routerGlobal, v6IsMulticast]; decide,
        fun h => absurd h.2.2.2 (by simp only [mcDst, v6IsMulticast]; decide),
        fun _ => ⟨Or.inl rfl, id⟩⟩
  · unfold Sends6
    refine ⟨rfl, 0, ⟨1500, 4, none, ll0⟩, rfl, ?_, ?_, by decide +kernel, rfl⟩
    · have hll : v6IsLinkLocal (BitVec.ofNat 128 (v6Dst paramProbPkt)).toNat = false := by
        rw [paramProbPkt_addrs.2]; simp only [hostGlobal, v6IsLinkLocal]; decide
      rw [ite_eq_right_iff.mpr (by intro h; rw [hll] at h; cases h)]
      rw [paramProbPkt_addrs.2]
      decide
    · have hll : v6IsLinkLocal (BitVec.ofNat 128 (v6Dst paramProbPkt)).toNat = false := by
        rw [paramProbPkt_addrs.2]; simp only [hostGlobal, v6IsLinkLocal]; decide
      rw [ite_eq_right_iff.mpr (by intro h; rw [hll] at h; cases h)]
      left
      exact paramProbPkt_addrs.1
  · unfold RateAllows Conforms
    simp [r3St0, State.initial, r3Cfg]

theorem paramProbPkt_fits : Fits r3Cfg r3St0 [(0, paramProbPkt)] := by
  intro p hp pc hpc
  match p, hp with
  | 0, _ => simp only [r3Cfg, Config.port] at hpc; cases hpc; decide +kernel

theorem mcHbhPkt_not_bad_dst :
    ¬ ((BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = v6Unspecified ∨
       (BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = v6Loopback ∨
       (v6IsMulticast (BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = true ∧
        v6MulticastScope (BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = 0)) := by
  have hdst : BitVec.ofNat 128 (v6Dst mcHbhPkt) = mcDst := by decide +kernel
  rw [hdst]
  simp only [mcDst, v6Unspecified, v6Loopback, v6IsMulticast, v6MulticastScope]
  decide

end FictionetSpec.Router.AuditR3Witnesses

end

section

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

end FictionetSpec.Router.Satisfiable

end

section

namespace FictionetSpec.Router.DoNothing
open FictionetSpec.Ip FictionetSpec.Ip.RfcExamples FictionetSpec.Router.Satisfiable
/-- RFC 1812 5.2.1.2 and 5.2.4.3: every decision the rules allow for the
forwardable datagram `a1` forwards it, putting packets on storage. -/
theorem forwardable_must_forward (dec : Decision) (st' : State)
    (h : Arrives cfg st0 a1 dec st') : dec.fate = .forward ∧ dec.forwarded ≠ [] := by
  obtain ⟨-, -, -, -, ⟨p, wires, hd, hfwd⟩, -⟩ := h
  have b4 : (a1.octets ≠ [] ∧ v4Version a1.octets = 4) := by decide +kernel
  have notBad : ¬ Header4Discard (udp 64) := by
    rintro (hb | ⟨e, he, -⟩)
    · exact not_bad_of_valid udp_valid64 udp_passes64 (by decide +kernel)
        (by rw [udp64_meaning]; simp) hb
    · exact udp_valid64 e he
  -- the rules for `a1`, whatever the fate in them
  have rules : ∀ dec', Decides cfg st0 a1 dec' p wires →
      dec'.fate = .forward ∧ wires.length = 1 ∧ p < 2 := by
    intro dec' hdec
    unfold Decides at hdec
    simp only [b4, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hdec
    rcases hdec with ⟨-, hdis, -⟩ | ⟨-, d, hd, hcases⟩
    · exact absurd hdis notBad
    rw [show a1.octets = udp 64 from rfl, udp64_meaning] at hd
    cases hd
    rcases hcases with ⟨hloc, -⟩ | ⟨dst, sr, fr, hcl, hfw⟩ | ⟨hog, -⟩
    · exfalso
      rcases hloc with ⟨h, -⟩ | h | h | ⟨h, -⟩
      · exact absurd h (by simp only [udpMeaning, cfg]; decide)
      · exact absurd h (by simp only [udpMeaning, v4IsLimitedBroadcast]; decide)
      · exact absurd h (by simp only [udpMeaning, v4IsZeroBroadcast]; decide)
      · exact absurd h (by simp only [udpMeaning, v4IsMulticast]; decide)
    · rcases hcl with ⟨-, -, -, -, rfl, rfl, rfl⟩ | ⟨heq, -⟩
      · unfold Forward4 at hfw
        cases hf : dec'.fate with
        | forward =>
          rw [hf] at hfw
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, d', ⟨-, -, -, hhdr⟩, pc, hpc, hout⟩ := hfw
          refine ⟨rfl, ?_⟩
          have tl : d'.header.totalLength.toNat = 28 := by rw [hhdr]; rfl
          have mtu : 28 ≤ pc.mtu := by
            match p, hpc with
            | 0, hpc => simp only [cfg, Config.port] at hpc; cases hpc; decide
            | 1, hpc => simp only [cfg, Config.port] at hpc; cases hpc; decide
            | n + 2, hpc => simp [cfg, Config.port] at hpc
          have hp : p < 2 := by
            match p, hpc with
            | 0, _ => decide
            | 1, _ => decide
            | n + 2, hpc => simp [cfg, Config.port] at hpc
          rw [tl] at hout
          simp only [mtu, ↓reduceIte] at hout
          obtain ⟨w, rfl, -⟩ := hout
          exact ⟨rfl, hp⟩
        | deliver => rw [hf] at hfw; exact hfw.elim
        | discard why =>
          rw [hf] at hfw
          cases why with
          | header => exact absurd hfw.2.2.2.2.1 (by simp [TimestampOverflows, udpMeaning])
          | address =>
            rcases hfw with ⟨hg, -⟩ | ⟨hs, -⟩ | ⟨hgd, -⟩ | ⟨hm, -⟩
            · exact absurd hg (by decide)
            · exact absurd hs.1 (by simp [cfg, Switches.rfcDefaults])
            · exact absurd hgd (by simp only [udpMeaning, v4IsLimitedBroadcast, v4IsZeroBroadcast, v4IsMulticast]; decide)
            · have : ¬ Martian4 (udpMeaning 64 0x8e2b) (udpMeaning 64 0x8e2b).header.dst := by
                simp only [Martian4, udpMeaning, v4IsThisNetwork, v4IsLoopback,
                  v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]
                decide
              exact absurd hm.2 this
          | ttl => exact absurd hfw.2.2.2.2.1 (by simp only [Ipv4TtlExpires, udpMeaning]; decide)
          | noRoute => exact absurd hfw.2.2.2.2.1 (by decide)
          | sourceRoute =>
            rcases hfw.2.2.2.2 with ⟨hs, -⟩ | ⟨-, ⟨ptr, route, hm⟩, -⟩ | ⟨⟨⟨i, ptr, route, hsr⟩, -⟩, -⟩
            · exact absurd hs (by simp [cfg, Switches.rfcDefaults])
            · simp [udpMeaning] at hm
            · simp [firstSourceRoute, udpMeaning] at hsr
          | tooBig =>
            obtain ⟨-, -, -, -, -, -, -, -, -, -, hdf, -⟩ := hfw
            simp [udpMeaning] at hdf
          | congestion => exact hfw.elim
      · exact absurd heq (by simp only [udpMeaning, cfg]; decide)
    · exact absurd hog.1 (by simp only [udpMeaning, v4IsMulticast]; decide)
  rcases hd with ⟨-, hdec⟩ | ⟨-, hdec, -, -, pc, hpc, hfull⟩
  · obtain ⟨hf, hw, -⟩ := rules dec hdec
    refine ⟨hf, ?_⟩
    rw [hfwd]
    simp only [hf, ↓reduceIte]
    intro hnil
    rw [hnil] at hw
    cases hw
  · obtain ⟨-, hw, hp⟩ := rules _ hdec
    rw [hw] at hfull
    match p, hp, hpc with
    | 0, _, hpc =>
      simp only [cfg, Config.port] at hpc; cases hpc; exact absurd hfull (by decide)
    | 1, _, hpc =>
      simp only [cfg, Config.port] at hpc; cases hpc; exact absurd hfull (by decide)

end FictionetSpec.Router.DoNothing

end
