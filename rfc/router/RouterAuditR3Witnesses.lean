import RouterSpec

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

private theorem echoReqPkt_meaning (cfg : Ipv6Config) :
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

private theorem echoRepPkt_addrs :
    BitVec.ofNat 128 (v6Src echoRepPkt) = ll0 ∧
    BitVec.ofNat 128 (v6Dst echoRepPkt) = hostGlobal := by
  constructor <;> decide +kernel

private theorem echoReqPkt_addrs :
    BitVec.ofNat 128 (v6Src echoReqPkt) = hostGlobal ∧
    BitVec.ofNat 128 (v6Dst echoReqPkt) = ll0 := by
  constructor <;> decide +kernel

private theorem echoRepPkt_echoReplyFor :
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

private theorem echoRepPkt_sends6 :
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

private theorem echoRepPkt_fits : Fits r3Cfg r3St0 [(0, echoRepPkt)] := by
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

/-- **R3-C7 positive witness (`Arrives`):** the full router arrival step accepts the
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
        Or.inl (Or.inr ⟨⟨1500, 4, none, ll0⟩, by simp [r3Cfg], rfl⟩)⟩
  · intro p hp
    match p, hp with
    | 0, _ =>
      exact ⟨_, rfl, by simp [onPort, echoRepDec], by simp [onPort, echoRepDec], by decide +kernel⟩
  · intro p hp
    match p, hp with
    | 0, _ => decide +kernel

/-- **R3-C7 negative witness 1:** silently dropping the unicast Echo Request sent from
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

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def badLinkLocalCfg : Config :=
  { r3Cfg with address6 := BitVec.ofNat 128 (0xfe80 * 2 ^ 112 + 0x99) }

/-- **R3-C7 negative witness 2:** RFC 4291 §2.5.6 forbids using a link-local address
(`fe80::99`) as the router's global IPv6 address `cfg.address6`. -/
theorem r3_c7_link_local_address6_refused : ¬ badLinkLocalCfg.Valid := by
  intro hv
  exact absurd hv.address6_ok.2.2.2 (by simp only [badLinkLocalCfg, v6IsLinkLocal]; decide)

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

/-- **R3-C7 negative witness 3:** originating a packet with `src = pc.linkLocal6`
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

private theorem mcHbhPkt_transitErrors :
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

private theorem paramProbPkt_error6 :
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

private theorem paramProbPkt_fits : Fits r3Cfg r3St0 [(0, paramProbPkt)] := by
  intro p hp pc hpc
  match p, hp with
  | 0, _ => simp only [r3Cfg, Config.port] at hpc; cases hpc; decide +kernel

private theorem mcHbhPkt_not_bad_dst :
    ¬ ((BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = v6Unspecified ∨
       (BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = v6Loopback ∨
       (v6IsMulticast (BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = true ∧
        v6MulticastScope (BitVec.ofNat 128 (v6Dst mcHbhPkt)).toNat = 0)) := by
  have hdst : BitVec.ofNat 128 (v6Dst mcHbhPkt) = mcDst := by decide +kernel
  rw [hdst]
  simp only [mcDst, v6Unspecified, v6Loopback, v6IsMulticast, v6MulticastScope]
  decide

/-- **R3-M1 positive witness:** on a router with `inspectHopByHop = true`, a packet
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
  refine ⟨(fun h => by cases h), fun _ => ⟨Or.inr paramProbPkt_error6, (fun h => by cases h)⟩⟩

/-- **R3-M1 negative witness 1:** silently dropping that multicast packet with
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

/-- **R3-M1 negative witness 2:** silently dropping that multicast packet with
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
  have hnotSilent : ¬ Ipv6Error.AllowedReport (v6IsMulticast (v6Dst mcHbhArrival.octets))
      (.optionUnrecognized 42 2) .silent := by
    intro hs; cases hs
  have hmust := hrep.2 hnotSilent
  exact hmust.2 rfl ⟨.error6 paramProbPkt, [(0, paramProbPkt)], paramProbPkt_error6,
    paramProbPkt_fits⟩

end FictionetSpec.Router.AuditR3Witnesses
