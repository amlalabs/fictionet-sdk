import Link.Witnesses.Fixtures
import WirePrelude

section

namespace Link
namespace Eth
/-- A length frame whose LLC data is not RFC 1042's has no client here: a
different SSAP, for one. -/
example : snapClient ([170, 6, 3, 0, 0, 0, 8, 0] ++ List.replicate 20 0) = none := by decide
example : snapClient [170, 170, 3, 0, 0, 0, 8] = none := by decide

/-- IEEE 802.1Q-2014 figure 9-1: all PCP bits, DEI and priority tagging. -/
example : tciBytes { pcp := 7, dei := true, vid := 0 } = [0xF0, 0] := by decide

example : (tciOf 0xAF 0xFE).pcp.val = 5 ∧
    (tciOf 0xAF 0xFE).dei = false ∧ (tciOf 0xAF 0xFE).vid.val = 4094 := by decide

example : padAllowed 18 8 60 ∧ padAllowed 18 8 64 ∧ ¬ padAllowed 18 8 61 := by decide

example (t : Tci) : t.dropEligible false false = false := by
  simp [Tci.dropEligible]

example (r : Request) (b : Bytes) (t : Tci) (h : r.tag = some t)
    (bad : t.vid.val = reservedVid) : ¬ Encodes r b := by
  intro ok
  exact ok.2.2.2.2.2.1 t h bad

end Eth
namespace Arp
end Arp
namespace Nd

/-- RFC 2464 section 4's example: built-in address 34-56-78-9A-BC-DE gives
36-56-78-FF-FE-9A-BC-DE. -/
example : interfaceIdentifier #v[0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE] =
    #v[0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE] := by decide

example : linkLocalOf (interfaceIdentifier #v[0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE]) =
    #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE] := by decide

end Nd
namespace Examples
example : Arp.Encodes arpRequest requestWire :=
  ⟨by unfold Arp.WellFormed; decide, by decide⟩
example : Arp.decode requestWire = .ok arpRequest := by rfl
example : Arp.decode (requestWire ++ List.replicate 18 0) = .ok arpRequest := by rfl
example : Arp.Encodes arpReply replyWire :=
  ⟨by unfold Arp.WellFormed; decide, by decide⟩
example : Arp.decode replyWire = .ok arpReply := by rfl

example : Arp.decode (requestWire.take 27) = .error .truncated := by rfl

/-- RFC 826 broadcasts ARP requests; RFC 894/2464 preserve the type field. -/
example : Eth.header ⟨Eth.broadcast, xMac, none, .typed Eth.etherTypeArp requestWire⟩ =
    [255, 255, 255, 255, 255, 255, 2, 0, 0, 0, 0, 1, 8, 6] := by decide
example : Eth.decode (List.replicate 59 0) = .error .tooShort := by rfl
example : Eth.decode (xMac.toList ++ yMac.toList ++ [5, 221] ++ List.replicate 46 0) =
    .error .undefinedLengthType := by decide +kernel
example : Eth.decode (xMac.toList ++ yMac.toList ++ [0x81, 0, 0x0F, 0xFF, 8, 0]
    ++ List.replicate 42 0) = .error .reservedVid := by rfl

example : Nd.multicastMac Nd.allRouters = #v[0x33, 0x33, 0, 0, 0, 2] := by decide
example : Nd.parseOptions [1, 1, 2, 0, 0, 0, 0, 1] =
    .ok [⟨1, 1, xMac.toList⟩] := by
  simp [Nd.parseOptions, Nd.scanOptions, Nd.scanOptionsAux, xMac]
example : Nd.interpret ⟨1, 1, xMac.toList⟩ = .sourceLinkAddr xMac.toList := by decide
example : Nd.checksumFor rsIp rsWire = 0x7BB8 ∧
    Nd.checksumValid rsIp rsWire = true := by decide +kernel
example : Nd.commonBroken .routerSolicitation rsIp rsWire = [] := by decide +kernel
example : Nd.Valid router rsIp rsWire ⟨.rs, []⟩ := by
  refine ⟨?_, .routerSolicitation, rfl, ?_, ?_, ?_⟩
  · simp [Nd.Receiver.WellFormed, router]
  · decide +kernel
  · simp
  · simp [Nd.decodeFields, Nd.Kind.fixedLen, rsWire, Nd.parseOptions,
      Nd.scanOptions, Nd.scanOptionsAux, Nd.bodyOf]
example : Nd.broken host .routerSolicitation rsIp rsWire = [.hostReceivedRs] := by decide
example : Nd.Error.hopLimit ∈
    Nd.commonBroken .routerSolicitation { rsIp with hopLimit := 254 } rsWire := by decide
example : Nd.Error.checksum ∈
    Nd.commonBroken .routerSolicitation rsIp [133, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
example : Nd.Error.code ∈
    Nd.commonBroken .routerSolicitation rsIp [133, 1, 0, 0, 0, 0, 0, 0] := by decide +kernel
example : Nd.parseOptions [1, 0] = .error .zeroLength := by
  simp [Nd.parseOptions, Nd.scanOptions, Nd.scanOptionsAux]
example : Nd.parseOptions [1, 1, 2] = .error .truncated := by
  simp [Nd.parseOptions, Nd.scanOptions, Nd.scanOptionsAux]
example : Nd.Error.unspecifiedSourceWithSlla ∈
    Nd.commonBroken .routerSolicitation rsIp
      (rsWire ++ [1, 1, 2, 0, 0, 0, 0, 1]) := by decide +kernel

/-- RFC 4861 section 9 retains known options alongside unknown and repeated ones. -/
example : Nd.usedOptions ⟨.ra none false false 0 none none,
    [.mtu 1500, .unrecognized 250 [0, 0, 0, 0, 0, 0],
     .sourceLinkAddr xMac.toList, .mtu 1280, .targetLinkAddr yMac.toList]⟩ =
    [.mtu 1500, .sourceLinkAddr xMac.toList, .mtu 1280] := by decide
/-- RFC 4861 section 6.3.4 and RFC 4862 section 5.5.3 b): a host ignores a
link-local prefix option with the on-link flag, the Autonomous flag or
both; a router's processing is not a host's. -/
example : ∀ onLink autonomous : Bool,
    let p : Nd.PrefixInfo := ⟨64, onLink, autonomous, .infinity, .infinity,
      #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    Nd.mustIgnore host (.prefixInfo p) = (onLink || autonomous) ∧
    Nd.mayIgnore host (.prefixInfo p) = true ∧
    Nd.mustIgnore router (.prefixInfo p) = false := by decide

example : Nd.mustIgnore host (.mtu 1501) = true ∧
    Nd.mustIgnore { host with configuredMtu := some 1400 } (.mtu 1401) = true ∧
    Nd.mustIgnore host (.mtu 1280) = false := by decide

/-- Profile clause (`rfc/link/DEVIATIONS.md`): a link configured for 9000
octets accepts an RA MTU option of 2000 or 9000 (which RFC 2464's `mustIgnore`
rejects) and still ignores 9001 and values below 1280. -/
example :
    Nd.mustIgnore { host with configuredMtu := some 9000 } (.mtu 2000) = true ∧
    Nd.mustIgnoreConfigured { host with configuredMtu := some 9000 } (.mtu 2000) = false ∧
    Nd.mustIgnoreConfigured { host with configuredMtu := some 9000 } (.mtu 9000) = false ∧
    Nd.mustIgnoreConfigured { host with configuredMtu := some 9000 } (.mtu 9001) = true ∧
    Nd.mustIgnoreConfigured { host with configuredMtu := some 9000 } (.mtu 1279) = true ∧
    Nd.mustIgnoreConfigured host (.mtu 1501) = true ∧
    Nd.mustIgnoreConfigured { host with configuredMtu := some 1400 } (.mtu 1401) = true := by
  decide

example : Nd.Rejects host rsIp multicastTargetNs .targetMulticast := by
  refine ⟨?_, .neighborSolicitation, rfl, ?_⟩
  · simp [Nd.Receiver.WellFormed, host, router]
  · decide +kernel
example : Nd.Error.sourceNotLinkLocal ∈ Nd.commonBroken .routerAdvertisement rsIp
    ([134, 0, 0, 0] ++ List.replicate 12 0) := by decide +kernel
example : Nd.Error.solicitedToMulticast ∈
    Nd.commonBroken .neighborAdvertisement rsIp solicitedMulticastNa := by decide +kernel
example : Nd.Error.notFirstHop ∈ Nd.broken host .redirect rsIp redirectWire := by decide +kernel
example : Nd.Error.tooShort ∈
    Nd.commonBroken .neighborAdvertisement rsIp [136, 0, 0, 0] := by decide +kernel

/-- RFC 4861 sections 4.1 and 6.3.7: the solicitation to all-routers is one
the host may send. -/
example : Nd.Encodes soliciting .none .rs [] rsIp rsWire := by
  refine ⟨soliciting_wellFormed, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide +kernel, by simp, rfl, by decide, by decide, by decide, by decide, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · exact ⟨Or.inr ⟨by decide, by simp [soliciting]⟩, fun _ => rfl, rfl⟩

/-- RFC 8319 section 4: a 4000-second MaxRtrAdvInterval with a 12000-second
Router Lifetime, both above RFC 4861's old ceilings, is a valid
advertisement. -/
example : Nd.Encodes (advertiser 4000) .none (.ra (some 64) false false 12000 none none) []
    raIp raLong := by
  refine ⟨advertiser_wellFormed _, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    by simp only [Nd.fixedReservedZero, Nd.Body.kind]; decide, by decide +kernel, by simp, rfl,
    by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
    Or.inr ⟨by decide, by decide⟩, by simp, by simp, rfl⟩

/-- RFC 8319 section 4: 65535 seconds is allowed for both. -/
example : Nd.Encodes (advertiser 65535) .none (.ra (some 64) false false 65535 none none) []
    raIp raLongest := by
  refine ⟨advertiser_wellFormed _, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    by simp only [Nd.fixedReservedZero, Nd.Body.kind]; decide, by decide +kernel, by simp, rfl,
    by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
    Or.inr ⟨by decide, by decide⟩, by simp, by simp, rfl⟩

/-- A MinRtrAdvInterval of 2 seconds, or of more than three quarters of
MaxRtrAdvInterval, sends no advertisement. -/
example : ¬ Nd.Encodes { advertiser 600 with minRtrAdvInterval := 2 } .none
    (.ra (some 64) false false 1800 none none) [] raIp raLong :=
  fun h => absurd (ra_min_interval h).1 (by decide)
example : ¬ Nd.Encodes { advertiser 600 with minRtrAdvInterval := 451 } .none
    (.ra (some 64) false false 1800 none none) [] raIp raLong :=
  fun h => absurd (ra_min_interval h).2 (by decide)

example : ¬ Nd.Encodes (advertiser 65536) .none (.ra (some 64) false false 65535 none none) []
    raIp raLongest := fun h => absurd (ra_ceilings h).2.1 (by decide)

end Examples
example : ∃ f, (∀ limit enforce, Eth.decodeFor limit enforce requestFrameWireEx = .ok f)
    ∧ f.dst = Eth.broadcast ∧ Arp.ofFrame f = some (.ok Examples.arpRequest) :=
  ⟨⟨Eth.broadcast, Examples.xMac, none,
      .typed Eth.etherTypeArp (Examples.requestWire ++ List.replicate 18 0)⟩,
    fun limit enforce => by cases limit <;> cases enforce <;> decide +kernel, rfl, rfl⟩

end Link

end

section

namespace Link.Model
theorem sendable_of_encodes {r : Eth.Request} {b : Bytes} (h : Eth.Encodes r b) : sendable r = true := by
  obtain ⟨ind, size, llcLe, typedRange, noTpid, vidOk, -⟩ := h
  obtain ⟨dst, src, tag, body⟩ := r
  simp only [sendable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨ind, size⟩, ?_⟩, ?_⟩
  · cases body with
    | llc d => simpa using llcLe d rfl
    | typed et d =>
      obtain ⟨lo, hi⟩ := typedRange et d rfl
      simp only [lo, hi, and_self, decide_true, Bool.true_and, Bool.or_eq_true, bne_iff_ne]
      cases tag with
      | some t => simp
      | none => exact Or.inr fun e => noTpid rfl d (by rw [e])
  · cases tag with
    | some t => simpa using vidOk t rfl
    | none => rfl

theorem arpWellFormed_iff (p : Arp.Packet) : arpWellFormed p = true ↔ Arp.WellFormed p := by
  simp [arpWellFormed, Arp.WellFormed]

theorem ndReceive_receives {rx : Nd.Receiver} (hrx : rx.WellFormed) (ip : Nd.IpFields) (icmp : Bytes) :
    Nd.Receives rx ip icmp (ndReceive rx ip icmp) := by
  refine ⟨hrx, ?_⟩
  unfold ndReceive
  by_cases rr : rx.role = .router ∧ byteAt icmp 0 = Nd.Kind.redirect.type
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rr), ite_eq_left_of_eq_true _ _ (eq_true rr)]
    split
    · exact Or.inr ⟨by assumption, rfl⟩
    · exact Or.inl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false rr), ite_eq_right_of_eq_false _ _ (eq_false rr)]
  have noValid : (¬ ∃ m, Nd.Valid rx ip icmp m) → (¬ ∃ m, Nd.Valid rx ip icmp m) ∧ Nd.Outcome.discard = .discard :=
    fun h => ⟨h, rfl⟩
  split
  · rename_i hk
    exact Or.inl (noValid fun ⟨m, _, k, hk', _⟩ => by rw [hk] at hk'; cases hk')
  · rename_i k hk
    split
    · rename_i ok
      split
      · rename_i m hm
        refine Or.inr ⟨m, ⟨hrx, k, hk, ok.1, ok.2, hm⟩, Or.inl ⟨fun _ => false, fun _ e => absurd e (by simp), ?_⟩⟩
        simp
      · rename_i hm
        exact Or.inl (noValid fun ⟨m, _, k', hk', _, _, hm'⟩ => by
          rw [hk] at hk'; cases hk'; rw [hm] at hm'; cases hm')
    · rename_i bad
      exact Or.inl (noValid fun ⟨m, _, k', hk', hb, hr, _⟩ => by
        rw [hk] at hk'; cases hk'; exact bad ⟨hb, hr⟩)

/-- RFC 826's request goes out in a frame padded with zeros to the minimum
size that `Eth.Encodes` allows, and reading that frame back gives the
request. -/
theorem sends_arp_request :
    ∃ b, Eth.Encodes arpRequestFrame b ∧ b.length = Eth.minFrameNoFcs
      ∧ ∃ f, Eth.decode b = .ok f ∧ Arp.ofFrame f = some (.ok Examples.arpRequest) := by
  refine ⟨frame arpRequestFrame, (encodes_frame arpRequestFrame_sendable).1, by decide +kernel, ?_⟩
  obtain ⟨pad, -, dec⟩ := Eth.decode_of_encodes (encodes_frame arpRequestFrame_sendable).1
  refine ⟨Eth.received arpRequestFrame pad, dec, ?_⟩
  have wf : Arp.WellFormed Examples.arpRequest := by unfold Arp.WellFormed; decide
  have untagged : (Eth.received arpRequestFrame pad).tag = none := rfl
  simp only [Arp.ofFrame, Eth.Frame.NoVlan, untagged, reduceCtorEq, false_implies,
    implies_true, ↓reduceIte]
  rw [Eth.Frame.client_typed (data := Arp.bytes Examples.arpRequest ++ pad) rfl]
  simp only [ite_true, Arp.decode_bytes _ wf]

/-- That request behind a tag of VLAN number 0 and priority 5 is read as ARP; the
same request on VLAN 42 is not. The last part starts from the bytes on
the wire. -/
theorem reads_arp_behind_priority_tag :
    (Arp.ofFrame ⟨Eth.broadcast, arpRequestFrame.src, some (Eth.tciOf 0xA0 0),
        .typed Eth.etherTypeArp (Arp.bytes Examples.arpRequest)⟩ = some (.ok Examples.arpRequest))
    ∧ Arp.ofFrame ⟨Eth.broadcast, arpRequestFrame.src, some (Eth.tciOf 0 42),
        .typed Eth.etherTypeArp (Arp.bytes Examples.arpRequest)⟩ = none
    ∧ ∃ f, Eth.decodeFor .envelope false
        (Eth.broadcast.toList ++ arpRequestFrame.src.toList ++ [0x81, 0x00, 0xA0, 0x00, 0x08, 0x06]
          ++ Arp.bytes Examples.arpRequest ++ List.replicate 18 0) = .ok f
      ∧ Arp.ofFrame f = some (.ok Examples.arpRequest) := by
  refine ⟨by decide +kernel, by decide +kernel,
    ⟨Eth.broadcast, arpRequestFrame.src, some (Eth.tciOf 0xA0 0),
      .typed Eth.etherTypeArp (Arp.bytes Examples.arpRequest ++ List.replicate 18 0)⟩,
    by decide +kernel, by decide +kernel⟩

/-- What the octets of a frame carry: with no tag and behind a tag of VLAN number 0 and
priority 5, the request; on VLAN 42, on the reserved number, behind two tags, and with the
tag cut short, nothing. -/
theorem carries_arp_behind_priority_tag :
    let frame (tag : Bytes) : Bytes := Eth.broadcast.toList ++ arpRequestFrame.src.toList ++ tag ++ [0x08, 0x06]
      ++ Arp.bytes Examples.arpRequest
    Eth.carried (frame []) = some (Eth.etherTypeArp, Arp.bytes Examples.arpRequest)
    ∧ Eth.carried (frame [0x81, 0x00, 0xA0, 0x00]) = some (Eth.etherTypeArp, Arp.bytes Examples.arpRequest)
    ∧ Eth.carried (frame [0x81, 0x00, 0x00, 0x2A]) = none
    ∧ Eth.carried (frame [0x81, 0x00, 0x0F, 0xFF]) = none
    ∧ Eth.carried (frame [0x81, 0x00, 0x00, 0x00, 0x81, 0x00, 0x00, 0x00]) = none
    ∧ Eth.carried ((frame [0x81, 0x00, 0x00, 0x00]).take 17) = none := by
  decide +kernel

/-- `ndEncode` writes that solicitation, and a router reading it with
`ndReceive` acts on it. -/
theorem rs_exchange :
    ndEncode Examples.soliciting .none .rs [] Examples.rsIp = some Examples.rsWire
    ∧ ndReceive Examples.router Examples.rsIp Examples.rsWire = .accept .rs [] := by
  constructor
  · simp only [ndEncode]
    rw [← rs_encodes.eq_build, ite_eq_left_of_eq_true _ _ (eq_true rs_encodes)]
  · simp only [ndReceive]
    decide +kernel

/-! ## Discarding does not meet the receive rule -/

/-- A router must act on a valid Router Solicitation: discarding it is not an
outcome `Nd.Receives` allows (RFC 4861 sections 6.1.1 and 6.2.6). -/
theorem router_must_take_rs :
    ¬ Nd.Receives Examples.router Examples.rsIp Examples.rsWire .discard :=
  Nd.Receives.not_discard (rs_encodes.valid router_wellFormed rfl) (by decide) (by decide)

end Link.Model
namespace Link.HostModel
open Nd Nd.Host
/-- Positive: the unicast poll of Y is a request X may send. -/
theorem arp_poll_sent :
    Arp.EthPollEncodes station tableAfter Eth.etherTypeIPv4 Examples.yIp xPollsY pollFrame
      (Model.frame pollFrame) :=
  ⟨rfl, ⟨Examples.xIp, by simp [station], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by unfold Arp.WellFormed; decide,
    ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (Model.encodes_frame (by decide +kernel)).1⟩

/-- Negative: a poll goes only to the hardware address the table holds for
the target; to Z's address it is no poll. -/
theorem arp_poll_elsewhere_refused (w : Bytes) :
    ¬ Arp.EthPollEncodes station tableAfter Eth.etherTypeIPv4 Examples.yIp xPollsY
      { pollFrame with dst := zMac } w := by
  rintro ⟨-, -, -, ⟨e, he, -, -, -, -, hdst, -⟩, -⟩
  simp [tableAfter] at he; subst he
  exact absurd hdst (by decide)

/-- Negative: nor is a request for Z, whose pair the table does not hold, a
poll. -/
theorem arp_poll_unknown_refused (r : Eth.Request) (w : Bytes) :
    ¬ Arp.EthPollEncodes station tableAfter Eth.etherTypeIPv4 zIp xAsksZ r w := by
  rintro ⟨-, -, -, ⟨e, he, -, hs, -⟩, -⟩
  simp [tableAfter] at he; subst he; simp [zIp, Examples.yIp] at hs

/-- RFC 4861 section 7.2.4: a node that sends nothing does not answer Y. -/
theorem nd_must_answer :
    ¬ Answers false xMac (fun _ => false) (fun _ => false) [(2000, yLl, solicitedNode xLl, xLl)] [] := by
  rintro ⟨f, -, -⟩
  exact Fin.elim0 (f ⟨0, by decide⟩)

/-- IEEE 802.3 clause 4.2.4.1.1: a frame to Y is not X's, and goes nowhere. -/
theorem frame_to_other (data : Bytes) (out : Option (StackBoundary.IpInput Bytes))
    (h : Eth.HandsUp xRecognition ⟨yMac, zMac, none, .typed Eth.etherTypeIPv4 data⟩ out) :
    out = none :=
  h.unrecognized x_recognizes.2.2.2

end Link.HostModel

end
