import RfcAcceptance
import LinkRfc
import LinkRowLinkAddr
import LinkRowPrefix
import LinkRowRedirect

/-! # RFC acceptance: the link codecs

The top theorems of `crates/protocols/link` (`LinkRfc`), each checked against
the link wire spec (`rfc/link`, `LinkWireSpec`). Each mutant gives a wrong
answer that the spec rules out on one input: an empty ARP packet, a
60-octet frame of zeros, a request for an empty IPv4 frame, a prefix with
a bit after its length, an end of input that skips the checks of a
received ND message. See `core/verification/README.md`, "The RFC
acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_link

namespace LinkAcceptance

/-- A slice of the given octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

/-- An ARP request with empty addresses: 8 octets of fixed fields. -/
def arpEmpty : arp.Request := ⟨1#u16, 2048#u16, 1#u16, sl [], sl [], sl [], sl []⟩

theorem arpRequest_wellFormed : Link.Arp.WellFormed Link.Examples.arpRequest := by
  unfold Link.Arp.WellFormed
  decide

/-- A request for an IPv4 frame with no data, from an individual address. -/
def ethEmpty : ethernet.Request :=
  ⟨Array.repeat 6#usize 0#u8, Array.repeat 6#usize 0#u8, none, .Typed 2048#u16, sl []⟩

theorem ethEmpty_valid : LinkEthEncode.Valid ethEmpty := by
  unfold LinkEthEncode.Valid ethEmpty
  decide

/-- The 16 octets of the address 1. -/
theorem prefixOne :
    Link.Nd.ip6At ((Wire.beBytes 16 (1 : Nat)).map Link.ofWire) 0 ≠
      Link.Nd.maskPrefix (Link.Nd.ip6At ((Wire.beBytes 16 (1 : Nat)).map Link.ofWire) 0) 0 := by
  decide

/-- A prefix option with Prefix Length 0 and the prefix 1. -/
def prefixInfo : ndp.PrefixInformation := ⟨0#u8, false, false, 0#u32, 0#u32, 1#u128⟩

/-- The Router Solicitation from RFC 4861 sections 4.1 / 6.3.7 (unspecified
source, all-routers destination, hop limit 255). -/
def envRs : ndp.Envelope :=
  ⟨0#u128, ndp.ALL_ROUTERS, 255#u8, 0#usize, 0#usize, none⟩

theorem rs_dst_eq :
    Link.Examples.rsIp.dst =
      Link.Nd.ip6At ((Wire.beBytes 16 envRs.destination.val).map Link.ofWire) 0 := by
  unfold envRs ndp.ALL_ROUTERS
  decide

theorem rs_encodes_example :
    Link.Nd.Encodes Link.Examples.soliciting .none .rs [] Link.Examples.rsIp Link.Examples.rsWire := by
  refine ⟨Link.Examples.soliciting_wellFormed, by decide, by decide, by decide, by decide,
    by decide, ?_, by decide +kernel, by simp, rfl, by decide, by decide, by decide, by decide, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · exact ⟨Or.inr ⟨by decide, by simp [Link.Examples.soliciting]⟩, fun _ => rfl, rfl⟩


/-- A host with no addresses, as a receiver's methods answer. -/
def viewU : ndp.ReceiverView Unit :=
  ⟨fun _ => ok .Host, fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false,
    fun _ _ => ok none, fun _ => ok none⟩

/-- The same host, as the spec's receiver. -/
def rxU : Link.Nd.Receiver :=
  ⟨.host, fun _ => none, fun _ => false, fun _ => false, fun _ => false, none⟩

theorem rxU_wf : rxU.WellFormed :=
  ⟨fun _ h => by simp [rxU] at h, fun _ h => by simp [rxU] at h⟩

/-- An envelope from and to the unspecified address, hop limit 255. -/
def envU : ndp.Envelope := ⟨0#u128, 0#u128, 255#u8, 0#usize, 0#usize, none⟩

/-- The same envelope, as the spec's IPv6 fields. -/
def ipU : Link.Nd.IpFields :=
  { src := Link.Nd.ip6At ((Wire.beBytes 16 envU.source.val).map Link.ofWire) 0
    dst := Link.Nd.ip6At ((Wire.beBytes 16 envU.destination.val).map Link.ofWire) 0
    hopLimit := 255 }

/-- The mutant `end`: it skips every check and ends the message. -/
def endSkips {R : Type} (_ : ndp.ReceiverView R) (s : ndp.Message R) :
    Result (core.result.Result Unit ndp.Error × ndp.Message R) :=
  ok (.Ok (), { s with done := true, ended := true })

/-- The one octet 133, a Router Solicitation's type, through `byte` from
the start: the fixed header is open and the parser is not full. -/
theorem byte133 (sum : fictionet_codec.checksum.Internet) :
    ∃ t : ndp.Message Unit, ndp.Message.Insts.Fictionet_codecParseBytewise.byte viewU
        (LinkNdDriveHeader.init envU () sum) 133#u8 = ok t ∧ t.done = false ∧ t.out = none := by
  obtain ⟨sz, hs, hk⟩ := LinkNdDriveHeader.size_kind 133#u8
  have hk' : sz.val = 8 := by simpa [Link.Nd.kindOf, Link.Nd.Kind.fixedLen] using hk
  have hstart := LinkNdFixed.start_byte 133#u8 sz hs
  simp only [hk', show ¬ (8 : Nat) = 0 by decide, ↓reduceIte] at hstart
  obtain ⟨t, -, hb⟩ := LinkNdRun.byte_header viewU (LinkNdDriveHeader.init envU () sum) 133#u8 rxU
    (fun v _ => ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨none, rfl, rfl⟩⟩)
    rfl rfl rfl (by simp [LinkNdDriveHeader.init]) _ _ hstart
  exact ⟨_, hb, rfl, rfl⟩

#rfc_acceptance LinkRfc.arp_decode_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant arp.decode := fun _ => ok (.Err .Truncated))
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h (sl (List.replicate 8 0#u8))
    rw [ok.injEq] at ho
    subst ho
    revert hv
    simp only [sl_val]
    decide)
  (pin := 8881342795600545854)

#rfc_acceptance LinkRfc.arp_encode_rfc
  (witness := ⟨arpEmpty, trivial⟩)
  (mutant arp.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h arpEmpty
    rw [ok.injEq] at ho
    subst ho
    exact hv _ ⟨by simp [Link.Arp.WellFormed, arpEmpty], rfl⟩)
  (pin := 2481889521856519391)

#rfc_acceptance LinkRfc.arp_encode_complete_rfc
  (witness := ⟨Link.Examples.arpRequest, _, ⟨arpRequest_wellFormed, rfl⟩, trivial⟩)
  (mutant arp.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, e, -, he, -⟩ := h Link.Examples.arpRequest _ ⟨arpRequest_wellFormed, rfl⟩
    simp at he)
  (pin := 12885802074122418333)

#rfc_acceptance LinkRfc.eth_decode_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant ethernet.decode := fun _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h (sl (List.replicate 60 0#u8))
    rw [ok.injEq] at ho
    subst ho
    revert hv
    simp only [sl_val]
    decide)
  (pin := 342943332008228921)

#rfc_acceptance LinkRfc.eth_receives_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant ethernet.decode := fun _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨out, ho, limit, enforce, hv⟩ := h (sl (List.replicate 60 0#u8))
    rw [ok.injEq] at ho
    subst ho
    revert hv
    simp only [sl_val]
    cases limit <;> cases enforce <;> decide)
  (pin := 13442892220952231911)

#rfc_acceptance LinkRfc.eth_encode_rfc
  (witness := ⟨ethEmpty, trivial⟩)
  (mutant ethernet.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h ethEmpty
    rw [ok.injEq] at ho
    subst ho
    exact hv _ (LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid))
  (pin := 3305596742945158076)

#rfc_acceptance LinkRfc.eth_encode_complete_rfc
  (witness := ⟨_, _, LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid, trivial⟩)
  (mutant ethernet.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, e, b, -, he, -⟩ := h _ _ (LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid)
    simp at he)
  (pin := 9222863388153471740)

#rfc_acceptance LinkRfc.eth_decode_with_fcs_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant ethernet.decode_with_fcs := fun _ => ok (.Err (.Frame .TooShort)))
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h (sl (List.replicate 64 0#u8))
    rw [ok.injEq] at ho
    subst ho
    simp only [sl_val, Link.Eth.decodeWithFcs, Link.Eth.decodeWithFcsFor, List.length_map,
      List.length_replicate, Link.Eth.minFrameNoFcs, Link.Eth.FrameLimit.withoutFcs,
      List.length_take, show ¬ (64 : Nat) < 60 + 4 by omega, ↓reduceIte,
      show min (64 - 4) 64 = 60 by omega, show ¬ (True ∧ (60 : Nat) > 1996) by omega] at hv
    split_ifs at hv
    · cases hv
    · have hdec : Link.Eth.decodeFor .envelope true
          ((List.map Link.ofWire (List.replicate 64 0#u8)).take 60) ≠ .error .tooShort := by
        decide
      exact hdec hv.symm)
  (pin := 16469241489640126109)

#rfc_acceptance LinkRfc.eth_receives_with_fcs_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant ethernet.decode_with_fcs := fun _ => ok (.Err (.Frame .TooShort)))
  (refutes := by
    intro h
    obtain ⟨out, ho, limit, enforce, hv⟩ := h (sl (List.replicate 64 0#u8))
    rw [ok.injEq] at ho
    subst ho
    simp only [sl_val, Link.Eth.decodeWithFcsFor, List.length_map, List.length_replicate,
      Link.Eth.minFrameNoFcs, List.length_take] at hv
    have hle : ¬ (enforce = true ∧ 60 > limit.withoutFcs) := by
      cases limit <;> cases enforce <;> decide
    simp only [show ¬ (64 : Nat) < 60 + 4 by omega, ↓reduceIte,
      show min (64 - 4) 64 = 60 by omega, hle] at hv
    split_ifs at hv
    · cases hv
    · have hdec : Link.Eth.decodeFor limit enforce
          ((List.map Link.ofWire (List.replicate 64 0#u8)).take 60) ≠ .error .tooShort := by
        cases limit <;> cases enforce <;> decide
      exact hdec hv)
  (pin := 15335584354236458324)

#rfc_acceptance LinkRfc.eth_encode_with_fcs_rfc
  (witness := ⟨ethEmpty, trivial⟩)
  (mutant ethernet.encode_with_fcs := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h ethEmpty
    rw [ok.injEq] at ho
    subst ho
    exact hv _ ⟨_, LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid, rfl⟩)
  (pin := 6295738011447076614)

#rfc_acceptance LinkRfc.eth_encode_with_fcs_complete_rfc
  (witness := ⟨_, _, ⟨_, LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid, rfl⟩, trivial⟩)
  (mutant ethernet.encode_with_fcs := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, e, f, -, he, -⟩ :=
      h _ _ ⟨_, LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid, rfl⟩
    simp at he)
  (pin := 155118861083742876)

#rfc_acceptance LinkRfc.nd_received_prefix_rfc
  (witness := ⟨.RouterSolicitation, prefixInfo, by simp [prefixInfo], trivial⟩)
  (mutant ndp.received_option := fun _ o => ok (.Ok o))
  (refutes := by
    intro h
    obtain ⟨value, ho, hv⟩ := h .RouterSolicitation prefixInfo (by simp [prefixInfo])
    simp only [ok.injEq, core.result.Result.Ok.injEq, ndp.NdOption.PrefixInformation.injEq,
      prefixInfo, ndp.PrefixInformation.mk.injEq, true_and] at ho
    subst ho
    exact prefixOne hv)
  (pin := 5516981211060623758)

#rfc_acceptance LinkRfc.nd_fixed_emit_rfc
  (witness := ⟨.RouterSolicitation, 0#u16, sl (List.replicate 40 0#u8), .routerSolicitation, rfl,
    by simp [Link.Nd.Kind.fixedLen], trivial⟩)
  (mutant ndp.fixed.emit := fun _ _ room => ok (.Ok 8#usize, room))
  (refutes := by
    intro h
    obtain ⟨n, room', he, -, -, hk, -⟩ :=
      h .RouterSolicitation 0#u16 (sl (List.replicate 40 0#u8)) _ rfl
        (by simp [Link.Nd.Kind.fixedLen])
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    revert hk
    simp only [sl_val]
    decide)
  (pin := 14118197501991678952)

#rfc_acceptance LinkRfc.nd_put_option_rfc
  (witness := ⟨.Mtu 1280#u32, sl [], trivial⟩)
  (mutant ndp.PutOption.new := fun _ _ => ok (.Err .Type))
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h (.Mtu 1280#u32) (sl [])
    rw [ok.injEq] at hr
    subst hr
    exact hm)
  (pin := 3493639756775305033)

#rfc_acceptance LinkRfc.nd_receive_rfc
  (witness := ⟨Unit, viewU, (), rxU, rxU_wf, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => ⟨none, rfl, rfl⟩, ⟨none, rfl, rfl⟩, envU, ipU, rfl, rfl, rfl, rfl, rfl, [],
    by decide, trivial⟩)
  (mutant ndp.Message.Insts.Fictionet_codecParseParseEventError.end := endSkips)
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h viewU () rxU rxU_wf rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => ⟨none, rfl, rfl⟩) ⟨none, rfl, rfl⟩ envU ipU rfl rfl rfl rfl rfl [] (by decide)
    obtain ⟨sum, -, hrecv⟩ := LinkNdDriveHeader.receiving_spec viewU envU ()
    rw [hrecv] at hr
    simp [envU, LinkNdDriveHeader.init, endSkips,
      ndp.Message.Insts.Fictionet_codecParseParseEventError.next,
      core.option.Option.take] at hr
    subst hr
    obtain ⟨H, os, he, -⟩ := hm
    simp at he)
  (pin := 9101915053320945253)

#rfc_acceptance LinkRfc.nd_rejects_rfc
  (witness := ⟨Unit, viewU, (), rxU, rxU_wf, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => ⟨none, rfl, rfl⟩, ⟨none, rfl, rfl⟩, envU, ipU, rfl, rfl, rfl, rfl, rfl, [],
    by decide, trivial⟩)
  (mutant ndp.Message.Insts.Fictionet_codecParseParseEventError.end := endSkips)
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h viewU () rxU rxU_wf rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => ⟨none, rfl, rfl⟩) ⟨none, rfl, rfl⟩ envU ipU rfl rfl rfl rfl rfl [133#u8]
      (by decide)
    obtain ⟨sum, -, hrecv⟩ := LinkNdDriveHeader.receiving_spec viewU envU ()
    obtain ⟨t, hb, hd, ho⟩ := byte133 sum
    simp only [envU] at hb
    rw [hrecv] at hr
    simp [envU, hb, LinkNdRun.full_spec, hd, ho, endSkips,
      ndp.Message.Insts.Fictionet_codecParseParseEventError.next,
      core.option.Option.take] at hr
    subst hr
    exact hm .hostReceivedRs ⟨rxU_wf, .routerSolicitation, rfl, by simp [Link.Nd.broken, rxU]⟩)
  (pin := 7321159878287957737)

#rfc_acceptance LinkRfc.nd_put_message_rfc
  (witness := ⟨envRs, .RouterSolicitation, sl [], Link.Examples.rsIp, by decide, rs_dst_eq,
    rfl, rfl, rfl, trivial⟩)
  (mutant ndp.PutMessage.new := fun _ _ _ => ok (.Err .Type))
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h envRs .RouterSolicitation (sl []) Link.Examples.rsIp
      (by decide) rs_dst_eq rfl rfl rfl
    rw [ok.injEq] at hr
    subst hr
    exact hm (by decide) Link.Examples.soliciting .none [] Link.Examples.rsWire
      (by decide) rs_encodes_example)
  (pin := 14352102865538693380)

/-- Four zero octets. -/
def zeros4 : Slice U8 := sl (List.replicate 4 0#u8)

#rfc_acceptance LinkRfc.eth_fcs_rfc
  (witness := ⟨zeros4, by simp [zeros4], trivial⟩)
  (mutant ethernet.fcs := fun _ => ok (Std.Array.repeat 4#usize 0#u8))
  (refutes := by
    intro h
    obtain ⟨a, ha, hv⟩ := h zeros4 (by simp [zeros4])
    rw [ok.injEq] at ha
    subst ha
    revert hv
    simp only [zeros4, sl_val]
    decide +kernel)
  (pin := 11015706414108599083)

#rfc_acceptance LinkRfc.eth_encode_at_port_rfc
  (witness := ⟨ethEmpty, false, false, trivial⟩)
  (mutant ethernet.encode_at_port := fun _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h ethEmpty false false
    rw [ok.injEq] at ho
    subst ho
    exact hv _ _ ⟨rfl, rfl, rfl, rfl⟩
      ⟨LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid, fun t ht => by
        simp [ethEmpty, LinkEthEncode.requestOf] at ht⟩)
  (pin := 6202958298447994129)

/-- The octets of RFC 826's example request. -/
def arpOctets : Slice U8 :=
  sl ((Link.Arp.bytes Link.Examples.arpRequest).map Link.toWire) (by decide)

/-- The mutant `ethernet_request`: always to the broadcast address. -/
def alwaysBroadcast (s : Std.Array U8 6#usize) (_ : Option (Std.Array U8 6#usize))
    (p : Slice U8) : Result ethernet.Request :=
  ok ⟨arp.BROADCAST, s, none, .Typed arp.ETHER_TYPE, p⟩

#rfc_acceptance LinkRfc.arp_eth_frame_rfc
  (witness := ⟨Std.Array.repeat 6#usize 0#u8, none, sl [], trivial⟩)
  (mutant arp.ethernet_request := alwaysBroadcast)
  (refutes := by
    intro h
    obtain ⟨r, hr, -, hp⟩ := h (Std.Array.repeat 6#usize 0#u8) (some (Std.Array.repeat 6#usize 0#u8))
      arpOctets
    simp only [alwaysBroadcast, ok.injEq] at hr
    subst hr
    obtain ⟨-, -, hd⟩ := hp Link.Examples.arpRequest (by
      simp only [arpOctets, sl_val, List.map_map]
      simp [Function.comp_def])
    simp only [Option.map_some] at hd
    revert hd
    unfold arp.BROADCAST
    decide +kernel)
  (pin := 499087207830388313)

/-! ## One rule per theorem: the option encoder

Each theorem below states one rule of `rfc/link` over `PutOption::new`, on
every option (`LinkRowLinkAddr`, `LinkRowPrefix`, `LinkRowRedirect`). Each
mutant refuses every option, which the theorem rules out for an option
`PutOption::new` never refuses. -/

#rfc_acceptance LinkRows.nd_option_link_addr_rfc
  (witness := ⟨.Mtu 1280#u32, sl [], trivial⟩)
  (mutant ndp.PutOption.new := fun _ _ => ok (.Err .Type))
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h (.SourceLinkLayer (Std.Array.repeat 6#usize 0#u8)) (sl [])
    rw [ok.injEq] at hr
    subst hr
    exact hm)
  (pin := 4824713950468577544)

/-! The No Link-Local Prefix rule (`LinkRowPrefix`). -/

#rfc_acceptance LinkRows.nd_option_no_link_local_prefix_rfc
  (witness := ⟨.Mtu 1280#u32, sl [], trivial⟩)
  (mutant ndp.PutOption.new := fun _ _ => ok (.Err .Type))
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h (.Mtu 1280#u32) (sl [])
    rw [ok.injEq] at hr
    subst hr
    exact hm)
  (pin := 9793574011616577728)

/-! The Redirected Header quote rule (`LinkRowRedirect`). -/

#rfc_acceptance LinkRows.nd_option_redirect_quote_rfc
  (witness := ⟨.Mtu 1280#u32, sl [], trivial⟩)
  (mutant ndp.PutOption.new := fun _ _ => ok (.Err .Type))
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h (.Mtu 1280#u32) (sl [])
    rw [ok.injEq] at hr
    subst hr
    exact hm)
  (pin := 3392283370695127377)

/-! ## The rules no codec theorem covers, and why

Each rule below was read against its text in `rfc/link/LinkWireSpec.lean`.

On 2026-11-24 the link spec was split. The codec is responsible for the
rules of `LinkWireSpec`: each format alone (the Ethernet frame, the ARP
packet, the ND message with its options, given the IPv6 fields as input).
Eight rules that bound an ND message to the packet and frame around it, or
named the sender's choices, moved unchanged to `LinkWireSpec`, because the
link layer, not this crate, builds that envelope and makes those choices.
They are listed with the link layer's coverage
(`crates/layers/link/verification/acceptance/LayerLinkAcceptance.lean`), with the reasons this file gave
for them:
* `Link.Nd.EncodesInEthernet`, `Link.Nd.EthFrameOk`,
  `Link.Nd.Ipv6PacketMatches`: every NA, NS and RS the layer sends
  (`RfcFormLinkCalls` steps for answers, NUD and resolution NS, DAD NS and
  RS; `LinkLayerProgress.build_na_encodes`, `build_dadNs_encodes`,
  `build_ns_multicast_encodes`, `build_ns_unicast_encodes`).
* `Link.Nd.Ipv6Encodes`: IP's IPv6 sends (`RfcFormLinkCalls` `send6`;
  `LinkLayer/Top/Deps/` and `LinkLayer/Lemmas/Nd/Wire/Header.lean`).
* `Link.Nd.ReceivesInEthernet`: the form does not name it. It reads the
  same composition as `CarriesNd` (`Eth.Receives`, IPv6 type,
  `Ipv6PacketMatches`) with `Nd.Receives` over the host's view
  (`LinkLayer/Lemmas/Receive/`), which `link_meets_rfc` covers.
* `Link.Nd.Recommended`: the SHOULDs on which options and flags a message
  carries. They are the sender's choices (the codec takes the options it
  is given) and are not part of `Encodes`.
* `Link.Nd.ProtectedRedirectMaximal` and `Link.Nd.SameEnvelope` (a Redirect
  under ESP): no code sends what they are about. The layer is a host: it
  sends no Redirect (RFC 4861 section 8.3) and no RA, and nothing implements
  ESP.

Also in `LinkInterfaceSpec` (host/interface configuration views and
invariants used by `LinkWireSpec`, proved by `crates/layers/link` rather than this
codec):
* `Link.Nd.Sender.WellFormed` and `Link.Nd.Receiver.WellFormed`: conditions
  on the sending or receiving interface (its MTU, its MAC, the addresses it
  has assigned, proxies or is checking). The codec takes the interface as
  given as hypotheses of `nd_put_message_rfc`, `nd_receive_rfc` and
  `nd_rejects_rfc`, and the link layer proves its interface meets them
  (`LinkLayerNdWire.sender_wellFormed`,
  `LinkLayerReceive.view_receiver_calls`).
* `Link.Nd.Sender.assigned`, `Link.Nd.Sender.dadInProgress` and
  `Link.Nd.Sender.proxied`: address-state fields of `Link.Nd.Sender`. -/

#rfc_coverage (spec := Link.Spec.Wire, Link.Spec.Wire.NoVlan)
  Link.Arp.decode => LinkRfc.arp_decode_rfc
  Link.Arp.bytes => LinkRfc.arp_encode_rfc
  Link.Arp.WellFormed => LinkRfc.arp_encode_rfc
  Link.Arp.Encodes => LinkRfc.arp_encode_rfc
  Link.Eth.decode => LinkRfc.eth_decode_rfc
  Link.Eth.decodeFor => LinkRfc.eth_decode_rfc
  Link.Eth.padAllowed => LinkRfc.eth_decode_rfc
  Link.Eth.Receives => LinkRfc.eth_receives_rfc
  Link.Eth.Encodes => LinkRfc.eth_encode_rfc
  Link.Eth.padLengthOk => LinkRfc.eth_encode_rfc
  Link.Eth.ZeroPadded => LinkRfc.eth_encode_rfc
  Link.Eth.EncodesFor => LinkRfc.eth_encode_rfc
  Link.Eth.EncodesUpTo => not covered
  Link.Eth.Ipv4Encodes => LinkRfc.eth_encode_rfc
  Link.Eth.Ipv4EncodesUpTo => not covered
  Link.Nd.maskPrefix => LinkRfc.nd_receive_rfc
  Link.Nd.bodyOf => LinkRfc.nd_receive_rfc
  Link.Nd.kindOf => LinkRfc.nd_receive_rfc
  Link.Nd.interpret => LinkRfc.nd_put_option_rfc
  Link.Nd.RawOption.bytes => LinkRfc.nd_put_option_rfc
  Link.Arp.EthFrameFor => LinkRfc.arp_eth_frame_rfc
  Link.Eth.EncodesAtPort => LinkRfc.eth_encode_at_port_rfc
  Link.Eth.EncodesWithFcs => LinkRfc.eth_encode_with_fcs_rfc
  Link.Eth.ReceivesWithFcs => LinkRfc.eth_receives_with_fcs_rfc
  Link.Eth.decodeWithFcs => LinkRfc.eth_decode_with_fcs_rfc
  Link.Eth.decodeWithFcsFor => LinkRfc.eth_decode_with_fcs_rfc
  Link.Eth.crcBits => LinkRfc.eth_decode_with_fcs_rfc
  Link.Eth.fcsOctets => LinkRfc.eth_fcs_rfc
  Link.Nd.Encodes => LinkRfc.nd_put_message_rfc
  Link.Nd.EncodesUpTo => not covered
  Link.Nd.NoLinkLocalPrefix => LinkRows.nd_option_no_link_local_prefix_rfc
  Link.Nd.Receives => LinkRfc.nd_receive_rfc
  Link.Nd.ReceivesConfiguredFor => LinkRfc.nd_receive_rfc
  Link.Nd.RedirectQuote => LinkRows.nd_option_redirect_quote_rfc
  Link.Nd.Rejects => LinkRfc.nd_rejects_rfc
  Link.Nd.Valid => LinkRfc.nd_rejects_rfc
  Link.Nd.fixedReservedZero => LinkRfc.nd_fixed_emit_rfc
  Link.Nd.linkAddrOk => LinkRows.nd_option_link_addr_rfc
  Link.Nd.optionSenderOk => LinkRfc.nd_put_option_rfc

end LinkAcceptance
