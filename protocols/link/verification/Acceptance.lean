import RfcAcceptance
import LinkRfc

/-! # RFC acceptance: the link codecs

The top theorems of `protocols/link` (`LinkRfc`), each checked against
the link spec (`rfc/link`, `LinkProtoSpec`). Each mutant gives a wrong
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
  (pin := 9841529531344246740)

#rfc_acceptance LinkRfc.arp_encode_rfc
  (witness := ⟨arpEmpty, trivial⟩)
  (mutant arp.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h arpEmpty
    rw [ok.injEq] at ho
    subst ho
    exact hv _ ⟨by simp [Link.Arp.WellFormed, arpEmpty], rfl⟩)
  (pin := 16030064615967514000)

#rfc_acceptance LinkRfc.arp_encode_complete_rfc
  (witness := ⟨Link.Examples.arpRequest, _, ⟨arpRequest_wellFormed, rfl⟩, trivial⟩)
  (mutant arp.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, e, -, he, -⟩ := h Link.Examples.arpRequest _ ⟨arpRequest_wellFormed, rfl⟩
    simp at he)
  (pin := 14123237024275306800)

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
  (pin := 18161872659600886949)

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
  (pin := 7734638637389132314)

#rfc_acceptance LinkRfc.eth_encode_rfc
  (witness := ⟨ethEmpty, trivial⟩)
  (mutant ethernet.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h ethEmpty
    rw [ok.injEq] at ho
    subst ho
    exact hv _ (LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid))
  (pin := 16985035578051373040)

#rfc_acceptance LinkRfc.eth_encode_complete_rfc
  (witness := ⟨_, _, LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid, trivial⟩)
  (mutant ethernet.encode := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, e, b, -, he, -⟩ := h _ _ (LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid)
    simp at he)
  (pin := 6158597119780200626)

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
  (pin := 11633756828334300918)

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
  (pin := 8323804588065742093)

#rfc_acceptance LinkRfc.nd_put_option_rfc
  (witness := ⟨.Mtu 1280#u32, sl [], trivial⟩)
  (mutant ndp.PutOption.new := fun _ _ => ok (.Err .Type))
  (refutes := by
    intro h
    obtain ⟨r, hr, hm⟩ := h (.Mtu 1280#u32) (sl [])
    rw [ok.injEq] at hr
    subst hr
    exact hm)
  (pin := 17105557800892159136)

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
      ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
      core.option.Option.take] at hr
    subst hr
    obtain ⟨H, os, he, -⟩ := hm
    simp at he)
  (pin := 10154927275244001562)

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
      ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
      core.option.Option.take] at hr
    subst hr
    exact hm .hostReceivedRs ⟨rxU_wf, .routerSolicitation, rfl, by simp [Link.Nd.broken, rxU]⟩)
  (pin := 7957669208879888916)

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
  (pin := 9815006041121064314)

#rfc_acceptance LinkRfc.eth_decode_with_fcs_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant ethernet.decode_with_fcs := fun _ => ok (.Err (.Frame .TooShort)))
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h (sl (List.replicate 64 0#u8))
    rw [ok.injEq] at ho
    subst ho
    revert hv
    simp only [sl_val]
    decide +kernel)
  (pin := 17415102796432691367)

#rfc_acceptance LinkRfc.eth_receives_with_fcs_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant ethernet.decode_with_fcs := fun _ => ok (.Err (.Frame .TooShort)))
  (refutes := by
    intro h
    obtain ⟨out, ho, limit, enforce, hv⟩ := h (sl (List.replicate 64 0#u8))
    rw [ok.injEq] at ho
    subst ho
    revert hv
    simp only [sl_val]
    cases limit <;> cases enforce <;> decide +kernel)
  (pin := 13572049392939936464)

#rfc_acceptance LinkRfc.eth_encode_with_fcs_rfc
  (witness := ⟨ethEmpty, trivial⟩)
  (mutant ethernet.encode_with_fcs := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h ethEmpty
    rw [ok.injEq] at ho
    subst ho
    exact hv _ ⟨_, LinkEthEncode.canonical_encodes ethEmpty ethEmpty_valid, rfl⟩)
  (pin := 4529772706197585931)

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
  (pin := 357617625265652868)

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
  (pin := 18224581561783124568)

#rfc_coverage (spec := LinkProtoSpec)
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
  Link.Eth.Ipv4Encodes => LinkRfc.eth_encode_rfc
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
  Link.Nd.Encodes => not covered
  Link.Nd.EncodesInEthernet => not covered
  Link.Nd.EthFrameOk => not covered
  Link.Nd.Ipv6Encodes => not covered
  Link.Nd.Ipv6PacketMatches => not covered
  Link.Nd.NoLinkLocalPrefix => not covered
  Link.Nd.ProtectedRedirectMaximal => not covered
  Link.Nd.Receives => LinkRfc.nd_receive_rfc
  Link.Nd.ReceivesInEthernet => not covered
  Link.Nd.Recommended => not covered
  Link.Nd.RedirectQuote => not covered
  Link.Nd.Rejects => LinkRfc.nd_rejects_rfc
  Link.Nd.SameEnvelope => not covered
  Link.Nd.Valid => LinkRfc.nd_rejects_rfc
  Link.Nd.fixedReservedZero => LinkRfc.nd_fixed_emit_rfc
  Link.Nd.linkAddrOk => not covered
  Link.Nd.optionSenderOk => LinkRfc.nd_put_option_rfc
  Link.Nd.Receiver.WellFormed => not covered
  Link.Nd.Sender.WellFormed => not covered
  Link.Nd.Sender.assigned => not covered
  Link.Nd.Sender.dadInProgress => not covered
  Link.Nd.Sender.proxied => not covered

end LinkAcceptance
