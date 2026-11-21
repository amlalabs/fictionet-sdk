import RfcAcceptance
import LinkRfc

/-! # RFC acceptance: the link codecs

The top theorems of `protocols/link` (`LinkRfc`), each checked against
the link spec (`rfc/link`, `LinkProtoSpec`). Each mutant gives a wrong
answer that the spec rules out on one input: an empty ARP packet, a
60-octet frame of zeros, a request for an empty IPv4 frame, a prefix with
a bit after its length. See `core/verification/README.md`, "The RFC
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
  (pin := 1805341992576842729)

#rfc_coverage (spec := LinkProtoSpec)
  Link.Arp.decode => LinkRfc.arp_decode_rfc
  Link.Arp.bytes => LinkRfc.arp_encode_rfc
  Link.Arp.WellFormed => LinkRfc.arp_encode_rfc
  Link.Arp.Encodes => LinkRfc.arp_encode_rfc
  Link.Arp.Encodes => LinkRfc.arp_encode_complete_rfc
  Link.Eth.decode => LinkRfc.eth_decode_rfc
  Link.Eth.decodeFor => LinkRfc.eth_decode_rfc
  Link.Eth.padAllowed => LinkRfc.eth_decode_rfc
  Link.Eth.Receives => LinkRfc.eth_receives_rfc
  Link.Eth.Encodes => LinkRfc.eth_encode_rfc
  Link.Eth.Encodes => LinkRfc.eth_encode_complete_rfc
  Link.Eth.padLengthOk => LinkRfc.eth_encode_rfc
  Link.Eth.ZeroPadded => LinkRfc.eth_encode_rfc
  Link.Eth.EncodesFor => LinkRfc.eth_encode_rfc
  Link.Eth.Ipv4Encodes => LinkRfc.eth_encode_rfc
  Link.Nd.maskPrefix => LinkRfc.nd_received_prefix_rfc
  Link.Nd.bodyOf => LinkRfc.nd_fixed_emit_rfc
  Link.Nd.kindOf => LinkRfc.nd_fixed_emit_rfc
  Link.Nd.interpret => LinkRfc.nd_put_option_rfc
  Link.Nd.RawOption.bytes => LinkRfc.nd_put_option_rfc
  Link.Arp.EthFrameFor => not covered
  Link.Eth.EncodesAtPort => not covered
  Link.Eth.EncodesWithFcs => not covered
  Link.Eth.ReceivesWithFcs => not covered
  Link.Nd.Encodes => not covered
  Link.Nd.EncodesInEthernet => not covered
  Link.Nd.EthFrameOk => not covered
  Link.Nd.Ipv6Encodes => not covered
  Link.Nd.Ipv6PacketMatches => not covered
  Link.Nd.NoLinkLocalPrefix => not covered
  Link.Nd.ProtectedRedirectMaximal => not covered
  Link.Nd.Receives => not covered
  Link.Nd.ReceivesInEthernet => not covered
  Link.Nd.Recommended => not covered
  Link.Nd.RedirectQuote => not covered
  Link.Nd.Rejects => not covered
  Link.Nd.SameEnvelope => not covered
  Link.Nd.Valid => not covered
  Link.Nd.fixedReservedZero => LinkRfc.nd_fixed_emit_rfc
  Link.Nd.linkAddrOk => not covered
  Link.Nd.optionSenderOk => LinkRfc.nd_put_option_rfc
  Link.Nd.Receiver.WellFormed => not covered
  Link.Nd.Sender.WellFormed => not covered
  Link.Nd.Sender.assigned => not covered
  Link.Nd.Sender.dadInProgress => not covered
  Link.Nd.Sender.proxied => not covered

end LinkAcceptance
