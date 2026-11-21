import RfcAcceptance
import UdpRfc

/-! # RFC acceptance: the UDP header

The top theorems of `protocols/udp` (`UdpRfc`), each checked against the UDP
spec (`rfc/udp`, `UdpProtoSpec`), and the coverage of the spec's rules. Each
mutant gives a wrong answer that the spec rules out on one concrete header.
See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpAcceptance

/-- A slice of octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

/-- A big-endian 16-bit field of two octets. -/
def be (hi lo : U8) : fictionet_pz.byteorder.U16 := Std.Array.make 2#usize [hi, lo]

/-- The header of four zero fields, whose Length is below eight. -/
def zero : udp.Header := ⟨be 0#u8 0#u8, be 0#u8 0#u8, be 0#u8 0#u8, be 0#u8 0#u8⟩

/-- The header from port 1 to port 0 with Length eight and no checksum. -/
def eight : udp.Header := ⟨be 0#u8 1#u8, be 0#u8 0#u8, be 0#u8 8#u8, be 0#u8 0#u8⟩

/-- `eight`'s octets. -/
def eightBytes : List U8 := [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 8#u8, 0#u8, 0#u8]

/-- A receive context: IPv4 between two zero addresses, the source valid. -/
def ctx0 : Udp.RecvCtx := { addrs := .v4 [0, 0, 0, 0] [0, 0, 0, 0] rfl rfl, sourceInvalid := false }

#rfc_acceptance UdpRfc.parse_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant udp.Header.parse := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl eightBytes)
    rw [Result.ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 11891781656681581810)

#rfc_acceptance UdpRfc.parse_rejects_rfc
  (witness := ⟨sl [], ctx0, trivial⟩)
  (mutant udp.Header.parse := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl eightBytes) ctx0
    rw [Result.ok.injEq] at hr
    subst hr
    have hm' : Udp.parseHeader ((sl eightBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) = none :=
      hm
    revert hm'
    decide +kernel)
  (pin := 10828524472149042373)

#rfc_acceptance UdpRfc.read_rfc
  (witness := ⟨Std.Array.make 8#usize eightBytes rfl, [], trivial⟩)
  (mutant udp.Header.pz_read := fun _ => ok zero)
  (refutes := fun claim => by
    obtain ⟨h, hh, hp⟩ := claim (Std.Array.make 8#usize eightBytes rfl) []
    rw [Result.ok.injEq] at hh
    subst hh
    revert hp
    decide +kernel)
  (pin := 6418943146046217900)

#rfc_acceptance UdpRfc.write_rfc
  (witness := ⟨eight, trivial⟩)
  (mutant udp.Header.pz_write := fun _ => ok (Std.Array.make 8#usize (List.replicate 8 0#u8)))
  (refutes := fun claim => by
    obtain ⟨a, ha, hm⟩ := claim eight
    rw [Result.ok.injEq] at ha
    subst ha
    revert hm
    decide +kernel)
  (pin := 14020298588795383781)

#rfc_acceptance UdpRfc.encode_rfc
  (witness := ⟨0#u16, 0#u16, 8#u16, 0#u16, [], by decide, trivial⟩)
  (mutant udp.Header.new := fun _ _ _ _ => ok zero)
  (refutes := fun claim => by
    obtain ⟨h, a, hh, ha, hm, -⟩ := claim 1#u16 0#u16 8#u16 0#u16 [] (by decide)
    rw [Result.ok.injEq] at hh
    subst hh
    rw [udp.Header.pz_write_eq, Result.ok.injEq] at ha
    subst ha
    revert hm
    decide +kernel)
  (pin := 15561674659459960967)

#rfc_acceptance UdpRfc.validate_rfc
  (witness := ⟨zero, trivial⟩)
  (mutant udp.Header.validate := fun _ => ok (.Ok ()))
  (refutes := fun claim => by
    obtain ⟨r, hr, hiff⟩ := claim zero
    rw [Result.ok.injEq] at hr
    subst hr
    have h8 := (hiff.1 rfl).2.2.1
    revert h8
    decide +kernel)
  (pin := 7091897751214655803)

#rfc_acceptance UdpRfc.round_trip_rfc
  (witness := ⟨eight, by unfold Udp.Header.Writable; decide +kernel,
    udp.Header.toBytes eight, udp.Header.pz_write_eq eight, sl eightBytes, by decide +kernel,
    trivial⟩)
  (mutant udp.Header.parse := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨rest, hp, -⟩ := claim eight (by unfold Udp.Header.Writable; decide +kernel)
      (udp.Header.toBytes eight) (udp.Header.pz_write_eq eight) (sl eightBytes) (by decide +kernel)
    simp at hp)
  (pin := 788251132080808154)

/- The crate reads and writes the eight header octets (RFC 768 Format and
Fields); `engines/udp` does the rest of reception and sending. So:
`RejectAllowed` is covered for the two reasons the header gives
(`truncatedHeader`, `lengthBelowMinimum`); the others need the payload length,
the checksum or the IP context. The crate has no code for Length against the
octets IP delivered or for the data octets (`LengthOk`, `datagramBytes`,
`datagramData`), nor for the checksum (`pseudoHeader`, `zeroChecksumField`,
`computedChecksum`, `transmittedChecksum`, `ChecksumMatches`: the caller gives
`Header::new` its Checksum field), nor a datagram writer (`Encodes`,
`EncodesRecommended`, `Datagram.Fits`: the caller gives `Header::new` its
Length). The receive and send rules over the IP context (`AcceptAllowed`,
`Receive`, the zero-checksum, tunnel, ICMP and specific-destination rules) are
host behavior in `engines/udp`. -/
#rfc_coverage (spec := UdpProtoSpec)
  Udp.decodeHeader => UdpRfc.parse_rfc
  Udp.headerLen => UdpRfc.parse_rfc
  Udp.RejectAllowed => UdpRfc.parse_rejects_rfc
  Udp.parseHeader => UdpRfc.read_rfc
  Udp.be16 => UdpRfc.read_rfc
  Udp.headerBytes => UdpRfc.write_rfc
  Udp.beBytes => UdpRfc.write_rfc
  Udp.layout => UdpRfc.encode_rfc
  Udp.Header.Writable => UdpRfc.validate_rfc
  Udp.LengthOk => not covered
  Udp.datagramBytes => not covered
  Udp.datagramData => not covered
  Udp.pseudoHeader => not covered
  Udp.zeroChecksumField => not covered
  Udp.computedChecksum => not covered
  Udp.transmittedChecksum => not covered
  Udp.ChecksumMatches => not covered
  Udp.Encodes => not covered
  Udp.EncodesRecommended => not covered
  Udp.Datagram.Fits => not covered
  Udp.AcceptAllowed => not covered
  Udp.Receive => not covered
  Udp.ReceiveRecommended => not covered
  Udp.ZeroChecksumPermitted => not covered
  Udp.ZeroChecksumAddressesValid => not covered
  Udp.ZeroChecksumError => not covered
  Udp.SpecificDestinationValid => not covered
  Udp.IpDelivery => not covered
  Udp.MayOmitChecksum => not covered
  Udp.TunnelEnabled => not covered
  Udp.TunnelRequirements => not covered
  Udp.TunnelRecommendations => not covered
  Udp.IcmpQuote.Originated => not covered
  Udp.IcmpActAllowed => not covered

end UdpAcceptance
