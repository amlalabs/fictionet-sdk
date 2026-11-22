import RfcAcceptance
import UdpRfc
import UdpDatagram

/-! # RFC acceptance: UDP headers and datagrams

The top theorems of `protocols/udp` (`UdpRfc` for the header, `UdpDatagram`
for whole datagrams), each checked against the UDP spec (`rfc/udp`,
`UdpProtoSpec`), and the coverage of the spec's rules. Each mutant gives a
wrong answer that the spec rules out on one concrete header or datagram.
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

/-- The worked datagram of `UdpProtoSpec`: from 192.0.2.1 port 1234 to
198.51.100.2 port 53, Length 11, the data "abc", and its checksum 0x4A37,
computed there by hand from RFC 768. -/
def exBytes : List U8 :=
  [4#u8, 210#u8, 0#u8, 53#u8, 0#u8, 11#u8, 0x4A#u8, 0x37#u8, 97#u8, 98#u8, 99#u8]

/-- Eight octets of room for a header, then the data "abc". -/
def exBlank : List U8 := [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 97#u8, 98#u8, 99#u8]

/-- The worked datagram's addresses, translated. -/
def exNet : datagram.Addresses :=
  .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] rfl)
    (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8] rfl)

/-- The worked datagram's addresses, in the spec. -/
def exAddrs : Udp.IpAddrs := .v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl

/-- The receiver of the worked datagram: its addresses, a valid source. -/
def exRecv : Udp.RecvCtx := { addrs := exAddrs, sourceInvalid := false }

/-- The sender of the worked datagram, checksums on (the default). -/
def exSend : Udp.SendCtx := { addrs := exAddrs }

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

#rfc_acceptance UdpDatagram.read_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant datagram.read := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl exBytes)
    rw [Result.ok.injEq] at hr
    subst hr
    obtain ⟨-, hrej⟩ := hm
    have h' : Udp.parseHeader ((sl exBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) = none :=
      hrej ctx0
    revert h'
    decide +kernel)
  (pin := 14047928429711716782)

#rfc_acceptance UdpDatagram.computed_rfc
  (witness := ⟨exNet, exAddrs, ⟨by decide +kernel, by decide +kernel⟩, sl exBlank,
    by decide +kernel, trivial⟩)
  (mutant datagram.computed := fun _ _ => ok 0#u16)
  (refutes := fun claim => by
    obtain ⟨c, hc, hv⟩ := claim exNet exAddrs ⟨by decide +kernel, by decide +kernel⟩ (sl exBlank)
      (by decide +kernel)
    rw [Result.ok.injEq] at hc
    subst hc
    revert hv
    decide +kernel)
  (pin := 17605810632525509624)

#rfc_acceptance UdpDatagram.transmitted_rfc
  (witness := ⟨0#u16, trivial⟩)
  (mutant datagram.transmitted := fun c => ok c)
  (refutes := fun claim => by
    obtain ⟨x, hx, hv⟩ := claim 0#u16
    rw [Result.ok.injEq] at hx
    subst hx
    revert hv
    decide +kernel)
  (pin := 15669613384415851430)

#rfc_acceptance UdpDatagram.verify_rfc
  (witness := ⟨sl exBytes, exNet, exRecv, ⟨by decide +kernel, by decide +kernel⟩, trivial⟩)
  (mutant datagram.verify := fun _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl exBytes) exNet exRecv ⟨by decide +kernel, by decide +kernel⟩
    obtain ⟨r', hr', hm'⟩ := UdpDatagram.read_rfc (sl exBytes)
    rw [hr, Result.ok.injEq] at hr'
    cases hr'
    rcases r with d | e
    · obtain ⟨hp, -⟩ := hm'
      obtain ⟨b, hb, hiff, -⟩ := hm
      rw [Result.ok.injEq] at hb
      subst hb
      have hpe : Udp.parseHeader ((sl exBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) =
          some ⟨1234, 53, 11, 0x4A37⟩ := by decide +kernel
      rw [hpe, Option.some.injEq] at hp
      rw [← hp] at hiff
      have hm2 : Udp.ChecksumMatches exRecv
          ((sl exBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) ⟨1234, 53, 11, 0x4A37⟩ := by
        decide +kernel
      exact absurd (hiff.2 hm2) (by decide)
    · obtain ⟨hno, -⟩ := hm'
      exact hno ⟨⟨1234, 53, 11, 0x4A37⟩, by decide +kernel,
        by unfold Udp.LengthOk; decide +kernel⟩)
  (pin := 2587633947478527472)

#rfc_acceptance UdpDatagram.write_rfc
  (witness := ⟨exNet, exSend, ⟨by decide +kernel, by decide +kernel⟩, 1234#u16, 53#u16,
    .Computed, (fun h => by cases h), sl exBlank, trivial⟩)
  (mutant datagram.write := fun _ _ _ _ o => ok (true, o))
  (refutes := fun claim => by
    obtain ⟨w, o', hw, -, henc, -⟩ := claim exNet exSend ⟨by decide +kernel, by decide +kernel⟩
      1234#u16 53#u16 .Computed (fun h => by cases h) (sl exBlank)
    rw [Result.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨-, -, -, x, hx, -⟩ := henc rfl
    have h0 := congrArg List.head? hx
    have hd : (Udp.layout ⟨(1234#u16 : Std.U16).val, (53#u16 : Std.U16).val,
        ((sl exBlank).val.drop Udp.headerLen).map fun b : U8 => (⟨b.bv⟩ : UInt8)⟩ x).head? =
        (Udp.layout ⟨(1234#u16 : Std.U16).val, (53#u16 : Std.U16).val,
        ((sl exBlank).val.drop Udp.headerLen).map fun b : U8 => (⟨b.bv⟩ : UInt8)⟩ 0).head? := rfl
    rw [hd] at h0
    revert h0
    decide +kernel)
  (pin := 13744233496275639388)

/- The crate reads and writes the eight header octets (RFC 768 Format and
Fields, `UdpRfc`) and whole datagrams (`UdpDatagram`): the octets IP
delivered read as a header, the first Length octets and the data, the
checksum over the pseudo-header, and a datagram written with its checksum.
`engines/udp` does the rest of reception and sending through these. So:
`RejectAllowed` is not covered as a whole. Its header and length reasons
(`truncatedHeader`, `lengthBelowMinimum`, `lengthExceedsPayload`) are stated
by `read_rfc` and its `checksumMismatch` by `verify_rfc`. The others
(`zeroChecksumIPv6`, `zeroChecksumAddresses`, `noChecksumRefused`,
`invalidSource`) need the receive context: the ports enabled for a zero
checksum, the application's choice and IP's verdict on the source.
`EncodesRecommended` adds that the sender picks a nonzero source port, which
is the engine's choice. `pseudoHeader` and `zeroChecksumField` are stated
inside `computedChecksum`, and `layout` inside `Encodes`; the helper
constants `headerLen`, `be16` and `beBytes` are not rules. None of these is
counted apart. The receive and send rules over the IP context
(`AcceptAllowed`, `Receive`, the zero-checksum, tunnel, ICMP and
specific-destination rules, `MayOmitChecksum`) are host behavior in
`engines/udp`. -/
#rfc_coverage (spec := UdpProtoSpec)
  Udp.decodeHeader => UdpRfc.parse_rfc
  Udp.parseHeader => UdpRfc.read_rfc
  Udp.headerBytes => UdpRfc.write_rfc
  Udp.Header.Writable => UdpRfc.validate_rfc
  Udp.LengthOk => UdpDatagram.read_rfc
  Udp.datagramBytes => UdpDatagram.read_rfc
  Udp.datagramData => UdpDatagram.read_rfc
  Udp.computedChecksum => UdpDatagram.computed_rfc
  Udp.transmittedChecksum => UdpDatagram.transmitted_rfc
  Udp.ChecksumMatches => UdpDatagram.verify_rfc
  Udp.Encodes => UdpDatagram.write_rfc
  Udp.Datagram.Fits => UdpDatagram.write_rfc
  Udp.RejectAllowed => not covered
  Udp.EncodesRecommended => not covered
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
