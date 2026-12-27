import QuicProofs.Effect.PacketRead

/-! # QUIC packets against the QUIC RFC spec

`Packet::read` (`src/quic.rs`) stated against the QUIC RFC spec (`rfc/quic`,
`QuicProtoSpec`) directly. The packets it reads have their protection
removed already, so each is the spec's header-unprotected image of a packet
(`QuicSpec.PacketImage`, RFC 9000 section 17, RFC 9001 section 5.4.2). A
translated octet is the spec octet with the same bits (`octs`); the octets
of a span `sp` of the input are `span bytes sp`. Both are notations and leave
no constant behind.

* `packet_read_rfc`: the octets `Packet::read` takes from the front of a
  datagram are the image of the spec packet whose fields are the translated
  packet's: a Version Negotiation packet and its versions (17.2.1), Initial
  with its token, 0-RTT and Handshake packets with their Length, packet
  number and payload (17.2.2 to 17.2.4, Figures 15 to 17, a payload of at
  least one octet), a Retry packet with its token and 16-octet tag (17.2.5),
  and a 1-RTT packet with the receiver's connection ID length (17.3.1). A
  long header of any other version is a long header as RFC 8999 5.1 and
  `QuicSpec.LongPrefix` define it. The Reserved Bits it accepts are zero
  (17.2, 17.3.1) and the connection IDs of versions 1 and 2 at most 20
  octets. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicPacketRfc

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-- RFC 9000 section 17: `Packet::read` takes the image of one packet from
the front of the datagram, the spec packet of the translated one. -/
theorem packet_read_rfc (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (p, n) => n.val ≤ bytes.length ∧
          match p with
          | .VersionNegotiation unused header versions => header.version.val = 0 ∧
              ∃ vs : List Nat, vs.length = versions.count.val ∧
                QuicSpec.PacketImage cidLen.val (.versionNegotiation unused.val
                  (span bytes header.dcid) (span bytes header.scid) vs)
                  (octs (bytes.val.take n.val)) 0
          | .OtherVersion bits header data => header.version.val ≠ 0 ∧
              header.version.val ≠ 1 ∧ header.version.val ≠ 0x6b3343cf ∧ bits.val < 128 ∧
              QuicSpec.LongPrefix (octs (bytes.val.take n.val)) header.version.val
                (span bytes header.dcid) (span bytes header.scid) (span bytes data)
          | .Retry unused header token tag => ∃ v : QuicSpec.Version,
              v.wire = header.version.val ∧
              QuicSpec.PacketImage cidLen.val (.retry v unused.val (span bytes header.dcid)
                (span bytes header.scid) (span bytes token) (span bytes tag))
                (octs (bytes.val.take n.val)) 0
          | .Initial header token _ number payload => ∃ v : QuicSpec.Version,
              v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen.val
                (.initial v 0 (span bytes header.dcid) (span bytes header.scid)
                  (span bytes token.data) number.len.val number.value.val (span bytes payload))
                (octs (bytes.val.take n.val)) pnOff
          | .ZeroRtt header _ number payload => ∃ v : QuicSpec.Version,
              v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen.val
                (.zeroRtt v 0 (span bytes header.dcid) (span bytes header.scid)
                  number.len.val number.value.val (span bytes payload))
                (octs (bytes.val.take n.val)) pnOff
          | .Handshake header _ number payload => ∃ v : QuicSpec.Version,
              v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen.val
                (.handshake v 0 (span bytes header.dcid) (span bytes header.scid)
                  number.len.val number.value.val (span bytes payload))
                (octs (bytes.val.take n.val)) pnOff
          | .Short spin kp dcid number payload => ∃ pnOff, QuicSpec.PacketImage cidLen.val
              (.oneRtt spin 0 kp (span bytes dcid) number.len.val number.value.val
                (span bytes payload))
              (octs (bytes.val.take n.val)) pnOff
      | .Err _ => True ⦄ := by
  apply spec_mono (QuicPacketFacts.packet_took bytes cidLen)
  rintro res hres
  rcases res with ⟨p, n⟩ | e
  · obtain ⟨hle, -, hm⟩ := hres
    refine ⟨hle, ?_⟩
    cases p with
    | OtherVersion bits header data =>
      refine ⟨hm.ver_ne_zero, fun e => hm.not_known (Or.inl e), ?_⟩
      exact ⟨fun e => hm.not_known (Or.inr e), hm.bits_lt, hm.prefix_ok⟩
    | _ => exact hm
  · trivial

end QuicPacketRfc
