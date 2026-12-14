import Quic.Spec.Core.Frames

section

namespace QuicSpec

/-! ## Packets (RFC 9000 section 17)

`Packet` is a packet with header protection removed: the first byte's
protected bits and the Packet Number are in the clear. The payload is the
protected (encrypted) Packet Payload; its plaintext is a frame sequence. -/

/- RFC 9000 §12, verbatim:

   QUIC endpoints communicate by exchanging packets.  Packets have
   confidentiality and integrity protection; see Section 12.1.  Packets
   are carried in UDP datagrams; see Section 12.2.
-/
inductive Packet
  /-- 17.2.1. `unused` is the 7 bits after Header Form (any value; clients
  MUST ignore it). -/
  | versionNegotiation (unused : Nat) (dcid scid : Bytes) (versions : List Nat)
  /-- 17.2.2. -/
  | initial (v : Version) (reserved : Nat) (dcid scid token : Bytes) (pnLen pn : Nat) (payload : Bytes)
  /-- 17.2.3. -/
  | zeroRtt (v : Version) (reserved : Nat) (dcid scid : Bytes) (pnLen pn : Nat) (payload : Bytes)
  /-- 17.2.4. -/
  | handshake (v : Version) (reserved : Nat) (dcid scid : Bytes) (pnLen pn : Nat) (payload : Bytes)
  /-- 17.2.5. `unused` is the low 4 bits (any value; clients MUST ignore). -/
  | retry (v : Version) (unused : Nat) (dcid scid token tag : Bytes)
  /-- 17.3.1. -/
  | oneRtt (spin : Bool) (reserved : Nat) (keyPhase : Bool) (dcid : Bytes) (pnLen pn : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/- RFC 9000 §12.4, verbatim:

   The "Pkts" column in Table 3 lists the types of packets that each
   frame type could appear in, indicated by the following characters:

   I:   Initial (Section 17.2.2)

   H:   Handshake (Section 17.2.4)

   0:   0-RTT (Section 17.2.3)

   1:   1-RTT (Section 17.3.1)
   ih:  Only a CONNECTION_CLOSE frame of type 0x1c can appear in Initial
        or Handshake packets.
-/
def Packet.packetType? : Packet → Option PacketType
  | .initial .. => some .initial
  | .zeroRtt .. => some .zeroRtt
  | .handshake .. => some .handshake
  | .oneRtt .. => some .oneRtt
  | _ => none

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Destination Connection ID Length:  The byte following the version
      contains the length in bytes of the Destination Connection ID
      field that follows it.  This length is encoded as an 8-bit
      unsigned integer.  In QUIC version 1, this value MUST NOT exceed
      20 bytes.  Endpoints that receive a version 1 long header with a
      value larger than 20 MUST drop the packet.  In order to properly
      form a Version Negotiation packet, servers SHOULD be able to read
      longer connection IDs from other QUIC versions.
-/
/- RFC 9000 §17.3.1, verbatim:

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),
     Key Phase (1),
     Packet Number Length (2),
     Destination Connection ID (0..160),
     Packet Number (8..32),
     Packet Payload (8..),
   }

   Destination Connection ID:  The Destination Connection ID is a
      connection ID that is chosen by the intended recipient of the
      packet.  See Section 5.1 for more details.
-/
def Packet.dcid : Packet → Bytes
  | .versionNegotiation _ d _ _ | .initial _ _ d _ _ _ _ _ | .zeroRtt _ _ d _ _ _ _
  | .handshake _ _ d _ _ _ _ | .retry _ _ d _ _ _ | .oneRtt _ _ _ d _ _ _ => d

/- RFC 9000 §17.2, verbatim:

   Reserved Bits:  Two bits (those with a mask of 0x0c) of byte 0 are
      reserved across multiple packet types.  These bits are protected
      using header protection; see Section 5.4 of [QUIC-TLS].  The value
      included prior to protection MUST be set to 0.  An endpoint MUST
      treat receipt of a packet that has a non-zero value for these bits
      after removing both packet and header protection as a connection
      error of type PROTOCOL_VIOLATION.  Discarding such a packet after
      only removing header protection can expose the endpoint to
      attacks; see Section 9.5 of [QUIC-TLS].
-/
/- RFC 9000 §17.3.1, verbatim:

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),
     Key Phase (1),
     Packet Number Length (2),
     Destination Connection ID (0..160),
     Packet Number (8..32),
     Packet Payload (8..),
   }

   Reserved Bits:  The next two bits (those with a mask of 0x18) of byte
      0 are reserved.  These bits are protected using header protection;
      see Section 5.4 of [QUIC-TLS].  The value included prior to
      protection MUST be set to 0.  An endpoint MUST treat receipt of a
      packet that has a non-zero value for these bits, after removing
      both packet and header protection, as a connection error of type
      PROTOCOL_VIOLATION.  Discarding such a packet after only removing
      header protection can expose the endpoint to attacks; see
      Section 9.5 of [QUIC-TLS].
-/
def Packet.reserved? : Packet → Option Nat
  | .initial _ r .. | .zeroRtt _ r .. | .handshake _ r .. | .oneRtt _ r .. => some r
  | _ => none

/- RFC 9369 §3.3.1, verbatim:

   The salt used to derive Initial keys in Section 5.2 of [QUIC-TLS]
   changes to:

   initial_salt = 0x0dede3def700a6db819381be6e269dcbf9bd2ed9

   This is the first 20 bytes of the sha256sum of "QUICv2 salt".
-/
/- RFC 9369 §4.1, verbatim:

   Both endpoints MUST send Handshake and 1-RTT packets using the
   negotiated version.  An endpoint MUST drop packets using any other
   version.  Endpoints have no need to generate the keying material that
   would allow them to decrypt or authenticate such packets.

   The client MUST NOT send 0-RTT packets using the negotiated version,
   even after processing a packet of that version from the server.
   Servers can accept 0-RTT and then process 0-RTT packets from the
   original version.
-/
/-- RFC 9369 3.3 and 4.1: long headers identify their key version; 1-RTT
uses the negotiated version. Different Initial versions use different keys. -/
def Packet.keyVersion (negotiated : Version) : Packet → Version
  | .initial v .. | .zeroRtt v .. | .handshake v .. | .retry v .. => v
  | _ => negotiated

/- RFC 9000 §17.2, verbatim:

   Destination Connection ID Length:  The byte following the version
      contains the length in bytes of the Destination Connection ID
      field that follows it.  This length is encoded as an 8-bit
      unsigned integer.  In QUIC version 1, this value MUST NOT exceed
      20 bytes.  Endpoints that receive a version 1 long header with a
      value larger than 20 MUST drop the packet.  In order to properly
      form a Version Negotiation packet, servers SHOULD be able to read
      longer connection IDs from other QUIC versions.

   Source Connection ID Length:  The byte following the Destination
      Connection ID contains the length in bytes of the Source
      Connection ID field that follows it.  This length is encoded as an
      8-bit unsigned integer.  In QUIC version 1, this value MUST NOT
      exceed 20 bytes.  Endpoints that receive a version 1 long header
      with a value larger than 20 MUST drop the packet.  In order to
      properly form a Version Negotiation packet, servers SHOULD be able
      to read longer connection IDs from other QUIC versions.
-/
/-- The fields shared by long header packets with a packet number:
17.2 byte 0 is Header Form 1, Fixed Bit 1, type bits, Reserved Bits (0x0c),
Packet Number Length minus one (0x03); then Version, DCID Len, DCID,
SCID Len, SCID, the type-specific fields, Length, Packet Number, Payload.
`pnOff` is the offset of the Packet Number field. -/
def LongPnImage (v : Version) (t : LongType) (reserved : Nat) (dcid scid typeSpecific : Bytes)
    (pnLen pn : Nat) (payload : Bytes) (bs : Bytes) (pnOff : Nat) : Prop :=
  reserved < 4 ∧ 1 ≤ pnLen ∧ pnLen ≤ 4 ∧ pn < 2 ^ (8 * pnLen) ∧
  -- RFC 9369 3: version 2 implements version 1 except for listed
  -- differences, and RFC 9000 17.2: "In QUIC version 1, this value MUST NOT
  -- exceed 20 bytes".
  dcid.length ≤ 20 ∧ scid.length ≤ 20 ∧
  -- Figures 15-17: Packet Payload (8..), at least one byte.
  1 ≤ payload.length ∧
  ∃ lenEnc,
    -- 17.2: Length covers the Packet Number and Payload fields.
    VarintEnc (pnLen + payload.length) lenEnc ∧
    let hdr : Bytes :=
      [UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * reserved + (pnLen - 1))] ++
      beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++
      [UInt8.ofNat scid.length] ++ scid ++ typeSpecific ++ lenEnc
    pnOff = hdr.length ∧ bs = hdr ++ beBytes pnLen pn ++ payload

/- RFC 9000 §17.2.5, verbatim:

   As shown in Figure 18, a Retry packet uses a long packet header with
   a type value of 0x03.  It carries an address validation token created
   by the server.  It is used by a server that wishes to perform a
   retry; see Section 8.1.

   Retry Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 3,
     Unused (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Retry Token (..),
     Retry Integrity Tag (128),
   }
-/
/-- RFC 9000 17.2.5, Figure 18: a Retry packet up to its Retry Integrity Tag:
Header Form and Fixed Bit 1, Long Packet Type, Unused (4), Version, the
connection ID lengths and IDs, then the Retry Token. RFC 9001 5.8 puts these
bytes after the original Destination Connection ID in the Retry
Pseudo-Packet. -/
def retryWithoutTag (v : Version) (unused : Nat) (dcid scid token : Bytes) : Bytes :=
  [UInt8.ofNat (0xC0 + 16 * LongType.bits v .retry + unused)] ++ beBytes 4 v.wire ++
    [UInt8.ofNat dcid.length] ++ dcid ++ [UInt8.ofNat scid.length] ++ scid ++ token

/- RFC 9001 §5.4.2, verbatim:

   pn_offset = 1 + len(connection_id)
-/
/-- `bs` is the header-unprotected image of packet `p`, and `pnOff` is the
offset of its Packet Number field (0 for packets without one). `cidLen` is
the receiver's connection ID length, which a short header does not carry
(17.3.1; 5.4.2 "pn_offset = 1 + len(connection_id)"). -/
def PacketImage (cidLen : Nat) : Packet → Bytes → Nat → Prop
  | .versionNegotiation unused dcid scid versions, bs, pnOff =>
      -- 17.2.1: Version 0, CID lengths are 8 bits (0..2040 bits), then a list
      -- of 32-bit versions.
      unused < 128 ∧ dcid.length ≤ 255 ∧ scid.length ≤ 255 ∧
      (∀ x ∈ versions, x < 2 ^ 32) ∧ pnOff = 0 ∧
      bs = [UInt8.ofNat (0x80 + unused)] ++ beBytes 4 0 ++ [UInt8.ofNat dcid.length] ++ dcid ++
        [UInt8.ofNat scid.length] ++ scid ++ versions.flatMap (beBytes 4)
  | .initial v r dcid scid token pnLen pn payload, bs, pnOff =>
      -- 17.2.2: Token Length (i), Token.
      ∃ tl, VarintEnc token.length tl ∧
        LongPnImage v .initial r dcid scid (tl ++ token) pnLen pn payload bs pnOff
  | .zeroRtt v r dcid scid pnLen pn payload, bs, pnOff =>
      LongPnImage v .zeroRtt r dcid scid [] pnLen pn payload bs pnOff
  | .handshake v r dcid scid pnLen pn payload, bs, pnOff =>
      LongPnImage v .handshake r dcid scid [] pnLen pn payload bs pnOff
  | .retry v unused dcid scid token tag, bs, pnOff =>
      -- 17.2.5: Unused (4), Retry Token (..), Retry Integrity Tag (128).
      unused < 16 ∧ dcid.length ≤ 20 ∧ scid.length ≤ 20 ∧ tag.length = 16 ∧ pnOff = 0 ∧
      bs = retryWithoutTag v unused dcid scid token ++ tag
  | .oneRtt spin r kp dcid pnLen pn payload, bs, pnOff =>
      -- 17.3.1: Header Form 0, Fixed Bit 1, Spin (0x20), Reserved (0x18),
      -- Key Phase (0x04), Packet Number Length (0x03), DCID, PN, Payload.
      r < 4 ∧ 1 ≤ pnLen ∧ pnLen ≤ 4 ∧ pn < 2 ^ (8 * pnLen) ∧ dcid.length = cidLen ∧
      dcid.length ≤ 20 ∧
      1 ≤ payload.length ∧ pnOff = 1 + dcid.length ∧
      bs = [UInt8.ofNat (0x40 + 0x20 * spin.toNat + 8 * r + 4 * kp.toNat + (pnLen - 1))] ++
        dcid ++ beBytes pnLen pn ++ payload

/-! ### What a receiver decodes from a long or short header -/

/-- First-byte facts visible before header protection is removed. -/
def byte0 (bs : Bytes) : Nat := (bs.headD 0).toNat

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Header Form:  The most significant bit (0x80) of byte 0 (the first
      byte) is set to 1 for long headers.
-/
def IsLong (bs : Bytes) : Prop := byte0 bs / 128 = 1

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Fixed Bit:  The next bit (0x40) of byte 0 is set to 1, unless the
      packet is a Version Negotiation packet.  Packets containing a zero
      value for this bit are not valid packets in this version and MUST
      be discarded.  A value of 1 for this bit allows QUIC to coexist
      with other protocols; see [RFC7983].
-/
def FixedBit (bs : Bytes) : Prop := (byte0 bs / 64) % 2 = 1

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Long headers are used for packets that are sent prior to the
   establishment of 1-RTT keys.  Once 1-RTT keys are available, a sender
   switches to sending packets using the short header (Section 17.3).
   The long form allows for special packets -- such as the Version
   Negotiation packet -- to be represented in this uniform fixed-length
   packet format.  Packets that use the long header contain the
   following fields:
-/
/-- The Version field of a long header packet. -/
def longVersion (bs : Bytes) : Nat := beNat ((bs.drop 1).take 4)

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

                    Figure 13: Long Header Packet Format
-/
/- RFC 8999 §5.1, verbatim:

   Long headers take the form described in Figure 2.

   Long Header Packet {
     Header Form (1) = 1,
     Version-Specific Bits (7),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..2040),
     Source Connection ID Length (8),
     Source Connection ID (0..2040),
     Version-Specific Data (..),
   }

                         Figure 2: QUIC Long Header

   A QUIC packet with a long header has the high bit of the first byte
   set to 1.  All other bits in that byte are version specific.

   The next four bytes include a 32-bit Version field.  Versions are
   described in Section 5.4.

   The next byte contains the length in bytes of the Destination
   Connection ID field that follows it.  This length is encoded as an
   8-bit unsigned integer.  The Destination Connection ID field follows
   the Destination Connection ID Length field and is between 0 and 255
   bytes in length.  Connection IDs are described in Section 5.3.

   The next byte contains the length in bytes of the Source Connection
   ID field that follows it.  This length is encoded as an 8-bit
   unsigned integer.  The Source Connection ID field follows the Source
   Connection ID Length field and is between 0 and 255 bytes in length.

   The remainder of the packet contains version-specific content.
-/
/-- A long header (version-independent part, RFC 9000 17.2 and 17.2.1):
`bs = b0 :: version(4) ++ [dl] ++ dcid ++ [sl] ++ scid ++ rest`. -/
def LongPrefix (bs : Bytes) (ver : Nat) (dcid scid rest : Bytes) : Prop :=
  ∃ b0, bs = [b0] ++ beBytes 4 ver ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid ++ rest ∧ dcid.length ≤ 255 ∧ scid.length ≤ 255 ∧ ver < 2 ^ 32

/-! ### Coalescing (RFC 9000 12.2) -/

/- RFC 9000 §12.2, verbatim:

   Initial (Section 17.2.2), 0-RTT (Section 17.2.3), and Handshake
   (Section 17.2.4) packets contain a Length field that determines the
   end of the packet.  The length includes both the Packet Number and
   Payload fields, both of which are confidentiality protected and
   initially of unknown length.  The length of the Payload field is
   learned once header protection is removed.

   Coalescing packets in order of increasing encryption levels (Initial,
   0-RTT, Handshake, 1-RTT; see Section 4.1.4 of [QUIC-TLS]) makes it
   more likely that the receiver will be able to process all the packets
   in a single pass.  A packet with a short header does not include a
   length, so it can only be the last packet included in a UDP datagram.
   An endpoint SHOULD include multiple frames in a single packet if they
   are to be sent at the same encryption level, instead of coalescing
   multiple packets at the same encryption level.

   Retry packets (Section 17.2.5), Version Negotiation packets
   (Section 17.2.1), and packets with a short header (Section 17.3) do
   not contain a Length field and so cannot be followed by other packets
   in the same UDP datagram.  Note also that there is no situation where
   a Retry or Version Negotiation packet is coalesced with another
   packet.
-/
/-- `pkt` is the first QUIC packet of datagram bytes `bs` and `rest` follows
it. Only Initial, 0-RTT and Handshake packets have a Length field and can be
followed by more packets; a short header packet, a Version Negotiation or
Retry packet, or a long header of a version this spec does not know, runs to
the end of the datagram (12.2). These fields are readable before header
protection is removed: header protection covers only the low bits of byte 0
and the Packet Number (RFC 9001 5.4). -/
def FirstPacket (bs pkt rest : Bytes) : Prop :=
  (¬ IsLong bs ∧ pkt = bs ∧ rest = []) ∨
  (IsLong bs ∧
    ((Version.ofWire? (longVersion bs) = none ∨
        (∃ v, Version.ofWire? (longVersion bs) = some v ∧
          LongType.ofBits v ((byte0 bs / 16) % 4) = .retry)) ∧
      pkt = bs ∧ rest = [])) ∨
  (∃ v dcid scid after hdrRest lenEnc len body,
    IsLong bs ∧ Version.ofWire? (longVersion bs) = some v ∧
    LongType.ofBits v ((byte0 bs / 16) % 4) ≠ .retry ∧
    LongPrefix bs v.wire dcid scid after ∧
    -- Initial packets carry Token Length and Token before Length.
    (if LongType.ofBits v ((byte0 bs / 16) % 4) = .initial then
        ∃ tl tlen token, VarintEnc tlen tl ∧ token.length = tlen ∧ after = tl ++ token ++ hdrRest
      else after = hdrRest) ∧
    hdrRest = lenEnc ++ body ∧ VarintEnc len lenEnc ∧
    len ≤ body.length ∧
    pkt = bs.take (bs.length - body.length + len) ∧
    rest = body.drop len)

/- RFC 9000 §12.2, verbatim:

   Initial (Section 17.2.2), 0-RTT (Section 17.2.3), and Handshake
   (Section 17.2.4) packets contain a Length field that determines the
   end of the packet.  The length includes both the Packet Number and
   Payload fields, both of which are confidentiality protected and
   initially of unknown length.  The length of the Payload field is
   learned once header protection is removed.

   Using the Length field, a sender can coalesce multiple QUIC packets
   into one UDP datagram.  This can reduce the number of UDP datagrams
   needed to complete the cryptographic handshake and start sending
   data.  This can also be used to construct Path Maximum Transmission
   Unit (PMTU) probes; see Section 14.4.1.  Receivers MUST be able to
   process coalesced packets.

   Retry packets (Section 17.2.5), Version Negotiation packets
   (Section 17.2.1), and packets with a short header (Section 17.3) do
   not contain a Length field and so cannot be followed by other packets
   in the same UDP datagram.  Note also that there is no situation where
   a Retry or Version Negotiation packet is coalesced with another
   packet.
-/
/-- A datagram split into the QUIC packets it carries. -/
inductive DatagramPackets : Bytes → List Bytes → Prop
  | last {bs pkt} : FirstPacket bs pkt [] → DatagramPackets bs [pkt]
  | more {bs pkt rest pkts} : rest ≠ [] → FirstPacket bs pkt rest → DatagramPackets rest pkts →
      DatagramPackets bs (pkt :: pkts)


end QuicSpec

end
