import Quic.Spec.Core.Protection

section

namespace QuicSpec

/-! ## Key derivation constants that version 2 changes (RFC 9369 3.3) -/

/- RFC 9001 §5.2, verbatim:

   initial_salt = 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a
   initial_secret = HKDF-Extract(initial_salt,
                                 client_dst_connection_id)
-/
/- RFC 9369 §3.3.1, verbatim:

   The salt used to derive Initial keys in Section 5.2 of [QUIC-TLS]
   changes to:

   initial_salt = 0x0dede3def700a6db819381be6e269dcbf9bd2ed9

   This is the first 20 bytes of the sha256sum of "QUICv2 salt".
-/
/-- RFC 9001 5.2 (v1) and RFC 9369 3.3.1 (v2): initial_salt. -/
def initialSalt : Version → Bytes
  | .v1 => ofHex "38762cf7f55934b34d179ae6a4c80cadccbb7f0a"
  | .v2 => ofHex "0dede3def700a6db819381be6e269dcbf9bd2ed9"

/- RFC 9001 §5.1, verbatim:

   The current encryption level secret and the label "quic key" are
   input to the KDF to produce the AEAD key; the label "quic iv" is used
   to derive the Initialization Vector (IV); see Section 5.3.  The
   header protection key uses the "quic hp" label; see Section 5.4.
   Using these labels provides key separation between QUIC and TLS; see
   Section 9.6.

   Both "quic key" and "quic hp" are used to produce keys, so the Length
   provided to HKDF-Expand-Label along with these labels is determined
   by the size of keys in the AEAD or header protection algorithm.  The
   Length provided with "quic iv" is the minimum length of the AEAD
   nonce or 8 bytes if that is larger; see [AEAD].
-/
/- RFC 9369 §3.3.2, verbatim:

   The labels used in [QUIC-TLS] to derive packet protection keys
   (Section 5.1), header protection keys (Section 5.4), Retry Integrity
   Tag keys (Section 5.8), and key updates (Section 6.1) change from
   "quic key" to "quicv2 key", from "quic iv" to "quicv2 iv", from
   "quic hp" to "quicv2 hp", and from "quic ku" to "quicv2 ku" to meet
   the guidance for new versions in Section 9.6 of that document.
-/
/-- RFC 9001 5.1, 5.4, 6.1 (v1) and RFC 9369 3.3.2 (v2): HKDF labels for the
packet key, IV, header protection key and key update. -/
def labelKey : Version → String | .v1 => "quic key" | .v2 => "quicv2 key"
def labelIv : Version → String | .v1 => "quic iv" | .v2 => "quicv2 iv"
def labelHp : Version → String | .v1 => "quic hp" | .v2 => "quicv2 hp"
/- RFC 9001 §6.1, verbatim:

   Endpoints maintain separate read and write secrets for packet
   protection.  An endpoint initiates a key update by updating its
   packet protection write secret and using that to protect new packets.
   The endpoint creates a new write secret from the existing write
   secret as performed in Section 7.2 of [TLS13].  This uses the KDF
   function provided by TLS with a label of "quic ku".  The
   corresponding key and IV are created from that secret as defined in
   Section 5.1.  The header protection key is not updated.

   secret_<n+1> = HKDF-Expand-Label(secret_<n>, "quic ku",
                                    "", Hash.length)
-/
/- RFC 9369 §3.3.2, verbatim:

   The labels used in [QUIC-TLS] to derive packet protection keys
   (Section 5.1), header protection keys (Section 5.4), Retry Integrity
   Tag keys (Section 5.8), and key updates (Section 6.1) change from
   "quic key" to "quicv2 key", from "quic iv" to "quicv2 iv", from
   "quic hp" to "quicv2 hp", and from "quic ku" to "quicv2 ku" to meet
   the guidance for new versions in Section 9.6 of that document.
-/
def labelKu : Version → String | .v1 => "quic ku" | .v2 => "quicv2 ku"

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.

   The first packet for an unsupported version can use different
   semantics and encodings for any version-specific field.  In
   particular, different packet protection keys might be used for
   different versions.  Servers that do not support a particular version
   are unlikely to be able to decrypt the payload of the packet or
   properly interpret the result.  Servers SHOULD respond with a Version
   Negotiation packet, provided that the datagram is sufficiently long.
-/
/-- The versions a server supports, as a set of wire values: version 1
and/or version 2. -/
def VersionSupported (supported : Version → Prop) (ver : Nat) : Prop :=
  ∃ v, Version.ofWire? ver = some v ∧ supported v

/- RFC 9000 §15, verbatim:

   Versions that follow the pattern 0x?a?a?a?a are reserved for use in
   forcing version negotiation to be exercised -- that is, any version
   number where the low four bits of all bytes is 1010 (in binary).  A
   client or server MAY advertise support for any of these reserved
   versions.
-/
/-- RFC 9000 15: "Versions that follow the pattern 0x?a?a?a?a are reserved
for use in forcing version negotiation to be exercised -- that is, any
version number where the low four bits of all bytes is 1010 (in binary)." -/
def ReservedVersion (ver : Nat) : Prop :=
  ver < 2 ^ 32 ∧ ∀ i, i < 4 → (ver / 256 ^ i) % 16 = 10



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

   Long Packet Type:  The next two bits (those with a mask of 0x30) of
      byte 0 contain a packet type.  Packet types are listed in Table 5.
-/
/-- The long header packet type of `wire`, when it is a long header of
version 1 or 2. -/
def longTypeOf? (wire : Bytes) : Option (Version × LongType) :=
  if byte0 wire / 128 = 1 then
    match Version.ofWire? (longVersion wire) with
    | some v => some (v, LongType.ofBits v ((byte0 wire / 16) % 4))
    | none => none
  else none

/- RFC 9000 §5.2, verbatim:

   Endpoints try to associate a packet with an existing connection.  If
   the packet has a non-zero-length Destination Connection ID
   corresponding to an existing connection, QUIC processes that packet
   accordingly.  Note that more than one connection ID can be associated
   with a connection; see Section 5.1.

   If the Destination Connection ID is zero length and the addressing
   information in the packet matches the addressing information the
   endpoint uses to identify a connection with a zero-length connection
   ID, QUIC processes the packet as part of that connection.  An
   endpoint can use just destination IP and port or both source and
   destination addresses for identification, though this makes
   connections fragile as described in Section 5.1.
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
/-- The Destination Connection ID of the protected packet `wire`: read from
the long header (17.2), or the `cidLen` bytes after the first byte of a short
header (17.3.1; the length is known to the receiver, 5.1). -/
def WireDcid (cidLen : Nat) (wire dcid : Bytes) : Prop :=
  (IsLong wire ∧ ∃ scid rest, LongPrefix wire (longVersion wire) dcid scid rest) ∨
  (¬ IsLong wire ∧ 1 + cidLen ≤ wire.length ∧ dcid = (wire.drop 1).take cidLen)


/- RFC 9001 §5.3, verbatim:

   The Authenticated Encryption with Associated Data (AEAD) function
   (see [AEAD]) used for QUIC packet protection is the AEAD that is
   negotiated for use with the TLS connection.  For example, if TLS is
   using the TLS_AES_128_GCM_SHA256 cipher suite, the AEAD_AES_128_GCM
   function is used.

   QUIC can use any of the cipher suites defined in [TLS13] with the
   exception of TLS_AES_128_CCM_8_SHA256.  A cipher suite MUST NOT be
   negotiated unless a header protection scheme is defined for the
   cipher suite.  This document defines a header protection scheme for
   all cipher suites defined in [TLS13] aside from
   TLS_AES_128_CCM_8_SHA256.  These cipher suites have a 16-byte
   authentication tag and produce an output 16 bytes larger than their
   input.

   An endpoint MUST NOT reject a ClientHello that offers a cipher suite
   that it does not support, or it would be impossible to deploy a new
   cipher suite.  This also applies to TLS_AES_128_CCM_8_SHA256.

   When constructing packets, the AEAD function is applied prior to
   applying header protection; see Section 5.4.  The unprotected packet
   header is part of the associated data (A).  When processing packets,
   an endpoint first removes the header protection.

   The key and IV for the packet are computed as described in
   Section 5.1.  The nonce, N, is formed by combining the packet
   protection IV with the packet number.  The 62 bits of the
   reconstructed QUIC packet number in network byte order are left-
   padded with zeros to the size of the IV.  The exclusive OR of the
   padded packet number and the IV forms the AEAD nonce.

   The associated data, A, for the AEAD is the contents of the QUIC
   header, starting from the first byte of either the short or long
   header, up to and including the unprotected packet number.

   The input plaintext, P, for the AEAD is the payload of the QUIC
   packet, as described in [QUIC-TRANSPORT].

   The output ciphertext, C, of the AEAD is transmitted in place of P.

   Some AEAD functions have limits for how many packets can be encrypted
   under the same key and IV; see Section 6.6.  This might be lower than
   the packet number limit.  An endpoint MUST initiate a key update
   (Section 6) prior to exceeding any limit set for the AEAD that is in
   use.
-/
/-- AEAD packet protection (RFC 9001 5.3; the AEAD and the key schedule are
primitives): given the packet type, the QUIC version (RFC 9369 3.3: Initial
keys and labels differ by version), the 1-RTT key generation (0 for other
types), the header bytes through the packet number as associated data, the
full packet number and the protected payload, removes protection with the
keys of the connection for that packet type, version and generation, and
returns the plaintext or nothing when authentication fails. Whether the
receiver holds those keys is `RecvConn.keysHeld`. -/
abbrev AeadOpen := PacketType → Version → Nat → Bytes → Nat → Bytes → Option Bytes

/- RFC 9001 §5.4, verbatim:

   The same header protection key is used for the duration of the
   connection, with the value not changing after a key update (see
   Section 6).  This allows header protection to be used to protect the
   key phase.
-/
/-- Header protection keys of the connection, by packet type and QUIC version
(RFC 9001 5.4; RFC 9369 3.3.2: the "quicv2 hp" label). -/
abbrev HpKeys := PacketType → Version → Bytes

/- RFC 9000 §17.2, verbatim:

   Packet Number Length:  In packet types that contain a Packet Number
      field, the least significant two bits (those with a mask of 0x03)
      of byte 0 contain the length of the Packet Number field, encoded
      as an unsigned two-bit integer that is one less than the length of
      the Packet Number field in bytes.  That is, the length of the
      Packet Number field is the value of this field plus one.  These
      bits are protected using header protection; see Section 5.4 of
      [QUIC-TLS].

   Packet Number:  This field is 1 to 4 bytes long.  The packet number
      is protected using header protection; see Section 5.4 of
      [QUIC-TLS].  The length of the Packet Number field is encoded in
      the Packet Number Length bits of byte 0; see above.
-/
/-- Packet Number Length of a packet with a packet number. -/
def Packet.pnLen : Packet → Nat
  | .initial _ _ _ _ _ l _ _ | .zeroRtt _ _ _ _ l _ _ | .handshake _ _ _ _ l _ _
  | .oneRtt _ _ _ _ l _ _ => l
  | _ => 0

/- RFC 9000 §17.2, verbatim:

   Packet Number Length:  In packet types that contain a Packet Number
      field, the least significant two bits (those with a mask of 0x03)
      of byte 0 contain the length of the Packet Number field, encoded
      as an unsigned two-bit integer that is one less than the length of
      the Packet Number field in bytes.  That is, the length of the
      Packet Number field is the value of this field plus one.  These
      bits are protected using header protection; see Section 5.4 of
      [QUIC-TLS].

   Length:  This is the length of the remainder of the packet (that is,
      the Packet Number and Payload fields) in bytes, encoded as a
      variable-length integer (Section 16).
-/
/-- The truncated Packet Number field. -/
def Packet.truncPn : Packet → Nat
  | .initial _ _ _ _ _ _ n _ | .zeroRtt _ _ _ _ _ n _ | .handshake _ _ _ _ _ n _
  | .oneRtt _ _ _ _ _ n _ => n
  | _ => 0

/- RFC 9000 §17.2, verbatim:

   Packet Payload:  This is the payload of the packet -- containing a
      sequence of frames -- that is protected using packet protection.
-/
/-- The protected Packet Payload. -/
def Packet.payload : Packet → Bytes
  | .initial _ _ _ _ _ _ _ x | .zeroRtt _ _ _ _ _ _ x | .handshake _ _ _ _ _ _ x
  | .oneRtt _ _ _ _ _ _ x => x
  | _ => []

/- RFC 9000 §17.2.2, verbatim:

   Token Length:  A variable-length integer specifying the length of the
      Token field, in bytes.  This value is 0 if no token is present.
      Initial packets sent by the server MUST set the Token Length field
      to 0; clients that receive an Initial packet with a non-zero Token
      Length field MUST either discard the packet or generate a
      connection error of type PROTOCOL_VIOLATION.

   Token:  The value of the token that was previously provided in a
      Retry packet or NEW_TOKEN frame; see Section 8.1.
-/
/-- The Token of an Initial packet. -/
def Packet.token : Packet → Bytes
  | .initial _ _ _ _ t _ _ _ => t
  | _ => []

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

   Key Phase:  The next bit (0x04) of byte 0 indicates the key phase,
      which allows a recipient of a packet to identify the packet
      protection keys that are used to protect the packet.  See
      [QUIC-TLS] for details.  This bit is protected using header
      protection; see Section 5.4 of [QUIC-TLS].
-/
/-- The Key Phase bit of a 1-RTT packet (17.3.1). -/
def Packet.keyPhase : Packet → Bool
  | .oneRtt _ _ kp _ _ _ _ => kp
  | _ => false


/- RFC 9001 §5.4.2, verbatim:

   The header protection algorithm uses both the header protection key
   and a sample of the ciphertext from the packet Payload field.

   The same number of bytes are always sampled, but an allowance needs
   to be made for the removal of protection by a receiving endpoint,
   which will not know the length of the Packet Number field.  The
   sample of ciphertext is taken starting from an offset of 4 bytes
   after the start of the Packet Number field.  That is, in sampling
   packet ciphertext for header protection, the Packet Number field is
   assumed to be 4 bytes long (its maximum possible encoded length).

   An endpoint MUST discard packets that are not long enough to contain
   a complete sample.

   To ensure that sufficient data is available for sampling, packets are
   padded so that the combined lengths of the encoded packet number and
   protected payload is at least 4 bytes longer than the sample required
   for header protection.  The cipher suites defined in [TLS13] -- other
   than TLS_AES_128_CCM_8_SHA256, for which a header protection scheme
   is not defined in this document -- have 16-byte expansions and
   16-byte header protection samples.  This results in needing at least
   3 bytes of frames in the unprotected payload if the packet number is
   encoded on a single byte, or 2 bytes of frames for a 2-byte packet
   number encoding.

   The sampled ciphertext can be determined by the following pseudocode:

   # pn_offset is the start of the Packet Number field.
   sample_offset = pn_offset + 4
   sample = packet[sample_offset..sample_offset+sample_length]

   Where the packet number offset of a short header packet can be
   calculated as:

   pn_offset = 1 + len(connection_id)

   And the packet number offset of a long header packet can be
   calculated as:

   pn_offset = 7 + len(destination_connection_id) +
                   len(source_connection_id) +
                   len(payload_length)
   if packet_type == Initial:
       pn_offset += len(token_length) +
                    len(token)

   For example, for a packet with a short header, an 8-byte connection
   ID, and protected with AEAD_AES_128_GCM, the sample takes bytes 13 to
   28 inclusive (using zero-based indexing).

   Multiple QUIC packets might be included in the same UDP datagram.
   Each packet is handled separately.
-/
/-- The offset of the Packet Number field, read from the protected packet
(RFC 9001 5.4.2): `1 + len(connection_id)` for a short header;
`7 + len(dcid) + len(scid) + len(Length)`, plus Token Length and Token for
an Initial, for a long header. -/
def PnOffsetOf (cidLen : Nat) (wire : Bytes) (off : Nat) : Prop :=
  (¬ IsLong wire ∧ off = 1 + cidLen) ∨
  (∃ v dcid scid after tokFields lenEnc len rest,
    IsLong wire ∧ Version.ofWire? (longVersion wire) = some v ∧
    LongType.ofBits v ((byte0 wire / 16) % 4) ≠ .retry ∧
    LongPrefix wire v.wire dcid scid after ∧
    (if LongType.ofBits v ((byte0 wire / 16) % 4) = .initial then
        ∃ tl tlen token, VarintEnc tlen tl ∧ token.length = tlen ∧ tokFields = tl ++ token
      else tokFields = []) ∧
    after = tokFields ++ lenEnc ++ rest ∧ VarintEnc len lenEnc ∧
    off = pnOffsetLong dcid.length scid.length lenEnc.length tokFields.length)


/- RFC 9000 §12.2, verbatim:

   Receivers MAY route based on the information in the first packet
   contained in a UDP datagram.  Senders MUST NOT coalesce QUIC packets
   with different connection IDs into a single UDP datagram.  Receivers
   SHOULD ignore any subsequent packets with a different Destination
   Connection ID than the first packet in the datagram.

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/-- 12.2: "Receivers SHOULD ignore any subsequent packets with a different
Destination Connection ID than the first packet in the datagram": a
receiver may ignore or process such a packet. Every packet in a datagram is
processed on its own (12.2 "MUST individually process each QUIC packet"),
including after an earlier one fails to decrypt. -/
def MayIgnoreCoalesced (firstDcid : Bytes) (p : Packet) : Prop := p.dcid ≠ firstDcid

/- RFC 9000 §12.2, verbatim:

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.

   Retry packets (Section 17.2.5), Version Negotiation packets
   (Section 17.2.1), and packets with a short header (Section 17.3) do
   not contain a Length field and so cannot be followed by other packets
   in the same UDP datagram.  Note also that there is no situation where
   a Retry or Version Negotiation packet is coalesced with another
   packet.
-/
/-- RFC 9000 12.2: packet boundaries, retaining an unparseable final suffix
as an attempted packet. A malformed later packet cannot erase earlier
complete packets or prevent their processing. -/
inductive DatagramSlices : Bytes → List Bytes → Prop
  | empty : DatagramSlices [] []
  | packet {bs packet rest packets} : bs ≠ [] → FirstPacket bs packet rest →
      DatagramSlices rest packets → DatagramSlices bs (packet :: packets)
  | malformed {bs} : bs ≠ [] → (¬ ∃ packet rest, FirstPacket bs packet rest) →
      DatagramSlices bs [bs]


/-! ## Version Negotiation at the client (RFC 9000 6.2, 17.2.1) -/

/- RFC 9000 §17.2.1, verbatim:

   A Version Negotiation packet is inherently not version specific.
   Upon receipt by a client, it will be identified as a Version
   Negotiation packet based on the Version field having a value of 0.

   The Version Negotiation packet is a response to a client packet that
   contains a version that is not supported by the server.  It is only
   sent by servers.
-/
/-- 17.2.1: a client reads a Version Negotiation packet (Version 0) whatever
the Unused bits and Fixed Bit hold. The remainder must be whole 32-bit
versions; RFC 9000 names no handling for a remainder that is not, so such a
packet is not a valid Version Negotiation packet. -/
def VnDecode (wire : Bytes) (p : Packet) : Prop :=
  IsLong wire ∧ longVersion wire = 0 ∧ PacketImage 0 p wire 0


/-! ## Stateless Reset (RFC 9000 10.3) -/

/- RFC 9000 §10.3, verbatim:

   Stateless Reset {
     Fixed Bits (2) = 1,
     Unpredictable Bits (38..),
     Stateless Reset Token (128),
   }

   A Stateless Reset uses an entire UDP datagram, starting with the
   first two bits of the packet header.  The remainder of the first byte
   and an arbitrary number of bytes following it are set to values that
   SHOULD be indistinguishable from random.  The last 16 bytes of the
   datagram contain a stateless reset token.

   Endpoints MUST send Stateless Resets formatted as a packet with a
   short header.  However, endpoints MUST treat any packet ending in a
   valid stateless reset token as a Stateless Reset, as other QUIC
   versions might allow the use of a long header.
-/
/-- 10.3, Figure 10: "Fixed Bits (2) = 1, Unpredictable Bits (38..),
Stateless Reset Token (128)". The first two bits are 0 and 1 ("Endpoints
MUST send Stateless Resets formatted as a packet with a short header"); at
least 38 unpredictable bits make at least 21 bytes; the last 16 bytes are
the token ("The last 16 bytes of the datagram contain a stateless reset
token"). The datagram is the whole Stateless Reset. -/
def StatelessResetEnc (token dg : Bytes) : Prop :=
  token.length = 16 ∧ 21 ≤ dg.length ∧ byte0 dg / 64 = 1 ∧ dg.drop (dg.length - 16) = token

/-! ## Authenticated version information (RFC 9369 4; RFC 9368 3, 4, 8)

The TLS transport-parameter envelope and its authentication remain external.
These relations specify the actual bytes inside version_information, its
mandatory emission by a version 2 capable endpoint even on version 1, and
the checks required before completing the handshake. -/

/- RFC 9368 §10.1, verbatim:

   IANA has registered the following value in the "QUIC Transport
   Parameters" registry maintained at <https://www.iana.org/assignments/
   quic>.

   Value:  0x11
   Parameter Name:  version_information
   Status:  permanent
   Specification:  RFC 9368
-/
/-- RFC 9368 10.1: the transport parameter identifier. -/
def versionInformationParameter : Nat := 0x11

/- RFC 9368 §3, verbatim:

   During the handshake, endpoints will exchange Version Information,
   which consists of a Chosen Version and a list of Available Versions.
   Any version of QUIC that supports this mechanism MUST provide a
   mechanism to exchange Version Information in both directions during
   the handshake, such that this data is authenticated.

   In QUIC version 1, the Version Information is transmitted using a new
   version_information transport parameter (see Section 7.4 of [QUIC]).
   The contents of Version Information are shown below (using the
   notation from Section 1.3 of [QUIC]):

   Version Information {
     Chosen Version (32),
     Available Versions (32) ...,
   }

                    Figure 2: Version Information Format

   The content of each field is described below:

   Chosen Version:  The version that the sender has chosen to use for
      this connection.  In most cases, this field will be equal to the
      value of the Version field in the long header that carries this
      data; however, future versions or extensions can choose to set
      different values in the long header Version field.

   The contents of the Available Versions field depend on whether it is
   sent by the client or by the server.

   Client-Sent Available Versions:  When sent by a client, the Available
      Versions field lists all the versions that this first flight is
      compatible with, ordered by descending preference.  Note that the
      version in the Chosen Version field MUST be included in this list
      to allow the client to communicate the Chosen Version's
      preference.  Note that this preference is only advisory; servers
      MAY choose to use their own preference instead.
   Server-Sent Available Versions:  When sent by a server, the Available
      Versions field lists all the Fully Deployed Versions of this
      server deployment (see Section 5).  The ordering of the versions
      in this field does not carry any semantics.  Note that the version
      in the Chosen Version field is not necessarily included in this
      list, because the server operator could be in the process of
      removing support for this version.  For the same reason, the
      Available Versions field MAY be empty.

   Clients and servers MAY both include versions following the pattern
   0x?a?a?a?a in their Available Versions list.  Those versions are
   reserved to exercise version negotiation (see Section 15 of [QUIC])
   and will never be selected when choosing a version to use.
-/
/-- RFC 9368 section 3, Figure 2: one chosen version followed by the
available versions; every version is an unsigned 32-bit wire value. -/
structure VersionInformation where
  chosen : Nat
  available : List Nat
  deriving DecidableEq, Repr

/- RFC 9368 §3, verbatim:

   During the handshake, endpoints will exchange Version Information,
   which consists of a Chosen Version and a list of Available Versions.
   Any version of QUIC that supports this mechanism MUST provide a
   mechanism to exchange Version Information in both directions during
   the handshake, such that this data is authenticated.

   In QUIC version 1, the Version Information is transmitted using a new
   version_information transport parameter (see Section 7.4 of [QUIC]).
   The contents of Version Information are shown below (using the
   notation from Section 1.3 of [QUIC]):

   Version Information {
     Chosen Version (32),
     Available Versions (32) ...,
   }

                    Figure 2: Version Information Format

   The content of each field is described below:

   Chosen Version:  The version that the sender has chosen to use for
      this connection.  In most cases, this field will be equal to the
      value of the Version field in the long header that carries this
      data; however, future versions or extensions can choose to set
      different values in the long header Version field.

   The contents of the Available Versions field depend on whether it is
   sent by the client or by the server.

   Client-Sent Available Versions:  When sent by a client, the Available
      Versions field lists all the versions that this first flight is
      compatible with, ordered by descending preference.  Note that the
      version in the Chosen Version field MUST be included in this list
      to allow the client to communicate the Chosen Version's
      preference.  Note that this preference is only advisory; servers
      MAY choose to use their own preference instead.
   Server-Sent Available Versions:  When sent by a server, the Available
      Versions field lists all the Fully Deployed Versions of this
      server deployment (see Section 5).  The ordering of the versions
      in this field does not carry any semantics.  Note that the version
      in the Chosen Version field is not necessarily included in this
      list, because the server operator could be in the process of
      removing support for this version.  For the same reason, the
      Available Versions field MAY be empty.

   Clients and servers MAY both include versions following the pattern
   0x?a?a?a?a in their Available Versions list.  Those versions are
   reserved to exercise version negotiation (see Section 15 of [QUIC])
   and will never be selected when choosing a version to use.
-/
/-- RFC 9368 section 3: the payload has no count or internal length field.
The enclosing transport parameter supplies its total length. -/
def VersionInformationEnc (info : VersionInformation) (payload : Bytes) : Prop :=
  info.chosen < 2 ^ 32 ∧ (∀ v ∈ info.available, v < 2 ^ 32) ∧
  payload = beBytes 4 info.chosen ++ info.available.flatMap (beBytes 4)

/-- RFC 9368 section 4: zero versions, incomplete 32-bit values, a missing
chosen value, and a client's list omitting its chosen version are parsing
failures. A server's available list may be empty or omit its chosen value. -/
def VersionInformationParsed (sender : Role) (info : VersionInformation) (payload : Bytes) : Prop :=
  VersionInformationEnc info payload ∧ info.chosen ≠ 0 ∧
  (∀ v ∈ info.available, v ≠ 0) ∧
  (sender = .client → info.chosen ∈ info.available)


/-! ## Transport parameters (RFC 9000 section 18)

The quic_transport_parameters extension is RFC 9001 section 8.2. RFC 9000
section 18: "The extension_data field of the quic_transport_parameters
extension defined in [QUIC-TLS] contains the QUIC transport parameters. They
are encoded as a sequence of transport parameters". This
section states that sequence and the value of each parameter section 18.2
/- RFC 9000 §18.2, verbatim:

      The default for this parameter is the maximum permitted UDP
      payload of 65527.  Values below 1200 are invalid.
-/
/- RFC 9000 §18.1, verbatim:

   Transport parameters with an identifier of the form "31 * N + 27" for
   integer values of N are reserved to exercise the requirement that
   unknown transport parameters be ignored.  These transport parameters
   have no semantics and can carry arbitrary values.
-/
defines. The limits on the values ("Values below 1200 are invalid", the
server-only parameters, and the rest) and the defaults of absent parameters
are the connection's checks (`QuicSpec.Connection.InvalidValue`,
`QuicSpec.Connection.ParametersError`, in QuicConnection.lean). Section 18.1: parameters with other
identifiers, reserved ones included, "have no semantics and can carry
arbitrary values". -/

/- RFC 9000 §18, verbatim:

   Transport Parameter {
     Transport Parameter ID (i),
     Transport Parameter Length (i),
     Transport Parameter Value (..),
   }

                  Figure 21: Transport Parameter Encoding

   The Transport Parameter Length field contains the length of the
   Transport Parameter Value field in bytes.

   QUIC encodes transport parameters into a sequence of bytes, which is
   then included in the cryptographic handshake.
-/
/-- Section 18, Figure 21: "Transport Parameter { Transport Parameter ID (i),
Transport Parameter Length (i), Transport Parameter Value (..) }". "The
Transport Parameter Length field contains the length of the Transport
Parameter Value field in bytes." Both integers are varints of any valid
length (section 16). -/
def TransportParameterEnc (id : Nat) (value : Bytes) (bs : Bytes) : Prop :=
  ∃ h, VarintsEnc [id, value.length] h ∧ bs = h ++ value

/- RFC 9000 §18, verbatim:

   Transport Parameters {
     Transport Parameter (..) ...,
   }
-/
/-- Section 18, Figure 20: "Transport Parameters { Transport Parameter (..)
..., }": the parameters in their order, and nothing after the last. -/
inductive TransportParametersEnc : List (Nat × Bytes) → Bytes → Prop
  | nil : TransportParametersEnc [] []
  | cons {id : Nat} {value b : Bytes} {ps : List (Nat × Bytes)} {bs : Bytes} :
      TransportParameterEnc id value b → TransportParametersEnc ps bs →
      TransportParametersEnc ((id, value) :: ps) (b ++ bs)

/- RFC 9000 §18.2, verbatim:

   Many transport parameters listed here have integer values.  Those
   transport parameters that are identified as integers use a variable-
   length integer encoding; see Section 16.  Transport parameters have a
   default value of 0 if the transport parameter is absent, unless
   otherwise stated.
-/
/-- Section 18.2: "Those transport parameters that are identified as integers
use a variable-length integer encoding": the value is one varint, of any
valid length, and nothing else. -/
def IntegerValue (v : Nat) (value : Bytes) : Prop := VarintEnc v value

/- RFC 9000 §18.2, verbatim:

   preferred_address (0x0d):  The server's preferred address is used to
      effect a change in server address at the end of the handshake, as
      described in Section 9.6.  This transport parameter is only sent
      by a server.  Servers MAY choose to only send a preferred address
      of one address family by sending an all-zero address and port
      (0.0.0.0:0 or [::]:0) for the other family.  IP addresses are
      encoded in network byte order.
-/
/-- Section 18.2, Figure 22: the fields of preferred_address. -/
structure PreferredAddress where
  ipv4 : Bytes
  ipv4Port : Nat
  ipv6 : Bytes
  ipv6Port : Nat
  connectionId : Bytes
  resetToken : Bytes
  deriving DecidableEq

/- RFC 9000 §18.2, verbatim:

   Preferred Address {
     IPv4 Address (32),
     IPv4 Port (16),
     IPv6 Address (128),
     IPv6 Port (16),
     Connection ID Length (8),
     Connection ID (..),
     Stateless Reset Token (128),
   }
-/
/-- Section 18.2, Figure 22: "IPv4 Address (32), IPv4 Port (16), IPv6
Address (128), IPv6 Port (16), Connection ID Length (8), Connection ID (..),
Stateless Reset Token (128)", in network byte order. -/
def PreferredAddressEnc (a : PreferredAddress) (value : Bytes) : Prop :=
  a.ipv4.length = 4 ∧ a.ipv4Port < 2 ^ 16 ∧ a.ipv6.length = 16 ∧ a.ipv6Port < 2 ^ 16 ∧
  a.connectionId.length < 2 ^ 8 ∧ a.resetToken.length = 16 ∧
  value = a.ipv4 ++ beBytes 2 a.ipv4Port ++ a.ipv6 ++ beBytes 2 a.ipv6Port ++
    [UInt8.ofNat a.connectionId.length] ++ a.connectionId ++ a.resetToken

/- RFC 9000 §18.2, verbatim:

   preferred_address (0x0d):  The server's preferred address is used to
      effect a change in server address at the end of the handshake, as
      described in Section 9.6.  This transport parameter is only sent
      by a server.  Servers MAY choose to only send a preferred address
      of one address family by sending an all-zero address and port
      (0.0.0.0:0 or [::]:0) for the other family.  IP addresses are
      encoded in network byte order.
-/
/-- Section 18.2: "Servers MAY choose to only send a preferred address of one
address family by sending an all-zero address and port (0.0.0.0:0 or [::]:0)
for the other family." The families a preferred_address offers, as host and
port. -/
def PreferredAddress.offered (a : PreferredAddress) : List (Bytes × Nat) :=
  (if a.ipv4.all (· == 0) ∧ a.ipv4Port = 0 then [] else [(a.ipv4, a.ipv4Port)]) ++
  (if a.ipv6.all (· == 0) ∧ a.ipv6Port = 0 then [] else [(a.ipv6, a.ipv6Port)])

/-- The value of the first parameter with identifier `id`. -/
def parameterValue (ps : List (Nat × Bytes)) (id : Nat) : Option Bytes :=
  (ps.find? (fun p => p.1 == id)).map (·.2)

end QuicSpec

end
