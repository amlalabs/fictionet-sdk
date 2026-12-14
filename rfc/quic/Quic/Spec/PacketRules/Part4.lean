import Quic.Spec.PacketRules.Part3

section

namespace QuicSpec

/-! ## Sender rules for packets and datagrams -/

/- RFC 9000 §7.2, verbatim:

   When an Initial packet is sent by a client that has not previously
   received an Initial or Retry packet from the server, the client
   populates the Destination Connection ID field with an unpredictable
   value.  This Destination Connection ID MUST be at least 8 bytes in
   length.  Until a packet is received from the server, the client MUST
   use the same Destination Connection ID value on all packets in this
   connection.
-/
/- RFC 9000 §17.2.5.1, verbatim:

   The server includes a connection ID of its choice in the Source
   Connection ID field.  This value MUST NOT be equal to the Destination
   Connection ID field of the packet sent by the client.  A client MUST
   discard a Retry packet that contains a Source Connection ID field
   that is identical to the Destination Connection ID field of its
   Initial packet.  The client MUST use the value from the Source
   Connection ID field of the Retry packet in the Destination Connection
   ID field of subsequent packets that it sends.
-/
/- RFC 9000 §17.2.5.3, verbatim:

   Subsequent Initial packets from the client include the connection ID
   and token values from the Retry packet.  The client copies the Source
   Connection ID field from the Retry packet to the Destination
   Connection ID field and uses this value until an Initial packet with
   an updated value is received; see Section 7.2.  The value of the
   Token field is copied to all subsequent Initial packets; see
   Section 8.1.2.
-/
/- RFC 9000 §7.2, verbatim:

   A client MUST change the Destination Connection ID it uses for
   sending packets in response to only the first received Initial or
   Retry packet.  A server MUST set the Destination Connection ID it
   uses for sending packets based on the first received Initial packet.
   Any further changes to the Destination Connection ID are only
   permitted if the values are taken from NEW_CONNECTION_ID frames; if
   subsequent Initial packets include a different Source Connection ID,
   they MUST be discarded.  This avoids unpredictable outcomes that
   might otherwise result from stateless processing of multiple Initial
   packets with different Source Connection IDs.
-/
/-- The client's Destination Connection ID duty (RFC 9000 7.2, 17.2.5.1,
17.2.5.3). -/
inductive ClientDcidPhase
  /-- Nothing received from the server yet; `firstDcid` is the DCID of the
  client's first Initial. 7.2: "This Destination Connection ID MUST be at
  least 8 bytes in length. Until a packet is received from the server, the
  client MUST use the same Destination Connection ID value on all packets in
  this connection." -/
  | beforeServer (firstDcid : Bytes)
  /-- A Retry was processed and no server Initial yet. 17.2.5.1: "The client
  MUST use the value from the Source Connection ID field of the Retry packet
  in the Destination Connection ID field of subsequent packets that it
  sends"; 17.2.5.3: it "uses this value until an Initial packet with an
  updated value is received". -/
  | afterRetry (retryScid : Bytes)
  /-- A server Initial was processed; `serverScid` is its Source Connection
  ID. 7.2: "A client MUST change the Destination Connection ID it uses for
  sending packets in response to only the first received Initial or Retry
  packet"; "Any further changes to the Destination Connection ID are only
  permitted if the values are taken from NEW_CONNECTION_ID frames" (and from
  preferred_address, 5.1.1, 9.6). -/
  | established (serverScid : Bytes)

/- RFC 9000 §17.2.2.1, verbatim:

   A client stops both sending and processing Initial packets when it
   sends its first Handshake packet.  A server stops sending and
   processing Initial packets when it receives its first Handshake
   packet.  Though packets might still be in flight or awaiting
   acknowledgment, no further Initial packets need to be exchanged
   beyond this point.  Initial packet protection keys are discarded (see
   Section 4.9.1 of [QUIC-TLS]) along with any loss recovery and
   congestion control state; see Section 6.4 of [QUIC-RECOVERY].
-/
/- RFC 9001 §5.6, verbatim:

   Once a client has installed 1-RTT keys, it MUST NOT send any more
   0-RTT packets.
-/
/- RFC 9000 §7.2, verbatim:

   A client MUST change the Destination Connection ID it uses for
   sending packets in response to only the first received Initial or
   Retry packet.  A server MUST set the Destination Connection ID it
   uses for sending packets based on the first received Initial packet.
   Any further changes to the Destination Connection ID are only
   permitted if the values are taken from NEW_CONNECTION_ID frames; if
   subsequent Initial packets include a different Source Connection ID,
   they MUST be discarded.  This avoids unpredictable outcomes that
   might otherwise result from stateless processing of multiple Initial
   packets with different Source Connection IDs.
-/
/- RFC 9000 §5.1.2, verbatim:

   Upon receipt of an increased Retire Prior To field, the peer MUST
   stop using the corresponding connection IDs and retire them with
   RETIRE_CONNECTION_ID frames before adding the newly provided
   connection ID to the set of active connection IDs.  This ordering
   allows an endpoint to replace all active connection IDs without the
   possibility of a peer having no available connection IDs and without
   exceeding the limit the peer sets in the active_connection_id_limit
   transport parameter; see Section 18.2.  Failure to cease using the
   connection IDs when requested can result in connection failures, as
   the issuing endpoint might be unable to continue using the connection
   IDs with the active connection.
-/
/- RFC 9001 §6.6, verbatim:

   Endpoints MUST count the number of encrypted packets for each set of
   keys.  If the total number of encrypted packets with the same key
   exceeds the confidentiality limit for the selected AEAD, the endpoint
   MUST stop using those keys.  Endpoints MUST initiate a key update
   before sending more protected packets than the confidentiality limit
   for the selected AEAD permits.  If a key update is not possible or
   integrity limits are reached, the endpoint MUST stop using the
   connection and only send stateless resets in response to receiving
   packets.  It is RECOMMENDED that endpoints immediately close the
   connection with a connection error of type AEAD_LIMIT_REACHED before
   reaching a state where key updates are not possible.
-/
/- RFC 9369 §5, verbatim:

   TLS session tickets and NEW_TOKEN tokens are specific to the QUIC
   version of the connection that provided them.  Clients MUST NOT use a
   session ticket or token from a QUIC version 1 connection to initiate
   a QUIC version 2 connection, and vice versa.  When a connection
   includes compatible version negotiation, any issued server tokens are
   considered to originate from the negotiated version, not the original
   one.

   After compatible version negotiation, any resulting session ticket
   maps to the negotiated version rather than the original one.
-/
/-- What a sender knows about the packet it builds. -/
structure PacketSendCtx where
  role : Role
  /-- RFC 9000 12.3: all packet numbers already sent in each space, in
  sending order. The application space includes both 0-RTT and 1-RTT;
  Retry does not clear this history (17.2.5.3). -/
  sentPacketNumbers : Space → List Nat
  /-- Largest packet number acknowledged separately in each space (17.1).
  Initial and Handshake acknowledgments do not permit app-data truncation. -/
  largestAcked : Space → Option Nat
  /-- The spin bit state of the path (17.4): whether it is enabled, and the
  path's events so far. -/
  spinEnabled : Bool
  spinPolicy : SpinPolicy
  spinEvents : List SpinEvent
  /-- 17.4: the endpoint's uniform random draw in the finite total weight
  of `spinPolicy`, for this path or connection ID (`SpinUseAllowed`). -/
  spinSelector : Nat
  /-- RFC 9369 4.1 "original version" and "negotiated version". -/
  originalVersion : Version
  negotiatedVersion : Version
  /-- RFC 9369 4.1: the server has processed the client's transport
  parameters before it sends any CRYPTO frames. -/
  peerTransportParametersProcessed : Prop
  /-- 17.2.2.1: the Initial space is abandoned. "A client stops both sending
  and processing Initial packets when it sends its first Handshake packet. A
  server stops sending and processing Initial packets when it receives its
  first Handshake packet." -/
  initialAbandoned : Prop
  /-- 17.2.3: the client has started processing 1-RTT packets from the
  server. -/
  processedOneRtt : Prop
  /-- RFC 9001 5.6: the client has installed 1-RTT keys ("Once a client has
  installed 1-RTT keys, it MUST NOT send any more 0-RTT packets"). TLS
  provides them when it has processed the server's first flight, which can
  be before the client processes any 1-RTT packet. -/
  oneRttKeysInstalled : Prop
  /-- Client only: the DCID duty of 7.2 and 17.2.5. -/
  clientDcid : ClientDcidPhase
  /-- 17.2.5.2, 17.2.5.3: the Retry this client processed, if any; its
  first Source Connection ID and cryptographic handshake message are kept
  below so every subsequent Initial can preserve them. -/
  retryReceived : Option Packet
  /-- RFC 9000 7.2: this endpoint's first Initial Source Connection ID. -/
  firstScid : Bytes
  firstHello : Bytes
  /-- Server only: the Source Connection ID of the first Initial packet it
  received from the client (7.2: "A server MUST set the Destination
  Connection ID it uses for sending packets based on the first received
  Initial packet"). -/
  clientFirstScid : Bytes
  /-- Connection IDs the peer issued besides the one in its first Initial:
  those received in NEW_CONNECTION_ID frames and, for a client, the
  server's preferred_address connection ID (7.2, 5.1.1, 9.6). -/
  peerIssuedCids : List Bytes
  /-- RFC 9000 5.1.1 and 19.16: the peer's issued connection IDs with
  their sequence numbers, including its handshake ID at sequence zero.
  The client's original destination and a Retry ID have no sequence. -/
  peerIssuedCidSeqs : List (Nat × Bytes)
  /-- 5.1.2: the packet's DCID is a connection ID the peer asked this
  endpoint to retire with an increased Retire Prior To ("the peer MUST stop
  using the corresponding connection IDs"). -/
  dcidRetired : Prop
  /-- The 1-RTT key state (RFC 9001 section 6). -/
  keys : KeySendState
  /-- RFC 9001 6.6: the AEAD of the cipher suite TLS selected. -/
  suite : Aead
  /-- RFC 9001 6.6, Appendix B: this endpoint does not send packets larger
  than 2^11 bytes and uses the higher confidentiality limit for that (the
  size rule is `SmallPacketOk`). -/
  smallPackets : Bool
  /-- RFC 9001 6.6: "Endpoints MUST count the number of encrypted packets for
  each set of keys": packets this endpoint has protected with the keys of
  each packet type, version and, for 1-RTT, key generation (0 for the other
  types). Initial keys for different versions are distinct (RFC 9369 3.3);
  after Retry the Initial counters refer to the new DCID-derived keys
  (RFC 9001 5.2). -/
  protectedCount : PacketType → Version → Nat → Nat
  /-- RFC 9001 6.6: the integrity limit was reached on this connection. -/
  integrityReached : Prop
  /-- RFC 9369 5: the QUIC version of the connection that issued each token
  this client holds: for a Retry token the version of the Retry, for a
  NEW_TOKEN token the version of the connection that sent it ("When a
  connection includes compatible version negotiation, any issued server
  tokens are considered to originate from the negotiated version"). -/
  tokenVersion : Bytes → Option Version
  /-- RFC 9369 5: the QUIC version of the connection that issued the TLS
  session ticket the client resumes with ("After compatible version
  negotiation, any resulting session ticket maps to the negotiated
  version"); none for a full handshake. -/
  ticketVersion : Option Version

/- RFC 9000 §19.6, verbatim:

   A CRYPTO frame (type=0x06) is used to transmit cryptographic
   handshake messages.  It can be sent in all packet types except 0-RTT.
   The CRYPTO frame offers the cryptographic protocol an in-order stream
   of bytes.  CRYPTO frames are functionally identical to STREAM frames,
   except that they do not bear a stream identifier; they are not flow
   controlled; and they do not carry markers for optional offset,
   optional length, and the end of the stream.
-/
def Frame.IsCrypto : Frame → Prop
  | .crypto .. => True
  | _ => False

/- RFC 9000 §7.2, verbatim:

   When an Initial packet is sent by a client that has not previously
   received an Initial or Retry packet from the server, the client
   populates the Destination Connection ID field with an unpredictable
   value.  This Destination Connection ID MUST be at least 8 bytes in
   length.  Until a packet is received from the server, the client MUST
   use the same Destination Connection ID value on all packets in this
   connection.

   A client MUST change the Destination Connection ID it uses for
   sending packets in response to only the first received Initial or
   Retry packet.  A server MUST set the Destination Connection ID it
   uses for sending packets based on the first received Initial packet.
   Any further changes to the Destination Connection ID are only
   permitted if the values are taken from NEW_CONNECTION_ID frames; if
   subsequent Initial packets include a different Source Connection ID,
   they MUST be discarded.  This avoids unpredictable outcomes that
   might otherwise result from stateless processing of multiple Initial
   packets with different Source Connection IDs.
-/
/-- The Destination Connection ID rules for any packet a client or server
sends. -/
def DcidSendOk (c : PacketSendCtx) (dcid : Bytes) : Prop :=
  (c.role = .client →
    match c.clientDcid with
    | .beforeServer d => dcid = d ∧ 8 ≤ d.length
    | .afterRetry d => dcid = d
    | .established s => dcid = s ∨ dcid ∈ c.peerIssuedCids) ∧
  -- 7.2: the server's DCID is the client's first Source Connection ID, or a
  -- connection ID the client issued later.
  (c.role = .server → dcid = c.clientFirstScid ∨ dcid ∈ c.peerIssuedCids) ∧
  ¬ c.dcidRetired

/- RFC 9001 §6.6, verbatim:

   Endpoints MUST count the number of encrypted packets for each set of
   keys.  If the total number of encrypted packets with the same key
   exceeds the confidentiality limit for the selected AEAD, the endpoint
   MUST stop using those keys.  Endpoints MUST initiate a key update
   before sending more protected packets than the confidentiality limit
   for the selected AEAD permits.  If a key update is not possible or
   integrity limits are reached, the endpoint MUST stop using the
   connection and only send stateless resets in response to receiving
   packets.  It is RECOMMENDED that endpoints immediately close the
   connection with a connection error of type AEAD_LIMIT_REACHED before
   reaching a state where key updates are not possible.
-/
/-- RFC 9001 6.6: the AEAD usage rules for a packet with a packet number,
protected with key generation `gen` (1-RTT; 0 is used for other types).
* "If the total number of encrypted packets with the same key exceeds the
  confidentiality limit for the selected AEAD, the endpoint MUST stop using
  those keys. Endpoints MUST initiate a key update before sending more
  protected packets than the confidentiality limit for the selected AEAD
  permits": this packet must keep its keys within the limit, so keys at the
  limit cannot be used and a 1-RTT sender must move to a new generation
  (`OneRttGenOk`). When that is not possible, no packet can be sent ("MUST
  stop using the connection").
* Once the integrity limit is reached, the endpoint stops using the
  connection and only sends stateless resets. The required local close at
  the crossing is represented by the receive outcome; the recommended
  proactive CONNECTION_CLOSE is sent before reaching the limit. -/
def PacketKeysOk (c : PacketSendCtx) (p : Packet) (gen : Nat) (_frames : List Frame) : Prop :=
  ∀ pt, p.packetType? = some pt →
    ConfWithin (aeadFor pt c.suite) c.smallPackets
      (c.protectedCount pt (p.keyVersion c.negotiatedVersion) (if pt = .oneRtt then gen else 0) + 1) ∧
    -- 6.6: after reaching the integrity limit the endpoint stops using the
    -- connection and only sends stateless resets. Closing at the crossing
    -- is a local terminal action, not permission to protect another packet.
    ¬ c.integrityReached

/- RFC 9001 §Appendix B, verbatim:

   The analyses that follow rely on a count of the number of block
   operations involved in producing each message.  This analysis is
   performed for packets of size up to 2^11 (l = 2^7) and 2^16 (l =
   2^12).  A size of 2^11 is expected to be a limit that matches common
   deployment patterns, whereas the 2^16 is the maximum possible size of
   a QUIC packet.  Only endpoints that strictly limit packet size can
   use the larger confidentiality and integrity limits that are derived
   using the smaller packet size.
-/
/-- RFC 9001 Appendix B: an endpoint that uses the higher limits for small
packets sends no packet larger than 2^11 bytes ("Only endpoints that
strictly limit packet size can use the larger confidentiality and integrity
limits"). -/
def SmallPacketOk (small : Bool) (wire : Bytes) : Prop := small = true → wire.length ≤ 2 ^ 11

/- RFC 9000 §17.2.2, verbatim:

   Token Length:  A variable-length integer specifying the length of the
      Token field, in bytes.  This value is 0 if no token is present.
      Initial packets sent by the server MUST set the Token Length field
      to 0; clients that receive an Initial packet with a non-zero Token
      Length field MUST either discard the packet or generate a
      connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9369 §5, verbatim:

   TLS session tickets and NEW_TOKEN tokens are specific to the QUIC
   version of the connection that provided them.  Clients MUST NOT use a
   session ticket or token from a QUIC version 1 connection to initiate
   a QUIC version 2 connection, and vice versa.  When a connection
   includes compatible version negotiation, any issued server tokens are
   considered to originate from the negotiated version, not the original
   one.
-/
/- RFC 9369 §4.1, verbatim:

   The server cannot send CRYPTO frames until it has processed the
   client's transport parameters.  The server MUST send all CRYPTO
   frames using the negotiated version.
-/
/- RFC 9000 §17.2.3, verbatim:

   A client MUST NOT send 0-RTT packets once it starts processing 1-RTT
   packets from the server.  This means that 0-RTT packets cannot
   contain any response to frames from 1-RTT packets.  For instance, a
   client cannot send an ACK frame in a 0-RTT packet, because that can
   only acknowledge a 1-RTT packet.  An acknowledgment for a 1-RTT
   packet MUST be carried in a 1-RTT packet.
-/
/- RFC 9001 §5.6, verbatim:

   Once a client has installed 1-RTT keys, it MUST NOT send any more
   0-RTT packets.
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
/-- MUST rules for one packet with a packet number, given its full packet
number, the 1-RTT key generation `gen` that protects it (used only for
1-RTT), and its plaintext frames. Byte-level layout (Fixed Bit 1, type bits,
CID length limits) is in `PacketImage`. -/
def PacketSendOk (c : PacketSendCtx) (p : Packet) (fullPn gen : Nat) (frames : List Frame) : Prop :=
  PacketKeysOk c p gen frames ∧
  -- 12.3: reaching the packet number limit ends sending on the connection;
  -- each space starts at zero and numbers are never reused, including Retry.
  (∀ sp n, n ∈ c.sentPacketNumbers sp → n < pnMax) ∧
  (∀ pt, p.packetType? = some pt → fullPn < pnMax ∧
    PnSequenceOk (c.sentPacketNumbers pt.space ++ [fullPn])) ∧
  (c.role = .server → (∃ f ∈ frames, f.IsCrypto) → c.peerTransportParametersProcessed) ∧
  match p with
  | .initial v r dcid scid token pnLen pn payload =>
      -- 17.2.2.1: no Initial packets once the Initial space is abandoned.
      ¬ c.initialAbandoned ∧
      -- 7.2: subsequent Initials keep the first Source Connection ID.
      scid = c.firstScid ∧
      DcidSendOk c dcid ∧
      -- 17.2: reserved bits MUST be 0 before protection.
      r = 0 ∧
      -- 17.2.2: "Initial packets sent by the server MUST set the Token Length
      -- field to 0".
      (c.role = .server → token = []) ∧
      -- RFC 9369 5: "Clients MUST NOT use a session ticket or token from a
      -- QUIC version 1 connection to initiate a QUIC version 2 connection,
      -- and vice versa": a token or ticket only from a connection of the
      -- version this connection starts in.
      (c.role = .client → token ≠ [] → c.tokenVersion token = some c.originalVersion) ∧
      (c.role = .client → c.ticketVersion = none ∨ c.ticketVersion = some c.originalVersion) ∧
      -- RFC 9369 4.1: Initial packets are in the original version or, once
      -- known, the negotiated one; "The server MUST send all CRYPTO frames
      -- using the negotiated version."
      (v = c.originalVersion ∨ v = c.negotiatedVersion) ∧
      (c.role = .server → ¬ c.peerTransportParametersProcessed → v = c.originalVersion) ∧
      (c.role = .server → (∃ f ∈ frames, f.IsCrypto) → v = c.negotiatedVersion) ∧
      PnLenOk (c.largestAcked .initial) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      -- RFC 9001 5.4.2: enough bytes for the sample.
      pnLen + payload.length ≥ 4 + hpSampleLen
  | .zeroRtt v r dcid scid pnLen pn payload =>
      -- RFC 9000 17.2.3: only clients send 0-RTT, and "A client MUST NOT
      -- send 0-RTT packets once it starts processing 1-RTT packets from the
      -- server."
      --
      -- RFC 9001 5.6: "Once a client has installed 1-RTT keys, it MUST NOT
      -- send any more 0-RTT packets."
      c.role = .client ∧ ¬ c.processedOneRtt ∧ ¬ c.oneRttKeysInstalled ∧ r = 0 ∧
      -- 7.2: 0-RTT uses the client's first Initial Source Connection ID.
      scid = c.firstScid ∧
      DcidSendOk c dcid ∧
      -- RFC 9369 4.1: "The client MUST NOT send 0-RTT packets using the
      -- negotiated version"; 0-RTT is in the original version (the
      -- connection's version when no negotiation happened, RFC 9000 5.2).
      v = c.originalVersion ∧
      PnLenOk (c.largestAcked .appData) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      pnLen + payload.length ≥ 4 + hpSampleLen
  | .handshake v r dcid scid pnLen pn payload =>
      -- RFC 9369 4.1: "Both endpoints MUST send Handshake and 1-RTT packets
      -- using the negotiated version."
      v = c.negotiatedVersion ∧ DcidSendOk c dcid ∧
      -- 5.1.1: "The initial connection ID issued by an endpoint is sent in
      -- the Source Connection ID field of the long packet header (Section
      -- 17.2) during the handshake", at either role.
      scid = c.firstScid ∧
      r = 0 ∧ PnLenOk (c.largestAcked .handshake) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      pnLen + payload.length ≥ 4 + hpSampleLen
  | .oneRtt spin r kp dcid pnLen pn payload =>
      DcidSendOk c dcid ∧
      -- 17.3.1: reserved bits MUST be 0 before protection.
      r = 0 ∧ SpinBitOk c.role c.spinEnabled c.spinPolicy c.spinSelector c.spinEvents spin ∧
      -- 17.3.1 Key Phase, RFC 9001 section 6.
      OneRttGenOk c.keys gen ∧ kp = keyPhaseOf gen ∧
      PnLenOk (c.largestAcked .appData) fullPn pnLen ∧ pn = pnTruncate fullPn pnLen ∧
      pnLen + payload.length ≥ 4 + hpSampleLen
  -- Version Negotiation is sent only by servers (17.2.1); Retry likewise
  -- (17.2.5). Their content rules are in `VnSendOk` and `RetrySendOk`.
  | .versionNegotiation .. | .retry .. => c.role = .server

/- RFC 9000 §6.1, verbatim:

   If the version selected by the client is not acceptable to the
   server, the server responds with a Version Negotiation packet; see
   Section 17.2.1.  This includes a list of versions that the server
   will accept.  An endpoint MUST NOT send a Version Negotiation packet
   in response to receiving a Version Negotiation packet.
-/
/- RFC 9000 §17.2.1, verbatim:

   A Version Negotiation packet is not acknowledged.  It is only sent in
   response to a packet that indicates an unsupported version; see
   Section 5.2.2.
-/
/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.
-/
/- RFC 9000 §17.2.1, verbatim:

   The server MUST include the value from the Source Connection ID field
   of the packet it receives in the Destination Connection ID field.
   The value for Source Connection ID MUST be copied from the
   Destination Connection ID of the received packet, which is initially
   randomly selected by a client.  Echoing both connection IDs gives
   clients some assurance that the server received the packet and that
   the Version Negotiation packet was not generated by an entity that
   did not observe the Initial packet.

   The remainder of the Version Negotiation packet is a list of 32-bit
   versions that the server supports.
-/
/- RFC 9000 §6.3, verbatim:

   Endpoints MAY add reserved versions to any field where unknown or
   unsupported versions are ignored to test that a peer correctly
   ignores the value.  For instance, an endpoint could include a
   reserved version in a Version Negotiation packet; see Section 17.2.1.
   Endpoints MAY send packets with a reserved version to test that a
   peer correctly discards the packet.
-/
/-- 17.2.1: a Version Negotiation packet in response to a long header packet
with Version `rver` and connection IDs `rdcid`, `rscid`, which arrived in a
UDP datagram of `dgLen` bytes. Version field 0 (in `PacketImage`).
* 6.1: "An endpoint MUST NOT send a Version Negotiation packet in response
  to receiving a Version Negotiation packet" (a packet with Version 0).
* 17.2.1: "It is only sent in response to a packet that indicates an
  unsupported version."
* 5.2.2: "Servers MUST drop smaller packets that specify unsupported
  versions": the SHOULD to respond applies to a packet "large enough to
  initiate a new connection for any supported version", which for versions
  1 and 2 is a datagram of at least 1200 bytes (14.1: servers discard
  Initial packets in smaller datagrams).
* 17.2.1: "The server MUST include the value from the Source Connection ID
  field of the packet it receives in the Destination Connection ID field.
  The value for Source Connection ID MUST be copied from the Destination
  Connection ID of the received packet." -/
def VnSendOk (supported : Version → Prop) (rver dgLen : Nat) (rdcid rscid : Bytes) : Packet → Prop
  | .versionNegotiation _ dcid scid versions =>
      rver ≠ 0 ∧ ¬ VersionSupported supported rver ∧ 1200 ≤ dgLen ∧
      dcid = rscid ∧ scid = rdcid ∧
      -- 17.2.1: "The remainder of the Version Negotiation packet is a list of
      -- 32-bit versions that the server supports"; 6.1: "This includes a
      -- list of versions that the server will accept"; 6.3: an endpoint MAY
      -- add reserved versions, for instance "a reserved version in a Version
      -- Negotiation packet". Each entry is a supported or a reserved
      -- version, and at least one is supported.
      (∀ x ∈ versions, VersionSupported supported x ∨ ReservedVersion x) ∧
      (∃ x ∈ versions, VersionSupported supported x)
  | _ => False

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.
-/
/-- What a server may do with a long header packet whose version it does
not support (5.2.2). -/
inductive UnsupportedOutcome
  | drop
  | sendVersionNegotiation

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.
-/
/-- 5.2.2: the outcomes allowed at a server for a long header packet `wire`
of a version it does not support, in a datagram of `dgLen` bytes. Dropping
is always allowed ("A server MAY limit the number of packets to which it
responds with a Version Negotiation packet"); a Version Negotiation reply
only under the conditions of `VnSendOk` ("Servers MUST drop smaller packets
that specify unsupported versions"). -/
def UnsupportedRecvAllowed (supported : Version → Prop) (dgLen : Nat) (wire : Bytes) :
    UnsupportedOutcome → Prop
  | .drop => True
  | .sendVersionNegotiation =>
      IsLong wire ∧ longVersion wire ≠ 0 ∧ ¬ VersionSupported supported (longVersion wire) ∧
      1200 ≤ dgLen

/- RFC 9369 §5, verbatim:

   Servers MUST validate the originating version of any session ticket
   or token and not accept one issued from a different version.  A
   rejected ticket results in falling back to a full TLS handshake,
   without 0-RTT.  A rejected token results in the client address
   remaining unverified, which limits the amount of data the server can
   send.
-/
/-- RFC 9369 5: "Servers MUST validate the originating version of any
session ticket or token and not accept one issued from a different
version." A server may accept a token (count the client address as
validated, RFC 9000 8.1.3) or a session ticket (resume and accept 0-RTT)
only when it was issued from the version the connection started in
(`origVersion`, the version of the client's Initial). `issued` is the
version the server finds the token or ticket was issued from, or none when
it cannot tell, which is a rejection. -/
def ServerTokenAcceptOk (issued : Option Version) (origVersion : Version) : Prop :=
  issued = some origVersion

/- RFC 9369 §4.1, verbatim:

   If the server sends a Retry packet, it MUST use the original version.
   The client ignores Retry packets using other versions.  The client
   MUST NOT use a different version in the subsequent Initial packet
   that contains the Retry token.  The server MAY encode the QUIC
   version in its Retry token to validate that the client did not switch
   versions, and drop the packet if it switched, to enforce client
   compliance.
-/
/-- 17.2.5.1, RFC 9001 5.8, RFC 9369 4.1: a Retry in response to a client
Initial with connection IDs `cdcid`, `cscid` in version `orig`. -/
def RetrySendOk (gcm : AesGcm128) (orig : Version) (cdcid cscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  match p with
  | .retry v _ dcid scid _ _ =>
      -- RFC 9369 4.1: "it MUST use the original version".
      v = orig ∧
      -- 17.2.5.1: DCID is the client's SCID; SCID MUST NOT equal the
      -- client's DCID.
      dcid = cscid ∧ scid ≠ cdcid ∧
      -- 17.2.5.2: "A client MUST discard a Retry packet with a zero-length
      -- Retry Token field"; no sentence forbids the server to send one.
      PacketImage 0 p wire 0 ∧
      RetryTagValid gcm v cdcid wire
  | _ => False

/- RFC 9000 §17.2.5.3, verbatim:

   Other than updating the Destination Connection ID and Token fields,
   the Initial packet sent by the client is subject to the same
   restrictions as the first Initial packet.  A client MUST use the same
   cryptographic handshake message it included in this packet.  A server
   MAY treat a packet that contains a different cryptographic handshake
   message as a connection error or discard it.  Note that including a
   Token field reduces the available space for the cryptographic
   handshake message, which might result in the client needing to send
   multiple Initial packets.
-/
/- RFC 9000 §17.2.2, verbatim:

   Note that if the server sends a TLS HelloRetryRequest (see
   Section 4.7 of [QUIC-TLS]), the client will send another series of
   Initial packets.  These Initial packets will continue the
   cryptographic handshake and will contain CRYPTO frames starting at an
   offset matching the size of the CRYPTO frames sent in the first
   flight of Initial packets.
-/
/-- CRYPTO data consistent with the handshake message `msg` (17.2.5.3: "A
client MUST use the same cryptographic handshake message it included in this
packet"): every CRYPTO byte at an offset inside `msg` (below `msg.length`)
is the byte of `msg` at that offset. Bytes at higher offsets are not
constrained: after a TLS HelloRetryRequest "the client will send another
series of Initial packets", with "CRYPTO frames starting at an offset
matching the size of the CRYPTO frames sent in the first flight" (17.2.2),
and that can follow a Retry. -/
def CryptoMatches (msg : Bytes) (frames : List Frame) : Prop :=
  ∀ off d, Frame.crypto off d ∈ frames →
    ∀ i, i < d.length → off + i < msg.length → d[i]? = msg[off + i]?

/- RFC 9000 §17.2.5.2, verbatim:

   A client sets the Destination Connection ID field of this Initial
   packet to the value from the Source Connection ID field in the Retry
   packet.  Changing the Destination Connection ID field also results in
   a change to the keys used to protect the Initial packet.  It also
   sets the Token field to the token provided in the Retry packet.  The
   client MUST NOT change the Source Connection ID because the server
   could include the connection ID as part of its token validation
   logic; see Section 8.1.4.
-/
/- RFC 9369 §4.1, verbatim:

   If the server sends a Retry packet, it MUST use the original version.
   The client ignores Retry packets using other versions.  The client
   MUST NOT use a different version in the subsequent Initial packet
   that contains the Retry token.  The server MAY encode the QUIC
   version in its Retry token to validate that the client did not switch
   versions, and drop the packet if it switched, to enforce client
   compliance.
-/
/- RFC 9000 §17.2.5.3, verbatim:

   Other than updating the Destination Connection ID and Token fields,
   the Initial packet sent by the client is subject to the same
   restrictions as the first Initial packet.  A client MUST use the same
   cryptographic handshake message it included in this packet.  A server
   MAY treat a packet that contains a different cryptographic handshake
   message as a connection error or discard it.  Note that including a
   Token field reduces the available space for the cryptographic
   handshake message, which might result in the client needing to send
   multiple Initial packets.
-/
/-- 17.2.5.2, 17.2.5.3, RFC 9369 4.1: a client Initial (with its frames)
sent after processing a Retry. `firstHello` is the cryptographic handshake
message the client's Initial packets carried before the Retry. -/
def InitialAfterRetryOk (orig : Version) (firstScid firstHello : Bytes) (retry : Packet) (p : Packet)
    (frames : List Frame) : Prop :=
  match retry, p with
  | .retry _ _ _ rscid rtoken _, .initial v _ dcid scid token _ _ _ =>
      dcid = rscid ∧ token = rtoken ∧
      -- "The client MUST NOT change the Source Connection ID".
      scid = firstScid ∧
      -- RFC 9369 4.1: "The client MUST NOT use a different version in the
      -- subsequent Initial packet that contains the Retry token."
      v = orig ∧
      -- 17.2.5.3: "A client MUST use the same cryptographic handshake
      -- message it included in this packet": the bytes of the first message
      -- are unchanged; CRYPTO data past it (a second ClientHello after a
      -- HelloRetryRequest, 17.2.2) is not restricted by this rule.
      CryptoMatches firstHello frames
  | _, _ => False

/- RFC 9000 §17.2.1, verbatim:

   A server MUST NOT send more than one Version Negotiation packet in
   response to a single UDP datagram.
-/
/-- 17.2.1 and 17.2.5.1: "A server MUST NOT send more than one Version
Negotiation packet in response to a single UDP datagram", and likewise for
Retry. `responses` are the packets a server sends in response to one
datagram. -/
def ResponsesToDatagramOk (responses : List Packet) : Prop :=
  (responses.filter fun p => match p with | .versionNegotiation .. => true | _ => false).length ≤ 1 ∧
  (responses.filter fun p => match p with | .retry .. => true | _ => false).length ≤ 1

/- RFC 9000 §17.2.2, verbatim:

   The first packet sent by a client always includes a CRYPTO frame that
   contains the start or all of the first cryptographic handshake
   message.  The first CRYPTO frame sent always begins at an offset of
   0; see Section 7.
-/
/-- 17.2.2: "The first packet sent by a client always includes a CRYPTO
frame that contains the start or all of the first cryptographic handshake
message. The first CRYPTO frame sent always begins at an offset of 0." The
frames of one packet are sent together, and 12.4 puts no order on the frames
of a payload; 7.5 has receivers buffer out-of-order CRYPTO data. So the rule
is that the first packet carries a nonempty CRYPTO frame at offset 0, at any
position among its frames: a client may send CRYPTO frames at later offsets
before it in the same packet. -/
def ClientFirstInitialOk (frames : List Frame) : Prop :=
  ∃ d, d ≠ [] ∧ Frame.crypto 0 d ∈ frames

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.
-/
/-- A packet as sent, with the frames its payload carries. -/
structure SentPacket where
  hdr : Packet
  frames : List Frame
  wire : Bytes

/- RFC 9000 §17.2.2, verbatim:

   An Initial packet uses long headers with a type value of 0x00.  It
   carries the first CRYPTO frames sent by the client and server to
   perform key exchange, and it carries ACK frames in either direction.
-/
def SentPacket.isInitial (p : SentPacket) : Prop := p.hdr.packetType? = some .initial

/- RFC 9000 §8, verbatim:

   The primary defense against amplification attacks is verifying that a
   peer is able to receive packets at the transport address that it
   claims.  Therefore, after receiving packets from an address that is
   not yet validated, an endpoint MUST limit the amount of data it sends
   to the unvalidated address to three times the amount of data received
   from that address.  This limit on the size of responses is known as
   the anti-amplification limit.
-/
/- RFC 9000 §8.1, verbatim:

   Prior to validating the client address, servers MUST NOT send more
   than three times as many bytes as the number of bytes they have
   received.  This limits the magnitude of any amplification attack that
   can be mounted using spoofed source addresses.  For the purposes of
   avoiding amplification prior to address validation, servers MUST
   count all of the payload bytes received in datagrams that are
   uniquely attributed to a single connection.  This includes datagrams
   that contain packets that are successfully processed and datagrams
   that contain packets that are all discarded.
-/
/-- What a sender knows about the path a datagram goes out on. -/
structure DatagramSendCtx where
  role : Role
  /-- The peer address on this path is not validated. 8: "after receiving
  packets from an address that is not yet validated, an endpoint MUST limit
  the amount of data it sends to the unvalidated address to three times the
  amount of data received from that address"; 8.1 and 14.1: a server before
  it validates the client address; 8.2, 9.3: either endpoint on a new path.
  (A client validates the server address with its first Initial's
  Destination Connection ID, 8.1, so it is not limited during the
  handshake.) -/
  unvalidated : Prop
  /-- Bytes received from that address that count toward the limit (8.1:
  "servers MUST count all of the payload bytes received in datagrams that
  are uniquely attributed to a single connection", including datagrams
  whose packets are all discarded). -/
  bytesReceived : Nat
  /-- Bytes already sent to that address. -/
  bytesSent : Nat
  /-- RFC 9001 Appendix B: the same flag as `PacketSendCtx.smallPackets`. -/
  smallPackets : Bool
  /-- RFC 9000 14.2: the endpoint's current maximum datagram size on this
  path ("The largest UDP payload an endpoint sends at any given time is
  referred to as the endpoint's maximum datagram size"). A datagram larger
  than it is a PMTU probe ("Both DPLPMTUD and PMTUD send datagrams that are
  larger than the current maximum datagram size, referred to as PMTU
  probes"). -/
  maxDatagramSize : Nat
  /-- RFC 9000 14.2: the endpoint "determines that the PMTU between" the
  local and remote IP addresses of this path "cannot support the smallest
  allowed maximum datagram size of 1200 bytes". -/
  pmtuTooSmall : Prop

/- RFC 9000 §8.1, verbatim:

   Prior to validating the client address, servers MUST NOT send more
   than three times as many bytes as the number of bytes they have
   received.  This limits the magnitude of any amplification attack that
   can be mounted using spoofed source addresses.  For the purposes of
   avoiding amplification prior to address validation, servers MUST
   count all of the payload bytes received in datagrams that are
   uniquely attributed to a single connection.  This includes datagrams
   that contain packets that are successfully processed and datagrams
   that contain packets that are all discarded.
-/
/-- 8, 8.1: sending `n` more bytes keeps within the anti-amplification
limit ("servers MUST NOT send more than three times as many bytes as the
number of bytes they have received"). -/
def AmpAllows (c : DatagramSendCtx) (n : Nat) : Prop :=
  c.unvalidated → c.bytesSent + n ≤ 3 * c.bytesReceived

/- RFC 9000 §19.17, verbatim:

   Endpoints can use PATH_CHALLENGE frames (type=0x1a) to check
   reachability to the peer and for path validation during connection
   migration.
-/
def SentPacket.HasPathChallenge (p : SentPacket) : Prop := ∃ d, Frame.pathChallenge d ∈ p.frames
/- RFC 9000 §19.18, verbatim:

   A PATH_RESPONSE frame (type=0x1b) is sent in response to a
   PATH_CHALLENGE frame.

   PATH_RESPONSE frames are formatted as shown in Figure 42.  The format
   of a PATH_RESPONSE frame is identical to that of the PATH_CHALLENGE
   frame; see Section 19.17.
-/
def SentPacket.HasPathResponse (p : SentPacket) : Prop := ∃ d, Frame.pathResponse d ∈ p.frames

end QuicSpec

end
