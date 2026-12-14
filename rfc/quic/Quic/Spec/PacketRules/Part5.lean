import Quic.Spec.PacketRules.Part4

section

namespace QuicSpec

/- RFC 9000 §12.2, verbatim:

   Receivers MAY route based on the information in the first packet
   contained in a UDP datagram.  Senders MUST NOT coalesce QUIC packets
   with different connection IDs into a single UDP datagram.  Receivers
   SHOULD ignore any subsequent packets with a different Destination
   Connection ID than the first packet in the datagram.
-/
/- RFC 9000 §14.1, verbatim:

   The server MUST also limit the number of bytes it sends before
   validating the address of the client; see Section 8.
-/
/- RFC 9000 §8.2.2, verbatim:

   An endpoint MUST expand datagrams that contain a PATH_RESPONSE frame
   to at least the smallest allowed maximum datagram size of 1200 bytes.
   This verifies that the path is able to carry datagrams of this size
   in both directions.  However, an endpoint MUST NOT expand the
   datagram containing the PATH_RESPONSE if the resulting data exceeds
   the anti-amplification limit.  This is expected to only occur if the
   received PATH_CHALLENGE was not sent in an expanded datagram.
-/
/- RFC 9000 §8.2.1, verbatim:

   An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
   to at least the smallest allowed maximum datagram size of 1200 bytes,
   unless the anti-amplification limit for the path does not permit
   sending a datagram of this size.  Sending UDP datagrams of this size
   ensures that the network path from the endpoint to the peer can be
   used for QUIC; see Section 14.
-/
/- RFC 9000 §19.19, verbatim:

   An endpoint sends a CONNECTION_CLOSE frame (type=0x1c or 0x1d) to
   notify its peer that the connection is being closed.
-/
/-- 19.19: a CONNECTION_CLOSE frame, of either type. -/
def Frame.IsConnectionClose : Frame → Prop
  | .connectionCloseQuic .. | .connectionCloseApp .. => True
  | _ => False

/- RFC 9000 §14, verbatim:

   The maximum datagram size is defined as the largest size of UDP
   payload that can be sent across a network path using a single UDP
   datagram.  QUIC MUST NOT be used if the network path cannot support a
   maximum datagram size of at least 1200 bytes.
-/
/- RFC 9000 §14.2, verbatim:

   The PMTU is the maximum size of the entire IP packet, including the
   IP header, UDP header, and UDP payload.  The UDP payload includes one
   or more QUIC packet headers and protected payloads.  The PMTU can
   depend on path characteristics and can therefore change over time.
   The largest UDP payload an endpoint sends at any given time is
   referred to as the endpoint's maximum datagram size.

   Both DPLPMTUD and PMTUD send datagrams that are larger than the
   current maximum datagram size, referred to as PMTU probes.  All QUIC
   packets that are not sent in a PMTU probe SHOULD be sized to fit
   within the maximum datagram size to avoid the datagram being
   fragmented or dropped [RFC8085].

   If a QUIC endpoint determines that the PMTU between any pair of local
   and remote IP addresses cannot support the smallest allowed maximum
   datagram size of 1200 bytes, it MUST immediately cease sending QUIC
   packets, except for those in PMTU probes or those containing
   CONNECTION_CLOSE frames, on the affected path.  An endpoint MAY
   terminate the connection if an alternative path cannot be found.
-/
/-- 12.2, 14, 14.1, 14.2, 8, 8.2.1, 8.2.2: rules for a datagram a sender
builds from packets. -/
def DatagramSendOk (c : DatagramSendCtx) (pkts : List SentPacket) (dg : Bytes) : Prop :=
  pkts ≠ [] ∧
  dg = (pkts.map SentPacket.wire).flatten ∧
  -- 12.2: Retry and Version Negotiation are never coalesced with any packet.
  (∀ p ∈ pkts, (match p.hdr with
      | .retry .. | .versionNegotiation .. => True
      | _ => False) → pkts.length = 1) ∧
  -- 12.2: only packets with a Length field can be followed by another.
  (∀ i, i + 1 < pkts.length →
      match (pkts.getD i ⟨.oneRtt false 0 false [] 1 0 [], [], []⟩).hdr with
      | .initial .. | .zeroRtt .. | .handshake .. => True
      | _ => False) ∧
  -- 12.2: "Senders MUST NOT coalesce QUIC packets with different connection
  -- IDs into a single UDP datagram."
  (∀ p ∈ pkts, ∀ q ∈ pkts, p.hdr.dcid = q.hdr.dcid) ∧
  -- 14.1: a client expands every datagram with an Initial packet to 1200
  -- bytes; a server does so for datagrams with ack-eliciting Initials.
  (c.role = .client → (∃ p ∈ pkts, p.isInitial) → dg.length ≥ 1200) ∧
  (c.role = .server → (∃ p ∈ pkts, p.isInitial ∧ ∃ f ∈ p.frames, f.AckEliciting) → dg.length ≥ 1200) ∧
  -- 8, 8.1, 14.1 ("The server MUST also limit the number of bytes it sends
  -- before validating the address of the client"): the anti-amplification
  -- limit. 8.2.2: "an endpoint MUST NOT expand the datagram containing the
  -- PATH_RESPONSE if the resulting data exceeds the anti-amplification
  -- limit" is the case of this rule for PATH_RESPONSE.
  AmpAllows c dg.length ∧
  -- 8.2.1: "An endpoint MUST expand datagrams that contain a PATH_CHALLENGE
  -- frame to at least the smallest allowed maximum datagram size of 1200
  -- bytes, unless the anti-amplification limit for the path does not permit
  -- sending a datagram of this size."
  ((∃ p ∈ pkts, p.HasPathChallenge) → dg.length ≥ 1200 ∨ ¬ AmpAllows c 1200) ∧
  -- 8.2.2: "An endpoint MUST expand datagrams that contain a PATH_RESPONSE
  -- frame to at least the smallest allowed maximum datagram size of 1200
  -- bytes", within the anti-amplification limit.
  ((∃ p ∈ pkts, p.HasPathResponse) → dg.length ≥ 1200 ∨ ¬ AmpAllows c 1200) ∧
  -- RFC 9001 Appendix B: packet size when the higher AEAD limits are used.
  (∀ p ∈ pkts, SmallPacketOk c.smallPackets p.wire) ∧
  -- 14: "QUIC MUST NOT be used if the network path cannot support a
  -- maximum datagram size of at least 1200 bytes." 14.2: "it MUST
  -- immediately cease sending QUIC packets, except for those in PMTU probes
  -- or those containing CONNECTION_CLOSE frames, on the affected path."
  (c.pmtuTooSmall → c.maxDatagramSize < dg.length ∨
    ∀ p ∈ pkts, ∃ f ∈ p.frames, f.IsConnectionClose)
/-! ## Receiving packets -/

/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/-- What a receiver may do with one packet. -/
inductive Outcome
  /-- Process the packet: its header, full packet number and frames. -/
  | accept (p : Packet) (fullPn : Nat) (frames : List Frame)
  /-- Drop it without closing the connection. -/
  | discard
  /-- RFC 9000 12.2: retain an undecryptable packet for later processing. -/
  | buffer
  /-- Close the connection with this transport error. -/
  | close (e : TransportError)
  /-- Treat the datagram as a Stateless Reset: "enter the draining period
  and not send any further packets on this connection" (10.3.1). -/
  | statelessReset

/- RFC 9000 §12.3, verbatim:

   Endpoints that track all individual packets for the purposes of
   detecting duplicates are at risk of accumulating excessive state.
   The data required for detecting duplicates can be limited by
   maintaining a minimum packet number below which all packets are
   immediately dropped.  Any minimum needs to account for large
   variations in round-trip time, which includes the possibility that a
   peer might probe network paths with much larger round-trip times; see
   Section 9.
-/
/- RFC 9001 §6.2, verbatim:

   An endpoint can defer sending the packet or acknowledgment according
   to its normal packet sending behavior; it is not necessary to
   immediately generate a packet in response to a key update.  The next
   packet sent by the endpoint will use the updated keys.  The next
   packet that contains an acknowledgment will cause the key update to
   be completed.  If an endpoint detects a second update before it has
   sent any packets with updated keys containing an acknowledgment for
   the packet that initiated the key update, it indicates that its peer
   has updated keys twice without awaiting confirmation.  An endpoint
   MAY treat such consecutive key updates as a connection error of type
   KEY_UPDATE_ERROR.
-/
/- RFC 9000 §10.3.1, verbatim:

   An endpoint MUST NOT check for any stateless reset tokens associated
   with connection IDs it has not used or for connection IDs that have
   been retired.
-/
/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/- RFC 9001 §6.3, verbatim:

   The process of creating new packet protection keys for receiving
   packets could reveal that a key update has occurred.  An endpoint MAY
   generate new keys as part of packet processing, but this creates a
   timing signal that could be used by an attacker to learn when key
   updates happen and thus leak the value of the Key Phase bit.
-/
/- RFC 9000 §5.2.1, verbatim:

   Due to packet reordering or loss, a client might receive packets for
   a connection that are encrypted with a key it has not yet computed.
   The client MAY drop these packets, or it MAY buffer them in
   anticipation of later packets that allow it to compute the key.
-/
/- RFC 9001 §6.3, verbatim:

   Endpoints are generally expected to have current and next receive
   packet protection keys available.  For a short period after a key
   update completes, up to the PTO, endpoints MAY defer generation of
   the next set of receive packet protection keys.  This allows
   endpoints to retain only two sets of receive keys; see Section 6.5.
-/
/- RFC 9000 §5.2, verbatim:

   Endpoints try to associate a packet with an existing connection.  If
   the packet has a non-zero-length Destination Connection ID
   corresponding to an existing connection, QUIC processes that packet
   accordingly.  Note that more than one connection ID can be associated
   with a connection; see Section 5.1.
-/
/- RFC 9000 §5.1.1, verbatim:

   When an endpoint issues a connection ID, it MUST accept packets that
   carry this connection ID for the duration of the connection or until
   its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
   frame (Section 19.16).  Connection IDs that are issued and not
   retired are considered active; any active connection ID is valid for
   use with the current connection at any time, in any packet type.
   This includes the connection ID issued by the server via the
   preferred_address transport parameter.
-/
/-- Connection facts the packet-level receive rules read. -/
structure RecvConn where
  role : Role
  /-- Length of the receiver's own connection IDs (short header DCID). -/
  cidLen : Nat
  /-- Version the client first used (RFC 9369 "original version"). -/
  originalVersion : Version
  /-- Version in use for Handshake packets (RFC 9369 "negotiated version"). -/
  negotiatedVersion : Version
  /-- The DCID of the client's first Initial (17.2.5.1, RFC 9001 5.8). -/
  originalDcid : Bytes
  /-- Server: the Source Connection ID it used in its Retry, if any
  (17.2.5.1). A packet using this distinct DCID was constructed after the
  client learned the Retry, unlike a delayed pre-Retry packet. -/
  retryScid : Option Bytes
  /-- Client: it has already processed an Initial or Retry from the server
  (17.2.5.2). -/
  sawServerInitialOrRetry : Prop
  /-- Length of the UDP payload this packet arrived in (14.1). -/
  datagramLen : Nat
  /-- Next expected packet number per space (17.1). -/
  expected : Space → Nat
  /-- Packet numbers already processed per space (12.3). -/
  processed : Space → Nat → Prop
  /-- 12.3: the minimum packet number per space below which this receiver
  drops all packets ("The data required for detecting duplicates can be
  limited by maintaining a minimum packet number below which all packets
  are immediately dropped"); 0 when it keeps no minimum. -/
  dropBelow : Space → Nat
  /-- 17.2.2.1: the Initial space is abandoned (client: it sent a Handshake
  packet; server: it received one). -/
  initialAbandoned : Prop
  /-- Server: the cryptographic handshake message the client sent before
  this server's Retry, when the server knows it (17.2.5.3). -/
  helloBeforeRetry : Option Bytes
  /-- Generation of the current 1-RTT receive keys (RFC 9001 section 6). -/
  curGen : Nat
  /-- The key generation each processed 1-RTT packet was opened with. -/
  pnGen : Nat → Option Nat
  /-- RFC 9001 6.2: the latest key update was initiated by the peer and this
  endpoint has not yet "sent any packets with updated keys containing an
  acknowledgment for the packet that initiated the key update". -/
  peerUpdateUnacked : Prop
  /-- 10.3.1: the packet is the first one in its datagram. -/
  firstInDatagram : Prop
  /-- 10.3.1: another packet in this datagram was successfully processed;
  the endpoint may then omit stateless reset detection for the datagram. -/
  datagramProcessed : Prop
  /-- 10.3.1: the last 16 bytes of the datagram (all of it if shorter). -/
  datagramTail : Bytes
  /-- 10.3.1: the stateless reset tokens associated with the remote address
  the datagram came from: tokens of connection IDs this endpoint has used
  and not retired ("MUST NOT check for any stateless reset tokens associated
  with connection IDs it has not used or for connection IDs that have been
  retired"). -/
  resetTokens : List Bytes
  /-- 7.2: the Source Connection ID of the first valid Initial packet
  received from the peer (a client: from the server; a server: the client's
  first Initial); none before one is received. -/
  peerScid : Option Bytes
  /-- Server: packet numbers it received in each space before it sent a
  Retry, when it kept them (17.2.5.3); nothing when it kept no state. -/
  pnsBeforeRetry : Space → Nat → Prop
  /-- RFC 9001 6.6: "endpoints MUST count the number of received packets that
  fail authentication during the lifetime of a connection": the count so far,
  across all keys. -/
  authFailures : Nat
  /-- RFC 9001 6.6, Appendix B: this endpoint does not attempt to remove
  protection from packets larger than 2^11 bytes and uses the higher
  integrity limit for that. -/
  smallRecv : Bool
  /-- The receive keys this endpoint holds, by packet type, QUIC version and
  1-RTT key generation (0 for the other types). Keys it derives while
  processing a packet count as held (RFC 9001 6.3: "An endpoint MAY generate
  new keys as part of packet processing"). Packets protected with keys it
  does not hold cannot be opened (RFC 9000 5.2.1: "a client might receive
  packets for a connection that are encrypted with a key it has not yet
  computed. The client MAY drop these packets"). Which keys must be held is
  `RecvConnOk`. -/
  keysHeld : PacketType → Version → Nat → Prop
  /-- This endpoint has 1-RTT receive keys. -/
  oneRttKeysReady : Prop
  /-- RFC 9001 4.1.2, 6.1: the peer's handshake is confirmed. This is a
  fact about the peer, whose confirmation point can differ from ours. -/
  peerHandshakeConfirmed : Prop
  /-- RFC 9001 6.1: the peer has received an acknowledgment for a packet
  it sent with the current keys. Required only for a subsequent update. -/
  acknowledgedCurrentKeyPhase : Prop
  /-- RFC 9001 6.1: permission to initiate an update, constrained by
  `RecvConnOk` to the handshake and acknowledgment facts above. -/
  peerMayUpdate : Prop
  /-- RFC 9001 6.3: "For a short period after a key update completes, up to
  the PTO, endpoints MAY defer generation of the next set of receive packet
  protection keys": this endpoint is in that period and has deferred them. -/
  nextKeysDeferred : Prop
  /-- RFC 9000 5.2: the non-empty connection IDs that associate a packet
  with this connection ("If the packet has a non-zero-length Destination
  Connection ID corresponding to an existing connection, QUIC processes that
  packet accordingly"): those this endpoint issued (5.1.1) and, at a server,
  the Destination Connection ID the client chose for its first Initial of
  this connection (7.2). Which must be included is `RecvConnOk`. -/
  localCids : List Bytes
  /-- 5.1.1: the connection IDs this endpoint issued that the peer has not
  retired with RETIRE_CONNECTION_ID ("When an endpoint issues a connection
  ID, it MUST accept packets that carry this connection ID for the duration
  of the connection or until its peer invalidates the connection ID via a
  RETIRE_CONNECTION_ID frame"). -/
  activeIssuedCids : List Bytes
  /-- 5.1.1, 19.16: this endpoint's issued connection IDs with their
  sequence numbers, including the handshake and preferred_address IDs.
  This binds the packet context used for RETIRE_CONNECTION_ID checks. -/
  issuedCidSeqs : List (Nat × Bytes)
  /-- 5.2: this endpoint uses a zero-length connection ID for this connection
  and the addressing information of the packet (local address and port, or
  both addresses) matches the one it uses to identify the connection. -/
  addrMatches : Prop

/- RFC 9000 §5.1.1, verbatim:

   When an endpoint issues a connection ID, it MUST accept packets that
   carry this connection ID for the duration of the connection or until
   its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
   frame (Section 19.16).  Connection IDs that are issued and not
   retired are considered active; any active connection ID is valid for
   use with the current connection at any time, in any packet type.
   This includes the connection ID issued by the server via the
   preferred_address transport parameter.
-/
/- RFC 9001 §6.3, verbatim:

   For this reason, endpoints MUST be able to retain two sets of packet
   protection keys for receiving packets: the current and the next.
   Retaining the previous keys in addition to these might improve
   performance, but this is not essential.
-/
/- RFC 9001 §6.2, verbatim:

   A peer is permitted to initiate a key update after receiving an
   acknowledgment of a packet in the current key phase.  An endpoint
   detects a key update when processing a packet with a key phase that
   differs from the value used to protect the last packet it sent.  To
   process this packet, the endpoint uses the next packet protection key
   and IV.  See Section 6.3 for considerations about generating these
   keys.
-/
/- RFC 9001 §6.3, verbatim:

   Endpoints responding to an apparent key update MUST NOT generate a
   timing side-channel signal that might indicate that the Key Phase bit
   was invalid (see Section 9.5).  Endpoints can use randomized packet
   protection keys in place of discarded keys when key updates are not
   yet permitted.  Using randomized keys ensures that attempting to
   remove packet protection does not result in timing variations, and
   results in packets with an invalid Key Phase bit being rejected.
-/
/- RFC 9001 §6.1, verbatim:

   An endpoint MUST retain old keys until it has successfully
   unprotected a packet sent using the new keys.  An endpoint SHOULD
   retain old keys for some time after unprotecting a packet sent using
   the new keys.  Discarding old keys too early can cause delayed
   packets to be discarded.  Discarding packets will be interpreted as
   packet loss by the peer and could adversely affect performance.
-/
/- RFC 9369 §4.1, verbatim:

   Once the client has learned the negotiated version, it SHOULD send
   subsequent Initial packets using that version.  The server MUST NOT
   discard its original version Initial receive keys until it
   successfully processes a Handshake packet with the negotiated
   version.
-/
/-- Requirements on the receiver's state, which a conforming receiver meets
whenever it processes a packet. -/
def RecvConnOk (rc : RecvConn) : Prop :=
  rc.cidLen ≤ 20 ∧ (∀ sp, rc.expected sp ≤ pnMax + 1) ∧
  -- 12.3: duplicate-history truncation cannot discard unseen future numbers.
  (∀ sp, rc.dropBelow sp ≤ rc.expected sp) ∧
  ((∃ gen, rc.keysHeld .oneRtt rc.negotiatedVersion gen) → rc.oneRttKeysReady) ∧
  (rc.peerMayUpdate ↔ rc.peerHandshakeConfirmed ∧
    (rc.curGen = 0 ∨ rc.acknowledgedCurrentKeyPhase)) ∧
  -- RFC 9001 6.3: deferral is possible only after an update completes,
  -- never for the first generation's next receive keys.
  (rc.nextKeysDeferred → 0 < rc.curGen) ∧
  -- 5.1.1: "it MUST accept packets that carry this connection ID".
  (∀ c ∈ rc.activeIssuedCids, c ∈ rc.localCids) ∧
  (∀ c ∈ rc.activeIssuedCids, ∃ n, (n, c) ∈ rc.issuedCidSeqs) ∧
  (∀ n d m, (n, d) ∈ rc.issuedCidSeqs → (m, d) ∈ rc.issuedCidSeqs → n = m) ∧
  (rc.oneRttKeysReady →
    -- RFC 9001 6.3: "endpoints MUST be able to retain two sets of packet
    -- protection keys for receiving packets: the current and the next".
    rc.keysHeld .oneRtt rc.negotiatedVersion rc.curGen ∧
    -- 6.2: on a changed Key Phase "the endpoint uses the next packet
    -- protection key and IV". 6.3: the next keys may be deferred for up to
    -- a PTO after a key update completes, and "Endpoints can use randomized
    -- packet protection keys in place of discarded keys when key updates
    -- are not yet permitted".
    (rc.peerMayUpdate → ¬ rc.nextKeysDeferred →
      rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen + 1)) ∧
    -- 6.1: "An endpoint MUST retain old keys until it has successfully
    -- unprotected a packet sent using the new keys."
    (0 < rc.curGen → (¬ ∃ q, rc.pnGen q = some rc.curGen) →
      rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen - 1))) ∧
  -- RFC 9369 4.1: "The server MUST NOT discard its original version Initial
  -- receive keys until it successfully processes a Handshake packet with the
  -- negotiated version" (Handshake packets of any other version are dropped,
  -- so every processed Handshake packet is of the negotiated version).
  (rc.role = .server → (¬ ∃ n, rc.processed .handshake n) →
    rc.keysHeld .initial rc.originalVersion 0)
/- RFC 9000 §5.2, verbatim:

   Incoming packets are classified on receipt.  Packets can either be
   associated with an existing connection or -- for servers --
   potentially create a new connection.

   Endpoints try to associate a packet with an existing connection.  If
   the packet has a non-zero-length Destination Connection ID
   corresponding to an existing connection, QUIC processes that packet
   accordingly.  Note that more than one connection ID can be associated
   with a connection; see Section 5.1.
-/
/-- 5.2: the packet is associated with this connection: its Destination
Connection ID is a non-empty connection ID of the connection, or it is empty
and the addressing information matches. -/
def DcidMatches (rc : RecvConn) (wire : Bytes) : Prop :=
  ∃ d, WireDcid rc.cidLen wire d ∧ ((d ≠ [] ∧ d ∈ rc.localCids) ∨ (d = [] ∧ rc.addrMatches))

/- RFC 9000 §19.16, verbatim:

   The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
   NOT refer to the Destination Connection ID field of the packet in
   which the frame is contained.  The peer MAY treat this as a
   connection error of type PROTOCOL_VIOLATION.
-/
/-- 19.16: the packet's Destination Connection ID sequence is looked up
from the IDs actually issued; it cannot be freely chosen by a caller. -/
def DcidSequenceMatches (rc : RecvConn) (wire : Bytes) (seq : Option Nat) : Prop :=
  ∃ d, WireDcid rc.cidLen wire d ∧
    match seq with
    | some n => (n, d) ∈ rc.issuedCidSeqs
    | none => ¬ ∃ n, (n, d) ∈ rc.issuedCidSeqs

/- RFC 9000 §5.2.1, verbatim:

   Valid packets sent to clients always include a Destination Connection
   ID that matches a value the client selects.  Clients that choose to
   receive zero-length connection IDs can use the local address and port
   to identify a connection.  Packets that do not match an existing
   connection -- based on Destination Connection ID or, if this value is
   zero length, local IP address and port -- are discarded.
-/
/- RFC 9000 §5.2, verbatim:

   Packets that are matched to an existing connection are discarded if
   the packets are inconsistent with the state of that connection.  For
   example, packets are discarded if they indicate a different protocol
   version than that of the connection or if the removal of packet
   protection is unsuccessful once the expected keys are available.
-/
/- RFC 9369 §4.1, verbatim:

   The client MUST NOT send 0-RTT packets using the negotiated version,
   even after processing a packet of that version from the server.
   Servers can accept 0-RTT and then process 0-RTT packets from the
   original version.
-/
/- RFC 9000 §7.2, verbatim:

   Upon first receiving an Initial or Retry packet from the server, the
   client uses the Source Connection ID supplied by the server as the
   Destination Connection ID for subsequent packets, including any 0-RTT
   packets.  This means that a client might have to change the
   connection ID it sets in the Destination Connection ID field twice
   during connection establishment: once in response to a Retry packet
   and once in response to an Initial packet from the server.  Once a
   client has received a valid Initial packet from the server, it MUST
   discard any subsequent packet it receives on that connection with a
   different Source Connection ID.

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
/- RFC 9001 §Appendix B.1.2, verbatim:

   Endpoints that do not attempt to remove protection from packets
   larger than 2^11 bytes can attempt to remove protection from at most
   2^57 packets.  Endpoints that do not restrict the size of processed
   packets can attempt to remove protection from at most 2^52 packets.
-/
/-- Header-level MUST discards, decided from the protected packet bytes
`wire` before decryption. -/
def MustDiscardHeader (rc : RecvConn) (gcm : AesGcm128) (wire : Bytes) : Prop :=
  -- 5.2.1: at a client, "Packets that do not match an existing connection --
  -- based on Destination Connection ID or, if this value is zero length,
  -- local IP address and port -- are discarded". 5.2.2: at a server such a
  -- packet is not processed by this connection: it may start a new one or
  -- is dropped (`UnmatchedRecvAllowed`).
  ¬ DcidMatches rc wire ∨
  -- 17.2, 17.3.1: Fixed Bit 0 "MUST be discarded". This holds for packets
  -- of this version: short headers and long headers of version 1 or 2
  -- (Version Negotiation, version 0, has no Fixed Bit).
  (¬ FixedBit wire ∧ (¬ IsLong wire ∨ Version.ofWire? (longVersion wire) ≠ none)) ∨
  -- 17.2: a version 1 long header with a CID length above 20 MUST be dropped.
  (IsLong wire ∧ Version.ofWire? (longVersion wire) ≠ none ∧
    ((wire.getD 5 0).toNat > 20 ∨
      (∃ d s rest, LongPrefix wire (longVersion wire) d s rest ∧ s.length > 20))) ∨
  -- RFC 9369 4.1: Handshake packets in a version other than the negotiated
  -- one MUST be dropped.
  (∃ v, longTypeOf? wire = some (v, .handshake) ∧ v ≠ rc.negotiatedVersion) ∨
  -- RFC 9000 5.2: "packets are discarded if they indicate a different
  -- protocol version than that of the connection"; with RFC 9369 4.1, an
  -- Initial is in the original or the negotiated version, and 0-RTT in the
  -- original version ("Servers can accept 0-RTT and then process 0-RTT
  -- packets from the original version").
  (∃ v, longTypeOf? wire = some (v, .initial) ∧ v ≠ rc.originalVersion ∧ v ≠ rc.negotiatedVersion) ∨
  (∃ v, longTypeOf? wire = some (v, .zeroRtt) ∧ v ≠ rc.originalVersion) ∨
  -- RFC 9001 5.6, the protection rules of RFC 9000 17.2.3: clients must
  -- discard 0-RTT packets without attempting to decrypt them.
  (rc.role = .client ∧ ∃ v, longTypeOf? wire = some (v, .zeroRtt)) ∨
  -- 17.2.2.1: no Initial packets are processed once the space is abandoned.
  (rc.initialAbandoned ∧ ∃ v, longTypeOf? wire = some (v, .initial)) ∨
  -- 14.1: a server MUST discard an Initial in a datagram below 1200 bytes.
  (rc.role = .server ∧ (∃ v, longTypeOf? wire = some (v, .initial)) ∧ rc.datagramLen < 1200) ∨
  -- 7.2: "Once a client has received a valid Initial packet from the server,
  -- it MUST discard any subsequent packet it receives on that connection with
  -- a different Source Connection ID."
  (rc.role = .client ∧ ∃ s, rc.peerScid = some s ∧ IsLong wire ∧
    ∃ d s' rest, LongPrefix wire (longVersion wire) d s' rest ∧ s' ≠ s) ∨
  -- 7.2: "if subsequent Initial packets include a different Source Connection
  -- ID, they MUST be discarded."
  (∃ s, rc.peerScid = some s ∧ (∃ v, longTypeOf? wire = some (v, .initial)) ∧
    ∃ d s' rest, LongPrefix wire (longVersion wire) d s' rest ∧ s' ≠ s) ∨
  -- RFC 9001 Appendix B: an endpoint using the higher integrity limit does
  -- "not attempt to remove protection from packets larger than 2^11 bytes".
  (rc.smallRecv = true ∧ wire.length > 2 ^ 11) ∨
  -- Retry at the client: 17.2.5.1 (SCID equal to its original DCID),
  -- 17.2.5.2 (after an Initial or Retry; tag not valid; empty token),
  -- RFC 9369 4.1 (ignores Retry in another version).
  (rc.role = .client ∧ ∃ v d s token tag u, PacketImage rc.cidLen (.retry v u d s token tag) wire 0 ∧
    (s = rc.originalDcid ∨ rc.sawServerInitialOrRetry ∨ ¬ RetryTagValid gcm v rc.originalDcid wire ∨
      token = [] ∨ v ≠ rc.originalVersion))
/- RFC 9000 §17.2.5.2, verbatim:

   The client responds to a Retry packet with an Initial packet that
   includes the provided Retry token to continue connection
   establishment.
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
/-- 17.2.5.2 and 17.2.5.3: Retry token, Source Connection ID and first
handshake message persist in subsequent Initials. Before a server Initial
arrives its Retry Source Connection ID is also the destination; afterwards
7.2 and `DcidSendOk` choose the updated destination. -/
def RetryContinuationOk (c : PacketSendCtx) (p : Packet) (frames : List Frame) : Prop :=
  c.role = .client → ∀ retry, c.retryReceived = some retry →
    match retry, p with
    | .retry _ _ _ rscid rtoken _, .initial v _ dcid scid token _ _ _ =>
        token = rtoken ∧ scid = c.firstScid ∧
        CryptoMatches c.firstHello frames ∧
        (match c.clientDcid with
         | .beforeServer _ => False
         | .afterRetry d => d = rscid ∧ dcid = rscid ∧ v = c.originalVersion
         | .established _ => True)
    | .retry .., _ => True
    | _, _ => False

/- RFC 9001 §5.3, verbatim:

   The Authenticated Encryption with Associated Data (AEAD) function
   (see [AEAD]) used for QUIC packet protection is the AEAD that is
   negotiated for use with the TLS connection.  For example, if TLS is
   using the TLS_AES_128_GCM_SHA256 cipher suite, the AEAD_AES_128_GCM
   function is used.

   When constructing packets, the AEAD function is applied prior to
   applying header protection; see Section 5.4.  The unprotected packet
   header is part of the associated data (A).  When processing packets,
   an endpoint first removes the header protection.
-/
/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.
-/
/-- RFC 9000 12.1, 12.3, 12.4 and 17, RFC 9001 5.3 and 5.4: a complete
sender relation for a protected packet. The same plaintext frames are
checked, encoded, authenticated as the payload, and header-protected into
the actual wire bytes. AEAD is the external primitive already used by the
receiver; successful opening relates its ciphertext to this plaintext.
The contexts refer to the same endpoint and packet type. -/
def ProtectedPacketSendOk (c : PacketSendCtx) (fc : SendCtx) (ss : SendState)
    (P : HpPrims) (hpKey : HpKeys) (aead : AeadOpen)
    (p : Packet) (full gen : Nat) (frames : List Frame) (wire : Bytes) : Prop :=
  fc.role = c.role ∧ p.packetType? = some fc.pt ∧
  -- 19.16: the RETIRE_CONNECTION_ID check must use this packet's DCID.
  (match fc.packetDcidSeq with
   | some seq => (seq, p.dcid) ∈ c.peerIssuedCidSeqs
   | none => ¬ ∃ seq, (seq, p.dcid) ∈ c.peerIssuedCidSeqs) ∧
  (fc.confirmed ↔ c.keys.confirmed) ∧
  (fc.pt ≠ .oneRtt → gen = 0) ∧
  PacketSendOk c p full gen frames ∧ RetryContinuationOk c p frames ∧
  -- 17.2.2: the client's first packet is an Initial carrying CRYPTO.
  (c.role = .client → (∀ sp, c.sentPacketNumbers sp = []) → fc.pt = .initial) ∧
  (c.role = .client → fc.pt = .initial → c.sentPacketNumbers .initial = [] →
    ClientFirstInitialOk frames) ∧
  SmallPacketOk c.smallPackets wire ∧
  ∃ plain image pnOff,
    PayloadSendOk fc ss frames plain ∧
    PacketImage p.dcid.length p image pnOff ∧
    aead fc.pt (p.keyVersion c.negotiatedVersion) gen
      (image.take (pnOff + p.pnLen)) full p.payload = some plain ∧
    HpProtected P fc.pt c.suite (hpKey fc.pt (p.keyVersion c.negotiatedVersion))
      pnOff image wire

/- RFC 9000 §12.3, verbatim:

   This enforces cryptographic separation between the data sent in the
   different packet number spaces.  Packet numbers in each space start
   at packet number 0.  Subsequent packets sent in the same packet
   number space MUST increase the packet number by at least one.

   A QUIC endpoint MUST NOT reuse a packet number within the same packet
   number space in one connection.  If the packet number for sending
   reaches 2^62-1, the sender MUST close the connection without sending
   a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
   a Stateless Reset (Section 10.3) in response to further packets that
   it receives.
-/
/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9000 12.3 and 17.2.2.1, RFC 9001 6.4 and 6.6: sending a packet
advances the shared number-space history, key usage count and current send
generation. A client's first Handshake abandons its Initial space. -/
def PacketSendCtx.advance (c : PacketSendCtx) (p : Packet) (full gen : Nat) : PacketSendCtx :=
  match p.packetType? with
  | none => c
  | some pt =>
      { c with
        sentPacketNumbers := fun sp => if sp = pt.space then c.sentPacketNumbers sp ++ [full]
          else c.sentPacketNumbers sp
        protectedCount := fun t v g =>
          if t = pt ∧ v = p.keyVersion c.negotiatedVersion ∧ g = gen then c.protectedCount t v g + 1
          else c.protectedCount t v g
        keys := if pt = .oneRtt then { c.keys with sendGen := gen } else c.keys
        initialAbandoned := c.initialAbandoned ∨ (c.role = .client ∧ pt = .handshake) }

/- RFC 9000 §12.2, verbatim:

   Using the Length field, a sender can coalesce multiple QUIC packets
   into one UDP datagram.  This can reduce the number of UDP datagrams
   needed to complete the cryptographic handshake and start sending
   data.  This can also be used to construct Path Maximum Transmission
   Unit (PMTU) probes; see Section 14.4.1.  Receivers MUST be able to
   process coalesced packets.

   Coalescing packets in order of increasing encryption levels (Initial,
   0-RTT, Handshake, 1-RTT; see Section 4.1.4 of [QUIC-TLS]) makes it
   more likely that the receiver will be able to process all the packets
   in a single pass.  A packet with a short header does not include a
   length, so it can only be the last packet included in a UDP datagram.
   An endpoint SHOULD include multiple frames in a single packet if they
   are to be sent at the same encryption level, instead of coalescing
   multiple packets at the same encryption level.

   Receivers MAY route based on the information in the first packet
   contained in a UDP datagram.  Senders MUST NOT coalesce QUIC packets
   with different connection IDs into a single UDP datagram.  Receivers
   SHOULD ignore any subsequent packets with a different Destination
   Connection ID than the first packet in the datagram.

   Retry packets (Section 17.2.5), Version Negotiation packets
   (Section 17.2.1), and packets with a short header (Section 17.3) do
   not contain a Length field and so cannot be followed by other packets
   in the same UDP datagram.  Note also that there is no situation where
   a Retry or Version Negotiation packet is coalesced with another
   packet.
-/
/-- RFC 9000 12.2: complete protected packets in datagram order. Checking
the next packet uses the sending state left by the previous packet, so
coalescing cannot reuse numbers, reset flow accounting, or answer a path
challenge twice. TLS and peer receive events occur outside this sequence. -/
inductive ProtectedPacketsSendOk (fc : SendCtx) (P : HpPrims) (hpKey : HpKeys) (aead : AeadOpen) :
    PacketSendCtx → SendState → List (SentPacket × Nat × Nat) → Prop
  | nil {c ss} : ProtectedPacketsSendOk fc P hpKey aead c ss []
  | cons {c ss p full gen rest pt} : p.hdr.packetType? = some pt →
      ProtectedPacketSendOk c { fc with pt := pt } ss P hpKey aead p.hdr full gen p.frames p.wire →
      ProtectedPacketsSendOk fc P hpKey aead (c.advance p.hdr full gen)
        (p.frames.foldl (fun state f => state.advance fc.path f) ss) rest →
      ProtectedPacketsSendOk fc P hpKey aead c ss ((p, full, gen) :: rest)

/- RFC 9000 §14.1, verbatim:

   A client MUST expand the payload of all UDP datagrams carrying
   Initial packets to at least the smallest allowed maximum datagram
   size of 1200 bytes by adding PADDING frames to the Initial packet or
   by coalescing the Initial packet; see Section 12.2.  Initial packets
   can even be coalesced with invalid packets, which a receiver will
   discard.  Similarly, a server MUST expand the payload of all UDP
   datagrams carrying ack-eliciting Initial packets to at least the
   smallest allowed maximum datagram size of 1200 bytes.
-/
/-- RFC 9000 12.1 to 12.4, 14.1 and 17, RFC 9001 5.4: the complete
protected datagram sender relation. Datagram size and ack-eliciting tests
inspect the same frames that are encoded and authenticated in the bytes. -/
def ProtectedDatagramSendOk (dc : DatagramSendCtx) (c : PacketSendCtx) (fc : SendCtx) (ss : SendState)
    (P : HpPrims) (hpKey : HpKeys) (aead : AeadOpen)
    (packets : List (SentPacket × Nat × Nat)) (wire : Bytes) : Prop :=
  dc.role = c.role ∧ dc.smallPackets = c.smallPackets ∧
  ProtectedPacketsSendOk fc P hpKey aead c ss packets ∧
  DatagramSendOk dc (packets.map Prod.fst) wire

/- RFC 9000 §17.2.1, verbatim:

   A Version Negotiation packet is inherently not version specific.
   Upon receipt by a client, it will be identified as a Version
   Negotiation packet based on the Version field having a value of 0.

   The server MUST include the value from the Source Connection ID field
   of the packet it receives in the Destination Connection ID field.
   The value for Source Connection ID MUST be copied from the
   Destination Connection ID of the received packet, which is initially
   randomly selected by a client.  Echoing both connection IDs gives
   clients some assurance that the server received the packet and that
   the Version Negotiation packet was not generated by an entity that
   did not observe the Initial packet.
-/
/-- RFC 9000 12.2 and 17.2.1: Version Negotiation occupies its entire
datagram, whose bytes encode the checked version list and echoed IDs. -/
def VnDatagramSendOk (dc : DatagramSendCtx) (supported : Version → Prop) (offered : List Version)
    (rver dgLen : Nat) (rdcid rscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  dc.role = .server ∧ VnSendOk supported rver dgLen rdcid rscid p ∧
  -- RFC 9368 2.1 and 5: Offered Versions can differ from Acceptable
  -- Versions during deployment, but every offered version must be listed.
  (∀ v ∈ offered, supported v) ∧
  (match p with
   | .versionNegotiation _ _ _ versions =>
       (∀ v ∈ offered, v.wire ∈ versions) ∧
       (∀ v ∈ versions, (∃ chosen ∈ offered, v = chosen.wire) ∨ ReservedVersion v)
   | _ => False) ∧
  PacketImage 0 p wire 0 ∧ DatagramSendOk dc [⟨p, [], wire⟩] wire

/- RFC 9000 §17.2.5.1, verbatim:

   A server MAY send Retry packets in response to Initial and 0-RTT
   packets.  A server can either discard or buffer 0-RTT packets that it
   receives.  A server can send multiple Retry packets as it receives
   Initial or 0-RTT packets.  A server MUST NOT send more than one Retry
   packet in response to a single UDP datagram.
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
/-- RFC 9000 12.2 and 17.2.5: Retry is a complete, uncoalesced datagram
subject to the same path anti-amplification limit. -/
def RetryDatagramSendOk (dc : DatagramSendCtx) (gcm : AesGcm128) (orig : Version)
    (cdcid cscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  dc.role = .server ∧ RetrySendOk gcm orig cdcid cscid p wire ∧
  DatagramSendOk dc [⟨p, [], wire⟩] wire
/- RFC 9001 §6.3, verbatim:

   For this reason, endpoints MUST be able to retain two sets of packet
   protection keys for receiving packets: the current and the next.
   Retaining the previous keys in addition to these might improve
   performance, but this is not essential.
-/
/-- RFC 9001 section 6: the key generations a receiver may try for a packet,
among the keys it holds. For 1-RTT, the generation whose Key Phase matches
the bit: the current one, or (opposite bit) the previous or next one (6.3:
endpoints keep "the current and the next"; 6.5: previous keys may be kept for
delayed packets, and either a packet number comparison or the Key Phase bit
alone selects between them). Other packet types have no key update (6.1
note) and use generation 0. -/
def KeyGenAllowed (rc : RecvConn) (p : Packet) (pt : PacketType) (gen : Nat) : Prop :=
  rc.keysHeld pt (p.keyVersion rc.negotiatedVersion) gen ∧
  match pt with
  | .oneRtt =>
      keyPhaseOf gen = p.keyPhase ∧
      (gen = rc.curGen ∨ gen = rc.curGen + 1 ∨ gen + 1 = rc.curGen)
  | _ => gen = 0

end QuicSpec

end
