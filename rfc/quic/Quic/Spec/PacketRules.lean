import Quic.Spec.PacketRules.Part7

section

namespace QuicSpec

/- RFC 9368 §4, verbatim:

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.
-/
/-- RFC 9369 section 4 and RFC 9368 sections 3, 4 and 8: a complete
authenticated exchange boundary. The client offer used by receive checks
is extracted from the actual client parameter, and both endpoints' send
obligations are checked. RFC 9368 section 4: "Both endpoints MUST parse
their peer's Version Information during the handshake", so the client
validates the server's parameter whether or not it sent one itself or acted
on Version Negotiation; a missing server parameter is an error only after
Version Negotiation (`VersionInformationViolation.missingAfterVn`). No
separate "validation succeeded" input is accepted. The TLS layer must supply
the authenticated parameter payloads. -/
def VersionInformationExchangeOk (c : VersionInformationCtx)
    (clientSupportsV2 serverSupportsV2 : Bool) (fullyDeployed : List Version)
    (clientParameter serverParameter : Option Bytes) : Prop :=
  VersionSelectionOk c ∧
  (clientSupportsV2 = true ↔ c.supported .v2) ∧
  (c.negotiated = .v2 ∨ .v2 ∈ fullyDeployed → serverSupportsV2 = true) ∧
  VersionInformationSendOk .client clientSupportsV2 c.firstFlight c.negotiated [] clientParameter ∧
  VersionInformationSendOk .server serverSupportsV2 c.firstFlight c.negotiated fullyDeployed serverParameter ∧
  (match clientParameter with
   | none => c.clientAvailable = []
   | some payload => ∃ info, VersionInformationParsed .client info payload ∧
       c.clientAvailable = info.available) ∧
  (∀ v : Version, v.wire ∈ c.clientAvailable → c.supported v) ∧
  (c.negotiated ≠ c.firstFlight → c.negotiated.wire ∈ c.clientAvailable) ∧
  VersionInformationAcceptAllowed { c with role := .server } clientParameter ∧
  VersionInformationAcceptAllowed { c with role := .client } serverParameter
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

   Header Form:  The most significant bit (0x80) of byte 0 is set to 0
      for the short header.
-/
/-- The packet type the protected bytes `wire` show before any key is used:
a long header's type, or 1-RTT for a short header (17.2, 17.3.1). -/
def WirePacketType (wire : Bytes) (pt : PacketType) : Prop :=
  (¬ IsLong wire ∧ pt = .oneRtt) ∨
  ∃ v, (longTypeOf? wire = some (v, .initial) ∧ pt = .initial) ∨
    (longTypeOf? wire = some (v, .zeroRtt) ∧ pt = .zeroRtt) ∨
    (longTypeOf? wire = some (v, .handshake) ∧ pt = .handshake)

/-! ## Side channels (RFC 9001 6.3 and 9.5; RFC 9000 10.3.1)

The relations above say which results a packet may have. These rules say
what an observer may learn from how the result is computed. A Lean function
has no running time, so the implementation supplies what an observer of it
can measure (its duration, the memory it reads) as a function, and the rule
is that this measure does not depend on the secret. -/

/- RFC 9001 §9.5, verbatim:

   An attacker could guess values for packet numbers or Key Phase and
   have an endpoint confirm guesses through timing side channels.
   Similarly, guesses for the packet number length can be tried and
   exposed.  If the recipient of a packet discards packets with
   duplicate packet numbers without attempting to remove packet
   protection, they could reveal through timing side channels that the
   packet number matches a received packet.  For authentication to be
   free from side channels, the entire process of header protection
   removal, packet number recovery, and packet protection removal MUST
   be applied together without timing and other side channels.

   For the sending of packets, construction and protection of packet
   payloads and packet numbers MUST be free from side channels that
   would reveal the packet number or its encoded size.

   During a key update, the time taken to generate new keys could reveal
   through timing side channels that a key update has occurred.
   Alternatively, where an attacker injects packets, this side channel
   could reveal the value of the Key Phase on injected packets.  After
   receiving a key update, an endpoint SHOULD generate and save the next
   set of receive packet protection keys, as described in Section 6.3.
   By generating new keys before a key update is received, receipt of
   packets will not create timing signals that leak the value of the Key
   Phase.

   This depends on not doing this key generation during packet
   processing, and it can require that endpoints maintain three sets of
   packet protection keys for receiving: for the previous key phase, for
   the current key phase, and for the next key phase.  Endpoints can
   instead choose to defer generation of the next receive packet
   protection keys until they discard old keys so that only two sets of
   receive keys need to be retained at any point in time.
-/
/-- What an observer can measure of the packet protection code, besides the
packets on the wire. `opening rc wire`: of the receive path on the protected
packet `wire` (header protection removal, packet number recovery, packet
protection removal, RFC 9001 9.5). `sealing pt full pnLen plain`: of building
and protecting a packet of type `pt` with packet number `full`, encoded in
`pnLen` bytes, and plaintext payload `plain`. `tokenCompare stored tail`: of
comparing a datagram's last 16 bytes with a stored stateless reset token
(RFC 9000 10.3.1). -/
structure ProtectionCost where
  opening : RecvConn → Bytes → Nat
  sealing : PacketType → Nat → Nat → Bytes → Nat
  tokenCompare : Bytes → Bytes → Nat

/- RFC 9001 §9.5, verbatim:

   An attacker could guess values for packet numbers or Key Phase and
   have an endpoint confirm guesses through timing side channels.
   Similarly, guesses for the packet number length can be tried and
   exposed.  If the recipient of a packet discards packets with
   duplicate packet numbers without attempting to remove packet
   protection, they could reveal through timing side channels that the
   packet number matches a received packet.  For authentication to be
   free from side channels, the entire process of header protection
   removal, packet number recovery, and packet protection removal MUST
   be applied together without timing and other side channels.

   For the sending of packets, construction and protection of packet
   payloads and packet numbers MUST be free from side channels that
   would reveal the packet number or its encoded size.

   During a key update, the time taken to generate new keys could reveal
   through timing side channels that a key update has occurred.
   Alternatively, where an attacker injects packets, this side channel
   could reveal the value of the Key Phase on injected packets.  After
   receiving a key update, an endpoint SHOULD generate and save the next
   set of receive packet protection keys, as described in Section 6.3.
   By generating new keys before a key update is received, receipt of
   packets will not create timing signals that leak the value of the Key
   Phase.

   This depends on not doing this key generation during packet
   processing, and it can require that endpoints maintain three sets of
   packet protection keys for receiving: for the previous key phase, for
   the current key phase, and for the next key phase.  Endpoints can
   instead choose to defer generation of the next receive packet
   protection keys until they discard old keys so that only two sets of
   receive keys need to be retained at any point in time.
-/
/-- The packet `wire` is not discarded on its header and no key the receiver
may try opens it: it fails in header protection removal, packet number
recovery or packet protection removal. -/
def OpeningFails (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ MustDiscardHeader rc gcm wire ∧
  ¬ ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain)

/- RFC 9001 §9.5, verbatim:

   An attacker could guess values for packet numbers or Key Phase and
   have an endpoint confirm guesses through timing side channels.
   Similarly, guesses for the packet number length can be tried and
   exposed.  If the recipient of a packet discards packets with
   duplicate packet numbers without attempting to remove packet
   protection, they could reveal through timing side channels that the
   packet number matches a received packet.  For authentication to be
   free from side channels, the entire process of header protection
   removal, packet number recovery, and packet protection removal MUST
   be applied together without timing and other side channels.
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
/- RFC 9001 §9.5, verbatim:

   For the sending of packets, construction and protection of packet
   payloads and packet numbers MUST be free from side channels that
   would reveal the packet number or its encoded size.
-/
/- RFC 9000 §10.3.1, verbatim:

   When comparing a datagram to stateless reset token values, endpoints
   MUST perform the comparison without leaking information about the
   value of the token.  For example, performing this comparison in
   constant time protects the value of individual stateless reset tokens
   from information leakage through timing side channels.  Another
   approach would be to store and compare the transformed values of
   stateless reset tokens instead of the raw token values, where the
   transformation is defined as a cryptographically secure pseudorandom
   function using a secret key (e.g., block cipher, Hashed Message
   Authentication Code (HMAC) [RFC2104]).  An endpoint is not expected
   to protect information about whether a packet was successfully
   decrypted or the number of valid stateless reset tokens.
-/
/-- RFC 9001 9.5: "For authentication to be free from side channels, the
entire process of header protection removal, packet number recovery, and
packet protection removal MUST be applied together without timing and other
side channels."

RFC 9001 6.3: "Endpoints responding to an apparent key
update MUST NOT generate a timing side-channel signal that might indicate
that the Key Phase bit was invalid". Two packets of one length and one type
(`WirePacketType`, read from unprotected bits) that both fail to open cost
the same, whichever stage failed, whatever packet number or Key Phase bit
header protection removal gave, and whichever keys were tried.

RFC 9001 9.5: "For the sending of packets, construction and protection of
packet payloads and packet numbers MUST be free from side channels that
would reveal the packet number or its encoded size." Sealing two packets of
one type whose packet number field and payload together have one length
costs the same, whatever the packet numbers and their encoded sizes.

RFC 9000 10.3.1: "When comparing a datagram to stateless reset token values,
endpoints MUST perform the comparison without leaking information about the
value of the token." Comparing a datagram tail costs
the same against any two stored tokens of one length. -/
def SideChannelFree (cost : ProtectionCost) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) : Prop :=
  (∀ rc first second pt, first.length = second.length →
    WirePacketType first pt → WirePacketType second pt →
    OpeningFails rc gcm P suite hpKey aead first →
    OpeningFails rc gcm P suite hpKey aead second →
    cost.opening rc first = cost.opening rc second) ∧
  (∀ pt firstPn firstLen firstPlain secondPn secondLen secondPlain,
    firstLen + firstPlain.length = secondLen + secondPlain.length →
    cost.sealing pt firstPn firstLen firstPlain = cost.sealing pt secondPn secondLen secondPlain) ∧
  (∀ stored other tail, stored.length = other.length →
    cost.tokenCompare stored tail = cost.tokenCompare other tail)

/-! ## 0-RTT and remembered transport parameters (RFC 9000 7.4.1) -/

/- RFC 9000 §7.4.1, verbatim:

   A client that attempts to send 0-RTT data MUST remember all other
   transport parameters used by the server that it is able to process.
   The server can remember these transport parameters or can store an
   integrity-protected copy of the values in the ticket and recover the
   information when accepting 0-RTT data.  A server uses the transport
   parameters in determining whether to accept 0-RTT data.

   When sending frames in 0-RTT packets, a client MUST only use
   remembered transport parameters; importantly, it MUST NOT use updated
   values that it learns from the server's updated transport parameters
   or from frames received in 1-RTT packets.  Updated values of
   transport parameters from the handshake apply only to 1-RTT packets.
   For instance, flow control limits from remembered transport
   parameters apply to all 0-RTT packets even if those values are
   increased by the handshake or by frames sent in 1-RTT packets.  A
   server MAY treat the use of updated transport parameters in 0-RTT as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- 7.4.1: "When sending frames in 0-RTT packets, a client MUST only use
remembered transport parameters; importantly, it MUST NOT use updated values
that it learns from the server's updated transport parameters or from frames
received in 1-RTT packets." The limits the frames of a 0-RTT packet are
checked against (`FrameSendOk`) are exactly the remembered ones: not raised
by the new handshake's parameters or by MAX_DATA, MAX_STREAM_DATA or
MAX_STREAMS frames. `remembered` is what the client stored with the session
ticket ("A client that attempts to send 0-RTT data MUST remember all other
transport parameters used by the server that it is able to process"). -/
def ZeroRttSendCtxOk (remembered : ZeroRttLimits) (c : SendCtx) : Prop :=
  c.pt = .zeroRtt →
    c.role = .client ∧
    c.peerMaxData = remembered.initialMaxData ∧
    (∀ s, c.peerMaxStreamData s = remembered.streamData s) ∧
    (∀ d, c.peerStreamLimit d = remembered.streams d) ∧
    c.peerActiveCidLimit = remembered.activeConnectionIdLimit

/- RFC 9000 §7.4.1, verbatim:

   If 0-RTT data is accepted by the server, the server MUST NOT reduce
   any limits or alter any values that might be violated by the client
   with its 0-RTT data.  In particular, a server that accepts 0-RTT data
   MUST NOT set values for the following parameters (Section 18.2) that
   are smaller than the remembered values of the parameters.
-/
/-- 7.4.1: "If 0-RTT data is accepted by the server, the server MUST NOT
reduce any limits or alter any values that might be violated by the client
with its 0-RTT data. In particular, a server that accepts 0-RTT data MUST NOT
set values for the following parameters (Section 18.2) that are smaller than
the remembered values of the parameters." `current` holds the values the
server sets in this handshake. -/
def ZeroRttLimitsKept (remembered current : ZeroRttLimits) : Prop :=
  remembered.activeConnectionIdLimit ≤ current.activeConnectionIdLimit ∧
  remembered.initialMaxData ≤ current.initialMaxData ∧
  remembered.initialMaxStreamDataBidiLocal ≤ current.initialMaxStreamDataBidiLocal ∧
  remembered.initialMaxStreamDataBidiRemote ≤ current.initialMaxStreamDataBidiRemote ∧
  remembered.initialMaxStreamDataUni ≤ current.initialMaxStreamDataUni ∧
  remembered.initialMaxStreamsBidi ≤ current.initialMaxStreamsBidi ∧
  remembered.initialMaxStreamsUni ≤ current.initialMaxStreamsUni

/- RFC 9000 §7.4.1, verbatim:

   A server MUST reject 0-RTT data if the restored values for transport
   parameters cannot be supported.
-/
/-- 7.4.1: whether a server may accept 0-RTT. "A server MUST reject 0-RTT
data if the restored values for transport parameters cannot be supported":
it accepts only when it recovered the remembered values (`restored`; none
when it kept or recovered nothing) and keeps every limit. -/
def ZeroRttAcceptOk (restored : Option ZeroRttLimits) (current : ZeroRttLimits)
    (accepted : Bool) : Prop :=
  accepted = true → ∃ remembered, restored = some remembered ∧ ZeroRttLimitsKept remembered current

/- RFC 9000 §7.4.1, verbatim:

   A client MUST NOT use remembered values for the following parameters:
   ack_delay_exponent, max_ack_delay, initial_source_connection_id,
   original_destination_connection_id, preferred_address,
   retry_source_connection_id, and stateless_reset_token.  The client
   MUST use the server's new values in the handshake instead; if the
   server does not provide new values, the default values are used.
-/
/-- 7.4.1: the transport parameters a client takes only from the handshake
in progress: "A client MUST NOT use remembered values for the following
parameters: ack_delay_exponent, max_ack_delay, initial_source_connection_id,
original_destination_connection_id, preferred_address,
retry_source_connection_id, and stateless_reset_token." Each is the value
the server sent, or none when it sent none. -/
structure HandshakeOnlyParameters where
  ackDelayExponent : Option Nat
  maxAckDelay : Option Nat
  initialSourceConnectionId : Option Bytes
  originalDestinationConnectionId : Option Bytes
  preferredAddress : Option Bytes
  retrySourceConnectionId : Option Bytes
  statelessResetToken : Option Bytes

/- RFC 9000 §7.4.1, verbatim:

   A client MUST NOT use remembered values for the following parameters:
   ack_delay_exponent, max_ack_delay, initial_source_connection_id,
   original_destination_connection_id, preferred_address,
   retry_source_connection_id, and stateless_reset_token.  The client
   MUST use the server's new values in the handshake instead; if the
   server does not provide new values, the default values are used.
-/
/-- 7.4.1: "The client MUST use the server's new values in the handshake
instead; if the server does not provide new values, the default values are
used." `used` is what the client applies in the new connection and `sent`
what the server's transport parameters of this handshake hold; no value from
an earlier connection is an input. 18.2: the default ack_delay_exponent is
3 and the default max_ack_delay is 25 milliseconds; the other five have no
default and are absent when not sent. -/
def HandshakeOnlyParametersOk (sent used : HandshakeOnlyParameters) : Prop :=
  used.ackDelayExponent = some (sent.ackDelayExponent.getD 3) ∧
  used.maxAckDelay = some (sent.maxAckDelay.getD 25) ∧
  used.initialSourceConnectionId = sent.initialSourceConnectionId ∧
  used.originalDestinationConnectionId = sent.originalDestinationConnectionId ∧
  used.preferredAddress = sent.preferredAddress ∧
  used.retrySourceConnectionId = sent.retrySourceConnectionId ∧
  used.statelessResetToken = sent.statelessResetToken

/-! ## Rules the RFCs state with SHOULD, SHOULD NOT or RECOMMENDED

The relations above give every MUST and the outcomes a MAY or SHOULD leaves
open. The definitions below state the sender-side SHOULD, SHOULD NOT and
RECOMMENDED sentences of the sections in scope, as the RFC writes them. An
endpoint that does not follow one is still within the MUST relations. -/

/- RFC 9000 §8.2.1, verbatim:

   An endpoint MAY send multiple PATH_CHALLENGE frames to guard against
   packet loss.  However, an endpoint SHOULD NOT send multiple
   PATH_CHALLENGE frames in a single packet.
-/
/-- 8.2.1: "An endpoint MAY send multiple PATH_CHALLENGE frames to guard
against packet loss. However, an endpoint SHOULD NOT send multiple
PATH_CHALLENGE frames in a single packet." -/
def OnePathChallenge (frames : List Frame) : Prop :=
  (frames.filter fun f => match f with | .pathChallenge _ => true | _ => false).length ≤ 1

/- RFC 9000 §8.2.1, verbatim:

   An endpoint SHOULD NOT probe a new path with packets containing a
   PATH_CHALLENGE frame more frequently than it would send an Initial
   packet.  This ensures that connection migration is no more load on a
   new path than establishing a new connection.
-/
/-- RFC 9000 8.2.1: "An endpoint SHOULD NOT probe a new path with packets containing
a PATH_CHALLENGE frame more frequently than it would send an Initial packet.
This ensures that connection migration is no more load on a new path than
establishing a new connection." `times` are the times this endpoint sent a
packet with a PATH_CHALLENGE frame on the path, oldest first, and
`initialGap i` is the time it would wait between its `i`-th and next
transmission of an Initial packet (RFC 9002 6.2: the probe timeout, doubled
at each expiry). -/
def PathProbeSpacingOk (initialGap : Nat → Nat) (times : List Nat) : Prop :=
  ∀ i earlier later, times[i]? = some earlier → times[i + 1]? = some later →
    earlier + initialGap i ≤ later

/- RFC 9000 §12.2, verbatim:

   Coalescing packets in order of increasing encryption levels (Initial,
   0-RTT, Handshake, 1-RTT; see Section 4.1.4 of [QUIC-TLS]) makes it
   more likely that the receiver will be able to process all the packets
   in a single pass.  A packet with a short header does not include a
   length, so it can only be the last packet included in a UDP datagram.
   An endpoint SHOULD include multiple frames in a single packet if they
   are to be sent at the same encryption level, instead of coalescing
   multiple packets at the same encryption level.
-/
/-- 12.2: "An endpoint SHOULD include multiple frames in a single packet if
they are to be sent at the same encryption level, instead of coalescing
multiple packets at the same encryption level": a datagram holds at most one
packet of each type. -/
def OnePacketPerLevel (pkts : List SentPacket) : Prop :=
  (pkts.filterMap fun p => p.hdr.packetType?).Nodup

/- RFC 9001 §4, verbatim:

   Because packets could be reordered on the wire, QUIC uses the packet
   type to indicate which keys were used to protect a given packet, as
   shown in Table 1.  When packets of different types need to be sent,
   endpoints SHOULD use coalesced packets to send them in the same UDP
   datagram.
-/
/-- RFC 9001 section 4: "When packets of different types need to be sent,
endpoints SHOULD use coalesced packets to send them in the same UDP
datagram." `flight` is the datagrams an endpoint sends on one path at one
time, in order, and `limit` the largest datagram it may send there. A
packet that starts the next datagram either could not follow the earlier
datagram's packets (they do not all carry a Length field, 12.2; it repeats
one of their types; its Destination Connection ID differs, 12.2) or does
not fit with them. -/
def CoalescesWhenPossible (limit : Nat) (flight : List (List SentPacket)) : Prop :=
  ∀ i earlier later first, flight[i]? = some earlier → flight[i + 1]? = some later →
    later.head? = some first →
    (∀ p ∈ earlier, match p.hdr with
      | .initial .. | .zeroRtt .. | .handshake .. => True
      | _ => False) →
    (∀ p ∈ earlier, p.hdr.packetType? ≠ first.hdr.packetType?) →
    (∀ p ∈ earlier, p.hdr.dcid = first.hdr.dcid) →
    limit < (earlier.map fun p => p.wire.length).sum + first.wire.length

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.
-/
/-- 10.3: "the endpoint SHOULD ensure that all packets it sends are at least
22 bytes longer than the minimum connection ID length that it requests the
peer to include in its packets, adding PADDING frames as necessary. This
ensures that any Stateless Reset sent by the peer is indistinguishable from
a valid packet sent to the endpoint." `minCidLen` is the length of the
shortest connection ID this endpoint has issued and the peer has not
retired. -/
def ResetCoverSizeOk (minCidLen : Nat) (wire : Bytes) : Prop := minCidLen + 22 ≤ wire.length

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.
-/
/-- 10.3: "An endpoint that sends a Stateless Reset in response to a packet
that is 43 bytes or shorter SHOULD send a Stateless Reset that is one byte
shorter than the packet it responds to." -/
def StatelessResetShortTriggerOk (trigger dg : Bytes) : Prop :=
  trigger.length ≤ 43 → dg.length + 1 = trigger.length

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.
-/
/-- 10.3: a Stateless Reset that also follows the size recommendation. A
trigger of 21 bytes or fewer then gets no Stateless Reset: the reset would
be shorter than the 21 bytes `StatelessResetEnc` needs. -/
def StatelessResetSendRecommended (unassociated loopState : Prop) (trigger token dg : Bytes) : Prop :=
  StatelessResetSendOk unassociated loopState trigger token dg ∧
  StatelessResetShortTriggerOk trigger dg

/- RFC 9000 §5.1.2, verbatim:

   Endpoints SHOULD NOT issue updates of the Retire Prior To field
   before receiving RETIRE_CONNECTION_ID frames that retire all
   connection IDs indicated by the previous Retire Prior To value.
-/
/-- 5.1.2: "Endpoints SHOULD NOT issue updates of the Retire Prior To field
before receiving RETIRE_CONNECTION_ID frames that retire all connection IDs
indicated by the previous Retire Prior To value." `retiredByPeer seq`: a
RETIRE_CONNECTION_ID frame for sequence number `seq` was received. -/
def RetirePriorToUpdateOk (ss : SendState) (retiredByPeer : Nat → Prop) : Frame → Prop
  | .newConnectionId _ rpt _ _ =>
      ss.rptSent < rpt → ∀ p ∈ ss.cidsIssued, p.1 < ss.rptSent → retiredByPeer p.1
  | _ => True

/- RFC 9000 §3.5, verbatim:

   If an application is no longer interested in the data it is receiving
   on a stream, it can abort reading the stream and specify an
   application error code.

   If the stream is in the "Recv" or "Size Known" state, the transport
   SHOULD signal this by sending a STOP_SENDING frame to prompt closure
   of the stream in the opposite direction.  This typically indicates
   that the receiving application is no longer reading data it receives
   from the stream, but it is not a guarantee that incoming data will be
   ignored.
-/
/-- 3.5: "If an application is no longer interested in the data it is
receiving on a stream, it can abort reading the stream and specify an
application error code. If the stream is in the "Recv" or "Size Known"
state, the transport SHOULD signal this by sending a STOP_SENDING frame to
prompt closure of the stream in the opposite direction." The frame owed
when the application aborts reading stream `s` with `code`. -/
def AbortReadingDue (c : SendCtx) (s code : Nat) (f : Frame) : Prop :=
  (c.recvPhase s = .recv ∨ c.recvPhase s = .sizeKnown) ∧ f = .stopSending s code

/- RFC 9000 §17.2.3, verbatim:

   After a client receives a Retry packet, 0-RTT packets are likely to
   have been lost or discarded by the server.  A client SHOULD attempt
   to resend data in 0-RTT packets after it sends a new Initial packet.
   New packet numbers MUST be used for any new packets that are sent; as
   described in Section 17.2.5.3, reusing packet numbers could
   compromise packet protection.
-/
/-- 17.2.3: "A client SHOULD attempt to resend data in 0-RTT packets after
it sends a new Initial packet. New packet numbers MUST be used for any new
packets that are sent" (the second sentence is `PnSequenceOk`). `sentBefore`
and `sentAfter` are the stream bytes the client's 0-RTT packets carried
before and after the new Initial, by stream and offset: every byte sent
before is sent again, unchanged. -/
def ZeroRttResent (sentBefore sentAfter : Nat → Nat → Option UInt8) : Prop :=
  ∀ s offset b, sentBefore s offset = some b → sentAfter s offset = some b

/- RFC 9001 §4.1.4, verbatim:

   However, a TLS implementation could perform some of its processing
   asynchronously.  In particular, the process of validating a
   certificate can take some time.  While waiting for TLS processing to
   complete, an endpoint SHOULD buffer received packets if they might be
   processed using keys that are not yet available.  These packets can
   be processed once keys are provided by TLS.  An endpoint SHOULD
   continue to respond to packets that can be processed during this
   time.
-/
/-- RFC 9001 4.1.4: "While waiting for TLS processing to complete, an
endpoint SHOULD buffer received packets if they might be processed using
keys that are not yet available. These packets can be processed once keys
are provided by TLS." `keysComing pt`: TLS has not yet provided the receive
keys of packet type `pt` and can still provide them (they are neither held
nor discarded). A packet of such a type that may be buffered
(`RecvOutcomeExact`) is buffered, not dropped. -/
def BufferWhileKeysComing (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (keysComing : PacketType → Prop) (wire : Bytes) (o : Outcome) : Prop :=
  RecvOutcomeExact rc gcm P suite hpKey aead st dcidSeq wire .buffer →
  (∃ pt, WirePacketType wire pt ∧ keysComing pt) → o = .buffer

end QuicSpec

end
