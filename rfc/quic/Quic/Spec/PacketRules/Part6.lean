import Quic.Spec.PacketRules.Part5

section

namespace QuicSpec

/- RFC 9001 §6.2, verbatim:

   A peer is permitted to initiate a key update after receiving an
   acknowledgment of a packet in the current key phase.  An endpoint
   detects a key update when processing a packet with a key phase that
   differs from the value used to protect the last packet it sent.  To
   process this packet, the endpoint uses the next packet protection key
   and IV.  See Section 6.3 for considerations about generating these
   keys.
-/
/- RFC 9001 §6.5, verbatim:

   As packets protected with keys from the next key phase use the same
   Key Phase value as those protected with keys from the previous key
   phase, it is necessary to distinguish between the two if packets
   protected with old keys are to be processed.  This can be done using
   packet numbers.  A recovered packet number that is lower than any
   packet number from the current key phase uses the previous packet
   protection keys; a recovered packet number that is higher than any
   packet number from the current key phase requires the use of the next
   packet protection keys.
-/
/- RFC 9001 §6.1, verbatim:

   An endpoint MUST retain old keys until it has successfully
   unprotected a packet sent using the new keys.  An endpoint SHOULD
   retain old keys for some time after unprotecting a packet sent using
   the new keys.  Discarding old keys too early can cause delayed
   packets to be discarded.  Discarding packets will be interpreted as
   packet loss by the peer and could adversely affect performance.
-/
/- RFC 9001 §6.5, verbatim:

   For receiving packets during a key update, packets protected with
   older keys might arrive if they were delayed by the network.
   Retaining old packet protection keys allows these packets to be
   successfully processed.
-/
/-- The key generations a receiver MUST try before it may discard a packet
whose protection it cannot remove: every held key that can have protected
it, except where the packet number comparison of RFC 9001 6.5 rules one out.
* Current keys: always (6.3).
* Next keys, on a changed Key Phase: 6.2 "To process this packet, the
  endpoint uses the next packet protection key and IV". 6.5: "A recovered
  packet number that is lower than any packet number from the current key
  phase uses the previous packet protection keys", so a receiver that holds
  the previous keys may skip the next ones for such a packet.
* Previous keys, on a changed Key Phase, when held (6.1: "MUST retain old
  keys until it has successfully unprotected a packet sent using the new
  keys"; 6.5: "Retaining old packet protection keys allows these packets to be
  successfully processed"). 6.5: "a recovered packet number that is higher than any
  packet number from the current key phase requires the use of the next
  packet protection keys", so a receiver that holds the next keys may skip
  the previous ones for such a packet. -/
def MustTryGen (rc : RecvConn) (p : Packet) (pt : PacketType) (full gen : Nat) : Prop :=
  rc.keysHeld pt (p.keyVersion rc.negotiatedVersion) gen ∧
  match pt with
  | .oneRtt =>
      keyPhaseOf gen = p.keyPhase ∧
      (gen = rc.curGen ∨
        (gen = rc.curGen + 1 ∧
          ¬ (0 < rc.curGen ∧ rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen - 1) ∧
              (∃ q, rc.pnGen q = some rc.curGen) ∧ ∀ q, rc.pnGen q = some rc.curGen → full < q)) ∨
        (gen + 1 = rc.curGen ∧
          ¬ (rc.keysHeld .oneRtt rc.negotiatedVersion (rc.curGen + 1) ∧
              (∃ q, rc.pnGen q = some rc.curGen) ∧ ∀ q, rc.pnGen q = some rc.curGen → q < full)))
  | _ => gen = 0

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
/- RFC 9001 §5.3, verbatim:

   When constructing packets, the AEAD function is applied prior to
   applying header protection; see Section 5.4.  The unprotected packet
   header is part of the associated data (A).  When processing packets,
   an endpoint first removes the header protection.
-/
/-- Header protection removed from `wire` with the key for its packet type
and version (the cipher of `hpCipherFor`, RFC 9001 5.4.1, with a key of that
cipher's length), giving packet `p` of type `pt` whose full packet number is
`full`; the AEAD with the keys of generation `gen`, which the receiver
holds, then returns `opened`. A packet too short for the header protection
sample has no such reading (RFC 9001 5.4.2). -/
def Decoded (rc : RecvConn) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen)
    (wire : Bytes) (p : Packet) (pt : PacketType) (full gen : Nat) (opened : Option Bytes) : Prop :=
  let v := p.keyVersion rc.negotiatedVersion
  (hpKey pt v).length = (hpCipherFor pt suite).keyLen ∧
  ∃ pnOff, PnOffsetOf rc.cidLen wire pnOff ∧ SampleComplete pnOff wire ∧
    PacketImage rc.cidLen p (hpUnprotect P (hpCipherFor pt suite) (hpKey pt v) pnOff wire) pnOff ∧
    p.packetType? = some pt ∧
    PnDecode (rc.expected pt.space) p.pnLen p.truncPn full ∧
    -- RFC 9000 section 12.3: the raw Appendix A.3 candidate can reach
    -- 2^62 at exhaustion; it must not become a decoded packet number.
    full < 2 ^ 62 ∧
    KeyGenAllowed rc p pt gen ∧
    -- The associated data is the header through the packet number, after
    -- header protection is removed (RFC 9001 5.3).
    aead pt v gen ((hpUnprotect P (hpCipherFor pt suite) (hpKey pt v) pnOff wire).take (pnOff + p.pnLen))
      full p.payload = opened

/- RFC 9000 §12.3, verbatim:

   A receiver MUST discard a newly unprotected packet unless it is
   certain that it has not processed another packet with the same packet
   number from the same packet number space.  Duplicate suppression MUST
   happen after removing packet protection for the reasons described in
   Section 9.5 of [QUIC-TLS].
-/
/-- 12.3: "A receiver MUST discard a newly unprotected packet unless it is
certain that it has not processed another packet with the same packet number
from the same packet number space." The receiver is certain when the number
is not processed and not below its kept minimum. -/
def CertainNew (rc : RecvConn) (sp : Space) (n : Nat) : Prop :=
  ¬ rc.processed sp n ∧ rc.dropBelow sp ≤ n

/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9001 6.4: "An endpoint that successfully removes protection with old
keys when newer keys were used for packets with lower packet numbers MUST
treat this as a connection error of type KEY_UPDATE_ERROR." -/
def OldKeysAfterNew (rc : RecvConn) (full gen : Nat) : Prop :=
  ∃ q h, q < full ∧ rc.pnGen q = some h ∧ h > gen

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
/-- RFC 9001 6.2: "If an endpoint detects a second update before it has sent
any packets with updated keys containing an acknowledgment for the packet
that initiated the key update ... An endpoint MAY treat such consecutive key
updates as a connection error of type KEY_UPDATE_ERROR." -/
def ConsecutiveUpdate (rc : RecvConn) (gen : Nat) : Prop :=
  gen > rc.curGen ∧ rc.peerUpdateUnacked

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
/-- 17.2.5.3: "A server MAY treat a packet that contains a different
cryptographic handshake message as a connection error or discard it." A
different message is a CRYPTO byte inside the range of the first message
that differs from it (`CryptoMatches`); data past that range, such as a
second ClientHello after a HelloRetryRequest (17.2.2), is not a change. -/
def HelloChanged (rc : RecvConn) (pt : PacketType) (plain : Bytes) : Prop :=
  rc.role = .server ∧ pt = .initial ∧
  ∃ h items, rc.helloBeforeRetry = some h ∧ PrefixParse plain items [] ∧
    ¬ CryptoMatches h (items.map Prod.fst)

/- RFC 9000 §14.1, verbatim:

   A server MUST discard an Initial packet that is carried in a UDP
   datagram with a payload that is smaller than the smallest allowed
   maximum datagram size of 1200 bytes.  A server MAY also immediately
   close the connection by sending a CONNECTION_CLOSE frame with an
   error code of PROTOCOL_VIOLATION; see Section 10.2.3.
-/
/-- 14.1: a server MAY also close with PROTOCOL_VIOLATION on an Initial in a
datagram below 1200 bytes (in place of only discarding it). -/
def SmallInitialCloseAllowed (rc : RecvConn) (wire : Bytes) : Prop :=
  rc.role = .server ∧ (∃ v, longTypeOf? wire = some (v, .initial)) ∧ rc.datagramLen < 1200

/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/- RFC 9000 §10.3, verbatim:

   Endpoints MUST send Stateless Resets formatted as a packet with a
   short header.  However, endpoints MUST treat any packet ending in a
   valid stateless reset token as a Stateless Reset, as other QUIC
   versions might allow the use of a long header.
-/
/-- 10.3.1: "If the last 16 bytes of the datagram are identical in value to
a stateless reset token, the endpoint MUST enter the draining period";
"endpoints MUST treat any packet ending in a valid stateless reset token as
a Stateless Reset" (10.3). -/
def TailIsResetToken (rc : RecvConn) : Prop :=
  rc.datagramTail.length = 16 ∧ rc.datagramTail ∈ rc.resetTokens

/- RFC 9000 §10.3.1, verbatim:

   This comparison can be performed for every inbound datagram.
   Endpoints MAY skip this check if any packet from a datagram is
   successfully processed.  However, the comparison MUST be performed
   when the first packet in an incoming datagram either cannot be
   associated with a connection or cannot be decrypted.
-/
/-- 10.3.1: "the comparison MUST be performed when the first packet in an
incoming datagram either cannot be associated with a connection or cannot be
decrypted" ("Endpoints MAY skip this check if any packet from a datagram is
successfully processed"). When it is performed and matches, only the
Stateless Reset outcome is allowed. -/
def MustTreatAsReset (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  rc.firstInDatagram ∧ ¬ rc.datagramProcessed ∧ TailIsResetToken rc ∧
  ¬ (¬ MustDiscardHeader rc gcm wire ∧
      ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain))

/- RFC 9000 §17.2.5.3, verbatim:

   A client MUST NOT reset the packet number for any packet number space
   after processing a Retry packet.  In particular, 0-RTT packets
   contain confidential information that will most likely be
   retransmitted on receiving a Retry packet.  The keys used to protect
   these new 0-RTT packets will not change as a result of responding to
   a Retry packet.  However, the data sent in these packets could be
   different than what was sent earlier.  Sending these new packets with
   the same packet number is likely to compromise the packet protection
   for those packets because the same key and nonce could be used to
   protect different content.  A server MAY abort the connection if it
   detects that the client reset the packet number.
-/
/-- 17.2.5.3: "A client MUST NOT reset the packet number for any packet
number space after processing a Retry packet"; "A server MAY abort the
connection if it detects that the client reset the packet number". A
packet authenticated with the distinct Retry destination proves it was
constructed afterwards; its number must exceed all pre-Retry numbers.
Merely receiving a delayed or duplicated pre-Retry packet is no evidence
of resetting (12.3). -/
def PnResetAfterRetry (rc : RecvConn) (p : Packet) (pt : PacketType) (full : Nat) : Prop :=
  rc.role = .server ∧
  -- A delayed pre-Retry packet can legitimately have a lower number.
  -- 7.2 and 17.2.5.1 establish that this distinct destination was learned
  -- from Retry, so this authenticated packet was made afterwards.
  (∃ d, rc.retryScid = some d ∧ d ≠ rc.originalDcid ∧ p.dcid = d) ∧
  ∃ q, rc.pnsBeforeRetry pt.space q ∧ full ≤ q

/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/-- RFC 9001 6.6: the packet `wire` fails authentication: it is not
discarded on its header, it decodes, and removing packet protection fails
with every key tried. -/
def AuthFails (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ MustDiscardHeader rc gcm wire ∧
  (∃ p pt full gen, Decoded rc P suite hpKey aead wire p pt full gen none) ∧
  ¬ ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain)

/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/-- RFC 9001 6.6: the integrity limit is exceeded, counting this packet
when it fails authentication. -/
def IntegrityExceeded (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ IntegWithin suite rc.smallRecv rc.authFailures ∨
  (AuthFails rc gcm P suite hpKey aead wire ∧ ¬ IntegWithin suite rc.smallRecv (rc.authFailures + 1))

/- RFC 9001 §6.6, verbatim:

   In addition to counting packets sent, endpoints MUST count the number
   of received packets that fail authentication during the lifetime of a
   connection.  If the total number of received packets that fail
   authentication within the connection, across all keys, exceeds the
   integrity limit for the selected AEAD, the endpoint MUST immediately
   close the connection with a connection error of type
   AEAD_LIMIT_REACHED and not process any more packets.
-/
/-- RFC 9001 6.6: this packet is the failure that takes the count past the
integrity limit. "If the total number of received packets that fail
authentication within the connection, across all keys, exceeds the
integrity limit for the selected AEAD, the endpoint MUST immediately close
the connection with a connection error of type AEAD_LIMIT_REACHED and not
process any more packets." -/
def IntegrityCrossed (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  AuthFails rc gcm P suite hpKey aead wire ∧ IntegWithin suite rc.smallRecv rc.authFailures ∧
  ¬ IntegWithin suite rc.smallRecv (rc.authFailures + 1)

/- RFC 9000 §5.2, verbatim:

   Packets that are matched to an existing connection are discarded if
   the packets are inconsistent with the state of that connection.  For
   example, packets are discarded if they indicate a different protocol
   version than that of the connection or if the removal of packet
   protection is unsuccessful once the expected keys are available.
-/
/- RFC 9000 §10.3.1, verbatim:

   If the last 16 bytes of the datagram are identical in value to a
   stateless reset token, the endpoint MUST enter the draining period
   and not send any further packets on this connection.
-/
/- RFC 9000 §17.2.5.3, verbatim:

   A client MUST NOT reset the packet number for any packet number space
   after processing a Retry packet.  In particular, 0-RTT packets
   contain confidential information that will most likely be
   retransmitted on receiving a Retry packet.  The keys used to protect
   these new 0-RTT packets will not change as a result of responding to
   a Retry packet.  However, the data sent in these packets could be
   different than what was sent earlier.  Sending these new packets with
   the same packet number is likely to compromise the packet protection
   for those packets because the same key and nonce could be used to
   protect different content.  A server MAY abort the connection if it
   detects that the client reset the packet number.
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
/-- The outcomes allowed for one packet with a packet number (Initial,
0-RTT, Handshake, 1-RTT), received as `wire`. `suite` is the AEAD of the
cipher suite TLS selected (Initial packets use AES-128 header protection
regardless); `hpKey` gives the header protection key per packet type and
version. The receiver's state must meet `RecvConnOk` (`RecvAllowed`). -/
def RecvOutcomeExact (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (wire : Bytes) : Outcome → Prop
  | .statelessReset => TailIsResetToken rc
  | .buffer =>
      -- 12.2 permits retaining packets that cannot yet be decrypted, but
      -- does not waive required header discards or the complete sample.
      ¬ MustDiscardHeader rc gcm wire ∧
      ¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
      ¬ IntegrityExceeded rc gcm P suite hpKey aead wire ∧
      -- The complete long-header Length must delimit this packet even
      -- before its protected packet number can be read (12.2).
      FirstPacket wire wire [] ∧
      (∃ pnOff, PnOffsetOf rc.cidLen wire pnOff ∧ SampleComplete pnOff wire) ∧
      ¬ ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain)
  | .discard =>
      ¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
      -- RFC 9001 6.6: the failure that crosses the integrity limit closes.
      ¬ IntegrityCrossed rc gcm P suite hpKey aead wire ∧
      (MustDiscardHeader rc gcm wire ∨
        -- No packet decodes (malformed header, or too short for the sample:
        -- RFC 9001 5.4.2 MUST discard).
        (¬ ∃ p pt full gen o, Decoded rc P suite hpKey aead wire p pt full gen o) ∨
        -- Removing packet protection fails (RFC 9000 5.2: "the removal of
        -- packet protection is unsuccessful once the expected keys are
        -- available"; 12.2) with every key the receiver must try (RFC 9001
        -- 6.1, 6.2, 6.3, 6.5; `MustTryGen`). A receiver that has not yet the
        -- keys for a packet has no reading of it (`KeyGenAllowed`) and falls
        -- under the case above.
        (∃ p pt full, (∃ gen, Decoded rc P suite hpKey aead wire p pt full gen none) ∧
          ∀ gen o, MustTryGen rc p pt full gen → Decoded rc P suite hpKey aead wire p pt full gen o →
            o = none) ∨
        (∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
          -- 12.3: not certain the packet number is new: MUST discard.
          (¬ CertainNew rc pt.space full ∨
            -- 17.2.2: a client receiving an Initial with a token may discard.
            (rc.role = .client ∧ pt = .initial ∧ p.token ≠ []) ∨
            -- 17.2.5.3: a changed handshake message after Retry.
            HelloChanged rc pt plain ∨
            -- RFC 9000 5.2 and 17.2.2: an invalid Initial MAY be discarded.
            (pt = .initial ∧
              (p.reserved? ≠ some 0 ∨ ∃ e, PayloadErrorAllowed ⟨pt, dcidSeq, gen⟩ st plain e)))))
  | .close e =>
      -- 10.3.1: when the datagram must be treated as a Stateless Reset, the
      -- endpoint "MUST enter the draining period and not send any further
      -- packets", so it may not send this CONNECTION_CLOSE.
      (¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
        SmallInitialCloseAllowed rc wire ∧ e = .protocolViolation) ∨
      -- RFC 9001 6.6: AEAD_LIMIT_REACHED once the integrity limit is
      -- exceeded.
      (¬ MustTreatAsReset rc gcm P suite hpKey aead wire ∧
        IntegrityExceeded rc gcm P suite hpKey aead wire ∧ e = .aeadLimitReached) ∨
      -- 17.2.5.3: "A server MAY abort the connection if it detects that the
      -- client reset the packet number" (the RFC names no error code).
      (¬ MustDiscardHeader rc gcm wire ∧ IntegWithin suite rc.smallRecv rc.authFailures ∧
        ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
          PnResetAfterRetry rc p pt full) ∨
      (¬ MustDiscardHeader rc gcm wire ∧
        -- RFC 9001 6.6: no packets are processed past the integrity limit.
        IntegWithin suite rc.smallRecv rc.authFailures ∧
        ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
          CertainNew rc pt.space full ∧
          -- 17.2 and 17.3.1: non-zero reserved bits after removing both
          -- protections MUST be a PROTOCOL_VIOLATION.
          ((p.reserved? ≠ some 0 ∧ e = .protocolViolation) ∨
            -- 17.2.2: non-zero Token Length at a client: PROTOCOL_VIOLATION.
            (rc.role = .client ∧ pt = .initial ∧ p.token ≠ [] ∧ e = .protocolViolation) ∨
            -- RFC 9001 6.4 (MUST) and 6.2 (MAY): KEY_UPDATE_ERROR.
            (pt = .oneRtt ∧ OldKeysAfterNew rc full gen ∧ e = .keyUpdateError) ∨
            (pt = .oneRtt ∧ ConsecutiveUpdate rc gen ∧ e = .keyUpdateError) ∨
            -- 17.2.5.3: "a connection error" (the RFC names no code).
            HelloChanged rc pt plain ∨
            PayloadErrorAllowed ⟨pt, dcidSeq, gen⟩ st plain e))
  | .accept p full frames =>
      ¬ MustDiscardHeader rc gcm wire ∧
      -- RFC 9001 6.6: "not process any more packets" past the integrity limit.
      IntegWithin suite rc.smallRecv rc.authFailures ∧
      ∃ pt gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain) ∧
        CertainNew rc pt.space full ∧
        p.reserved? = some 0 ∧
        -- 17.2.2: a client MUST discard or close on an Initial with a token.
        ¬ (rc.role = .client ∧ pt = .initial ∧ p.token ≠ []) ∧
        -- RFC 9001 6.4: a MUST error.
        ¬ (pt = .oneRtt ∧ OldKeysAfterNew rc full gen) ∧
        PayloadAcceptAllowed ⟨pt, dcidSeq, gen⟩ st plain frames

/- RFC 9000 §11, verbatim:

   The most appropriate error code (Section 20) SHOULD be included in
   the frame that signals the error.  Where this specification
   identifies error conditions, it also identifies the error code that
   is used; though these are worded as requirements, different
   implementation strategies might lead to different errors being
   reported.  In particular, an endpoint MAY use any applicable error
   code when it detects an error condition; a generic error code (such
   as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
   of specific error codes.
-/
/-- RFC 9000 section 11: a generic connection error may replace a
specific error. This choice changes only the reported close code, never
the conditions under which a packet can be accepted. -/
def RecvOutcomeOk (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (wire : Bytes) (o : Outcome) : Prop :=
  match o with
  | .close reported => reported.Valid ∧ ∃ specified, ErrorCodeAllowed specified reported ∧
      RecvOutcomeExact rc gcm P suite hpKey aead st dcidSeq wire (.close specified)
  | _ => RecvOutcomeExact rc gcm P suite hpKey aead st dcidSeq wire o

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/- RFC 9000 §12.3, verbatim:

   A receiver MUST discard a newly unprotected packet unless it is
   certain that it has not processed another packet with the same packet
   number from the same packet number space.  Duplicate suppression MUST
   happen after removing packet protection for the reasons described in
   Section 9.5 of [QUIC-TLS].
-/
/-- What a receiver may do with one packet with a packet number: its state
meets the requirements of `RecvConnOk` (the keys it must hold, the
connection IDs it must accept), and the outcome is one `RecvOutcomeOk`
allows. -/
def RecvAllowed (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (dcidSeq : Option Nat)
    (wire : Bytes) (o : Outcome) : Prop :=
  RecvConnOk rc ∧ RecvStateOk st ∧ st.role = rc.role ∧
  (DcidMatches rc wire → DcidSequenceMatches rc wire dcidSeq) ∧
  RecvOutcomeOk rc gcm P suite hpKey aead st dcidSeq wire o

/- RFC 9000 §17.2.5.2, verbatim:

   A client MUST accept and process at most one Retry packet for each
   connection attempt.  After the client has received and processed an
   Initial or Retry packet from the server, it MUST discard any
   subsequent Retry packets that it receives.
-/
/-- A client keeps a Retry exactly when none of the discard rules of
17.2.5.1, 17.2.5.2 and RFC 9369 4.1 applies (`MustDiscardHeader`). -/
def RetryAccepted (rc : RecvConn) (gcm : AesGcm128) (wire : Bytes) (p : Packet) : Prop :=
  rc.role = .client ∧ ¬ MustDiscardHeader rc gcm wire ∧
  (∃ v u d s token tag, p = .retry v u d s token tag) ∧ PacketImage rc.cidLen p wire 0
/- RFC 9000 §12.2, verbatim:

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/-- RFC 9000 12.2 and 12.4: state after the outcome of one packet. A
successful payload advances frame state in order; a discarded or buffered
packet has no frame effects. Closing or reset terminates frame processing. -/
def RecvState.afterOutcome (st : RecvState) : Outcome → RecvState
  | .accept p _ frames =>
      match p.packetType? with
      | some pt => frames.foldl (fun state f => state.advance pt.space f) st
      | none => st
  | .close _ | .statelessReset => { st with connectionClosed := true }
  | .discard | .buffer => st

/- RFC 9000 §17.1, verbatim:

   At a receiver, protection of the packet number is removed prior to
   recovering the full packet number.  The full packet number is then
   reconstructed based on the number of significant bits present, the
   value of those bits, and the largest packet number received in a
   successfully authenticated packet.  Recovering the full packet number
   is necessary to successfully complete the removal of packet
   protection.

   Once header protection is removed, the packet number is decoded by
   finding the packet number value that is closest to the next expected
   packet.  The next expected packet is the highest received packet
   number plus one.  Pseudocode and an example for packet number
   decoding can be found in Appendix A.3.
-/
/-- RFC 9000 12.2, 12.3 and 17.1: packet-number state between two packet
attempts. TLS-owned keys can become available between attempts, but the
number history cannot be reset when moving to the next coalesced packet. -/
def CoalescedNumberProgress (before after : RecvConn) (outcome : Outcome) : Prop :=
  before.role = after.role ∧ before.originalVersion = after.originalVersion ∧
  before.originalDcid = after.originalDcid ∧
  (∀ sp, before.dropBelow sp ≤ after.dropBelow sp) ∧
  match outcome with
  | .accept p n _ =>
      ∃ pt, p.packetType? = some pt ∧
        (∀ sp q, after.processed sp q ↔ before.processed sp q ∨ (sp = pt.space ∧ q = n)) ∧
        (after.initialAbandoned ↔ before.initialAbandoned ∨ (before.role = .server ∧ pt = .handshake))
  | _ => (∀ sp q, after.processed sp q ↔ before.processed sp q) ∧
      (after.initialAbandoned ↔ before.initialAbandoned)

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
/-- RFC 9000 5.1.1, 7.2, 12.2 and 19.16: processing a coalesced packet
cannot make later packets unmatched by forgetting connection IDs. Only
received RETIRE_CONNECTION_ID frames permit removing issued IDs here. -/
def CoalescedIdentityProgress (before after : RecvConn) (outcome : Outcome) : Prop :=
  before.cidLen = after.cidLen ∧ (before.addrMatches ↔ after.addrMatches) ∧
  (before.oneRttKeysReady → after.oneRttKeysReady ∧ before.negotiatedVersion = after.negotiatedVersion) ∧
  (before.peerHandshakeConfirmed → after.peerHandshakeConfirmed) ∧
  (before.curGen = after.curGen → before.acknowledgedCurrentKeyPhase → after.acknowledgedCurrentKeyPhase) ∧
  before.issuedCidSeqs = after.issuedCidSeqs ∧ before.resetTokens = after.resetTokens ∧
  (after.peerScid = match outcome with
    | .accept (.initial _ _ _ scid _ _ _ _) _ _ => before.peerScid.or (some scid)
    | _ => before.peerScid) ∧
  (after.sawServerInitialOrRetry ↔ before.sawServerInitialOrRetry ∨
    (before.role = .client ∧ ∃ v r d s token len pn payload full frames,
      outcome = .accept (.initial v r d s token len pn payload) full frames)) ∧
  let frames := match outcome with | .accept _ _ fs => fs | _ => []
  let retired := fun d => ∃ seq, .retireConnectionId seq ∈ frames ∧ (seq, d) ∈ before.issuedCidSeqs
  (∀ d ∈ before.localCids, ¬ retired d → d ∈ after.localCids) ∧
  (∀ d ∈ after.localCids, d ∈ before.localCids) ∧
  (∀ d, d ∈ after.activeIssuedCids ↔ d ∈ before.activeIssuedCids ∧ ¬ retired d) ∧
  -- RFC 9369 4.1: a client also learns the version from a differing long
  -- header carrying only ACKs; once learned, it does not change.
  ((¬ ∃ f ∈ frames, f.IsCrypto) → before.negotiatedVersion = after.negotiatedVersion ∨
    before.role = .client ∧ ∃ v r d s len pn payload full,
      v ≠ before.originalVersion ∧ after.negotiatedVersion = v ∧
      (outcome = .accept (.initial v r d s [] len pn payload) full frames ∨
       outcome = .accept (.handshake v r d s len pn payload) full frames))

/- RFC 9000 §17.1, verbatim:

   At a receiver, protection of the packet number is removed prior to
   recovering the full packet number.  The full packet number is then
   reconstructed based on the number of significant bits present, the
   value of those bits, and the largest packet number received in a
   successfully authenticated packet.  Recovering the full packet number
   is necessary to successfully complete the removal of packet
   protection.
-/
/-- RFC 9000 17.1: reconstruction tracks successfully authenticated packet
numbers, even if an authenticated Initial is subsequently discarded for an
invalid payload. This differs from the processed-packet duplicate set. -/
def CoalescedExpectedProgress (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (before after : RecvConn) (wire : Bytes) : Prop :=
  (MustDiscardHeader before gcm wire ∧ after.expected = before.expected) ∨
  (¬ MustDiscardHeader before gcm wire ∧
    ((∃ p pt n gen plain, Decoded before P suite hpKey aead wire p pt n gen (some plain) ∧
      ∀ sp, after.expected sp = if sp = pt.space then max (before.expected sp) (n + 1)
        else before.expected sp) ∨
    ((¬ ∃ p pt n gen plain, Decoded before P suite hpKey aead wire p pt n gen (some plain)) ∧
      after.expected = before.expected)))

/- RFC 9000 §12.2, verbatim:

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/-- RFC 9000 12.2: one actual packet-processing attempt, with the keys
available at that point. The context is not a replacement for processing:
the trace below requires the wire outcome and serial state transitions. -/
structure ReceiveAttempt where
  conn : RecvConn
  dcidSeq : Option Nat
  outcome : Outcome

/- RFC 9001 §6.2, verbatim:

   If a packet is successfully processed using the next key and IV, then
   the peer has initiated a key update.  The endpoint MUST update its
   send keys to the corresponding key phase in response, as described in
   Section 6.1.  Sending keys MUST be updated before sending an
   acknowledgment for the packet that was received with updated keys.
   By acknowledging the packet that triggered the key update in a packet
   protected with the updated keys, the endpoint signals that the key
   update is complete.
-/
/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9001 6.2 and 6.4: successful packets retain the authenticated
generation and advance receive keys monotonically across a datagram. -/
def CoalescedKeyProgress (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen)
    (before after : RecvConn) (wire : Bytes) (outcome : Outcome) : Prop :=
  match outcome with
  | .accept p full _ =>
      ∃ pt gen plain, Decoded before P suite hpKey aead wire p pt full gen (some plain) ∧
        (if pt = .oneRtt then
          after.curGen = max before.curGen gen ∧
          after.pnGen = (fun q => if q = full then some gen else before.pnGen q)
        else after.curGen = before.curGen ∧ after.pnGen = before.pnGen)
  | _ => after.curGen = before.curGen ∧ after.pnGen = before.pnGen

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
/-- RFC 9000 12.2 and RFC 9001 6.6: each packet is attempted independently,
including after failed decryption. Frame effects, duplicate suppression,
and authentication-failure counting carry across attempts. Different DCIDs
may be ignored as permitted by 12.2. TLS key availability is a per-attempt
environment input, since TLS message processing is a separate protocol. -/
inductive CoalescedChecks (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (firstDcid : Bytes) :
    RecvState → List Bytes → List ReceiveAttempt → Prop
  | nil {st} : CoalescedChecks gcm P suite hpKey aead firstDcid st [] []
  | cons {st wire wires attempt attempts} :
      (if st.connectionClosed then attempt.outcome = .discard else
        RecvAllowed attempt.conn gcm P suite hpKey aead st attempt.dcidSeq wire attempt.outcome ∨
        (attempt.outcome = .discard ∧ ∃ d, WireDcid attempt.conn.cidLen wire d ∧ d ≠ firstDcid)) →
      (∀ next rest, attempts = next :: rest →
        CoalescedNumberProgress attempt.conn next.conn attempt.outcome ∧
        CoalescedIdentityProgress attempt.conn next.conn attempt.outcome ∧
        CoalescedKeyProgress P suite hpKey aead attempt.conn next.conn wire attempt.outcome ∧
        (CoalescedExpectedProgress gcm P suite hpKey aead attempt.conn next.conn wire ∨
          (next.conn.expected = attempt.conn.expected ∧
            (st.connectionClosed = true ∨ (attempt.outcome = .discard ∧
              ∃ d, WireDcid attempt.conn.cidLen wire d ∧ d ≠ firstDcid)))) ∧
        ((next.conn.authFailures = attempt.conn.authFailures ∧
            (st.connectionClosed = true ∨ (attempt.outcome = .discard ∧
              ∃ d, WireDcid attempt.conn.cidLen wire d ∧ d ≠ firstDcid))) ∨
          (AuthFails attempt.conn gcm P suite hpKey aead wire ∧
            next.conn.authFailures = attempt.conn.authFailures + 1) ∨
          (¬ AuthFails attempt.conn gcm P suite hpKey aead wire ∧
            next.conn.authFailures = attempt.conn.authFailures))) →
      CoalescedChecks gcm P suite hpKey aead firstDcid
        (st.afterOutcome attempt.outcome) wires attempts →
      CoalescedChecks gcm P suite hpKey aead firstDcid st (wire :: wires) (attempt :: attempts)

/- RFC 9000 §12.2, verbatim:

   Every QUIC packet that is coalesced into a single UDP datagram is
   separate and complete.  The receiver of coalesced QUIC packets MUST
   individually process each QUIC packet and separately acknowledge
   them, as if they were received as the payload of different UDP
   datagrams.  For example, if decryption fails (because the keys are
   not available or for any other reason), the receiver MAY either
   discard or buffer the packet for later processing and MUST attempt to
   process the remaining packets.
-/
/- RFC 9000 §10.3.1, verbatim:

   An endpoint detects a potential Stateless Reset using the trailing 16
   bytes of the UDP datagram.  An endpoint remembers all stateless reset
   tokens associated with the connection IDs and remote addresses for
   datagrams it has recently sent.  This includes Stateless Reset Token
   field values from NEW_CONNECTION_ID frames and the server's transport
   parameters but excludes stateless reset tokens associated with
   connection IDs that are either unused or retired.  The endpoint
   identifies a received datagram as a Stateless Reset by comparing the
   last 16 bytes of the datagram with all stateless reset tokens
   associated with the remote address on which the datagram was
   received.
-/
/-- RFC 9000 12.2 and 10.3.1: a complete protected-datagram receive trace.
Every slice has an outcome. Datagram length, reset suffix, and the exception
for a successfully processed coalesced packet are derived from this same
datagram and trace, not independently chosen inputs. Retry and Version
Negotiation have their own receive relations. -/
def CoalescedRecvAllowed (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState) (wire : Bytes)
    (attempts : List ReceiveAttempt) : Prop :=
  ∃ packets first firstDcid,
    DatagramSlices wire packets ∧ packets.head? = some first ∧
    (∃ a, attempts.head? = some a ∧
      (WireDcid a.conn.cidLen first firstDcid ∨
        (firstDcid = [] ∧ ¬ ∃ d, WireDcid a.conn.cidLen first d))) ∧
    CoalescedChecks gcm P suite hpKey aead firstDcid st packets attempts ∧
    (∀ i a, attempts[i]? = some a →
      a.conn.datagramLen = wire.length ∧
      a.conn.datagramTail = wire.drop (wire.length - 16) ∧
      (a.conn.firstInDatagram ↔ i = 0) ∧
      (a.conn.datagramProcessed ↔ ∃ b ∈ attempts, ∃ p n frames, b.outcome = .accept p n frames))

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.

   Servers MUST drop incoming packets under all other circumstances.
-/
/-- What an endpoint may do with a packet of a supported version (or a short
header) that matches no existing connection (5.2: by Destination Connection
ID, or by addressing information for a zero-length one). -/
inductive UnmatchedOutcome
  | drop
  /-- Server: start a new connection with this Initial (5.2.2, section 7).
  The packet is then processed by that connection (`RecvAllowed`). -/
  | newConnection
  /-- Server: buffer a 0-RTT packet for a late Initial (5.2.2). -/
  | buffer

end QuicSpec

end
