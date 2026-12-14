import Quic.Spec.PacketRules.Part2

section

namespace QuicSpec

/- RFC 9000 §13.2.5, verbatim:

   An endpoint measures the delays intentionally introduced between the
   time the packet with the largest packet number is received and the
   time an acknowledgment is sent.  The endpoint encodes this
   acknowledgment delay in the ACK Delay field of an ACK frame; see
   Section 19.3.  This allows the receiver of the ACK frame to adjust
   for any intentional delays, which is important for getting a better
   estimate of the path RTT when acknowledgments are delayed.

   A packet might be held in the OS kernel or elsewhere on the host
   before being processed.  An endpoint MUST NOT include delays that it
   does not control when populating the ACK Delay field in an ACK frame.
   However, endpoints SHOULD include buffering delays caused by
   unavailability of decryption keys, since these delays can be large
   and are likely to be non-repeating.
-/
/- RFC 9000 §19.3, verbatim:

   ACK Frame {
     Type (i) = 0x02..0x03,
     Largest Acknowledged (i),
     ACK Delay (i),
     ACK Range Count (i),
     First ACK Range (i),
     ACK Range (..) ...,
     [ECN Counts (..)],
   }

   ACK Delay:  A variable-length integer encoding the acknowledgment
      delay in microseconds; see Section 13.2.5.  It is decoded by
      multiplying the value in the field by 2 to the power of the
      ack_delay_exponent transport parameter sent by the sender of the
      ACK frame; see Section 18.2.  Compared to simply expressing the
      delay as an integer, this encoding allows for a larger range of
      values within the same number of bytes, at the cost of lower
      resolution.
-/
/-- RFC 9000 19.3 and 13.2.5: the delay reports measured, controlled host
delay at the advertised resolution. The RFC does not prescribe rounding.
Reporting a delay beyond max_ack_delay is recommended rather than required,
so a smaller report is also permitted in that case. -/
def AckDelaySendOk (c : SendCtx) (largest field : Nat) : Prop :=
  let measured := c.measuredAckDelay c.pt.space largest
  let quantum := 2 ^ c.ackDelayExponent
  let reported := ackDelayMicros c.ackDelayExponent field
  (reported < measured + quantum ∧ measured < reported + quantum) ∨
    (c.maxAckDelayMicros < measured ∧ reported ≤ measured)

/- RFC 9000 §19.11, verbatim:

   An endpoint MUST NOT open more streams than permitted by the current
   stream limit set by its peer.  For instance, a server that receives a
   unidirectional stream limit of 3 is permitted to open streams 3, 7,
   and 11, but not stream 15.  An endpoint MUST terminate a connection
   with an error of type STREAM_LIMIT_ERROR if a peer opens more streams
   than was permitted.  This includes violations of remembered limits in
   Early Data; see Section 7.4.1.
-/
/- RFC 9001 §6, verbatim:

   This mechanism replaces the key update mechanism of TLS, which relies
   on KeyUpdate messages sent using 1-RTT encryption keys.  Endpoints
   MUST NOT send a TLS KeyUpdate message.  Endpoints MUST treat the
   receipt of a TLS KeyUpdate message as a connection error of type
   0x010a, equivalent to a fatal TLS alert of unexpected_message; see
   Section 4.8.
-/
/- RFC 9000 §19.7, verbatim:

   Token:  An opaque blob that the client can use with a future Initial
      packet.  The token MUST NOT be empty.  A client MUST treat receipt
      of a NEW_TOKEN frame with an empty Token field as a connection
      error of type FRAME_ENCODING_ERROR.
-/
/- RFC 9000 §4.5, verbatim:

   An endpoint MUST NOT send data on a stream at or beyond the final
   size.

   Once a final size for a stream is known, it cannot change.  If a
   RESET_STREAM or STREAM frame is received indicating a change in the
   final size for the stream, an endpoint SHOULD respond with an error
   of type FINAL_SIZE_ERROR; see Section 11 for details on error
   handling.  A receiver SHOULD treat receipt of data at or beyond the
   final size as an error of type FINAL_SIZE_ERROR, even after a stream
   is closed.  Generating these errors is not mandatory, because
   requiring that an endpoint generate these errors also means that the
   endpoint needs to maintain the final size state for closed streams,
   which could mean a significant state commitment.
-/
/- RFC 9000 §5.1.1, verbatim:

   Additional connection IDs are communicated to the peer using
   NEW_CONNECTION_ID frames (Section 19.15).  The sequence number on
   each newly issued connection ID MUST increase by 1.  The connection
   ID that a client selects for the first Destination Connection ID
   field it sends and any connection ID provided by a Retry packet are
   not assigned sequence numbers.
-/
/- RFC 9000 §5.1, verbatim:

   Connection IDs MUST NOT contain any information that can be used by
   an external observer (that is, one that does not cooperate with the
   issuer) to correlate them with other connection IDs for the same
   connection.  As a trivial example, this means the same connection ID
   MUST NOT be issued more than once on the same connection.
-/
/- RFC 9000 §10.3.2, verbatim:

   The same stateless reset token MUST NOT be used for multiple
   connection IDs.  Endpoints are not required to compare new values
   against all previous values, but a duplicate value MAY be treated as
   a connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §5.1.1, verbatim:

   An endpoint SHOULD ensure that its peer has a sufficient number of
   available and unused connection IDs.  Endpoints advertise the number
   of active connection IDs they are willing to maintain using the
   active_connection_id_limit transport parameter.  An endpoint MUST NOT
   provide more connection IDs than the peer's limit.  An endpoint MAY
   send connection IDs that temporarily exceed a peer's limit if the
   NEW_CONNECTION_ID frame also requires the retirement of any excess,
   by including a sufficiently large value in the Retire Prior To field.
-/
/- RFC 9000 §19.16, verbatim:

   Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
   greater than any previously sent to the peer MUST be treated as a
   connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §12.5, verbatim:

   Note that it is not possible to send the following frames in 0-RTT
   packets for various reasons: ACK, CRYPTO, HANDSHAKE_DONE, NEW_TOKEN,
   PATH_RESPONSE, and RETIRE_CONNECTION_ID.  A server MAY treat receipt
   of these frames in 0-RTT packets as a connection error of type
   PROTOCOL_VIOLATION.
-/
/- RFC 9000 §8.2.1, verbatim:

   The endpoint MUST use unpredictable data in every PATH_CHALLENGE
   frame so that it can associate the peer's response with the
   corresponding PATH_CHALLENGE.
-/
/- RFC 9000 §8.2.2, verbatim:

   A PATH_RESPONSE frame MUST be sent on the network path where the
   PATH_CHALLENGE frame was received.  This ensures that path validation
   by a peer only succeeds if the path is functional in both directions.
   This requirement MUST NOT be enforced by the endpoint that initiates
   path validation, as that would enable an attack on migration; see
   Section 9.3.3.

   An endpoint MUST NOT send more than one PATH_RESPONSE frame in
   response to one PATH_CHALLENGE frame; see Section 13.3.  The peer is
   expected to send more PATH_CHALLENGE frames as necessary to evoke
   additional PATH_RESPONSE frames.
-/
/- RFC 9000 §10.2.3, verbatim:

   When sending a CONNECTION_CLOSE frame, the goal is to ensure that the
   peer will process the frame.  Generally, this means sending the frame
   in a packet with the highest level of packet protection to avoid the
   packet being discarded.  After the handshake is confirmed (see
   Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
   CONNECTION_CLOSE frames in a 1-RTT packet.  However, prior to
   confirming the handshake, it is possible that more advanced packet
   protection keys are not available to the peer, so another
   CONNECTION_CLOSE frame MAY be sent in a packet that uses a lower
   packet protection level.  More specifically:

   Sending a CONNECTION_CLOSE of type 0x1d in an Initial or Handshake
   packet could expose application state or be used to alter application
   state.  A CONNECTION_CLOSE of type 0x1d MUST be replaced by a
   CONNECTION_CLOSE of type 0x1c when sending the frame in Initial or
   Handshake packets.  Otherwise, information about the application
   state might be revealed.  Endpoints MUST clear the value of the
   Reason Phrase field and SHOULD use the APPLICATION_ERROR code when
   converting to a CONNECTION_CLOSE of type 0x1c.
-/
/-- Every MUST / MUST NOT on sending a single frame. A sender must never
send a frame its receiver is required (MUST) to close on, so each receive
MUST of `FrameViolation` that depends on the sender's choice has a sender
rule here. -/
def FrameSendOk (c : SendCtx) (ss : SendState) (f : Frame) : Prop :=
  -- 12.4, 12.5, 17.2.2, 17.2.4: only frames permitted in the packet type.
  f.PermittedIn c.pt ∧
  (∀ s, f.streamId? = some s →
    -- 19.11: "An endpoint MUST NOT open more streams than permitted"; any
    -- frame naming a stream opens it at the peer (3.2), and the peer closes
    -- with STREAM_LIMIT_ERROR on any frame for a stream over the limit.
    (streamInitiator s = c.role → streamIndex s < c.peerStreamLimit (streamDir s)) ∧
    -- 3.1, 3.2 with 19.5, 19.8, 19.10: no frame for a peer-initiated stream
    -- the peer has not created.
    (streamInitiator s ≠ c.role → c.peerStreamOpened s) ∧
    -- 19.4, 19.8, 19.13: no STREAM, RESET_STREAM or STREAM_DATA_BLOCKED on
    -- a stream this endpoint cannot send on.
    (f.UsesSendPart → ¬ RecvOnly c.role s ∧
      ss.streamPhase s ≠ .dataRecvd ∧ ss.streamPhase s ≠ .resetRecvd) ∧
    -- 19.5, 19.10: no STOP_SENDING or MAX_STREAM_DATA on a stream this
    -- endpoint cannot receive on.
    (f.UsesRecvPart → ¬ SendOnly c.role s)) ∧
  match f with
  | .ack l delay fr rs ecn =>
      ¬ AckNegative l fr rs ∧
      -- 12.5 and 19.3: an ACK frame only acknowledges packet numbers of the
      -- space of its packet; 13.1: only packets received and processed.
      (∀ pn, AckAcknowledges l fr rs pn → c.received c.pt.space pn) ∧
      -- 19.3.2: ECN fields report cumulative counts for this space.
      (∀ e, ecn = some e → e = c.ecnReceived c.pt.space) ∧
      (c.ecnAccessible = false → ecn = none) ∧
      (c.ecnAccessible = true →
        let e := c.ecnReceived c.pt.space
        e.ect0 + e.ect1 + e.ce > 0 → ecn = some e) ∧
      AckDelaySendOk c l delay
  | .crypto off data =>
      off + data.length ≤ varintMax ∧
      -- 19.6: the frame carries the stream bytes at its offset.
      off + data.length ≤ (c.cryptoStream c.pt.space).length ∧
      data = ((c.cryptoStream c.pt.space).drop off).take data.length ∧
      -- RFC 9001 section 6: "Endpoints MUST NOT send a TLS KeyUpdate
      -- message": no byte of one, its msg_type byte included, is sent.
      ¬ TlsMsgStarted tlsKeyUpdateType ((c.cryptoStream c.pt.space).take (off + data.length))
  -- 19.7: only servers send NEW_TOKEN; "The token MUST NOT be empty."
  | .newToken tok => c.role = .server ∧ tok ≠ []
  | .stream s off data fin =>
      -- 19.4, 3.3: no transmission or retransmission after RESET_STREAM.
      ss.streamPhase s ≠ .resetSent ∧
      -- 2.2: data at an offset cannot change on retransmission.
      (∀ i old, i < data.length → ss.streamSent s (off + i) = some old → data[i]? = some old) ∧
      off + data.length ≤ varintMax ∧
      -- 19.10: data MUST NOT exceed the largest MAX_STREAM_DATA advertised.
      off + data.length ≤ c.peerMaxStreamData s ∧
      -- 19.9: total data MUST NOT exceed the MAX_DATA advertised.
      (ss.advance c.path f).connSent ≤ c.peerMaxData ∧
      -- 4.5: "An endpoint MUST NOT send data on a stream at or beyond the
      -- final size"; "Once a final size for a stream is known, it cannot
      -- change".
      (∀ F, ss.finalSent s = some F → off + data.length ≤ F ∧ (fin = true → off + data.length = F)) ∧
      -- 4.5: the final size is one higher than the largest offset sent.
      (fin = true → ss.sentHighest s ≤ off + data.length)
  | .resetStream s error fs =>
      fs ≤ c.peerMaxStreamData s ∧ (ss.advance c.path f).connSent ≤ c.peerMaxData ∧
      (∀ old, ss.resetSent s = some old → old = (error, fs)) ∧
      -- 4.5: the Final Size is the final size of the stream: one higher
      -- than the largest offset sent (zero if none), and it cannot change.
      fs = ss.sentHighest s ∧
      (∀ F, ss.finalSent s = some F → fs = F)
  -- 19.11, 19.14: the count cannot exceed 2^60.
  | .maxStreams _ n => n ≤ 2 ^ 60
  | .streamsBlocked d n => n ≤ 2 ^ 60 ∧ n = c.peerStreamLimit d
  -- 19.12 and 19.13: fields identify the limit at which blocking occurred.
  | .dataBlocked n => c.dataBlockedAt = some n
  | .streamDataBlocked s n =>
      ss.streamPhase s ≠ .resetSent ∧ c.streamBlockedAt s = some n
  -- 19.10 and 3.3: only while receiving, before final size is known.
  | .maxStreamData s _ => c.recvPhase s = .recv
  -- 3.3: "A receiver MAY send a STOP_SENDING frame in any state where it has
  -- not received a RESET_STREAM frame"; 3.5: "STOP_SENDING SHOULD only be
  -- sent for a stream that has not been reset by the peer". No MUST limits
  -- STOP_SENDING by state; the SHOULD is `QuicSpec.Streams.StopSendingRecommended`.
  | .newConnectionId seq rpt cid tok =>
      -- 19.15: Retire Prior To MUST be at most the Sequence Number; not sent
      -- while requiring zero-length DCIDs.
      rpt ≤ seq ∧ ¬ c.requiresZeroLenDcid ∧
      -- 5.1.1: "The sequence number on each newly issued connection ID MUST
      -- increase by 1"; 5.1: "the same connection ID MUST NOT be issued more
      -- than once". Otherwise the frame repeats one already issued (19.15:
      -- the same frame may be received several times).
      -- A newly issued connection ID and its token come from the endpoint's
      -- uncorrelated connection ID source (5.1) and hard-to-guess token
      -- source (10.3.2).
      ((seq = ss.lastCidSeq + 1 ∧ cid ∉ ss.cidsIssued.map (fun x => x.2.1) ∧
          cid = c.cidSource seq ∧ tok = c.resetTokenSource seq cid) ∨
        (seq, cid, tok) ∈ ss.cidsIssued) ∧
      -- 10.3.2: "The same stateless reset token MUST NOT be used for multiple
      -- connection IDs."
      (∀ p ∈ ss.cidsIssued, p.2.2 = tok → p.2.1 = cid) ∧
      -- 5.1.1: "An endpoint MUST NOT provide more connection IDs than the
      -- peer's limit", unless Retire Prior To retires the excess.
      (ownActiveAfter ss seq rpt).length ≤ c.peerActiveCidLimit
  | .retireConnectionId seq =>
      -- 19.16: not if the peer gave a zero-length CID; MUST NOT refer to the
      -- packet's own DCID; the peer closes on a sequence number "greater
      -- than any previously sent to the peer".
      ¬ c.peerCidZeroLen ∧ c.packetDcidSeq ≠ some seq ∧ seq ≤ c.largestPeerCidSeq ∧
      -- 12.5: "it is not possible to send the following frames in 0-RTT
      -- packets ... RETIRE_CONNECTION_ID", which a server MAY treat as a
      -- PROTOCOL_VIOLATION (`FrameViolation.retireIn0Rtt`).
      c.pt ≠ .zeroRtt
  -- 19.20: only the server, and not before the handshake completes.
  | .handshakeDone => c.role = .server ∧ c.handshakeComplete
  -- 8.2.1: "The endpoint MUST use unpredictable data in every PATH_CHALLENGE
  -- frame": the next output of the unpredictable source.
  | .pathChallenge d => d = c.challengeSource ss.challengesSent
  -- 8.2.2: a PATH_RESPONSE answers a PATH_CHALLENGE received and not yet
  -- answered ("An endpoint MUST NOT send more than one PATH_RESPONSE frame in
  -- response to one PATH_CHALLENGE frame"), on the path it arrived on ("A
  -- PATH_RESPONSE frame MUST be sent on the network path where the
  -- PATH_CHALLENGE frame was received"). Sending removes the entry
  -- (`SendState.advance`).
  | .pathResponse d => (c.path, d) ∈ ss.challengesToAnswer
  -- 10.2.3: "After the handshake is confirmed ..., an endpoint MUST send any
  -- CONNECTION_CLOSE frames in a 1-RTT packet." "A CONNECTION_CLOSE of type
  -- 0x1d MUST be replaced by a CONNECTION_CLOSE of type 0x1c when sending the
  -- frame in Initial or Handshake packets" (Table 3 forbids 0x1d there);
  -- "Endpoints MUST clear the value of the Reason Phrase field and SHOULD use
  -- the APPLICATION_ERROR code when converting": the Reason Phrase of the
  -- converted frame is empty, and its error code is a choice.
  | .connectionCloseQuic _ ft reason =>
      ft = c.closeFrameType.getD 0 ∧
      (c.confirmed → c.pt = .oneRtt) ∧
      ((c.pt = .initial ∨ c.pt = .handshake) → c.appClose → reason = [])
  | .connectionCloseApp _ _ => c.confirmed → c.pt = .oneRtt
  | _ => True

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- Frames a sender may put in one packet, checked in order. -/
inductive FramesSendOk (c : SendCtx) : SendState → List Frame → Prop
  | nil {ss} : FramesSendOk c ss []
  | cons {ss f fs} : FrameSendOk c ss f → FramesSendOk c (ss.advance c.path f) fs →
      FramesSendOk c ss (f :: fs)

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- A valid plaintext payload from a sender: 12.4 "MUST contain at least one
frame", every frame allowed, types in their shortest encoding. -/
def PayloadSendOk (c : SendCtx) (ss : SendState) (fs : List Frame) (bs : Bytes) : Prop :=
  SendCtxOk c ∧ SendStateOk ss ∧ fs ≠ [] ∧ FramesSendOk c ss fs ∧ FramesEnc fs bs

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
/-- 12.3: each packet after the first has a larger number than the one
before ("MUST increase the packet number by at least one"; "MUST NOT
reuse"). "If the packet number for sending reaches 2^62-1, the sender MUST
close the connection without sending a CONNECTION_CLOSE frame or any further
packets": no packet with number 2^62-1 is sent, so every number is below it,
as `PacketSendOk` requires of each packet. -/
def PnIncreasing : List Nat → Prop
  | [] => True
  | [p] => p < pnMax
  | p :: q :: r => p < q ∧ PnIncreasing (q :: r)

/- RFC 9000 §12.3, verbatim:

   This enforces cryptographic separation between the data sent in the
   different packet number spaces.  Packet numbers in each space start
   at packet number 0.  Subsequent packets sent in the same packet
   number space MUST increase the packet number by at least one.
-/
/-- 12.3: the packet numbers sent in one space, in sending order. "Packet
numbers in each space start at packet number 0." -/
def PnSequenceOk (pns : List Nat) : Prop :=
  (pns = [] ∨ pns.head? = some 0) ∧ PnIncreasing pns
/-! ## Spin bit (RFC 9000 17.4) -/

/- RFC 9000 §17.4, verbatim:

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.
-/
/-- 17.4: on a 1-RTT packet that increases the highest packet number seen on
the path, the server sets its spin value to the received bit and the client
to its inverse. -/
def spinOnReceive (role : Role) (received : Bool) : Bool :=
  match role with
  | .server => received
  | .client => !received

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.
-/
/-- 17.4: the spin value after receiving a 1-RTT packet. -/
def spinAfter (role : Role) (current : Bool) (highestSeen : Option Nat) (pn : Nat) (received : Bool) : Bool :=
  match highestSeen with
  | none => spinOnReceive role received
  | some h => if pn > h then spinOnReceive role received else current

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.

   An endpoint resets the spin value for a network path to 0 when
   changing the connection ID being used on that network path.
-/
/-- 17.4: what changes the spin value of one network path: a 1-RTT packet
received on it (packet number and spin bit), or this endpoint changing the
connection ID it uses on the path. -/
inductive SpinEvent
  | recv (pn : Nat) (bit : Bool)
  | cidChange

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.
-/
/-- 17.4: the per-path spin state: the spin value and the highest packet
number seen from the peer on the path. -/
structure SpinPath where
  value : Bool
  highest : Option Nat

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.
-/
/-- 17.4: "The spin value is initialized to 0 in the endpoint for each
network path." -/
def SpinPath.init : SpinPath := ⟨false, none⟩

/- RFC 9000 §17.4, verbatim:

   An endpoint resets the spin value for a network path to 0 when
   changing the connection ID being used on that network path.
-/
/-- 17.4: one event. "An endpoint resets the spin value for a network path
to 0 when changing the connection ID being used on that network path." -/
def SpinPath.step (role : Role) (sp : SpinPath) : SpinEvent → SpinPath
  | .recv pn bit =>
      { value := spinAfter role sp.value sp.highest pn bit
        highest := some (match sp.highest with | none => pn | some h => max h pn) }
  | .cidChange => { sp with value := false }

/- RFC 9000 §17.4, verbatim:

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.

   When a server receives a 1-RTT packet that increases the highest
   packet number seen by the server from the client on a given network
   path, it sets the spin value for that path to be equal to the spin
   bit in the received packet.

   When a client receives a 1-RTT packet that increases the highest
   packet number seen by the client from the server on a given network
   path, it sets the spin value for that path to the inverse of the spin
   bit in the received packet.

   An endpoint resets the spin value for a network path to 0 when
   changing the connection ID being used on that network path.
-/
/-- The stored spin value of a path after its events, oldest first. -/
def spinValueOf (role : Role) (events : List SpinEvent) : Bool :=
  (events.foldl (SpinPath.step role) SpinPath.init).value

/- RFC 9000 §17.4, verbatim:

   Each endpoint unilaterally decides if the spin bit is enabled or
   disabled for a connection.  Implementations MUST allow administrators
   of clients and servers to disable the spin bit either globally or on
   a per-connection basis.  Even when the spin bit is not disabled by
   the administrator, endpoints MUST disable their use of the spin bit
   for a random selection of at least one in every 16 network paths, or
   for one in every 16 connection IDs, in order to ensure that QUIC
   connections that disable the spin bit are commonly observed on the
   network.  As each endpoint disables the spin bit independently, this
   ensures that the spin bit signal is disabled on approximately one in
   eight network paths.
-/
/-- RFC 9000 17.4: a finite distribution for the endpoint's independent
random choice on each path or connection ID. A uniform draw in the total
weight selects the enabled interval first and the disabled interval second.
Randomness of the draw is an external source obligation, like randomness
used by the cryptographic primitives; the distribution's disabled mass is
checked here rather than inferred from a single chosen integer. -/
structure SpinPolicy where
  enabledWeight : Nat
  disabledWeight : Nat
  supported : Bool
  adminDisabled : Bool
  /-- 17.4: implementations must allow an administrator to disable spin. -/
  adminCanDisable : Prop

/- RFC 9000 §17.4, verbatim:

   The spin bit is an OPTIONAL feature of this version of QUIC.  An
   endpoint that does not support this feature MUST disable it, as
   defined below.

   Each endpoint unilaterally decides if the spin bit is enabled or
   disabled for a connection.  Implementations MUST allow administrators
   of clients and servers to disable the spin bit either globally or on
   a per-connection basis.  Even when the spin bit is not disabled by
   the administrator, endpoints MUST disable their use of the spin bit
   for a random selection of at least one in every 16 network paths, or
   for one in every 16 connection IDs, in order to ensure that QUIC
   connections that disable the spin bit are commonly observed on the
   network.  As each endpoint disables the spin bit independently, this
   ensures that the spin bit signal is disabled on approximately one in
   eight network paths.
-/
/-- 17.4: the distribution disables at least one path or CID in sixteen,
and the administrator has the required control. -/
def SpinPolicyOk (policy : SpinPolicy) : Prop :=
  0 < policy.enabledWeight + policy.disabledWeight ∧
  policy.enabledWeight + policy.disabledWeight ≤ 16 * policy.disabledWeight ∧
  policy.adminCanDisable

/- RFC 9000 §17.4, verbatim:

   The spin bit is an OPTIONAL feature of this version of QUIC.  An
   endpoint that does not support this feature MUST disable it, as
   defined below.

   Each endpoint unilaterally decides if the spin bit is enabled or
   disabled for a connection.  Implementations MUST allow administrators
   of clients and servers to disable the spin bit either globally or on
   a per-connection basis.  Even when the spin bit is not disabled by
   the administrator, endpoints MUST disable their use of the spin bit
   for a random selection of at least one in every 16 network paths, or
   for one in every 16 connection IDs, in order to ensure that QUIC
   connections that disable the spin bit are commonly observed on the
   network.  As each endpoint disables the spin bit independently, this
   ensures that the spin bit signal is disabled on approximately one in
   eight network paths.

   When the spin bit is disabled, endpoints MAY set the spin bit to any
   value and MUST ignore any incoming value.  It is RECOMMENDED that
   endpoints set the spin bit to a random value either chosen
   independently for each packet or chosen independently for each
   connection ID.
-/
/-- 17.4: enabling is possible only on an enabled random outcome, when
supported and not administratively disabled. Additional disabling is
permitted. The draw is uniform over the finite weighted distribution. -/
def SpinUseAllowed (enabled : Bool) (policy : SpinPolicy) (selector : Nat) : Prop :=
  SpinPolicyOk policy ∧ selector < policy.enabledWeight + policy.disabledWeight ∧
  (enabled = true → policy.supported = true ∧ policy.adminDisabled = false ∧
    selector < policy.enabledWeight)

/- RFC 9000 §17.4, verbatim:

   When the spin bit is disabled, endpoints MAY set the spin bit to any
   value and MUST ignore any incoming value.  It is RECOMMENDED that
   endpoints set the spin bit to a random value either chosen
   independently for each packet or chosen independently for each
   connection ID.

   If the spin bit is enabled for the connection, the endpoint maintains
   a spin value for each network path and sets the spin bit in the
   packet header to the currently stored value when a 1-RTT packet is
   sent on that path.  The spin value is initialized to 0 in the
   endpoint for each network path.  Each endpoint also remembers the
   highest packet number seen from its peer on each path.
-/
/-- 17.4: the spin bit a sender may put in a 1-RTT packet on a path whose
events so far are `events`. Enabled: "sets the spin bit in the packet header
to the currently stored value". Disabled: any value ("MAY set the spin bit
to any value"). Enabling is limited by `SpinUseAllowed`. -/
def SpinBitOk (role : Role) (enabled : Bool) (policy : SpinPolicy) (selector : Nat)
    (events : List SpinEvent) (bit : Bool) : Prop :=
  SpinUseAllowed enabled policy selector ∧ (enabled = true → bit = spinValueOf role events)

/-! ## Key update on the send side (RFC 9001 section 6) -/

/- RFC 9001 §6.1, verbatim:

   An endpoint MUST NOT initiate a key update prior to having confirmed
   the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
   subsequent key update unless it has received an acknowledgment for a
   packet that was sent protected with keys from the current key phase.
   This ensures that keys are available to both peers before another key
   update can be initiated.  This can be implemented by tracking the
   lowest packet number sent with each key phase and the highest
   acknowledged packet number in the 1-RTT space: once the latter is
   higher than or equal to the former, another key update can be
   initiated.
-/
/-- The sender's 1-RTT key state. Key generations count key updates: 0 is
the first set of 1-RTT keys, and each update adds one. -/
structure KeySendState where
  /-- Generation of the current write keys. -/
  sendGen : Nat
  /-- Highest generation a packet from the peer was successfully opened
  with. -/
  recvGen : Nat
  /-- The handshake is confirmed (RFC 9001 4.1.2). -/
  confirmed : Prop
  /-- An acknowledgment was received for a packet this endpoint sent
  protected with keys of the given generation. -/
  ackedInGen : Nat → Prop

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

   An endpoint never sends packets that are protected with old keys.
   Only the current keys are used.  Keys used for protecting packets can
   be discarded immediately after switching to newer keys.
-/
/- RFC 9001 §6.1, verbatim:

   An endpoint MUST NOT initiate a key update prior to having confirmed
   the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
   subsequent key update unless it has received an acknowledgment for a
   packet that was sent protected with keys from the current key phase.
   This ensures that keys are available to both peers before another key
   update can be initiated.  This can be implemented by tracking the
   lowest packet number sent with each key phase and the highest
   acknowledged packet number in the 1-RTT space: once the latter is
   higher than or equal to the former, another key update can be
   initiated.
-/
/- RFC 9001 §6.4, verbatim:

   Packets with higher packet numbers MUST be protected with either the
   same or newer packet protection keys than packets with lower packet
   numbers.  An endpoint that successfully removes protection with old
   keys when newer keys were used for packets with lower packet numbers
   MUST treat this as a connection error of type KEY_UPDATE_ERROR.
-/
/-- RFC 9001 section 6: the key generation a sender may protect its next
1-RTT packet with.
* 6.2: "If a packet is successfully processed using the next key and IV,
  then the peer has initiated a key update. The endpoint MUST update its send
  keys to the corresponding key phase in response"; 6.4: "An endpoint never
  sends packets that are protected with old keys."
* 6.1: an endpoint initiates an update by moving to the next generation, but
  "MUST NOT initiate a key update prior to having confirmed the handshake"
  and "MUST NOT initiate a subsequent key update unless it has received an
  acknowledgment for a packet that was sent protected with keys from the
  current key phase".
* 6.4: "Packets with higher packet numbers MUST be protected with either the
  same or newer packet protection keys": the generation never goes down.
* 6.6: the AEAD confidentiality limit also restricts the generation: keys
  at the limit may not be used, which forces a key update. That rule is in
  `PacketKeysOk`, which every packet must also satisfy. -/
def OneRttGenOk (k : KeySendState) (gen : Nat) : Prop :=
  if k.recvGen > k.sendGen then gen = k.recvGen
  else gen = k.sendGen ∨
    (gen = k.sendGen + 1 ∧ k.confirmed ∧ (k.sendGen = 0 ∨ k.ackedInGen k.sendGen))

/- RFC 9001 §6, verbatim:

   The Key Phase bit indicates which packet protection keys are used to
   protect the packet.  The Key Phase bit is initially set to 0 for the
   first set of 1-RTT packets and toggled to signal each subsequent key
   update.
-/
/-- RFC 9001 section 6: "The Key Phase bit is initially set to 0 for the
first set of 1-RTT packets and toggled to signal each subsequent key
update." -/
def keyPhaseOf (gen : Nat) : Bool := decide (gen % 2 = 1)

/-! ## AEAD usage limits (RFC 9001 6.6, Appendix B) -/

/- RFC 9001 §5, verbatim:

   *  Initial packets use AEAD_AES_128_GCM with keys derived from the
      Destination Connection ID field of the first Initial packet sent
      by the client; see Section 5.2.
-/
/-- RFC 9001 section 5 and 5.2: "Initial packets use AEAD_AES_128_GCM";
every other packet type uses the AEAD of the cipher suite TLS selected. -/
def aeadFor (pt : PacketType) (suite : Aead) : Aead :=
  match pt with
  | .initial => .aes128gcm
  | _ => suite

/- RFC 9001 §6.6, verbatim:

   For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality limit
   is 2^23 encrypted packets; see Appendix B.1.  For
   AEAD_CHACHA20_POLY1305, the confidentiality limit is greater than the
   number of possible packets (2^62) and so can be disregarded.  For
   AEAD_AES_128_CCM, the confidentiality limit is 2^21.5 encrypted
   packets; see Appendix B.2.  Applying a limit reduces the probability
   that an attacker can distinguish the AEAD in use from a random
   permutation; see [AEBounds], [ROBUST], and [GCM-MU].
-/
/-- `n ≤ 2^(e/2)`, for the limits 6.6 and Appendix B state as half powers of
two (2^21.5, 2^26.5), written `n^2 ≤ 2^e`. -/
def AtMostHalfPow (n e : Nat) : Prop := n * n ≤ 2 ^ e

/- RFC 9001 §6.6, verbatim:

   For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality limit
   is 2^23 encrypted packets; see Appendix B.1.  For
   AEAD_CHACHA20_POLY1305, the confidentiality limit is greater than the
   number of possible packets (2^62) and so can be disregarded.  For
   AEAD_AES_128_CCM, the confidentiality limit is 2^21.5 encrypted
   packets; see Appendix B.2.  Applying a limit reduces the probability
   that an attacker can distinguish the AEAD in use from a random
   permutation; see [AEBounds], [ROBUST], and [GCM-MU].

   Endpoints that limit the size of packets MAY use higher
   confidentiality and integrity limits; see Appendix B for details.
-/
/-- 6.6: `n` packets protected with one key are within the confidentiality
limit of AEAD `a`. `small`: the endpoint does not send packets larger than
2^11 bytes and uses the higher limit Appendix B gives for that ("Endpoints
that limit the size of packets MAY use higher confidentiality and integrity
limits; see Appendix B"). -/
def ConfWithin (a : Aead) (small : Bool) (n : Nat) : Prop :=
  match a with
  -- 6.6: "For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality
  -- limit is 2^23 encrypted packets"; B.1.1: 2^28 for packets up to 2^11
  -- bytes.
  | .aes128gcm | .aes256gcm => n ≤ 2 ^ (if small then 28 else 23)
  -- 6.6: "For AEAD_AES_128_CCM, the confidentiality limit is 2^21.5
  -- encrypted packets"; B.2: 2^26.5 for packets up to 2^11 bytes.
  | .aes128ccm => AtMostHalfPow n (if small then 53 else 43)
  -- 6.6: "For AEAD_CHACHA20_POLY1305, the confidentiality limit is greater
  -- than the number of possible packets (2^62) and so can be disregarded."
  | .chacha20poly1305 => True

/- RFC 9001 §6.6, verbatim:

   For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the integrity limit is
   2^52 invalid packets; see Appendix B.1.  For AEAD_CHACHA20_POLY1305,
   the integrity limit is 2^36 invalid packets; see [AEBounds].  For
   AEAD_AES_128_CCM, the integrity limit is 2^21.5 invalid packets; see
   Appendix B.2.  Applying this limit reduces the probability that an
   attacker can successfully forge a packet; see [AEBounds], [ROBUST],
   and [GCM-MU].
-/
/-- 6.6: `n` received packets that failed authentication are within the
integrity limit of AEAD `a`. `small`: the endpoint does not attempt to
remove protection from packets larger than 2^11 bytes and uses the higher
limit Appendix B gives for that. -/
def IntegWithin (a : Aead) (small : Bool) (n : Nat) : Prop :=
  match a with
  -- 6.6: "For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the integrity limit is
  -- 2^52 invalid packets"; B.1.2: 2^57 for packets up to 2^11 bytes.
  | .aes128gcm | .aes256gcm => n ≤ 2 ^ (if small then 57 else 52)
  -- 6.6: "For AEAD_AES_128_CCM, the integrity limit is 2^21.5 invalid
  -- packets"; B.2: 2^26.5 for packets up to 2^11 bytes.
  | .aes128ccm => AtMostHalfPow n (if small then 53 else 43)
  -- 6.6: "For AEAD_CHACHA20_POLY1305, the integrity limit is 2^36 invalid
  -- packets" (Appendix B gives no higher value).
  | .chacha20poly1305 => n ≤ 2 ^ 36

end QuicSpec

end
