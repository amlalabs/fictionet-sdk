import Quic.Spec.PacketRules.Part1

section

namespace QuicSpec

/- RFC 9000 §12.4, verbatim:

   For more details about these restrictions, see Section 12.5.  Note
   that all frames can appear in 1-RTT packets.  An endpoint MUST treat
   receipt of a frame in a packet type that is not permitted as a
   connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §12.5, verbatim:

   Note that it is not possible to send the following frames in 0-RTT
   packets for various reasons: ACK, CRYPTO, HANDSHAKE_DONE, NEW_TOKEN,
   PATH_RESPONSE, and RETIRE_CONNECTION_ID.  A server MAY treat receipt
   of these frames in 0-RTT packets as a connection error of type
   PROTOCOL_VIOLATION.
-/
/- RFC 9000 §13.1, verbatim:

   An endpoint SHOULD treat receipt of an acknowledgment for a packet it
   did not send as a connection error of type PROTOCOL_VIOLATION, if it
   is able to detect the condition.  For further discussion of how this
   might be achieved, see Section 21.4.
-/
/- RFC 9001 §6.2, verbatim:

   An endpoint that receives an acknowledgment that is carried in a
   packet protected with old keys where any acknowledged packet was
   protected with newer keys MAY treat that as a connection error of
   type KEY_UPDATE_ERROR.  This indicates that a peer has received and
   acknowledged a packet that initiates a key update, but has not
   updated keys in response.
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

   Clients MUST NOT send NEW_TOKEN frames.  A server MUST treat receipt
   of a NEW_TOKEN frame as a connection error of type
   PROTOCOL_VIOLATION.
-/
/- RFC 9000 §19.15, verbatim:

   Transmission errors, timeouts, and retransmissions might cause the
   same NEW_CONNECTION_ID frame to be received multiple times.  Receipt
   of the same frame multiple times MUST NOT be treated as a connection
   error.  A receiver can use the sequence number supplied in the
   NEW_CONNECTION_ID frame to handle receiving the same
   NEW_CONNECTION_ID frame multiple times.
-/
/- RFC 9000 §10.3.2, verbatim:

   The same stateless reset token MUST NOT be used for multiple
   connection IDs.  Endpoints are not required to compare new values
   against all previous values, but a duplicate value MAY be treated as
   a connection error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §5.1.1, verbatim:

   A NEW_CONNECTION_ID frame might cause an endpoint to add some active
   connection IDs and retire others based on the value of the Retire
   Prior To field.  After processing a NEW_CONNECTION_ID frame and
   adding and retiring active connection IDs, if the number of active
   connection IDs exceeds the value advertised in its
   active_connection_id_limit transport parameter, an endpoint MUST
   close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
-/
/- RFC 9000 §5.1.2, verbatim:

   An endpoint SHOULD limit the number of connection IDs it has retired
   locally for which RETIRE_CONNECTION_ID frames have not yet been
   acknowledged.  An endpoint SHOULD allow for sending and tracking a
   number of RETIRE_CONNECTION_ID frames of at least twice the value of
   the active_connection_id_limit transport parameter.  An endpoint MUST
   NOT forget a connection ID without retiring it, though it MAY choose
   to treat having connection IDs in need of retirement that exceed this
   limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
-/
/- RFC 9000 §19.20, verbatim:

   A HANDSHAKE_DONE frame can only be sent by the server.  Servers MUST
   NOT send a HANDSHAKE_DONE frame before completing the handshake.  A
   server MUST treat receipt of a HANDSHAKE_DONE frame as a connection
   error of type PROTOCOL_VIOLATION.
-/
/- RFC 9000 §17.2.3, verbatim:

   A server SHOULD treat a violation of remembered limits
   (Section 7.4.1) as a connection error of an appropriate type (for
   instance, a FLOW_CONTROL_ERROR for exceeding stream data limits).
-/
/- RFC 9000 §7.4.1, verbatim:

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
/-- Every receive-side error condition of a single frame, with its error
code and whether the RFC requires it. -/
inductive FrameViolation (ctx : PacketCtx) (st : RecvState) : Frame → TransportError → Req → Prop
  /-- 12.4: "An endpoint MUST treat receipt of a frame in a packet type that
  is not permitted as a connection error of type PROTOCOL_VIOLATION."
  17.2.4 states the same for Handshake packets. (12.5 lists ACK, CRYPTO,
  HANDSHAKE_DONE, NEW_TOKEN, PATH_RESPONSE as a MAY for 0-RTT; for those the
  Table 3 MUST of 12.4 already applies.) -/
  | notPermitted {f} : ¬ f.PermittedIn ctx.pt → FrameViolation ctx st f .protocolViolation .must
  /-- 12.5: RETIRE_CONNECTION_ID cannot be sent in 0-RTT; "A server MAY treat
  receipt of these frames in 0-RTT packets as a connection error of type
  PROTOCOL_VIOLATION." -/
  | retireIn0Rtt {seq} : ctx.pt = .zeroRtt →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .may
  /-- 19.3.1: a negative computed packet number. -/
  | ackNegative {l d fr rs ecn} : AckNegative l fr rs →
      FrameViolation ctx st (.ack l d fr rs ecn) .frameEncodingError .must
  /-- 13.1: "An endpoint SHOULD treat receipt of an acknowledgment for a
  packet it did not send as a connection error of type PROTOCOL_VIOLATION".
  An ACK acknowledges packets of the space it arrives in (12.5, 19.3), so a
  packet number sent only in another space counts as not sent. -/
  | ackUnsent {l d fr rs ecn pn} : AckAcknowledges l fr rs pn → ¬ st.sentPns ctx.pt.space pn →
      FrameViolation ctx st (.ack l d fr rs ecn) .protocolViolation .may
  /-- RFC 9001 6.2: "An endpoint that receives an acknowledgment that is
  carried in a packet protected with old keys where any acknowledged packet
  was protected with newer keys MAY treat that as a connection error of type
  KEY_UPDATE_ERROR." -/
  | ackFromOldKeys {l d fr rs ecn pn g} : ctx.pt = .oneRtt → AckAcknowledges l fr rs pn →
      st.sentGen pn = some g → g > ctx.keyGen →
      FrameViolation ctx st (.ack l d fr rs ecn) .keyUpdateError .may
  /-- 19.4: RESET_STREAM for a send-only stream. -/
  | resetSendOnly {s e fs} : SendOnly st.role s →
      FrameViolation ctx st (.resetStream s e fs) .streamStateError .must
  /-- 19.5: STOP_SENDING for a locally initiated stream not yet created. -/
  | stopUncreated {s e} : LocalUncreated st s →
      FrameViolation ctx st (.stopSending s e) .streamStateError .must
  /-- 19.5: STOP_SENDING for a receive-only stream. -/
  | stopRecvOnly {s e} : RecvOnly st.role s →
      FrameViolation ctx st (.stopSending s e) .streamStateError .must
  /-- 19.6: offset plus length above 2^62-1: FRAME_ENCODING_ERROR or
  CRYPTO_BUFFER_EXCEEDED. -/
  | cryptoTooFarFE {off data} : off + data.length > varintMax →
      FrameViolation ctx st (.crypto off data) .frameEncodingError .must
  | cryptoTooFarCB {off data} : off + data.length > varintMax →
      FrameViolation ctx st (.crypto off data) .cryptoBufferExceeded .must
  /-- RFC 9001 section 6: "Endpoints MUST treat the receipt of a TLS
  KeyUpdate message as a connection error of type 0x010a" (CRYPTO_ERROR with
  the unexpected_message alert, 10). The message is received once all of it
  is in the in-order CRYPTO stream of its level. -/
  | tlsKeyUpdate {off data s} :
      CryptoInOrder (cryptoAfter (st.cryptoRecv ctx.pt.space) off data) s →
      TlsMsgWhole tlsKeyUpdateType s →
      FrameViolation ctx st (.crypto off data) (.cryptoError 10) .must
  /-- The same error raised as soon as the msg_type byte of the KeyUpdate
  message is in order, before its body arrives: the message is a KeyUpdate
  from that byte on, so this is also allowed. -/
  | tlsKeyUpdateStarted {off data s} :
      CryptoInOrder (cryptoAfter (st.cryptoRecv ctx.pt.space) off data) s →
      TlsMsgStarted tlsKeyUpdateType s →
      FrameViolation ctx st (.crypto off data) (.cryptoError 10) .may
  /-- 19.7: "A client MUST treat receipt of a NEW_TOKEN frame with an empty
  Token field as a connection error of type FRAME_ENCODING_ERROR." -/
  | newTokenEmpty : st.role = .client →
      FrameViolation ctx st (.newToken []) .frameEncodingError .must
  /-- 19.7: "A server MUST treat receipt of a NEW_TOKEN frame as a connection
  error of type PROTOCOL_VIOLATION." -/
  | newTokenAtServer {tok} : st.role = .server →
      FrameViolation ctx st (.newToken tok) .protocolViolation .must
  /-- 19.8: STREAM for a locally initiated stream not yet created. -/
  | streamUncreated {s off data fin} : LocalUncreated st s →
      FrameViolation ctx st (.stream s off data fin) .streamStateError .must
  /-- 19.8: STREAM for a send-only stream. -/
  | streamSendOnly {s off data fin} : SendOnly st.role s →
      FrameViolation ctx st (.stream s off data fin) .streamStateError .must
  /-- RFC 9000 2.2 and 19.8: changed bytes at an already received offset
  may be reported; merely overlapping or repeating data is valid. -/
  | streamDataChanged {s off data fin i old} : i < data.length →
      st.streamRecv s (off + i) = some old → data[i]? ≠ some old →
      FrameViolation ctx st (.stream s off data fin) .protocolViolation .may
  /-- 19.8: offset plus length above 2^62-1: FRAME_ENCODING_ERROR or
  FLOW_CONTROL_ERROR. -/
  | streamTooFarFE {s off data fin} : off + data.length > varintMax →
      FrameViolation ctx st (.stream s off data fin) .frameEncodingError .must
  | streamTooFarFC {s off data fin} : off + data.length > varintMax →
      FrameViolation ctx st (.stream s off data fin) .flowControlError .must
  /-- 19.10: more data on a stream than the largest MAX_STREAM_DATA sent. -/
  | streamOverStreamLimit {s off data fin} : off + data.length > st.maxStreamDataSent s →
      FrameViolation ctx st (.stream s off data fin) .flowControlError .must
  /-- 19.10 with 4.5 (the final size is the data a RESET_STREAM accounts
  for): a final size above the stream limit. -/
  | resetOverStreamLimit {s e fs} : fs > st.maxStreamDataSent s →
      FrameViolation ctx st (.resetStream s e fs) .flowControlError .must
  /-- 19.9: more data on the connection than the largest MAX_DATA sent. -/
  | streamOverConnLimit {s off data fin} :
      st.connRecv + (max (st.highestRecv s) (off + data.length) - st.highestRecv s) > st.maxDataSent →
      FrameViolation ctx st (.stream s off data fin) .flowControlError .must
  | resetOverConnLimit {s e fs} :
      st.connRecv + (max (st.highestRecv s) fs - st.highestRecv s) > st.maxDataSent →
      FrameViolation ctx st (.resetStream s e fs) .flowControlError .must
  /-- 4.5 and 20.1 FINAL_SIZE_ERROR (1): data beyond a known final size
  (SHOULD). -/
  | streamBeyondFinal {s off data fin F} : st.finalSize s = some F → off + data.length > F →
      FrameViolation ctx st (.stream s off data fin) .finalSizeError .may
  /-- 20.1 FINAL_SIZE_ERROR (2): a final size below the data already received
  (SHOULD, 4.5). -/
  | streamFinalBelow {s off data} : off + data.length < st.highestRecv s →
      FrameViolation ctx st (.stream s off data true) .finalSizeError .may
  | resetFinalBelow {s e fs} : fs < st.highestRecv s →
      FrameViolation ctx st (.resetStream s e fs) .finalSizeError .may
  /-- 20.1 FINAL_SIZE_ERROR (3): a final size different from the one known
  (SHOULD, 4.5). -/
  | streamFinalChanged {s off data F} : st.finalSize s = some F → off + data.length ≠ F →
      FrameViolation ctx st (.stream s off data true) .finalSizeError .may
  | resetFinalChanged {s e fs F} : st.finalSize s = some F → fs ≠ F →
      FrameViolation ctx st (.resetStream s e fs) .finalSizeError .may
  /-- 19.10: MAX_STREAM_DATA for a locally initiated stream not yet created. -/
  | msdUncreated {s n} : LocalUncreated st s →
      FrameViolation ctx st (.maxStreamData s n) .streamStateError .must
  /-- 19.10: MAX_STREAM_DATA for a receive-only stream. -/
  | msdRecvOnly {s n} : RecvOnly st.role s →
      FrameViolation ctx st (.maxStreamData s n) .streamStateError .must
  /-- 19.11: Maximum Streams above 2^60. -/
  | maxStreamsTooBig {d n} : n > 2 ^ 60 →
      FrameViolation ctx st (.maxStreams d n) .frameEncodingError .must
  /-- 19.11, 20.1: a frame for a peer stream beyond the advertised limit. -/
  | overStreamLimit {f s} : f.streamId? = some s → OverLimit st s →
      FrameViolation ctx st f .streamLimitError .must
  /-- 19.13: STREAM_DATA_BLOCKED for a send-only stream. -/
  | sdbSendOnly {s n} : SendOnly st.role s →
      FrameViolation ctx st (.streamDataBlocked s n) .streamStateError .must
  /-- 19.14: Maximum Streams above 2^60: STREAM_LIMIT_ERROR or
  FRAME_ENCODING_ERROR. -/
  | streamsBlockedTooBigSL {d n} : n > 2 ^ 60 →
      FrameViolation ctx st (.streamsBlocked d n) .streamLimitError .must
  | streamsBlockedTooBigFE {d n} : n > 2 ^ 60 →
      FrameViolation ctx st (.streamsBlocked d n) .frameEncodingError .must
  /-- 19.15: Retire Prior To greater than Sequence Number. -/
  | ncidRetireAboveSeq {seq rpt cid tok} : rpt > seq →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .frameEncodingError .must
  /-- 19.15: received while this endpoint sends zero-length DCIDs. -/
  | ncidZeroLen {seq rpt cid tok} : st.sendsZeroLenDcid →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .protocolViolation .must
  /-- 19.15: a previously issued CID with a different token or sequence
  number, or a sequence number reused for a different CID (MAY). An exact
  repeat is not a violation ("MUST NOT be treated as a connection error"). -/
  | ncidConflict {seq rpt cid tok} :
      (∃ p ∈ st.peerCids,
        (p.2.1 = cid ∧ ((p.2.2 ≠ [] ∧ p.2.2 ≠ tok) ∨ p.1 ≠ seq)) ∨
        (p.1 = seq ∧ p.2.1 ≠ cid)) →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .protocolViolation .may
  /-- 10.3.2: "The same stateless reset token MUST NOT be used for multiple
  connection IDs. Endpoints are not required to compare new values against
  all previous values, but a duplicate value MAY be treated as a connection
  error of type PROTOCOL_VIOLATION." A token already issued for a different
  connection ID. -/
  | ncidTokenReused {seq rpt cid tok} :
      (∃ p ∈ st.peerCids, p.2.2 = tok ∧ p.2.1 ≠ cid) →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .protocolViolation .may
  /-- 5.1.1: "After processing a NEW_CONNECTION_ID frame and adding and
  retiring active connection IDs, if the number of active connection IDs
  exceeds the value advertised in its active_connection_id_limit transport
  parameter, an endpoint MUST close the connection with an error of type
  CONNECTION_ID_LIMIT_ERROR." -/
  | ncidOverLimit {seq rpt cid tok} : (activeAfterNcid st seq rpt).length > st.activeCidLimit →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .connectionIdLimitError .must
  /-- 5.1.2: an endpoint "MAY choose to treat having connection IDs in need
  of retirement that exceed this limit as a connection error of type
  CONNECTION_ID_LIMIT_ERROR". -/
  | ncidRetireBacklog {seq rpt cid tok} :
      st.pendingRetire + (retiredByNcid st seq rpt).length > st.retireTrackLimit →
      FrameViolation ctx st (.newConnectionId seq rpt cid tok) .connectionIdLimitError .may
  /-- 19.16: a sequence number greater than any sent to the peer. -/
  | retireUnsent {seq} : seq > st.largestCidSeqSent →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .must
  /-- 19.16: refers to the packet's own Destination Connection ID (MAY). -/
  | retireOwnDcid {seq} : ctx.dcidSeq = some seq →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .may
  /-- 19.16: received by an endpoint that provided a zero-length CID. -/
  | retireZeroLen {seq} : st.ownCidZeroLen →
      FrameViolation ctx st (.retireConnectionId seq) .protocolViolation .must
  /-- 19.18: PATH_RESPONSE matching no PATH_CHALLENGE sent (MAY). -/
  | pathResponseUnmatched {d} : d ∉ st.challengesSent →
      FrameViolation ctx st (.pathResponse d) .protocolViolation .may
  /-- 19.20: "A server MUST treat receipt of a HANDSHAKE_DONE frame as a
  connection error of type PROTOCOL_VIOLATION." -/
  | handshakeDoneAtServer : st.role = .server →
      FrameViolation ctx st .handshakeDone .protocolViolation .must
  /-- 17.2.3: "A server SHOULD treat a violation of remembered limits
  (Section 7.4.1) as a connection error of an appropriate type (for
  instance, a FLOW_CONTROL_ERROR for exceeding stream data limits)." -/
  | zeroRttOverRemembered {f r e} : ctx.pt = .zeroRtt → st.zeroRttLimits = some r →
      ZeroRttExceeds r st f e → FrameViolation ctx st f e .may
  /-- 7.4.1: "A server MAY treat the use of updated transport parameters in
  0-RTT as a connection error of type PROTOCOL_VIOLATION." -/
  | zeroRttUpdatedParameters {f r e} : ctx.pt = .zeroRtt → st.zeroRttLimits = some r →
      ZeroRttExceeds r st f e → FrameViolation ctx st f .protocolViolation .may

/- RFC 9000 §12.4, verbatim:

   The Frame Type field uses a variable-length integer encoding (see
   Section 16), with one exception.  To ensure simple and efficient
   implementations of frame parsing, a frame type MUST use the shortest
   possible encoding.  For frame types defined in this document, this
   means a single-byte encoding, even though it is possible to encode
   these values as a two-, four-, or eight-byte variable-length integer.
   For instance, though 0x4001 is a legitimate two-byte encoding for a
   variable-length integer with a value of 1, PING frames are always
   encoded as a single byte with the value 0x01.  This rule applies to
   all current and future QUIC frame types.  An endpoint MAY treat the
   receipt of a frame type that uses a longer encoding than necessary as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- Violations across the frames of a payload, each frame checked in the
state left by the frames before it. -/
inductive ItemsViolation (ctx : PacketCtx) : RecvState → List (Frame × Bool) → TransportError → Req → Prop
  | head {st f m rest e r} : FrameViolation ctx st f e r → ItemsViolation ctx st ((f, m) :: rest) e r
  /-- 12.4: "An endpoint MAY treat the receipt of a frame type that uses a
  longer encoding than necessary as a connection error of type
  PROTOCOL_VIOLATION." -/
  | longType {st f rest} : ItemsViolation ctx st ((f, false) :: rest) .protocolViolation .may
  | tail {st f m rest e r} : ItemsViolation ctx (st.advance ctx.pt.space f) rest e r →
      ItemsViolation ctx st ((f, m) :: rest) e r

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- Errors a receiver may raise for the decrypted payload `bs`. -/
def PayloadSpecificError (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (e : TransportError) : Prop :=
  -- 12.4: "An endpoint MUST treat receipt of a packet containing no frames as
  -- a connection error of type PROTOCOL_VIOLATION."
  (bs = [] ∧ e = .protocolViolation) ∨
  ∃ items rest, PrefixParse bs items rest ∧
    (ItemsViolation ctx st items e .must ∨ ItemsViolation ctx st items e .may ∨
      -- 12.4 (unknown type) and 20.1 ("badly formatted"): FRAME_ENCODING_ERROR.
      (NoFrameAt rest ∧ e = .frameEncodingError))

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
/-- RFC 9000 sections 11, 12.4 and 19: a specific frame error or the
generic replacement codes section 11 permits. -/
def PayloadErrorAllowed (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (e : TransportError) : Prop :=
  RecvStateOk st ∧ ∃ specified, PayloadSpecificError ctx st bs specified ∧ ErrorCodeAllowed specified e

/- RFC 9000 §12.4, verbatim:

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.

   An endpoint MUST treat the receipt of a frame of unknown type as a
   connection error of type FRAME_ENCODING_ERROR.
-/
/-- The receiver may accept payload `bs` as the frames `fs` exactly when the
whole payload parses into at least one frame and no MUST rule is violated. -/
def PayloadAcceptAllowed (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (fs : List Frame) : Prop :=
  RecvStateOk st ∧ bs ≠ [] ∧ ∃ items, PrefixParse bs items [] ∧ fs = items.map Prod.fst ∧
    ∀ e, ¬ ItemsViolation ctx st items e .must

/- RFC 9000 §19.17, verbatim:

   The recipient of this frame MUST generate a PATH_RESPONSE frame
   (Section 19.18) containing the same Data value.
-/
/- RFC 9000 §19.15, verbatim:

   An endpoint that receives a NEW_CONNECTION_ID frame with a sequence
   number smaller than the Retire Prior To field of a previously
   received NEW_CONNECTION_ID frame MUST send a corresponding
   RETIRE_CONNECTION_ID frame that retires the newly received connection
   ID, unless it has already done so for that sequence number.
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
/-- What a receiver must do in response to frames it accepted (no error is
involved). -/
inductive ResponseDue (st : RecvState) : Frame → Frame → Prop
  /-- 19.17: "The recipient of this frame MUST generate a PATH_RESPONSE frame
  (Section 19.18) containing the same Data value." -/
  | pathResponse {d} : ResponseDue st (.pathChallenge d) (.pathResponse d)
  /-- 19.15: "An endpoint that receives a NEW_CONNECTION_ID frame with a
  sequence number smaller than the Retire Prior To field of a previously
  received NEW_CONNECTION_ID frame MUST send a corresponding
  RETIRE_CONNECTION_ID frame that retires the newly received connection ID,
  unless it has already done so for that sequence number." -/
  | retire {seq rpt cid tok} : seq < st.largestRetirePriorTo → seq ∉ st.retiredPeerSeqs →
      ResponseDue st (.newConnectionId seq rpt cid tok) (.retireConnectionId seq)
  /-- 5.1.2: "Upon receipt of an increased Retire Prior To field, the peer
  MUST stop using the corresponding connection IDs and retire them with
  RETIRE_CONNECTION_ID frames": every active connection ID below the new
  value. -/
  | retirePrior {seq rpt cid tok s} : rpt > st.largestRetirePriorTo →
      s ∈ st.activePeerSeqs → s < rpt →
      ResponseDue st (.newConnectionId seq rpt cid tok) (.retireConnectionId s)

/- RFC 9000 §3.5, verbatim:

   A STOP_SENDING frame requests that the receiving endpoint send a
   RESET_STREAM frame.  An endpoint that receives a STOP_SENDING frame
   MUST send a RESET_STREAM frame if the stream is in the "Ready" or
   "Send" state.  If the stream is in the "Data Sent" state, the
   endpoint MAY defer sending the RESET_STREAM frame until the packets
   containing outstanding data are acknowledged or declared lost.  If
   any outstanding data is declared lost, the endpoint SHOULD send a
   RESET_STREAM frame instead of retransmitting the data.
-/
/- RFC 9000 §19.17, verbatim:

   The recipient of this frame MUST generate a PATH_RESPONSE frame
   (Section 19.18) containing the same Data value.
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
/-- RFC 9000 3.5, 19.5, 19.15 and 19.17: the required response frames.
STOP_SENDING requires one RESET_STREAM in Ready or Send; its error code is
an allowed choice, not a requirement to emit every possible error code.
Scheduling and retransmission do not require an immediate response packet. -/
def FrameResponsesOk (st : RecvState) (received : Frame) (responses : List Frame) : Prop :=
  (∀ f, ResponseDue st received f → f ∈ responses) ∧
  (∀ s requested, received = .stopSending s requested →
    (st.sendPhase s = .ready ∨ st.sendPhase s = .send) →
    ∃ chosen, chosen ≤ varintMax ∧ .resetStream s chosen (st.sentHighest s) ∈ responses)

/- RFC 9000 §4.6, verbatim:

   Once a receiver advertises a stream limit using the MAX_STREAMS
   frame, advertising a smaller limit has no effect.  MAX_STREAMS frames
   that do not increase the stream limit MUST be ignored.
-/
/- RFC 9000 §19.11, verbatim:

   Loss or reordering can cause an endpoint to receive a MAX_STREAMS
   frame with a lower stream limit than was previously received.
   MAX_STREAMS frames that do not increase the stream limit MUST be
   ignored.
-/
/-- 19.11: "MAX_STREAMS frames that do not increase the stream limit MUST be
ignored": the limit after a MAX_STREAMS frame. -/
def peerLimitAfter (current received : Nat) : Nat := max current received

/-! ## Sender rules for frames -/

/- RFC 9000 §13.1, verbatim:

   A packet MUST NOT be acknowledged until packet protection has been
   successfully removed and all frames contained in the packet have been
   processed.  For STREAM frames, this means the data has been enqueued
   in preparation to be received by the application protocol, but it
   does not require that data be delivered and consumed.
-/
/- RFC 9000 §8.2.1, verbatim:

   The endpoint MUST use unpredictable data in every PATH_CHALLENGE
   frame so that it can associate the peer's response with the
   corresponding PATH_CHALLENGE.
-/
/- RFC 9000 §5.1, verbatim:

   Connection IDs MUST NOT contain any information that can be used by
   an external observer (that is, one that does not cooperate with the
   issuer) to correlate them with other connection IDs for the same
   connection.  As a trivial example, this means the same connection ID
   MUST NOT be issued more than once on the same connection.
-/
/- RFC 9000 §10.3.2, verbatim:

   The stateless reset token MUST be difficult to guess.  In order to
   create a stateless reset token, an endpoint could randomly generate
   [RANDOM] a secret for every connection that it creates.  However,
   this presents a coordination problem when there are multiple
   instances in a cluster or a storage problem for an endpoint that
   might lose state.  Stateless reset specifically exists to handle the
   case where state is lost, so this approach is suboptimal.
-/
/- RFC 9000 §10.3, verbatim:

   To support this process, an endpoint issues a stateless reset token,
   which is a 16-byte value that is hard to guess.  If the peer
   subsequently receives a Stateless Reset, which is a UDP datagram that
   ends in that stateless reset token, the peer will immediately end the
   connection.
-/
/-- What a sender knows when it writes a frame. -/
structure SendCtx where
  role : Role
  pt : PacketType
  /-- 19.20: the server has completed the handshake. -/
  handshakeComplete : Prop
  /-- 19.15: this endpoint requires the peer to send zero-length DCIDs. -/
  requiresZeroLenDcid : Prop
  /-- 19.16: the peer provided a zero-length connection ID. -/
  peerCidZeroLen : Prop
  /-- Sequence number of the DCID of the packet being built (19.16). -/
  packetDcidSeq : Option Nat
  /-- The stream limit the peer has in force, by type: the larger of the
  peer's initial_max_streams_bidi / initial_max_streams_uni transport
  parameter (18.2, 4.6) and the largest Maximum Streams received in a
  MAX_STREAMS frame of that type (19.11). For 0-RTT packets the transport
  parameter is the value remembered from the earlier connection (7.4.1). -/
  peerStreamLimit : Dir → Nat
  /-- The connection flow control limit the peer has in force: the larger of
  the peer's initial_max_data transport parameter (18.2, 4.1) and the largest
  Maximum Data received in a MAX_DATA frame (19.9). For 0-RTT packets the
  transport parameter is the remembered value (7.4.1). -/
  peerMaxData : Nat
  /-- The stream flow control limit the peer has in force, per stream: the
  larger of the peer's initial limit for the stream's type (18.2:
  initial_max_stream_data_bidi_remote for a bidirectional stream this
  endpoint opened, initial_max_stream_data_bidi_local for a bidirectional
  stream the peer opened, initial_max_stream_data_uni for a unidirectional
  stream this endpoint opened; 4.1) and the largest Maximum Stream Data
  received for the stream in a MAX_STREAM_DATA frame (19.10). For 0-RTT
  packets the transport parameters are the remembered values (7.4.1). -/
  peerMaxStreamData : Nat → Nat
  /-- Peer-initiated streams whose receiving part this endpoint has created
  (3.2: on the first STREAM, STREAM_DATA_BLOCKED or RESET_STREAM frame for
  it, or MAX_STREAM_DATA or STOP_SENDING for a bidirectional one; 2.1: using
  a stream ID opens every lower-numbered stream of that type). Only these
  exist on the peer's side (3.1: the sending part of a peer-initiated
  bidirectional stream starts when the receiving part is created). -/
  peerStreamOpened : Nat → Prop
  /-- The peer's active_connection_id_limit transport parameter (5.1.1). -/
  peerActiveCidLimit : Nat
  /-- Packet numbers this endpoint received and fully processed, per packet
  number space (13.1: "A packet MUST NOT be acknowledged until packet
  protection has been successfully removed and all frames contained in the
  packet have been processed"). -/
  received : Space → Nat → Prop
  /-- RFC 9000 19.3.2: cumulative counts of received ECN-marked packets
  in each space, not merely packets covered by this ACK's ranges. -/
  ecnReceived : Space → EcnCounts
  /-- RFC 9000 13.4.1, used by 19.3.2: the endpoint can read and report
  ECN marks from received IP headers. -/
  ecnAccessible : Bool
  /-- RFC 9000 19.3 and 13.2.5: measured host-controlled delay for the
  largest acknowledged packet, in microseconds; excludes delays outside
  the endpoint's control. -/
  measuredAckDelay : Space → Nat → Nat
  /-- RFC 9000 19.3: the exponent this endpoint advertised. -/
  ackDelayExponent : Nat
  /-- RFC 9000 13.2.5 and 18.2: max_ack_delay expressed in microseconds. -/
  maxAckDelayMicros : Nat
  /-- RFC 9000 19.5, 19.10 and 3.3: local receiving states. -/
  recvPhase : Nat → RecvStreamPhase
  /-- RFC 9000 19.12 and 19.13: the limits at which blocking was observed
  for the notification being sent. These may precede a later limit update. -/
  dataBlockedAt : Option Nat
  streamBlockedAt : Nat → Option Nat
  /-- RFC 9000 19.19: triggering frame type, or none if unknown. -/
  closeFrameType : Option Nat
  /-- Largest sequence number among the connection IDs the peer issued to
  this endpoint (19.16). -/
  largestPeerCidSeq : Nat
  /-- The network path the packet is sent on (8.2.2). -/
  path : Nat
  /-- 8.2.1: the endpoint's unpredictable source for PATH_CHALLENGE data:
  `challengeSource i` is its `i`-th 8-byte output ("The endpoint MUST use
  unpredictable data in every PATH_CHALLENGE frame"). -/
  challengeSource : Nat → Bytes
  /-- The handshake is confirmed (RFC 9001 4.1.2: at the server when the
  handshake completes; at the client when HANDSHAKE_DONE is received, or,
  as it MAY choose, when a 1-RTT packet it sent is acknowledged). -/
  confirmed : Prop
  /-- The connection is being closed with an application error: the close a
  0-RTT or 1-RTT packet carries as a CONNECTION_CLOSE of type 0x1d (19.19,
  10.2.3). -/
  appClose : Prop
  /-- The bytes of the cryptographic handshake stream this endpoint sends
  at each encryption level, as TLS hands them to QUIC (RFC 9001 4.1.3; RFC
  9000 19.6: CRYPTO frames carry this stream, one per number space). -/
  cryptoStream : Space → Bytes
  /-- 5.1: the endpoint's connection ID generator: `cidSource seq` is the
  connection ID it issues with sequence number `seq`. The RFC requires of it:
  "Connection IDs MUST NOT contain any information that can be used by an
  external observer (that is, one that does not cooperate with the issuer)
  to correlate them with other connection IDs for the same connection". -/
  cidSource : Nat → Bytes
  /-- 10.3.2: the endpoint's stateless reset token generator:
  `resetTokenSource seq cid` is the token it issues for connection ID `cid`
  with sequence number `seq` (a random value per connection ID, or a
  pseudorandom function of a static key and the connection ID as 10.3.2
  describes). The RFC requires of it: "The stateless reset token MUST be
  difficult to guess"; 10.3: "a 16-byte value that is hard to guess". -/
  resetTokenSource : Nat → Bytes → Bytes

/- RFC 9000 §16, verbatim:

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.
-/
/- RFC 9000 §19.11, verbatim:

   Maximum Streams:  A count of the cumulative number of streams of the
      corresponding type that can be opened over the lifetime of the
      connection.  This value cannot exceed 2^60, as it is not possible
      to encode stream IDs larger than 2^62-1.  Receipt of a frame that
      permits opening of a stream larger than this limit MUST be treated
      as a connection error of type FRAME_ENCODING_ERROR.
-/
/-- RFC 9000 16, 18.2 and 19.11: values supplied by validated transport
parameters and MAX frames stay within their wire domains. In particular,
unbounded credit cannot silently disable the flow-control rules. -/
def SendCtxOk (c : SendCtx) : Prop :=
  c.peerMaxData ≤ varintMax ∧ (∀ s, c.peerMaxStreamData s ≤ varintMax) ∧
  (∀ d, c.peerStreamLimit d ≤ 2 ^ 60) ∧ c.ackDelayExponent ≤ 20

/- RFC 9000 §3.1, verbatim:

   The sending part of a stream that the endpoint initiates (types 0 and
   2 for clients, 1 and 3 for servers) is opened by the application.
   The "Ready" state represents a newly created stream that is able to
   accept data from the application.  Stream data might be buffered in
   this state in preparation for sending.
-/
/-- Sender-side state the rules read and frames change. -/
structure SendState where
  /-- RFC 9000 3.1, 3.3 and 19.4: current sending state per stream. -/
  streamPhase : Nat → SendStreamPhase
  /-- Per stream: one higher than the largest byte offset sent (4.5). -/
  sentHighest : Nat → Nat
  /-- RFC 9000 2.2 and 19.8: the immutable bytes already sent, by stream
  and offset, including bytes sent in packets subsequently lost. -/
  streamSent : Nat → Nat → Option UInt8
  /-- Sum of `sentHighest` over all streams (19.9). -/
  connSent : Nat
  /-- Per stream: the final size this endpoint sent (a STREAM frame with
  FIN, or a RESET_STREAM), once sent (4.5). -/
  finalSent : Nat → Option Nat
  /-- RFC 9000 13.3, applying to 19.4: a retransmitted RESET_STREAM
  preserves both its application error and final size. -/
  resetSent : Nat → Option (Nat × Nat)
  /-- Connection IDs this endpoint issued: (sequence, CID, token), the
  handshake one (sequence 0) and the preferred_address one (1) included. A
  connection ID issued without a token (a client's handshake one, 18.2) has
  the empty token here. -/
  cidsIssued : List (Nat × Bytes × Bytes)
  /-- Largest sequence number issued (5.1.1). -/
  lastCidSeq : Nat
  /-- Sequence numbers of issued connection IDs that are still active at
  the peer: not retired by a RETIRE_CONNECTION_ID from the peer and not
  below a Retire Prior To this endpoint sent (5.1.1, 5.1.2). -/
  ownActiveSeqs : List Nat
  /-- Largest Retire Prior To this endpoint sent (19.15). -/
  rptSent : Nat
  /-- Number of PATH_CHALLENGE frames this endpoint has sent: the next one
  carries the next output of the unpredictable source (8.2.1). -/
  challengesSent : Nat
  /-- PATH_CHALLENGE frames received from the peer and not yet answered,
  each with its Data and the network path it arrived on (8.2.2). Receiving a
  PATH_CHALLENGE adds an entry; sending its PATH_RESPONSE removes it. -/
  challengesToAnswer : List (Nat × Bytes)

/- RFC 9000 §19.9, verbatim:

   Maximum Data:  A variable-length integer indicating the maximum
      amount of data that can be sent on the entire connection, in units
      of bytes.
-/
/-- RFC 9000 19.9 and 19.10: the sender cannot lower its connection-level
usage independently of the stream offsets it has already sent. -/
def SendStateOk (ss : SendState) : Prop :=
  ss.connSent = ((List.range (varintMax + 1)).map ss.sentHighest).sum ∧
  (∀ s, ss.sentHighest s ≤ varintMax) ∧
  (∀ s, varintMax < s → ss.sentHighest s = 0) ∧ ss.ownActiveSeqs.Nodup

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
/- RFC 9000 §5.1.2, verbatim:

   An endpoint might need to stop accepting previously issued connection
   IDs in certain circumstances.  Such an endpoint can cause its peer to
   retire connection IDs by sending a NEW_CONNECTION_ID frame with an
   increased Retire Prior To field.  The endpoint SHOULD continue to
   accept the previously issued connection IDs until they are retired by
   the peer.  If the endpoint can no longer process the indicated
   connection IDs, it MAY close the connection.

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
/-- 5.1.1, 5.1.2: the connection IDs active at the peer after it processes
NEW_CONNECTION_ID `seq`, `rpt` from this endpoint. -/
def ownActiveAfter (ss : SendState) (seq rpt : Nat) : List Nat :=
  let w := if seq ∈ ss.cidsIssued.map Prod.fst then ss.ownActiveSeqs else seq :: ss.ownActiveSeqs
  w.filter fun s => decide (max ss.rptSent rpt ≤ s)

/- RFC 9000 §3.1, verbatim:

   The sending part of a stream that the endpoint initiates (types 0 and
   2 for clients, 1 and 3 for servers) is opened by the application.
   The "Ready" state represents a newly created stream that is able to
   accept data from the application.  Stream data might be buffered in
   this state in preparation for sending.
-/
/- RFC 9000 §8.2.2, verbatim:

   An endpoint MUST NOT send more than one PATH_RESPONSE frame in
   response to one PATH_CHALLENGE frame; see Section 13.3.  The peer is
   expected to send more PATH_CHALLENGE frames as necessary to evoke
   additional PATH_RESPONSE frames.
-/
/-- RFC 9000 3.1, 3.3, 4.5, 8.2.2 and 19: sending a frame on network
path `path` advances stream, connection-ID and response state. -/
def SendState.advance (ss : SendState) (path : Nat) : Frame → SendState
  | .pathChallenge _ => { ss with challengesSent := ss.challengesSent + 1 }
  -- 8.2.2: the PATH_RESPONSE answers one PATH_CHALLENGE received on this path.
  | .pathResponse d => { ss with challengesToAnswer := ss.challengesToAnswer.erase (path, d) }
  | .streamDataBlocked s _ =>
      { ss with streamPhase := fun x =>
          if x = s ∧ ss.streamPhase s = .ready then .send else ss.streamPhase x }
  | .stream s off data fin =>
      let old := ss.sentHighest s
      let new := max old (off + data.length)
      { ss with
        streamSent := fun x => if x = s then cryptoAfter (ss.streamSent s) off data else ss.streamSent x
        streamPhase := fun x => if x = s then (if fin then .dataSent else
          if ss.streamPhase s = .dataSent then .dataSent else .send) else ss.streamPhase x
        sentHighest := fun x => if x = s then new else ss.sentHighest x
        connSent := ss.connSent + (new - old)
        finalSent := fun x => if x = s ∧ fin = true then some (off + data.length) else ss.finalSent x }
  | .resetStream s error fs =>
      let old := ss.sentHighest s
      let new := max old fs
      { ss with
        resetSent := fun x => if x = s then some (error, fs) else ss.resetSent x
        streamPhase := fun x => if x = s then .resetSent else ss.streamPhase x
        sentHighest := fun x => if x = s then new else ss.sentHighest x
        connSent := ss.connSent + (new - old)
        finalSent := fun x => if x = s then some fs else ss.finalSent x }
  | .newConnectionId seq rpt cid tok =>
      { ss with
        cidsIssued :=
          if seq ∈ ss.cidsIssued.map Prod.fst then ss.cidsIssued else ss.cidsIssued ++ [(seq, cid, tok)]
        lastCidSeq := max ss.lastCidSeq seq
        ownActiveSeqs := ownActiveAfter ss seq rpt
        rptSent := max ss.rptSent rpt }
  | _ => ss

/- RFC 9000 §19.4, verbatim:

   An endpoint that receives a RESET_STREAM frame for a send-only stream
   MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/- RFC 9000 §19.8, verbatim:

   An endpoint MUST terminate the connection with error
   STREAM_STATE_ERROR if it receives a STREAM frame for a locally
   initiated stream that has not yet been created, or for a send-only
   stream.
-/
/- RFC 9000 §19.13, verbatim:

   An endpoint that receives a STREAM_DATA_BLOCKED frame for a send-only
   stream MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/-- Frames that act on this endpoint's sending part of a stream (19.4, 19.8,
19.13): the receiver closes with STREAM_STATE_ERROR when the stream is
send-only for it, that is receive-only for the sender. -/
def Frame.UsesSendPart : Frame → Prop
  | .stream .. | .resetStream .. | .streamDataBlocked .. => True
  | _ => False

/- RFC 9000 §19.5, verbatim:

   A STOP_SENDING frame can be sent for streams in the "Recv" or "Size
   Known" states; see Section 3.2.  Receiving a STOP_SENDING frame for a
   locally initiated stream that has not yet been created MUST be
   treated as a connection error of type STREAM_STATE_ERROR.  An
   endpoint that receives a STOP_SENDING frame for a receive-only stream
   MUST terminate the connection with error STREAM_STATE_ERROR.
-/
/- RFC 9000 §19.10, verbatim:

   A MAX_STREAM_DATA frame can be sent for streams in the "Recv" state;
   see Section 3.2.  Receiving a MAX_STREAM_DATA frame for a locally
   initiated stream that has not yet been created MUST be treated as a
   connection error of type STREAM_STATE_ERROR.  An endpoint that
   receives a MAX_STREAM_DATA frame for a receive-only stream MUST
   terminate the connection with error STREAM_STATE_ERROR.
-/
/-- Frames that act on this endpoint's receiving part of a stream (19.5,
19.10): the receiver closes when the stream is receive-only for it, that is
send-only for the sender. -/
def Frame.UsesRecvPart : Frame → Prop
  | .stopSending .. | .maxStreamData .. => True
  | _ => False

end QuicSpec

end
