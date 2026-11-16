/-
# QUIC wire format: a specification written from the RFCs

## MUST and MUST NOT coverage

Rows enumerate the mandatory rules in the scope below. Names are in
`QuicSpec` unless qualified; alternatives permitted by an RFC remain alternatives. State rules
already present here are indexed here until a separate move proves equivalence.
Cryptographic source security remains the external obligation described below.

| RFC section | Mandatory obligation | Definition |
| --- | --- | --- |
| 9000 2.1 | Never reuse a stream identifier | `FrameSendOk`; stream lifetime: `QuicStreamSpec.Names`, `QuicStreamSpec.MachineStep` |
| 9000 2.2 | Offer ordered byte-stream delivery and buffer out-of-order bytes | `QuicStreamSpec.StreamStep`, `QuicStreamSpec.EngineDuties` |
| 9000 2.2 | Preserve bytes at repeated offsets; stay within peer credit | `FrameSendOk` |
| 9000 3.2 | Create lower streams of the same type first | `RecvState.advance`, `RecvState.advanceFrame` |
| 9000 3.3 | No sends from terminal sender states; no STREAM or STREAM_DATA_BLOCKED after reset | `FrameSendOk` |
| 9000 3.5 | Answer STOP_SENDING in Ready or Send with RESET_STREAM | `ResponseDue`, `FrameResponsesOk` |
| 9000 4.1 | Never exceed connection or stream credit; close on excess | `FrameSendOk`, `FrameViolation.streamOverStreamLimit`, `FrameViolation.streamOverConnLimit`, `FrameViolation.resetOverStreamLimit`, `FrameViolation.resetOverConnLimit` |
| 9000 4.1, 4.6 | Ignore non-increasing MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS | `peerLimitAfter`, `RecvState.advanceFrame` |
| 9000 4.2, 4.6 | Never wait for BLOCKED frames before extending credit | `QuicStreamSpec.EngineDuties` |
| 9000 4.4 | Preserve opposite direction's flow-control state after reset | `RecvState.advanceFrame`; stream lifetime: `QuicStreamSpec.resetSend`, `QuicStreamSpec.resetStream` |
| 9000 4.5 | Account final sizes at connection level; never send beyond final size | `RecvState.advanceFrame`, `SendState.advance`, `FrameSendOk` |
| 9000 4.6 | Stream counts at most two to the sixtieth; never exceed advertised count; close on excess | `FrameSendOk`, `FrameViolation.maxStreamsTooBig`, `FrameViolation.overStreamLimit` |
| 9000 5.1 | Uncorrelated issued connection IDs; no duplicate issuance | `SendCtx.cidSource`, `FrameSendOk` |
| 9000 5.1 | Concurrent zero-ID connections cannot share the same local tuple without excluding migration and reuse | `QuicEndpointSpec.Fresh`, `QuicEndpointSpec.ConfigValid` |
| 9000 5.1.1 | Increment each new ID sequence by one; respect peer active-ID limit | `FrameSendOk`, `ownActiveAfter` |
| 9000 5.1.1 | Accept every unretired issued ID; close on excessive active peer IDs | `RecvConnOk`, `FrameViolation.ncidOverLimit` |
| 9000 5.1.2 | Stop using and retire IDs below the increased cutoff; never forget without retirement | `RecvState.advanceFrame`, `ResponseDue`, `FrameResponsesOk`, `DcidSendOk` |
| 9000 5.2.1; 9369 4.1 | Discard wrong versions, except compatible original-version Initial and zero-RTT | `MustDiscardHeader`, `KeyGenAllowed` |
| 9000 5.2.2 | Drop undersized unsupported-version datagrams and other unmatched server packets | `UnsupportedRecvAllowed`, `UnmatchedRecvAllowed` |
| 9000 6.1 | Never answer Version Negotiation with Version Negotiation | `VnSendOk` |
| 9000 6.2 | Discard VN after processed traffic or containing selected version; otherwise abandon for a single-version client | `VnMustDiscard`, `VnRecvAllowed` |
| 9000 7.2 | First client destination ID at least eight bytes; retain it until first Initial or Retry | `DcidSendOk`, `PacketSendCtx.advance` |
| 9000 7.2 | Change destination ID only for the first Initial or Retry, then use peer-issued IDs | `DcidSendOk`, `CoalescedIdentityProgress` |
| 9000 7.2 | Reject subsequent long headers with changed handshake source ID | `MustDiscardHeader`, `CoalescedIdentityProgress` |
| 9000 7.4; 18 | Never send a parameter more than once in one extension; duplicate receipt may be TRANSPORT_PARAMETER_ERROR | `TransportParametersEnc`, `TransportParametersSendOk`, `TransportParametersDuplicate` |
| 9000 8, 8.1 | Unvalidated-address output at most three times attributed datagram bytes, including discarded packets | `AmpAllows`, `DatagramSendCtx.bytesReceived`, `DatagramSendOk` |
| 9000 8.2.1 | Unpredictable challenge data; expand to twelve hundred bytes unless amplification forbids it | `FrameSendOk`, `DatagramSendOk` |
| 9000 8.2.1 | Never discard a datagram solely for a small PATH_CHALLENGE or PATH_RESPONSE | `RecvAllowed`, `discard_ignores_datagram_len` |
| 9000 8.2.1, 8.2.3 | Repeat validation with an expanded challenge after an undersized successful exchange | `PathMtuRevalidated`, `PathValidationState.step` |
| 9000 8.2.2 | Respond with identical data, on the challenge path, at most once | `ResponseDue`, `FrameSendOk`, `SendState.advance` |
| 9000 8.2.2 | Do not delay PATH_RESPONSE except for congestion control; receiver cannot require response arrival on challenge path | `PathResponseDuty` in the connection module; `PathValidationState.step` |
| 9000 8.2.2 | Expand response datagrams unless amplification forbids expansion; never exceed that allowance | `DatagramSendOk`, `AmpAllows` |
| 9000 8.2.3 | Match the actual challenge and validate its path even if the response arrives elsewhere | `PathValidationState.step`, `PathMtuRevalidated` |
| 9000 10.2.3 | Confirmed close uses one-RTT; convert early application close to transport close and clear reason | `FrameSendOk`, `Frame.PermittedIn` |
| 9000 10.3, 11 | Use CONNECTION_CLOSE for stateful fatal errors; never reset an associated connection | `StatelessResetSendOk` |
| 9000 10.3 | Reset shorter than three times trigger; discard packets too short to be valid | `StatelessResetSendOk`, `RecvOutcomeExact` |
| 9000 10.3 | Emit short-header reset; recognize reset tokens on either header form | `StatelessResetEnc`, `MustTreatAsReset` |
| 9000 10.3.1 | Compare tokens when first packet is unmatched or cannot decrypt; drain on match and stop sending | `MustTreatAsReset`, `RecvOutcomeExact`, `UnmatchedRecvAllowed` |
| 9000 10.3.1 | Check only used and unretired IDs; compare without leaking token values | `RecvConn.resetTokens`, `TailIsResetToken` |
| 9000 10.3.2 | Unguessable reset tokens; no token shared across IDs | `SendCtx.resetTokenSource`, `FrameSendOk` |
| 9000 10.3.3 | Reset strictly shrinks unless retained state prevents loops | `StatelessResetSendOk` |
| 9000 12.2 | Never coalesce different destination IDs | `DatagramSendOk` |
| 9000 12.2 | Process coalesced packets individually, continuing after decryption failure | `CoalescedChecks`, `CoalescedRecvAllowed` |
| 9000 12.3 | Increase packet numbers without reuse; stop silently at exhaustion | `PnSequenceOk`, `PacketSendOk`, `RecvOutcomeExact` |
| 9000 12.3 | Suppress duplicates only after authentication; discard numbers not certainly new | `CertainNew`, `RecvOutcomeExact` |
| 9000 12.4 | Nonempty frame payload; reject empty payload and forbidden packet/frame combinations | `PayloadSendOk`, `PayloadSpecificError`, `FrameViolation.notPermitted` |
| 9000 12.4 | Unknown frame type is FRAME_ENCODING_ERROR; emit shortest frame type encoding | `NoFrameAt`, `PayloadSpecificError`, `FrameEnc` |
| 9000 12.5 | Application close only in application space; ACKs refer only to their own space | `Frame.PermittedIn`, `FrameViolation`, `FrameSendOk` |
| 9000 13.1 | ACK only successfully processed packets | `SendCtx.received`, `FrameSendOk` |
| 9000 13.2.5 | Exclude uncontrolled delays from ACK Delay | `AckDelaySendOk` |
| 9000 13.3 | RESET_STREAM contents never change on retransmission; accept stale credit frames | `FrameSendOk`, `RecvState.advanceFrame` |
| 9000 13.4.1 | Report available ECN marks, counting each packet in its own number space | `SendCtx`, `FrameSendOk` |
| 9000 14, 14.1 | Do not close solely for datagram size; discard server Initial below twelve hundred bytes, with the explicit optional close | `RecvOutcomeExact`, `SmallInitialCloseAllowed` |
| 9000 14.1 | Pad client Initial and ack-eliciting server Initial datagrams; enforce amplification | `DatagramSendOk` |
| 9000 17.1 | Full number before ACK; afterward encode a range strictly above twice the unacknowledged gap | `PnLenOk`, `pnTruncate` |
| 9000 17.2, 17.3.1 | Fixed bit one except VN; discard zero fixed bit | `PacketImage`, `MustDiscardHeader` |
| 9000 17.2 | Both long-header IDs at most twenty bytes; drop oversized IDs | `LongPnImage`, `MustDiscardHeader` |
| 9000 17.2, 17.3.1 | Reserved bits zero before protection; authenticated nonzero bits are PROTOCOL_VIOLATION | `PacketSendOk`, `RecvOutcomeExact` |
| 9000 17.2.1 | Ignore VN unused bits; zero version; echo both IDs; no version-specific CID restriction on response | `PacketImage`, `VnSendOk`, `VnRecvAllowed` |
| 9000 17.2.1 | At most one VN response per datagram | `ResponsesToDatagramOk` |
| 9000 17.2.2 | Server Initial token empty; client rejects or errors on nonempty token | `PacketSendOk`, `RecvOutcomeExact` |
| 9000 17.2.3; 9001 5.6 | New packet numbers after zero-RTT loss; never send zero-RTT after installing one-RTT keys | `PacketSendOk`, `PnSequenceOk` |
| 9000 17.2.4 | Handshake packets contain only permitted frames | `FrameViolation.notPermitted`, `FrameSendOk` |
| 9000 17.2.5.1 | At most one Retry per datagram; use original version and client source ID as destination | `ResponsesToDatagramOk`, `RetrySendOk` |
| 9000 17.2.5.2 | Discard Retry after processed traffic, second Retry, original-ID source, invalid tag or empty token; ignore unused bits | `MustDiscardHeader`, `RetryAccepted`, `RetryTagValid` |
| 9000 17.2.5.3 | Preserve client source ID, handshake message and all number spaces after Retry | `InitialAfterRetryOk`, `PnResetAfterRetry`, `RecvOutcomeExact` |
| 9000 17.4 | Unsupported or administratively disabled spin stays disabled; disable a random fraction of at least one in sixteen | `SpinPolicyOk`, `SpinUseAllowed` |
| 9000 17.4 | Ignore incoming spin when disabled | `SpinBitOk` |
| 9000 19.3 | Handle both ACK formats | `BodyEnc`, `FrameSendOk` |
| 9000 19.3.1 | Negative expanded ACK number is FRAME_ENCODING_ERROR | `FrameViolation.ackNegative` |
| 9000 19.4 | RESET_STREAM on send-only stream is STREAM_STATE_ERROR | `FrameViolation.resetSendOnly` |
| 9000 19.5 | STOP_SENDING on uncreated local or receive-only stream is STREAM_STATE_ERROR | `FrameViolation.stopUncreated`, `FrameViolation.stopRecvOnly` |
| 9000 19.6 | CRYPTO end below two to the sixty-second; otherwise encoding or buffer error | `FrameViolation.cryptoTooFarFE`, `FrameViolation.cryptoTooFarCB` |
| 9000 19.7 | Nonempty NEW_TOKEN; empty token is encoding error; clients never send it; servers reject it | `FrameSendOk`, `FrameViolation.newTokenEmpty`, `FrameViolation.newTokenAtServer` |
| 9000 19.8 | Reject STREAM on uncreated local or send-only stream | `FrameViolation.streamUncreated`, `FrameViolation.streamSendOnly` |
| 9000 19.8 | STREAM end below two to the sixty-second; otherwise encoding or flow-control error | `FrameViolation.streamTooFarFE`, `FrameViolation.streamTooFarFC` |
| 9000 19.9, 19.10 | Enforce total final-size and per-stream maxima, including early data; reject excess | `FrameSendOk`, `FrameViolation.streamOverConnLimit`, `FrameViolation.streamOverStreamLimit`, `FrameViolation.resetOverConnLimit`, `FrameViolation.resetOverStreamLimit` |
| 9000 19.10 | Reject MAX_STREAM_DATA on uncreated local or receive-only stream | `FrameViolation.msdUncreated`, `FrameViolation.msdRecvOnly` |
| 9000 19.11 | Bound counts; ignore non-increasing maxima; enforce stream count at both ends | `FrameSendOk`, `RecvState.advanceFrame`, `FrameViolation.maxStreamsTooBig`, `FrameViolation.overStreamLimit` |
| 9000 19.13 | STREAM_DATA_BLOCKED on send-only stream is STREAM_STATE_ERROR | `FrameViolation.sdbSendOnly` |
| 9000 19.14 | STREAMS_BLOCKED above two to the sixtieth is STREAM_LIMIT_ERROR or FRAME_ENCODING_ERROR | `FrameViolation.streamsBlockedTooBigSL`, `FrameViolation.streamsBlockedTooBigFE` |
| 9000 19.15 | Validate ID length; cutoff no greater than sequence; reject when using zero-length destination IDs | `BodyEnc`, `FrameSendOk`, `FrameViolation.ncidRetireAboveSeq`, `FrameViolation.ncidZeroLen` |
| 9000 19.15 | Exact duplicate ID frame is not itself an error; ignore non-increasing cutoff | `FrameViolation.ncidConflict`, `RecvState.advanceFrame` |
| 9000 19.15 | Retire IDs arriving below an earlier cutoff unless already retired | `ResponseDue`, `FrameResponsesOk` |
| 9000 19.16 | Reject unsent sequence or retirement with zero-length local IDs; never retire the packet's destination ID | `FrameViolation.retireUnsent`, `FrameViolation.retireZeroLen`, `FrameSendOk` |
| 9000 19.17 | Echo challenge data in PATH_RESPONSE | `ResponseDue`, `FrameResponsesOk` |
| 9000 19.20 | Only server sends HANDSHAKE_DONE, after completion; server receiving it errors | `FrameSendOk`, `FrameViolation.handshakeDoneAtServer` |
| 9001 4.1.2 | Close packet level depends on actual confirmation | `FrameSendOk` |
| 9001 5.4, 5.4.1 | Apply header protection after payload protection with the cipher's key and prescribed bit mask | `HpProtected`, `hpMask`, `hpApply`, `hpRemove` |
| 9001 5.4.2 | Sample sixteen bytes at number offset plus four; discard incomplete sample | `hpSample`, `SampleComplete`, `RecvOutcomeExact` |
| 9001 5.5 | Discard unauthenticatable packets, including apparent key updates; higher numbers cannot use older generations | `AuthFails`, `KeyGenAllowed`, `RecvOutcomeExact` |
| 9001 5.6 | Server never sends zero-RTT; client never decrypts it | `PacketSendOk`, `MustDiscardHeader` |
| 9001 5.7 | Never decrypt one-RTT before TLS completion | `KeyGenAllowed` |
| 9001 6 | Never send TLS KeyUpdate; received complete message is CRYPTO_ERROR with unexpected_message | `FrameSendOk`, `FrameViolation.tlsKeyUpdate`, `TlsMsgWhole` |
| 9001 6.1 | No update before confirmation or before ACK of current phase; retain old keys until new-key success | `OneRttGenOk`, `RecvConnOk` |
| 9001 6.2 | Match send generation to successfully received new generation before acknowledging it | `OneRttGenOk`, `FrameSendOk` |
| 9001 6.3 | Hold current and next receive keys and try eligible generations | `RecvConnOk`, `MustTryGen` |
| 9001 6.3, 9.5 | Key generation, header removal, number recovery and payload protection must not reveal keys, packet numbers or encoded lengths through side channels | `HpPrims`, `AeadOpen`, `HpKeys` are external cryptographic boundaries |
| 9001 6.4 | Increasing numbers use same or newer keys; old keys after newer lower-number success are KEY_UPDATE_ERROR | `PacketSendOk`, `OldKeysAfterNew`, `RecvOutcomeExact` |
| 9001 6.6 | Count sends per key, stop spent keys and update before exceeding confidentiality limit | `KeySendState`, `ConfWithin`, `PacketSendOk` |
| 9001 6.6 | Stop unusable connection; count failed authentication across keys and immediately close on integrity excess | `IntegWithin`, `IntegrityCrossed`, `RecvOutcomeExact` |
| 9001 Appendix B | Larger usage limits require packets bounded to two to the eleventh bytes | `SmallPacketOk`, `DatagramSendOk` |
| 9368 2.1, 4 | Clients never send VN; servers ignore VN; client discards VN containing original version or following acted-on VN | `VnSendOk`, `VnMustDiscard`, `VnRecvAllowed` |
| 9368 2.2, 2.3 | Only explicitly compatible, supported and advertised version can be selected | `VersionSelectionOk` |
| 9368 3 | Client includes chosen version in authenticated available versions | `VersionInformationParsed`, `VersionInformationExchangeOk` |
| 9368 4 | Parse both peers' information; reject malformed length, any zero version, or client chosen version absent from available list | `VersionInformationParsed`, `VersionInformationViolation.malformed` |
| 9368 4 | Server checks client's original chosen version; client checks negotiated version was offered | `VersionInformationViolation`, `VersionSelectionOk` |
| 9368 4, 8 | After acted-on VN require server information and validate available list against original selection; legacy substitution only for version one | `EffectiveVersionInformation`, `VersionInformationViolation`, `VersionInformationAcceptAllowed` |
| 9369 3 | Version two retains version-one requirements except the specified wire and crypto constants | `Version.wire`, `LongType.bits`, `initialSalt`, `retryKey`, `retryNonce`, `labelKey`, `labelIv`, `labelHp`, `labelKu` |
| 9369 4 | Version-two endpoints send, process and validate version information | `VersionInformationSendOk`, `VersionInformationExchangeOk` |
| 9369 4.1 | Retry and its continuation keep original version; server CRYPTO uses negotiated version | `RetrySendOk`, `InitialAfterRetryOk`, `PacketSendOk` |
| 9369 4.1 | Retain original Initial receive keys until negotiated Handshake succeeds; Handshake and one-RTT use negotiated version and others are dropped | `RecvConnOk`, `MustDiscardHeader`, `PacketKeysOk`, `KeyGenAllowed` |
| 9369 4.1 | Zero-RTT stays in original version | `PacketKeysOk`, `KeyGenAllowed` |
| 9369 5 | Validate originating version of address tokens and never reuse across versions | `ServerTokenAcceptOk`, `PacketSendOk` |

Sources (RFC text from https://www.rfc-editor.org/rfc/):
* RFC 9000 (QUIC transport): sections 12 (packets and frames), 16
  (variable-length integers), 17 (packet formats), 19 (frame types and
  formats), and the error codes of section 20 that those sections name;
  the rules those sections point to and a stock endpoint needs for the
  packets and frames they define: 2.1 and 2.2, 3.1 to 3.5 (stream IDs,
  creation, immutable bytes and stream-state duties), 4.5 (final size),
  5.1 (connection IDs), 5.2 (matching packets
  to connections by Destination Connection ID in 5.2, 5.2.1 and 5.2.2, the
  version mismatch rules, and the server's handling of unsupported
  versions in 5.2.2), 6.1 to 6.3 (Version Negotiation and reserved
  versions), 7.2 (connection IDs of the first packets), 7.4 and 18 (the transport parameter list and its no-duplicate rule), 8 (the
  anti-amplification limit of 8 and 8.1, and the path validation rules of
  8.2.1, 8.2.2 and 8.2.3 for PATH_CHALLENGE and PATH_RESPONSE), 10.2.3
  (the packet types and contents of CONNECTION_CLOSE), 10.3 (Stateless
  Reset, with the token rules of 10.3.2), 11 (generic error substitution),
  13.1 and 13.2.5 (acknowledgments and their delay), 13.3 (immutable reset
  retransmissions), 13.4.1 (ECN feedback), 14.1
  (datagram size), 15 (reserved versions), 17.2.5.3 (packet numbers after
  Retry), 17.4 (spin bit).
* RFC 9001 (QUIC-TLS): section 5.4 (header protection), section 6 (key
  update: the Key Phase bit, the keys a receiver must hold, KEY_UPDATE_ERROR,
  and the ban on TLS KeyUpdate messages), section 6.6 with Appendix B (AEAD
  usage limits and AEAD_LIMIT_REACHED), the Retry Pseudo-Packet of section
  5.8, which a client needs to check a Retry, and the handshake confirmation
  of section 4.1.2 that 10.2.3 of RFC 9000 refers to.
* RFC 9369 (QUIC version 2), sections 3 to 5.
* RFC 9368 sections 2 to 4, 6 and 8, for the authenticated version_information
  payload and downgrade checks that RFC 9369 section 4 requires, and its
  transport parameter and error identifiers in section 10.
* RFC 8446 (TLS 1.3) section 4, only for the framing of a handshake message
  (msg_type, 24-bit length) and the key_update type value 24, which the
  RFC 9001 section 6 KeyUpdate ban needs to find a KeyUpdate message in the
  CRYPTO stream.

This file is independent of any implementation. It states:
* which byte strings are valid packets and frames, and what each one means
  (the decoded value with every field);
* which inputs a receiver must reject, and with which outcome or error code;
* what a sender must produce (every MUST and MUST NOT in scope).

Where the RFC allows a choice (SHOULD, MAY, "A or B"), the spec states the
set of allowed outcomes, not one fixed answer. Encoders are relations, since
a value has several valid encodings (any varint length for most fields).

Reading convention for requirements: `Req.must` marks a violation the RFC
says MUST be treated as the error; the receiver may then not accept the
packet. `Req.may` marks a violation the RFC allows (MAY) or recommends
(SHOULD) treating as the error; the receiver may accept or report it.

## Scope

Covered: every packet type of versions 1 and 2 (Version Negotiation, Initial,
0-RTT, Handshake, Retry, 1-RTT), the Stateless Reset (RFC 9000 10.3: format,
sender limits, detection), coalescing, packet number encoding and decoding,
varints, every frame type of RFC 9000 section 19, the frame/packet type
table and number-space rules of 12.4 and 12.5, the per-frame receive errors
of section 19 (including the ones that depend on connection state: stream
direction, stream limits, flow control limits, final size, connection ID
rules of 5.1 and 19.15/19.16, stateless reset token reuse, acknowledgments
of packets never sent, PATH_RESPONSE matching), the matching sender rules
(including the path validation rules of 8.2.1 and 8.2.2: unpredictable
challenge data, one response per challenge on the path it came in on,
datagram expansion, the second path validation of 8.2.1 and 8.2.3), the
CONNECTION_CLOSE rules of 10.2.3, the TLS KeyUpdate ban of RFC 9001 section
6, the anti-amplification limit on datagrams sent to an
unvalidated address (8, 8.1, 14.1), matching packets to connections by
Destination Connection ID (5.1.1, 5.2, 5.2.1, 5.2.2), Version Negotiation at
both ends (5.2.2, 6.1, 6.2, 6.3, 17.2.1), the Initial and connection ID rules
of 7.2 and 17.2.2.1,
the spin bit (including the random one-in-16 disabling), the Key Phase bit
and the key update rules that put it on the wire, decide which receive keys
must be held and tried, or raise KEY_UPDATE_ERROR (RFC 9001 section 6, and
the Initial receive keys of RFC 9369 4.1), the AEAD confidentiality and integrity limits (RFC
9001 6.6), header protection (mask application, sample location, cipher
choice and key length, AES and ChaCha20 mask construction), the Retry
integrity tag input, and the version 2 differences (version number, packet
type bits, Retry key and nonce, salt and labels, the version rules of RFC
9369 4.1, and the version binding of tokens and session tickets of RFC 9369
section 5).

Randomness: where the RFC requires unpredictable, hard to guess or
uncorrelated values (PATH_CHALLENGE data, the spin bit disabling, stateless
reset tokens, connection IDs), that is a property of the source, not of one
value. Source functions denote the endpoint's actual cryptographic sources;
they must meet the cited unpredictability and unlinkability requirements.
Their computational security and the entropy of sampled draws are external
cryptographic obligations, just as correctness of AES and the AEAD primitives
is external. The byte relations bind emitted values to those sources; they
do not prove a source secure merely because it returns bytes. For spin, the
finite distribution and minimum disabled probability are checked explicitly.

Left out, with reasons:
* The transport-parameter envelope (RFC 9000 section 18) and other TLS
  extension contents have their own encoding and get their own spec. The
  version_information payload and its validation are included because
  RFC 9369 section 4 requires them. Other values that come from parameters
  (ack_delay_exponent, active_connection_id_limit, stream and flow control
  limits, stateless_reset_token) are parameters here.
* The AEAD algorithms, AES, ChaCha20, HKDF and the key schedule (RFC 9001
  5.1, 5.2, 5.3 and the "quic ku" derivation of 6.1): cryptographic
  primitives defined by FIPS 197, RFC 8439, RFC 5869, NIST SP 800-38D and
  TLS 1.3, not wire format of these RFCs. They are parameters here; the
  labels and salts that version 2 changes are stated.
* The contents of the TLS messages carried in CRYPTO frames (RFC 8446 and
  RFC 9001 section 4): they belong to the TLS spec. CRYPTO frames are
  covered as byte streams. The one QUIC rule on those messages, the RFC 9001
  section 6 ban on TLS KeyUpdate messages, is covered: the spec reads only
  the message framing of RFC 8446 section 4 to find message boundaries.
* RFC 9368 sections 2.1 to 2.4 and 6 require connection history for
  handshake conversion, version learning and restart. Those transitions
  are specified in engines/quic-conn/verification/QuicConnEngineSpec.lean by
  CompatibleFirstFlight, Step.convert, recordReceive, Restart and
  VersionNegotiatedExecution. They are required engine obligations, not
  endpoint exclusions. This file owns packet encodings, per-packet version
  validity and authenticated version-information payloads and errors.
* Extension frames (19.21): no extension is in scope, so every type outside
  0x00..0x1e is unknown and is a FRAME_ENCODING_ERROR (12.4).
* Loss recovery and congestion control (RFC 9002): a separate document, not
  among the assigned RFCs.
* The contents of TLS session tickets: TLS messages belong to the TLS spec.
  The version a ticket was issued from is a parameter, and the RFC 9369
  section 5 rules on it are stated.
-/

namespace QuicSpec

/-! ## Bytes -/

abbrev Bytes := List UInt8

/-- Big-endian value of a byte string (RFC 9000 section 17: "All numeric
values are encoded in network byte order"). -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun a b => a * 256 + b.toNat) 0

/-- The `k`-byte big-endian encoding of `n` (the value must be below
`256^k` for this to be exact; callers state that bound). -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => beBytes k (n / 256) ++ [UInt8.ofNat (n % 256)]

/-- Little-endian value (RFC 9001 5.4.4 reads the ChaCha20 counter as a
little-endian value). -/
def leNat (bs : Bytes) : Nat := bs.foldr (fun b a => a * 256 + b.toNat) 0

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

/-- Bytes written as lowercase hex, for the constants the RFCs print. -/
def ofHex (s : String) : Bytes := go s.toList
where
  go : List Char → Bytes
    | a :: b :: r => UInt8.ofNat (16 * hexDigit a + hexDigit b) :: go r
    | _ => []

/-! ## Variable-length integers (RFC 9000 section 16) -/

/-- Largest value a varint carries: 2^62-1 (section 16, Table 4). -/
def varintMax : Nat := 2 ^ 62 - 1

/-- Section 16: `bs` is a varint encoding of `v`. The two most significant
bits of the first byte are the base-2 logarithm `k` of the length
`2^k` (1, 2, 4 or 8 bytes); the value is the remaining `8*2^k - 2` bits in
network byte order. Values need not use the shortest length (section 16:
"Values do not need to be encoded on the minimum number of bytes"). -/
def VarintEnc (v : Nat) (bs : Bytes) : Prop :=
  ∃ k : Fin 4,
    bs.length = 2 ^ k.val ∧
    v < 2 ^ (8 * 2 ^ k.val - 2) ∧
    beNat bs = k.val * 2 ^ (8 * 2 ^ k.val - 2) + v

/-- Section 16, Table 4: the shortest length that holds `v`. -/
def varintMinLen (v : Nat) : Nat :=
  if v < 2 ^ 6 then 1
  else if v < 2 ^ 14 then 2
  else if v < 2 ^ 30 then 4
  else 8

/-- Shortest encoding; required for the Frame Type field (12.4). -/
def VarintMinEnc (v : Nat) (bs : Bytes) : Prop :=
  VarintEnc v bs ∧ bs.length = varintMinLen v

/-- A run of varints, each in any valid length. -/
inductive VarintsEnc : List Nat → Bytes → Prop
  | nil : VarintsEnc [] []
  | cons {v vs b bs} : VarintEnc v b → VarintsEnc vs bs → VarintsEnc (v :: vs) (b ++ bs)

/-- RFC 9000 Appendix A.1 sample encodings, checked against `VarintEnc`. -/
example : VarintEnc 151288809941952652 (ofHex "c2197c5eff14e88c") := ⟨3, by decide⟩
example : VarintEnc 494878333 (ofHex "9d7f3e7d") := ⟨2, by decide⟩
example : VarintEnc 15293 (ofHex "7bbd") := ⟨1, by decide⟩
example : VarintEnc 37 (ofHex "25") := ⟨0, by decide⟩
example : VarintEnc 37 (ofHex "4025") := ⟨1, by decide⟩

/-! ## Error codes (RFC 9000 section 20.1) -/

inductive TransportError
  | noError                 -- 0x00
  | internalError           -- 0x01
  | connectionRefused       -- 0x02
  | flowControlError        -- 0x03
  | streamLimitError        -- 0x04
  | streamStateError        -- 0x05
  | finalSizeError          -- 0x06
  | frameEncodingError      -- 0x07
  | transportParameterError -- 0x08
  | connectionIdLimitError  -- 0x09
  | protocolViolation       -- 0x0a
  | invalidToken            -- 0x0b
  | applicationError        -- 0x0c
  | cryptoBufferExceeded    -- 0x0d
  | keyUpdateError          -- 0x0e
  | aeadLimitReached        -- 0x0f
  | noViablePath            -- 0x10
  | versionNegotiationError -- 0x11, RFC 9368 10.2
  /-- CRYPTO_ERROR 0x0100-0x01ff: `alert` is the low byte (`alert < 256`). -/
  | cryptoError (alert : Nat)
  deriving DecidableEq, Repr

/-- Section 20.1: the wire code of each transport error. -/
def TransportError.code : TransportError → Nat
  | .noError => 0x00
  | .internalError => 0x01
  | .connectionRefused => 0x02
  | .flowControlError => 0x03
  | .streamLimitError => 0x04
  | .streamStateError => 0x05
  | .finalSizeError => 0x06
  | .frameEncodingError => 0x07
  | .transportParameterError => 0x08
  | .connectionIdLimitError => 0x09
  | .protocolViolation => 0x0a
  | .invalidToken => 0x0b
  | .applicationError => 0x0c
  | .cryptoBufferExceeded => 0x0d
  | .keyUpdateError => 0x0e
  | .aeadLimitReached => 0x0f
  | .noViablePath => 0x10
  | .versionNegotiationError => 0x11
  | .cryptoError a => 0x0100 + a

/-- Section 20.1: the meaning of a code in a CONNECTION_CLOSE of type 0x1c.
Codes outside the table carry no meaning defined by RFC 9000 (section 20:
error codes are 62-bit integers, so any varint value is a valid field). -/
def TransportError.ofCode? (n : Nat) : Option TransportError :=
  if n = 0x00 then some .noError
  else if n = 0x01 then some .internalError
  else if n = 0x02 then some .connectionRefused
  else if n = 0x03 then some .flowControlError
  else if n = 0x04 then some .streamLimitError
  else if n = 0x05 then some .streamStateError
  else if n = 0x06 then some .finalSizeError
  else if n = 0x07 then some .frameEncodingError
  else if n = 0x08 then some .transportParameterError
  else if n = 0x09 then some .connectionIdLimitError
  else if n = 0x0a then some .protocolViolation
  else if n = 0x0b then some .invalidToken
  else if n = 0x0c then some .applicationError
  else if n = 0x0d then some .cryptoBufferExceeded
  else if n = 0x0e then some .keyUpdateError
  else if n = 0x0f then some .aeadLimitReached
  else if n = 0x10 then some .noViablePath
  else if n = 0x11 then some .versionNegotiationError
  else if 0x0100 ≤ n ∧ n ≤ 0x01ff then some (.cryptoError (n - 0x0100))
  else none

/-- RFC 9000 section 11 permits generic connection errors in place of the
specific code named by a rule. This changes the reported code, never
whether a mandatory error may be accepted. -/
def ErrorCodeAllowed (specified reported : TransportError) : Prop :=
  reported = specified ∨ reported = .protocolViolation ∨ reported = .internalError

/-- RFC 9000 20.1: the CRYPTO_ERROR constructor represents precisely a
single TLS alert byte, not arbitrary integers beyond its allocated range. -/
def TransportError.Valid : TransportError → Prop
  | .cryptoError alert => alert < 256
  | _ => True

/-- Whether a requirement is MUST (the receiver may not accept) or MAY /
SHOULD (the receiver may accept or report the error). -/
inductive Req | must | may
  deriving DecidableEq, Repr

/-! ## Roles, streams, packet types -/

inductive Role | client | server
  deriving DecidableEq, Repr

inductive Dir | bidi | uni
  deriving DecidableEq, Repr

/-- RFC 9000 2.1 (used by the stream rules of section 19): bit 0x01 of a
stream ID is the initiator (0 client, 1 server). -/
def streamInitiator (s : Nat) : Role := if s % 2 = 0 then .client else .server

/-- RFC 9000 2.1: bit 0x02 of a stream ID is the direction (0 bidirectional,
1 unidirectional). -/
def streamDir (s : Nat) : Dir := if (s / 2) % 2 = 0 then .bidi else .uni

/-- Position of a stream among streams of its type: 19.11 example, a
unidirectional limit of 3 lets a server open 3, 7, 11 (indices 0, 1, 2) and
not 15 (index 3). -/
def streamIndex (s : Nat) : Nat := s / 4

/-- A stream on which endpoint `r` only sends: unidirectional, opened by `r`. -/
def SendOnly (r : Role) (s : Nat) : Prop := streamDir s = .uni ∧ streamInitiator s = r

/-- A stream on which endpoint `r` only receives: unidirectional, opened by
the peer. -/
def RecvOnly (r : Role) (s : Nat) : Prop := streamDir s = .uni ∧ streamInitiator s ≠ r

/-- Packet types that carry frames (12.4, Table 3 "Pkts" letters I H 0 1). -/
inductive PacketType | initial | zeroRtt | handshake | oneRtt
  deriving DecidableEq, Repr

/-- RFC 9000 12.3: packet number spaces. -/
inductive Space | initial | handshake | appData
  deriving DecidableEq, Repr

def PacketType.space : PacketType → Space
  | .initial => .initial
  | .handshake => .handshake
  | .zeroRtt => .appData
  | .oneRtt => .appData

/-! ## Frames (RFC 9000 section 19): the decoded meaning -/

/-- 19.3.1: one Gap / ACK Range Length pair. -/
structure AckRange where
  gap : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- 19.3.2: the three ECN counts, present only in type 0x03. -/
structure EcnCounts where
  ect0 : Nat
  ect1 : Nat
  ce : Nat
  deriving DecidableEq, Repr

/-- The meaning of each frame. Encoding choices (varint lengths, the OFF and
LEN bits of STREAM) are not part of the meaning; the STREAM offset is 0
when the Offset field is absent (19.8). -/
inductive Frame
  /-- 19.1, type 0x00. -/
  | padding
  /-- 19.2, type 0x01. -/
  | ping
  /-- 19.3, types 0x02 (no ECN) and 0x03 (ECN counts present). -/
  | ack (largest ackDelay firstRange : Nat) (ranges : List AckRange) (ecn : Option EcnCounts)
  /-- 19.4, type 0x04. -/
  | resetStream (streamId appError finalSize : Nat)
  /-- 19.5, type 0x05. -/
  | stopSending (streamId appError : Nat)
  /-- 19.6, type 0x06. -/
  | crypto (offset : Nat) (data : Bytes)
  /-- 19.7, type 0x07. -/
  | newToken (token : Bytes)
  /-- 19.8, types 0x08..0x0f. -/
  | stream (streamId offset : Nat) (data : Bytes) (fin : Bool)
  /-- 19.9, type 0x10. -/
  | maxData (maximum : Nat)
  /-- 19.10, type 0x11. -/
  | maxStreamData (streamId maximum : Nat)
  /-- 19.11, types 0x12 (bidirectional) and 0x13 (unidirectional). -/
  | maxStreams (dir : Dir) (maximum : Nat)
  /-- 19.12, type 0x14. -/
  | dataBlocked (maximum : Nat)
  /-- 19.13, type 0x15. -/
  | streamDataBlocked (streamId maximum : Nat)
  /-- 19.14, types 0x16 (bidirectional) and 0x17 (unidirectional). -/
  | streamsBlocked (dir : Dir) (maximum : Nat)
  /-- 19.15, type 0x18. -/
  | newConnectionId (seq retirePriorTo : Nat) (cid : Bytes) (resetToken : Bytes)
  /-- 19.16, type 0x19. -/
  | retireConnectionId (seq : Nat)
  /-- 19.17, type 0x1a. -/
  | pathChallenge (data : Bytes)
  /-- 19.18, type 0x1b. -/
  | pathResponse (data : Bytes)
  /-- 19.19, type 0x1c: QUIC-layer close, with the triggering frame type. -/
  | connectionCloseQuic (errorCode frameType : Nat) (reason : Bytes)
  /-- 19.19, type 0x1d: application close. -/
  | connectionCloseApp (errorCode : Nat) (reason : Bytes)
  /-- 19.20, type 0x1e. -/
  | handshakeDone
  deriving DecidableEq, Repr

/-- 12.4 Table 3, "Pkts" column: the packet types each frame may appear in.
"ih" for CONNECTION_CLOSE: only type 0x1c in Initial and Handshake. -/
def Frame.pkts : Frame → List PacketType
  | .padding | .ping => [.initial, .handshake, .zeroRtt, .oneRtt]
  | .ack .. => [.initial, .handshake, .oneRtt]
  | .resetStream .. | .stopSending .. => [.zeroRtt, .oneRtt]
  | .crypto .. => [.initial, .handshake, .oneRtt]
  | .newToken .. => [.oneRtt]
  | .stream .. => [.zeroRtt, .oneRtt]
  | .maxData .. | .maxStreamData .. | .maxStreams .. | .dataBlocked ..
  | .streamDataBlocked .. | .streamsBlocked .. | .newConnectionId ..
  | .retireConnectionId .. | .pathChallenge .. => [.zeroRtt, .oneRtt]
  | .pathResponse .. => [.oneRtt]
  | .connectionCloseQuic .. => [.initial, .handshake, .zeroRtt, .oneRtt]
  | .connectionCloseApp .. => [.zeroRtt, .oneRtt]
  | .handshakeDone => [.oneRtt]

def Frame.PermittedIn (f : Frame) (pt : PacketType) : Prop := pt ∈ f.pkts

/-- 12.4 "Spec" column N: PADDING, ACK and CONNECTION_CLOSE are not
ack-eliciting; every other frame is (RFC 9000 13.2, referenced by 12.4). -/
def Frame.AckEliciting : Frame → Prop
  | .padding | .ack .. | .connectionCloseQuic .. | .connectionCloseApp .. => False
  | _ => True

/-- The stream a stream-bearing frame refers to. -/
def Frame.streamId? : Frame → Option Nat
  | .resetStream s .. | .stopSending s .. | .stream s .. | .maxStreamData s ..
  | .streamDataBlocked s .. => some s
  | _ => none

/-- 19.3.1: the acknowledged ranges as (smallest, largest) pairs, computed in
the integers so that a negative packet number is visible. After the first
range, `largest = previous_smallest - gap - 2` and
`smallest = largest - ack_range`. -/
def ackFollowing : Int → List AckRange → List (Int × Int)
  | _, [] => []
  | prevSmallest, r :: rs =>
    let lg := prevSmallest - (r.gap : Int) - 2
    let sm := lg - (r.len : Int)
    (sm, lg) :: ackFollowing sm rs

/-- 19.3: the First ACK Range covers `largest - firstRange ..= largest`. -/
def ackIntervals (largest firstRange : Nat) (ranges : List AckRange) : List (Int × Int) :=
  let sm : Int := (largest : Int) - (firstRange : Int)
  (sm, (largest : Int)) :: ackFollowing sm ranges

/-- 19.3.1: "If any computed packet number is negative". -/
def AckNegative (largest firstRange : Nat) (ranges : List AckRange) : Prop :=
  ∃ iv ∈ ackIntervals largest firstRange ranges, iv.1 < 0

/-- 19.3.1: the packet numbers an ACK frame acknowledges ("all packets
between the smallest packet number and the largest, inclusive"). -/
def AckAcknowledges (largest firstRange : Nat) (ranges : List AckRange) (pn : Nat) : Prop :=
  ∃ iv ∈ ackIntervals largest firstRange ranges, iv.1 ≤ (pn : Int) ∧ (pn : Int) ≤ iv.2

/-- 19.3: ACK Delay in microseconds is the field times
2^ack_delay_exponent (a transport parameter of the ACK's sender). -/
def ackDelayMicros (ackDelayExponent field : Nat) : Nat := field * 2 ^ ackDelayExponent

/-- RFC 9000 3.1 and 3.3: states that constrain transmission of stream
frames, including retransmission after FIN and cessation after reset. -/
inductive SendStreamPhase
  | ready | send | dataSent | dataRecvd | resetSent | resetRecvd
  deriving DecidableEq, Repr

/-- RFC 9000 3.2, 3.3, 19.5 and 19.10: receiving stream states used when
sending STOP_SENDING and MAX_STREAM_DATA. -/
inductive RecvStreamPhase
  | recv | sizeKnown | dataRecvd | dataRead | resetRecvd | resetRead
  deriving DecidableEq, Repr

/-! ## Frame encoding (RFC 9000 section 19) -/

/-- The fields after the Frame Type, for wire type value `t`. `atEnd` holds
when the frame is the last thing in the packet payload; a STREAM frame with
the LEN bit clear extends to the end of the packet (19.8), so it needs
`atEnd`. Field values are bounded by the varint encodings. -/
def BodyEnc (atEnd : Prop) : Frame → Nat → Bytes → Prop
  | .padding, t, b => t = 0x00 ∧ b = []
  | .ping, t, b => t = 0x01 ∧ b = []
  | .ack largest delay first ranges ecn, t, b =>
      t = (if ecn.isSome then 0x03 else 0x02) ∧
      VarintsEnc
        ([largest, delay, ranges.length, first] ++
          (ranges.flatMap fun r => [r.gap, r.len]) ++
          (match ecn with
            | some e => [e.ect0, e.ect1, e.ce]
            | none => []))
        b
  | .resetStream s e fs, t, b => t = 0x04 ∧ VarintsEnc [s, e, fs] b
  | .stopSending s e, t, b => t = 0x05 ∧ VarintsEnc [s, e] b
  | .crypto off data, t, b =>
      t = 0x06 ∧ ∃ h, VarintsEnc [off, data.length] h ∧ b = h ++ data
  | .newToken tok, t, b =>
      t = 0x07 ∧ ∃ h, VarintsEnc [tok.length] h ∧ b = h ++ tok
  | .stream s off data fin, t, b =>
      ∃ offBit lenBit : Bool,
        t = 0x08 + 4 * offBit.toNat + 2 * lenBit.toNat + fin.toNat ∧
        -- 19.8: OFF clear means the data starts at offset 0.
        (offBit = false → off = 0) ∧
        -- 19.8: LEN clear means the data runs to the end of the packet.
        (lenBit = false → atEnd) ∧
        ∃ h, VarintsEnc ([s] ++ (if offBit then [off] else []) ++
                (if lenBit then [data.length] else [])) h ∧
          b = h ++ data
  | .maxData n, t, b => t = 0x10 ∧ VarintsEnc [n] b
  | .maxStreamData s n, t, b => t = 0x11 ∧ VarintsEnc [s, n] b
  | .maxStreams d n, t, b => t = (if d = .bidi then 0x12 else 0x13) ∧ VarintsEnc [n] b
  | .dataBlocked n, t, b => t = 0x14 ∧ VarintsEnc [n] b
  | .streamDataBlocked s n, t, b => t = 0x15 ∧ VarintsEnc [s, n] b
  | .streamsBlocked d n, t, b => t = (if d = .bidi then 0x16 else 0x17) ∧ VarintsEnc [n] b
  | .newConnectionId seq rpt cid tok, t, b =>
      t = 0x18 ∧
      -- 19.15: Length is 8 bits; values below 1 or above 20 are invalid.
      1 ≤ cid.length ∧ cid.length ≤ 20 ∧
      -- 19.15: Stateless Reset Token is 128 bits.
      tok.length = 16 ∧
      ∃ h, VarintsEnc [seq, rpt] h ∧ b = h ++ [UInt8.ofNat cid.length] ++ cid ++ tok
  | .retireConnectionId seq, t, b => t = 0x19 ∧ VarintsEnc [seq] b
  -- 19.17, 19.18: Data is 64 bits.
  | .pathChallenge d, t, b => t = 0x1a ∧ d.length = 8 ∧ b = d
  | .pathResponse d, t, b => t = 0x1b ∧ d.length = 8 ∧ b = d
  | .connectionCloseQuic e ft reason, t, b =>
      t = 0x1c ∧ ∃ h, VarintsEnc [e, ft, reason.length] h ∧ b = h ++ reason
  | .connectionCloseApp e reason, t, b =>
      -- 19.19: type 0x1d has no Frame Type field.
      t = 0x1d ∧ ∃ h, VarintsEnc [e, reason.length] h ∧ b = h ++ reason
  | .handshakeDone, t, b => t = 0x1e ∧ b = []

/-- A frame on the wire, as a receiver reads it: the Frame Type is a varint
in any length (a longer-than-needed type is still the same frame; 12.4 lets
the receiver treat it as an error, which `ItemsViolation` states), and
`minimal` records whether the type used the shortest encoding. -/
def FrameWire (atEnd : Prop) (f : Frame) (minimal : Bool) (bs : Bytes) : Prop :=
  ∃ t tb body,
    bs = tb ++ body ∧ VarintEnc t tb ∧
    (minimal = true ↔ tb.length = varintMinLen t) ∧
    BodyEnc atEnd f t body

/-- A frame as a sender must write it: 12.4 "a frame type MUST use the
shortest possible encoding" (for the types of RFC 9000, one byte). -/
def FrameEnc (atEnd : Prop) (f : Frame) (bs : Bytes) : Prop := FrameWire atEnd f true bs

/-- 12.4: a payload is a sequence of complete frames. `PrefixParse bs items
rest` says that `bs` starts with the complete frames `items` (with their
type-minimality flags) and `rest` follows them. A frame counts as last when
nothing follows it in `bs`. -/
inductive PrefixParse : Bytes → List (Frame × Bool) → Bytes → Prop
  | here {bs} : PrefixParse bs [] bs
  | step {f m enc r items rest} :
      FrameWire (r = []) f m enc → PrefixParse r items rest →
      PrefixParse (enc ++ r) ((f, m) :: items) rest

/-- `rest` does not start with any valid frame: an unknown type (12.4: type
values outside 0x00..0x1e), a truncated type or field, a length that runs
past the payload, or a NEW_CONNECTION_ID Length outside 1..20. -/
def NoFrameAt (rest : Bytes) : Prop :=
  rest ≠ [] ∧ ¬ ∃ f m enc r, rest = enc ++ r ∧ FrameWire (r = []) f m enc

/-! ## Receiver state used by the section 19 rules -/

/-! ## TLS handshake message framing in the CRYPTO stream

RFC 9001 section 6: "Endpoints MUST NOT send a TLS KeyUpdate message.
Endpoints MUST treat the receipt of a TLS KeyUpdate message as a connection
error of type 0x010a, equivalent to a fatal TLS alert of unexpected_message".
Finding a KeyUpdate message in the CRYPTO stream of an encryption level
(RFC 9000 19.6: a stream per level) needs the TLS handshake message framing
of RFC 8446 section 4, and only that. -/

/-- RFC 8446 section 4: `enum { ... key_update(24), ... } HandshakeType`. -/
def tlsKeyUpdateType : Nat := 24

/-- RFC 8446 section 4: a handshake message is `HandshakeType msg_type;
uint24 length; body`, where length is the number of body bytes.
`TlsMsgAt s o`: a message starts at offset `o` of the in-order CRYPTO stream
bytes `s`. The first starts at 0, and each later one right after the body of
the one before it. -/
inductive TlsMsgAt (s : Bytes) : Nat → Prop
  | first : TlsMsgAt s 0
  | next {o} : TlsMsgAt s o → o + 4 ≤ s.length →
      TlsMsgAt s (o + 4 + beNat ((s.drop (o + 1)).take 3))

/-- The msg_type byte of a message of type `t` is in `s`. -/
def TlsMsgStarted (t : Nat) (s : Bytes) : Prop :=
  ∃ o, TlsMsgAt s o ∧ o < s.length ∧ (s.getD o 0).toNat = t

/-- A whole message of type `t` (header and body) is in `s`. -/
def TlsMsgWhole (t : Nat) (s : Bytes) : Prop :=
  ∃ o, TlsMsgAt s o ∧ o + 4 ≤ s.length ∧ (s.getD o 0).toNat = t ∧
    o + 4 + beNat ((s.drop (o + 1)).take 3) ≤ s.length

/-- The CRYPTO bytes received at one encryption level, by stream offset
(19.6: "The stream does not have an explicit end, so CRYPTO frames do not
have a FIN bit"). A byte already received keeps its first value. -/
def cryptoAfter (m : Nat → Option UInt8) (off : Nat) (data : Bytes) : Nat → Option UInt8 :=
  fun i => match m i with
    | some b => some b
    | none => if off ≤ i then data[i - off]? else none

/-- `s` is the in-order part of the received CRYPTO bytes `m`: every byte
from offset 0 with no gap, up to the first missing offset. This is what the
QUIC layer hands to TLS (RFC 9001 4.1.3). -/
def CryptoInOrder (m : Nat → Option UInt8) (s : Bytes) : Prop :=
  (∀ i (h : i < s.length), m i = some s[i]) ∧ m s.length = none

/-- What a receiver knows when it checks a frame. Every field is something a
rule of section 19 (or 12.4/12.5) refers to. -/
structure RecvState where
  /-- The receiver's role. -/
  role : Role
  /-- Locally initiated streams this endpoint has created (19.5, 19.8, 19.10:
  "locally initiated stream that has not yet been created"). -/
  localCreated : Nat → Prop
  /-- RFC 9000 2.1 and 3.2: peer streams created so far, including lower
  numbered streams of the same type implicitly opened by a larger ID. -/
  peerCreated : Nat → Prop
  /-- The stream limit in force for the peer, by type: the larger of this
  endpoint's initial_max_streams_bidi / initial_max_streams_uni transport
  parameter (18.2, 4.6) and the largest Maximum Streams it sent in a
  MAX_STREAMS frame of that type (19.11). -/
  peerStreamLimit : Dir → Nat
  /-- The connection flow control limit in force for the peer: the larger of
  this endpoint's initial_max_data transport parameter (18.2, 4.1) and the
  largest Maximum Data it sent in a MAX_DATA frame (19.9). -/
  maxDataSent : Nat
  /-- The stream flow control limit in force for the peer, per stream: the
  larger of this endpoint's initial limit for the stream's type (18.2:
  initial_max_stream_data_bidi_local for a bidirectional stream this
  endpoint opened, initial_max_stream_data_bidi_remote for a bidirectional
  stream the peer opened, initial_max_stream_data_uni for a unidirectional
  stream the peer opened; 4.1) and the largest Maximum Stream Data it sent
  for the stream in a MAX_STREAM_DATA frame (19.10). -/
  maxStreamDataSent : Nat → Nat
  /-- Largest received offset (offset plus length) per stream (19.10, 4.5). -/
  highestRecv : Nat → Nat
  /-- RFC 9000 2.2 and 19.8: stream bytes retained for reassembly and
  optional detection of inconsistent retransmissions. -/
  streamRecv : Nat → Nat → Option UInt8
  /-- Sum of `highestRecv` over all streams: data counted toward MAX_DATA
  (19.9: "The sum of the final sizes on all streams"). -/
  connRecv : Nat
  /-- Final size of each stream, once known (4.5, 20.1 FINAL_SIZE_ERROR). -/
  finalSize : Nat → Option Nat
  /-- This endpoint sends packets with a zero-length Destination Connection
  ID (19.15). -/
  sendsZeroLenDcid : Prop
  /-- This endpoint provided a zero-length connection ID to the peer (19.16). -/
  ownCidZeroLen : Prop
  /-- Largest connection ID sequence number this endpoint sent to the peer
  (19.16). -/
  largestCidSeqSent : Nat
  /-- Every connection ID the peer issued so far, as (sequence, CID, token)
  (5.1.1, 19.15): the one it chose in the Source Connection ID field of its
  long header packets (sequence 0; its token is the server's
  stateless_reset_token transport parameter, and empty for a client, which
  sends no token for it, 18.2), the server's preferred_address connection ID
  (sequence 1, with the token preferred_address carries), and each
  NEW_CONNECTION_ID frame received. A real token is 16 bytes (19.15), so the
  empty one never equals a received token. -/
  peerCids : List (Nat × Bytes × Bytes)
  /-- Largest Retire Prior To received (19.15). -/
  largestRetirePriorTo : Nat
  /-- Sequence numbers of the active connection IDs the peer issued to this
  endpoint: issued (in the handshake as sequence 0, in preferred_address as
  1, or in NEW_CONNECTION_ID) and not retired (5.1.1: "Connection IDs that
  are issued and not retired are considered active"). No duplicates. -/
  activePeerSeqs : List Nat
  /-- Sequence numbers of the peer's connection IDs this endpoint has
  retired (5.1.2). -/
  retiredPeerSeqs : List Nat
  /-- This endpoint's active_connection_id_limit transport parameter
  (5.1.1). -/
  activeCidLimit : Nat
  /-- Connection IDs this endpoint has retired whose RETIRE_CONNECTION_ID
  frames are not yet acknowledged (5.1.2). -/
  pendingRetire : Nat
  /-- The limit this endpoint chose for `pendingRetire` (5.1.2: it "SHOULD
  allow for sending and tracking a number of RETIRE_CONNECTION_ID frames of
  at least twice the value of the active_connection_id_limit"). -/
  retireTrackLimit : Nat
  /-- PATH_CHALLENGE data this endpoint sent (19.18). -/
  challengesSent : List Bytes
  /-- Packet numbers this endpoint sent, per packet number space (13.1,
  19.3, 12.5). -/
  sentPns : Space → Nat → Prop
  /-- The 1-RTT key generation (RFC 9001 section 6: 0 for the first 1-RTT
  keys, plus one per key update) each 1-RTT packet this endpoint sent was
  protected with. -/
  sentGen : Nat → Option Nat
  /-- The CRYPTO bytes received so far at each encryption level, by stream
  offset (19.6), for the KeyUpdate rule of RFC 9001 section 6. -/
  cryptoRecv : Space → Nat → Option UInt8
  /-- RFC 9000 19.3: acknowledgments already received are irrevocable. -/
  ackedPns : Space → Nat → Prop
  /-- RFC 9000 19.7: distinct NEW_TOKEN values retained for future use. -/
  newTokens : List Bytes
  /-- RFC 9000 4.1, 19.9 and 19.10: the peer's current advertised limits,
  initialized from its transport parameters. -/
  maxDataRecv : Nat
  maxStreamDataRecv : Nat → Nat
  /-- RFC 9000 19.11: the peer's current cumulative stream limits. -/
  maxStreamsRecv : Dir → Nat
  /-- RFC 9000 3.5: the local sending state and highest offset sent, used
  to determine the RESET_STREAM response to STOP_SENDING. -/
  sendPhase : Nat → SendStreamPhase
  sentHighest : Nat → Nat
  /-- RFC 9000 19.20 and RFC 9001 4.1.2: confirmation at the client. -/
  handshakeConfirmed : Bool
  /-- RFC 9000 19.19: CONNECTION_CLOSE closes every remaining stream. -/
  connectionClosed : Bool

/-- RFC 9000 19.6, 19.9 and 19.10: stream offsets are finite, and the
connection counter is the sum of per-stream accounted offsets. In
particular, an infinite CRYPTO map cannot make in-order TLS parsing empty.
Closed streams may retain their offsets, as required for flow accounting. -/
def RecvStateOk (st : RecvState) : Prop :=
  st.maxDataSent ≤ varintMax ∧ (∀ s, st.maxStreamDataSent s ≤ varintMax) ∧
  (∀ d, st.peerStreamLimit d ≤ 2 ^ 60) ∧
  st.connRecv = ((List.range (varintMax + 1)).map st.highestRecv).sum ∧
  (∀ s, st.highestRecv s ≤ varintMax) ∧
  (∀ s, varintMax < s → st.highestRecv s = 0) ∧
  (∀ sp i, varintMax ≤ i → st.cryptoRecv sp i = none) ∧
  st.activePeerSeqs.Nodup ∧ st.retiredPeerSeqs.Nodup ∧
  (∀ seq ∈ st.activePeerSeqs, seq ∉ st.retiredPeerSeqs)

/-- The packet a frame arrived in. -/
structure PacketCtx where
  pt : PacketType
  /-- Sequence number of the connection ID in the packet's Destination
  Connection ID field, if known (19.16). -/
  dcidSeq : Option Nat
  /-- The 1-RTT key generation the packet was opened with (0 for other
  packet types; RFC 9001 section 6). -/
  keyGen : Nat

/-- 19.15: the Retire Prior To in force after a NEW_CONNECTION_ID frame
("A receiver MUST ignore any Retire Prior To fields that do not increase the
largest received Retire Prior To value"). -/
def retireBoundAfter (st : RecvState) (rpt : Nat) : Nat := max st.largestRetirePriorTo rpt

/-- The active sequence numbers plus the one a NEW_CONNECTION_ID frame
carries, when it is new (a repeat of a known sequence number adds nothing;
19.15). -/
def withNewSeq (st : RecvState) (seq : Nat) : List Nat :=
  if seq ∈ st.activePeerSeqs ∨ seq ∈ st.retiredPeerSeqs then st.activePeerSeqs
  else seq :: st.activePeerSeqs

/-- 5.1.1, 5.1.2: the active connection IDs "after processing a
NEW_CONNECTION_ID frame and adding and retiring active connection IDs":
every sequence number below the Retire Prior To in force is retired. -/
def activeAfterNcid (st : RecvState) (seq rpt : Nat) : List Nat :=
  (withNewSeq st seq).filter fun s => decide (retireBoundAfter st rpt ≤ s)

/-- 5.1.2, 19.15: the connection IDs a NEW_CONNECTION_ID frame forces this
endpoint to retire. -/
def retiredByNcid (st : RecvState) (seq rpt : Nat) : List Nat :=
  (withNewSeq st seq).filter fun s => decide (s < retireBoundAfter st rpt)

/-- RFC 9000 4.5 and 19: receiving a frame in number space `sp` changes
the state used by later frames, including duplicate and flow accounting. -/
def RecvState.advanceFrame (st : RecvState) (sp : Space) : Frame → RecvState
  | .ack l _ fr rs _ =>
      { st with ackedPns := fun space pn =>
          st.ackedPns space pn ∨ (space = sp ∧ AckAcknowledges l fr rs pn) }
  | .newToken token =>
      { st with newTokens := if token ∈ st.newTokens then st.newTokens else st.newTokens ++ [token] }
  | .maxData n => { st with maxDataRecv := max st.maxDataRecv n }
  | .maxStreamData s n =>
      { st with maxStreamDataRecv := fun x =>
          if x = s then max (st.maxStreamDataRecv s) n else st.maxStreamDataRecv x }
  | .maxStreams d n =>
      { st with maxStreamsRecv := fun x =>
          if x = d then max (st.maxStreamsRecv d) n else st.maxStreamsRecv x }
  | .handshakeDone => { st with handshakeConfirmed := true }
  | .connectionCloseQuic .. | .connectionCloseApp .. => { st with connectionClosed := true }
  | .crypto off data =>
      { st with
        cryptoRecv := fun x => if x = sp then cryptoAfter (st.cryptoRecv x) off data else st.cryptoRecv x }
  | .stream s off data fin =>
      let e := off + data.length
      let old := st.highestRecv s
      let endOffset := match st.finalSize s with | some final => min e final | none => e
      let keptData := data.take (endOffset - off)
      let new := max old endOffset
      { st with
        streamRecv := fun x => if x = s then cryptoAfter (st.streamRecv s) off keptData else st.streamRecv x
        highestRecv := fun x => if x = s then new else st.highestRecv x
        connRecv := st.connRecv + (new - old)
        -- RFC 9000 4.5: an already known final size cannot change, even if
        -- the receiver elects not to report the recommended error.
        finalSize := fun x => if x = s ∧ fin = true ∧ old ≤ e then (st.finalSize x).or (some e)
          else st.finalSize x }
  | .resetStream s _ fs =>
      let old := st.highestRecv s
      let new := max old ((st.finalSize s).getD fs)
      { st with
        highestRecv := fun x => if x = s then new else st.highestRecv x
        connRecv := st.connRecv + (new - old)
        finalSize := fun x => if x = s ∧ old ≤ fs then (st.finalSize x).or (some fs) else st.finalSize x }
  | .newConnectionId seq rpt cid tok =>
      { st with
        peerCids := if (seq, cid, tok) ∈ st.peerCids then st.peerCids else st.peerCids ++ [(seq, cid, tok)]
        -- 19.15: Retire Prior To values that do not increase it are ignored.
        largestRetirePriorTo := retireBoundAfter st rpt
        activePeerSeqs := activeAfterNcid st seq rpt
        retiredPeerSeqs := st.retiredPeerSeqs ++ retiredByNcid st seq rpt
        pendingRetire := st.pendingRetire + (retiredByNcid st seq rpt).length }
  | _ => st

/-- RFC 9000 2.1, 3.2 and 19.8: mentioning a peer stream opens every
lower stream of the same type before processing the frame's effect. -/
def RecvState.advance (st : RecvState) (sp : Space) (f : Frame) : RecvState :=
  let next := st.advanceFrame sp f
  match f.streamId? with
  | none => next
  | some s => { next with peerCreated := fun x => st.peerCreated x ∨
      (streamInitiator s ≠ st.role ∧ x ≤ s ∧ x % 4 = s % 4) }

/-- A peer-initiated stream at or above the advertised limit (19.11:
"if a peer opens more streams than was permitted"; 20.1 STREAM_LIMIT_ERROR:
"a frame for a stream identifier that exceeded its advertised stream
limit"). -/
def OverLimit (st : RecvState) (s : Nat) : Prop :=
  streamInitiator s ≠ st.role ∧ streamIndex s ≥ st.peerStreamLimit (streamDir s)

/-- A locally initiated stream not yet created. -/
def LocalUncreated (st : RecvState) (s : Nat) : Prop :=
  streamInitiator s = st.role ∧ ¬ st.localCreated s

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

/-- Errors a receiver may raise for the decrypted payload `bs`. -/
def PayloadSpecificError (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (e : TransportError) : Prop :=
  -- 12.4: "An endpoint MUST treat receipt of a packet containing no frames as
  -- a connection error of type PROTOCOL_VIOLATION."
  (bs = [] ∧ e = .protocolViolation) ∨
  ∃ items rest, PrefixParse bs items rest ∧
    (ItemsViolation ctx st items e .must ∨ ItemsViolation ctx st items e .may ∨
      -- 12.4 (unknown type) and 20.1 ("badly formatted"): FRAME_ENCODING_ERROR.
      (NoFrameAt rest ∧ e = .frameEncodingError))

/-- RFC 9000 sections 11, 12.4 and 19: a specific frame error or the
generic replacement codes section 11 permits. -/
def PayloadErrorAllowed (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (e : TransportError) : Prop :=
  RecvStateOk st ∧ ∃ specified, PayloadSpecificError ctx st bs specified ∧ ErrorCodeAllowed specified e

/-- The receiver may accept payload `bs` as the frames `fs` exactly when the
whole payload parses into at least one frame and no MUST rule is violated. -/
def PayloadAcceptAllowed (ctx : PacketCtx) (st : RecvState) (bs : Bytes) (fs : List Frame) : Prop :=
  RecvStateOk st ∧ bs ≠ [] ∧ ∃ items, PrefixParse bs items [] ∧ fs = items.map Prod.fst ∧
    ∀ e, ¬ ItemsViolation ctx st items e .must

/-- What a receiver must do in response to frames it accepted (no error is
involved). -/
inductive ResponseDue (st : RecvState) : Frame → Frame → Prop
  /-- 19.17: "The recipient of this frame MUST generate a PATH_RESPONSE frame
  containing the same Data value." -/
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

/-- RFC 9000 3.5, 19.5, 19.15 and 19.17: the required response frames.
STOP_SENDING requires one RESET_STREAM in Ready or Send; its error code is
an allowed choice, not a requirement to emit every possible error code.
Scheduling and retransmission do not require an immediate response packet. -/
def FrameResponsesOk (st : RecvState) (received : Frame) (responses : List Frame) : Prop :=
  (∀ f, ResponseDue st received f → f ∈ responses) ∧
  (∀ s requested, received = .stopSending s requested →
    (st.sendPhase s = .ready ∨ st.sendPhase s = .send) →
    ∃ chosen, chosen ≤ varintMax ∧ .resetStream s chosen (st.sentHighest s) ∈ responses)

/-- 19.11: "MAX_STREAMS frames that do not increase the stream limit MUST be
ignored": the limit after a MAX_STREAMS frame. -/
def peerLimitAfter (current received : Nat) : Nat := max current received

/-! ## Sender rules for frames -/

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
  /-- RFC 9000 17.2.3: received application-space numbers carried in
  0-RTT, whose acknowledgments wait for handshake completion. -/
  receivedZeroRtt : Nat → Prop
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

/-- RFC 9000 16, 18.2 and 19.11: values supplied by validated transport
parameters and MAX frames stay within their wire domains. In particular,
unbounded credit cannot silently disable the flow-control rules. -/
def SendCtxOk (c : SendCtx) : Prop :=
  c.peerMaxData ≤ varintMax ∧ (∀ s, c.peerMaxStreamData s ≤ varintMax) ∧
  (∀ d, c.peerStreamLimit d ≤ 2 ^ 60) ∧ c.ackDelayExponent ≤ 20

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

/-- RFC 9000 19.9 and 19.10: the sender cannot lower its connection-level
usage independently of the stream offsets it has already sent. -/
def SendStateOk (ss : SendState) : Prop :=
  ss.connSent = ((List.range (varintMax + 1)).map ss.sentHighest).sum ∧
  (∀ s, ss.sentHighest s ≤ varintMax) ∧
  (∀ s, varintMax < s → ss.sentHighest s = 0) ∧ ss.ownActiveSeqs.Nodup

/-- 5.1.1, 5.1.2: the connection IDs active at the peer after it processes
NEW_CONNECTION_ID `seq`, `rpt` from this endpoint. -/
def ownActiveAfter (ss : SendState) (seq rpt : Nat) : List Nat :=
  let w := if seq ∈ ss.cidsIssued.map Prod.fst then ss.ownActiveSeqs else seq :: ss.ownActiveSeqs
  w.filter fun s => decide (max ss.rptSent rpt ≤ s)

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

/-- Frames that act on this endpoint's sending part of a stream (19.4, 19.8,
19.13): the receiver closes with STREAM_STATE_ERROR when the stream is
send-only for it, that is receive-only for the sender. -/
def Frame.UsesSendPart : Frame → Prop
  | .stream .. | .resetStream .. | .streamDataBlocked .. => True
  | _ => False

/-- Frames that act on this endpoint's receiving part of a stream (19.5,
19.10): the receiver closes when the stream is receive-only for it, that is
send-only for the sender. -/
def Frame.UsesRecvPart : Frame → Prop
  | .stopSending .. | .maxStreamData .. => True
  | _ => False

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
      (∀ pn, AckAcknowledges l fr rs pn → c.pt = .oneRtt →
        c.receivedZeroRtt pn → c.handshakeComplete) ∧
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
  -- 19.5 and 3.3 allow STOP_SENDING even after all data arrived, but not
  -- after receipt of RESET_STREAM.
  | .stopSending s _ => c.recvPhase s ≠ .resetRecvd ∧ c.recvPhase s ≠ .resetRead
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

/-- Frames a sender may put in one packet, checked in order. -/
inductive FramesSendOk (c : SendCtx) : SendState → List Frame → Prop
  | nil {ss} : FramesSendOk c ss []
  | cons {ss f fs} : FrameSendOk c ss f → FramesSendOk c (ss.advance c.path f) fs →
      FramesSendOk c ss (f :: fs)

/-- The encoding of a frame sequence, as a sender writes it. -/
inductive FramesEnc : List Frame → Bytes → Prop
  | nil : FramesEnc [] []
  | cons {f fs enc rest} : FrameEnc (fs = []) f enc → FramesEnc fs rest →
      FramesEnc (f :: fs) (enc ++ rest)

/-- A valid plaintext payload from a sender: 12.4 "MUST contain at least one
frame", every frame allowed, types in their shortest encoding. -/
def PayloadSendOk (c : SendCtx) (ss : SendState) (fs : List Frame) (bs : Bytes) : Prop :=
  SendCtxOk c ∧ SendStateOk ss ∧ fs ≠ [] ∧ FramesSendOk c ss fs ∧ FramesEnc fs bs

/-- RFC 9000 19.4 and 3.3: resetting a stream forbids even retransmission
of an empty STREAM frame on that stream. -/
example (c : SendCtx) (ss : SendState) (s error size off : Nat) (fin : Bool) :
    ¬ FrameSendOk c (ss.advance c.path (.resetStream s error size)) (.stream s off [] fin) := by
  simp [FrameSendOk, SendState.advance]

/-- RFC 9000 4.5: accepting a conflicting reset instead of raising the
recommended error still cannot replace an already known final size. -/
example (st : RecvState) (sp : Space) (s error old new : Nat) (h : st.finalSize s = some old) :
    (st.advance sp (.resetStream s error new)).finalSize s = some old := by
  simp [RecvState.advance, RecvState.advanceFrame, Frame.streamId?, h]

/-! ## Versions (RFC 9000 17.2, RFC 9369 3.1, 3.2) -/

inductive Version | v1 | v2
  deriving DecidableEq, Repr

/-- RFC 9000 (version 1 is 0x00000001); RFC 9369 3.1: 0x6b3343cf. -/
def Version.wire : Version → Nat
  | .v1 => 0x00000001
  | .v2 => 0x6b3343cf

def Version.ofWire? (n : Nat) : Option Version :=
  if n = 0x00000001 then some .v1 else if n = 0x6b3343cf then some .v2 else none

inductive LongType | initial | zeroRtt | handshake | retry
  deriving DecidableEq, Repr

/-- RFC 9000 17.2 Table 5 (version 1) and RFC 9369 3.2 (version 2): the Long
Packet Type bits. -/
def LongType.bits : Version → LongType → Nat
  | .v1, .initial => 0 | .v1, .zeroRtt => 1 | .v1, .handshake => 2 | .v1, .retry => 3
  | .v2, .initial => 1 | .v2, .zeroRtt => 2 | .v2, .handshake => 3 | .v2, .retry => 0

/-- The long packet type a pair of type bits names in a version. -/
def LongType.ofBits : Version → Nat → LongType
  | .v1, 0 => .initial | .v1, 1 => .zeroRtt | .v1, 2 => .handshake | .v1, _ => .retry
  | .v2, 1 => .initial | .v2, 2 => .zeroRtt | .v2, 3 => .handshake | .v2, _ => .retry

/-! ## Packets (RFC 9000 section 17)

`Packet` is a packet with header protection removed: the first byte's
protected bits and the Packet Number are in the clear. The payload is the
protected (encrypted) Packet Payload; its plaintext is a frame sequence. -/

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

def Packet.packetType? : Packet → Option PacketType
  | .initial .. => some .initial
  | .zeroRtt .. => some .zeroRtt
  | .handshake .. => some .handshake
  | .oneRtt .. => some .oneRtt
  | _ => none

def Packet.dcid : Packet → Bytes
  | .versionNegotiation _ d _ _ | .initial _ _ d _ _ _ _ _ | .zeroRtt _ _ d _ _ _ _
  | .handshake _ _ d _ _ _ _ | .retry _ _ d _ _ _ | .oneRtt _ _ _ d _ _ _ => d

def Packet.reserved? : Packet → Option Nat
  | .initial _ r .. | .zeroRtt _ r .. | .handshake _ r .. | .oneRtt _ r .. => some r
  | _ => none

/-- RFC 9369 3.3 and 4.1: long headers identify their key version; 1-RTT
uses the negotiated version. Different Initial versions use different keys. -/
def Packet.keyVersion (negotiated : Version) : Packet → Version
  | .initial v .. | .zeroRtt v .. | .handshake v .. | .retry v .. => v
  | _ => negotiated

/-- The fields shared by long header packets with a packet number:
17.2 byte 0 is Header Form 1, Fixed Bit 1, type bits, Reserved Bits (0x0c),
Packet Number Length minus one (0x03); then Version, DCID Len, DCID,
SCID Len, SCID, the type-specific fields, Length, Packet Number, Payload.
`pnOff` is the offset of the Packet Number field. -/
def LongPnImage (v : Version) (t : LongType) (reserved : Nat) (dcid scid typeSpecific : Bytes)
    (pnLen pn : Nat) (payload : Bytes) (bs : Bytes) (pnOff : Nat) : Prop :=
  reserved < 4 ∧ 1 ≤ pnLen ∧ pnLen ≤ 4 ∧ pn < 2 ^ (8 * pnLen) ∧
  -- 17.2: "In QUIC version 1, this value MUST NOT exceed 20 bytes" (RFC 9369
  -- 3: version 2 implements version 1 except for listed differences).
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
      bs = [UInt8.ofNat (0xC0 + 16 * LongType.bits v .retry + unused)] ++ beBytes 4 v.wire ++
        [UInt8.ofNat dcid.length] ++ dcid ++ [UInt8.ofNat scid.length] ++ scid ++ token ++ tag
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

def IsLong (bs : Bytes) : Prop := byte0 bs / 128 = 1

def FixedBit (bs : Bytes) : Prop := (byte0 bs / 64) % 2 = 1

/-- The Version field of a long header packet. -/
def longVersion (bs : Bytes) : Nat := beNat ((bs.drop 1).take 4)

/-- A long header (version-independent part, RFC 9000 17.2 and 17.2.1):
`bs = b0 :: version(4) ++ [dl] ++ dcid ++ [sl] ++ scid ++ rest`. -/
def LongPrefix (bs : Bytes) (ver : Nat) (dcid scid rest : Bytes) : Prop :=
  ∃ b0, bs = [b0] ++ beBytes 4 ver ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid ++ rest ∧ dcid.length ≤ 255 ∧ scid.length ≤ 255 ∧ ver < 2 ^ 32

/-! ### Coalescing (RFC 9000 12.2) -/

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

/-- A datagram split into the QUIC packets it carries. -/
inductive DatagramPackets : Bytes → List Bytes → Prop
  | last {bs pkt} : FirstPacket bs pkt [] → DatagramPackets bs [pkt]
  | more {bs pkt rest pkts} : rest ≠ [] → FirstPacket bs pkt rest → DatagramPackets rest pkts →
      DatagramPackets bs (pkt :: pkts)

/-! ## Header protection (RFC 9001 section 5.4) -/

/-- 5.4.2: the sample is 16 bytes starting 4 bytes after the start of the
Packet Number field. -/
def hpSampleLen : Nat := 16

def hpSample (pnOff : Nat) (pkt : Bytes) : Bytes := (pkt.drop (pnOff + 4)).take hpSampleLen

/-- 5.4.2: "An endpoint MUST discard packets that are not long enough to
contain a complete sample." -/
def SampleComplete (pnOff : Nat) (pkt : Bytes) : Prop := pnOff + 4 + hpSampleLen ≤ pkt.length

/-- Header protection ciphers (5.4.3, 5.4.4). -/
inductive HpCipher | aes128 | aes256 | chacha20
  deriving DecidableEq, Repr

/-- 5.4.3: "AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES ...
AEAD_AES_256_GCM uses 256-bit AES"; 5.4.4: ChaCha20 "uses a 256-bit key".
The header protection key length in bytes. -/
def HpCipher.keyLen : HpCipher → Nat
  | .aes128 => 16
  | .aes256 => 32
  | .chacha20 => 32

/-- The AEADs RFC 9001 defines header protection for (5.4.1). -/
inductive Aead | aes128gcm | aes128ccm | aes256gcm | chacha20poly1305
  deriving DecidableEq, Repr

/-- 5.4.3, 5.4.4: the header protection cipher of each AEAD. -/
def Aead.hpCipher : Aead → HpCipher
  | .aes128gcm | .aes128ccm => .aes128
  | .aes256gcm => .aes256
  | .chacha20poly1305 => .chacha20

/-- 5.4.1: "Prior to TLS selecting a cipher suite, AES header protection is
used (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection."
Initial packets are protected before (and independently of) the cipher
suite TLS selects; every other packet type uses the selected suite's AEAD
`suite`. -/
def hpCipherFor (pt : PacketType) (suite : Aead) : HpCipher :=
  match pt with
  | .initial => .aes128
  | _ => suite.hpCipher

/-- Primitives defined outside these RFCs (FIPS 197, RFC 8439 2.4). -/
structure HpPrims where
  /-- AES in ECB mode on one 16-byte block, with a 16- or 32-byte key. -/
  aesEcb : Bytes → Bytes → Bytes
  /-- Raw ChaCha20 (RFC 8439 2.4): key, 32-bit block counter, 12-byte
  nonce, plaintext; returns the ciphertext. -/
  chacha20 : Bytes → Nat → Bytes → Bytes → Bytes

/-- 5.4.3 and 5.4.4: the mask. AES: `AES-ECB(hp_key, sample)`. ChaCha20:
counter = sample[0..3] read little-endian, nonce = sample[4..15], mask =
ChaCha20 applied to 5 zero bytes. Only the first 5 bytes are used (5.4.1). -/
def hpMask (P : HpPrims) (c : HpCipher) (hpKey sample : Bytes) : Bytes :=
  match c with
  | .aes128 | .aes256 => (P.aesEcb hpKey sample).take 5
  | .chacha20 => P.chacha20 hpKey (leNat (sample.take 4)) (sample.drop 4) [0, 0, 0, 0, 0]

/-- XOR `m` into `pkt` starting at `start`. -/
def xorAt (pkt : Bytes) (start : Nat) (m : Bytes) : Bytes :=
  pkt.mapIdx fun i b => if start ≤ i ∧ i < start + m.length then b ^^^ m.getD (i - start) 0 else b

/-- 5.4.1: the first-byte bits header protection covers: 4 for long headers,
5 for short headers. -/
def hpByte0Mask (long : Bool) : UInt8 := if long then 0x0f else 0x1f

/-- 5.4.1, Figure 6: apply header protection to an unprotected packet whose
Packet Number field starts at `pnOff`. `pn_length` comes from the
unprotected first byte. -/
def hpApply (mask : Bytes) (pnOff : Nat) (pkt : Bytes) : Bytes :=
  let long := (pkt.headD 0) &&& 0x80 == 0x80
  let pnLen := ((pkt.headD 0) &&& 0x03).toNat + 1
  let p1 := xorAt pkt 0 [(mask.getD 0 0) &&& hpByte0Mask long]
  xorAt p1 pnOff ((mask.drop 1).take pnLen)

/-- 5.4.1: removal differs only in that `pn_length` is read after unmasking
the first byte. -/
def hpRemove (mask : Bytes) (pnOff : Nat) (pkt : Bytes) : Bytes :=
  let long := (pkt.headD 0) &&& 0x80 == 0x80
  let p1 := xorAt pkt 0 [(mask.getD 0 0) &&& hpByte0Mask long]
  let pnLen := ((p1.headD 0) &&& 0x03).toNat + 1
  xorAt p1 pnOff ((mask.drop 1).take pnLen)

/-- 5.4: the protected packet a sender puts on the wire, from the image with
the packet number in the clear and the payload already AEAD-protected
(5.4.1: "Header protection is applied after packet protection"). The sample
lies past the packet number field, so it is the same before and after. -/
def HpProtected (P : HpPrims) (pt : PacketType) (suite : Aead) (hpKey : Bytes) (pnOff : Nat)
    (image wire : Bytes) : Prop :=
  hpKey.length = (hpCipherFor pt suite).keyLen ∧
  SampleComplete pnOff image ∧
  wire = hpApply (hpMask P (hpCipherFor pt suite) hpKey (hpSample pnOff image)) pnOff image

/-- 5.4: what a receiver recovers. -/
def hpUnprotect (P : HpPrims) (c : HpCipher) (hpKey : Bytes) (pnOff : Nat) (wire : Bytes) : Bytes :=
  hpRemove (hpMask P c hpKey (hpSample pnOff wire)) pnOff wire

/-- 5.4.2: offset of the Packet Number field in a long header (Initial
adds Token Length and Token); computable from the protected packet. -/
def pnOffsetLong (dcidLen scidLen lengthFieldLen : Nat) (initialTokenFields : Nat) : Nat :=
  7 + dcidLen + scidLen + lengthFieldLen + initialTokenFields

/-! ## Packet numbers (RFC 9000 12.3, 17.1, Appendix A.2, A.3) -/

/-- 12.3: packet numbers are in 0..2^62-1. -/
def pnMax : Nat := 2 ^ 62 - 1

/-- 17.1 and A.3: the full packet number a receiver recovers. It is the value
congruent to the truncated number modulo `2^(8*pnLen)` closest to the next
expected packet number; the window is (expected - win/2, expected + win/2],
and when that value falls outside 0..2^62-1 the neighbor inside the range is
taken (A.3's overflow and underflow checks). `expected` is the largest
packet number successfully processed in the space plus one (0 when none,
since packet numbers start at 0, 12.3). -/
def PnDecode (expected pnLen truncated full : Nat) : Prop :=
  let win : Int := 2 ^ (8 * pnLen)
  ∃ w : Int, w % win = (truncated : Int) ∧
    (expected : Int) - win / 2 < w ∧ w ≤ (expected : Int) + win / 2 ∧
    (full : Int) = (if w < 0 then w + win else if w ≥ 2 ^ 62 then w - win else w)

/-- A.3 example: largest 0xa82f30ea, 16-bit value 0x9b32 decodes to
0xa82f9b32. -/
example : PnDecode (0xa82f30ea + 1) 2 0x9b32 0xa82f9b32 := ⟨0xa82f9b32, by decide⟩

/-- 17.1: the Packet Number field length a sender may use. Before any
acknowledgment in the space, the full packet number (no truncation). After,
"more than twice as large a range as the difference between the largest
acknowledged packet number and the packet number being sent". -/
def PnLenOk (largestAcked : Option Nat) (pn pnLen : Nat) : Prop :=
  1 ≤ pnLen ∧ pnLen ≤ 4 ∧
  match largestAcked with
  | none => pn < 2 ^ (8 * pnLen)
  | some la => 2 ^ (8 * pnLen) > 2 * (pn - la)

/-- A.2 examples. -/
example : PnLenOk (some 0xabe8b3) 0xac5c02 2 := by unfold PnLenOk; decide
example : ¬ PnLenOk (some 0xabe8b3) 0xac5c02 1 := by unfold PnLenOk; decide
example : PnLenOk (some 0xabe8b3) 0xace8fe 3 := by unfold PnLenOk; decide
example : ¬ PnLenOk (some 0xabe8b3) 0xace8fe 2 := by unfold PnLenOk; decide

/-- The truncated value written in the header: the low `8*pnLen` bits. -/
def pnTruncate (pn pnLen : Nat) : Nat := pn % 2 ^ (8 * pnLen)

/-- 12.3: each packet after the first has a larger number than the one
before ("MUST increase the packet number by at least one"; "MUST NOT
reuse"), all within 0..2^62-1. -/
def PnIncreasing : List Nat → Prop
  | [] => True
  | [p] => p ≤ pnMax
  | p :: q :: r => p < q ∧ PnIncreasing (q :: r)

/-- 12.3: the packet numbers sent in one space, in sending order. "Packet
numbers in each space start at packet number 0." -/
def PnSequenceOk (pns : List Nat) : Prop :=
  (pns = [] ∨ pns.head? = some 0) ∧ PnIncreasing pns

/-! ## Retry integrity (RFC 9001 5.8, RFC 9369 3.3.3) -/

/-- RFC 9001 5.8 (v1) and RFC 9369 3.3.3 (v2): the AES-128-GCM key. -/
def retryKey : Version → Bytes
  | .v1 => ofHex "be0c690b9f66575a1d766b54e368c84e"
  | .v2 => ofHex "8fb4b01b56ac48e260fbcbcead7ccc92"

/-- The 96-bit nonce. -/
def retryNonce : Version → Bytes
  | .v1 => ofHex "461599d35d632bf2239825bb"
  | .v2 => ofHex "d86969bc2d7c6d9990efb04a"

/-- RFC 9001 Figure 8: the Retry Pseudo-Packet is ODCID Length, Original
Destination Connection ID, then the Retry packet without its tag. -/
def retryPseudoPacket (odcid retryWithoutTag : Bytes) : Bytes :=
  [UInt8.ofNat odcid.length] ++ odcid ++ retryWithoutTag

/-- AES-128-GCM (NIST SP 800-38D): key, nonce, associated data, plaintext;
returns ciphertext followed by the 16-byte tag. -/
abbrev AesGcm128 := Bytes → Bytes → Bytes → Bytes → Bytes

/-- RFC 9001 5.8: the tag is the AES-128-GCM output for the empty plaintext
with the pseudo-packet as associated data. `retryBytes` is the whole Retry
packet as received. -/
def RetryTagValid (gcm : AesGcm128) (v : Version) (odcid retryBytes : Bytes) : Prop :=
  16 ≤ retryBytes.length ∧
  retryBytes.drop (retryBytes.length - 16) =
    gcm (retryKey v) (retryNonce v) (retryPseudoPacket odcid (retryBytes.take (retryBytes.length - 16))) []

/-! ## Key derivation constants that version 2 changes (RFC 9369 3.3) -/

/-- RFC 9001 5.2 (v1) and RFC 9369 3.3.1 (v2): initial_salt. -/
def initialSalt : Version → Bytes
  | .v1 => ofHex "38762cf7f55934b34d179ae6a4c80cadccbb7f0a"
  | .v2 => ofHex "0dede3def700a6db819381be6e269dcbf9bd2ed9"

/-- RFC 9001 5.1, 5.4, 6.1 (v1) and RFC 9369 3.3.2 (v2): HKDF labels for the
packet key, IV, header protection key and key update. -/
def labelKey : Version → String | .v1 => "quic key" | .v2 => "quicv2 key"
def labelIv : Version → String | .v1 => "quic iv" | .v2 => "quicv2 iv"
def labelHp : Version → String | .v1 => "quic hp" | .v2 => "quicv2 hp"
def labelKu : Version → String | .v1 => "quic ku" | .v2 => "quicv2 ku"

/-! ## Spin bit (RFC 9000 17.4) -/

/-- 17.4: on a 1-RTT packet that increases the highest packet number seen on
the path, the server sets its spin value to the received bit and the client
to its inverse. -/
def spinOnReceive (role : Role) (received : Bool) : Bool :=
  match role with
  | .server => received
  | .client => !received

/-- 17.4: the spin value after receiving a 1-RTT packet. -/
def spinAfter (role : Role) (current : Bool) (highestSeen : Option Nat) (pn : Nat) (received : Bool) : Bool :=
  match highestSeen with
  | none => spinOnReceive role received
  | some h => if pn > h then spinOnReceive role received else current

/-- 17.4: what changes the spin value of one network path: a 1-RTT packet
received on it (packet number and spin bit), or this endpoint changing the
connection ID it uses on the path. -/
inductive SpinEvent
  | recv (pn : Nat) (bit : Bool)
  | cidChange

/-- 17.4: the per-path spin state: the spin value and the highest packet
number seen from the peer on the path. -/
structure SpinPath where
  value : Bool
  highest : Option Nat

/-- 17.4: "The spin value is initialized to 0 in the endpoint for each
network path." -/
def SpinPath.init : SpinPath := ⟨false, none⟩

/-- 17.4: one event. "An endpoint resets the spin value for a network path
to 0 when changing the connection ID being used on that network path." -/
def SpinPath.step (role : Role) (sp : SpinPath) : SpinEvent → SpinPath
  | .recv pn bit =>
      { value := spinAfter role sp.value sp.highest pn bit
        highest := some (match sp.highest with | none => pn | some h => max h pn) }
  | .cidChange => { sp with value := false }

/-- The stored spin value of a path after its events, oldest first. -/
def spinValueOf (role : Role) (events : List SpinEvent) : Bool :=
  (events.foldl (SpinPath.step role) SpinPath.init).value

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

/-- 17.4: the distribution disables at least one path or CID in sixteen,
and the administrator has the required control. -/
def SpinPolicyOk (policy : SpinPolicy) : Prop :=
  0 < policy.enabledWeight + policy.disabledWeight ∧
  policy.enabledWeight + policy.disabledWeight ≤ 16 * policy.disabledWeight ∧
  policy.adminCanDisable

/-- 17.4: enabling is possible only on an enabled random outcome, when
supported and not administratively disabled. Additional disabling is
permitted. The draw is uniform over the finite weighted distribution. -/
def SpinUseAllowed (enabled : Bool) (policy : SpinPolicy) (selector : Nat) : Prop :=
  SpinPolicyOk policy ∧ selector < policy.enabledWeight + policy.disabledWeight ∧
  (enabled = true → policy.supported = true ∧ policy.adminDisabled = false ∧
    selector < policy.enabledWeight)

/-- 17.4: the spin bit a sender may put in a 1-RTT packet on a path whose
events so far are `events`. Enabled: "sets the spin bit in the packet header
to the currently stored value". Disabled: any value ("MAY set the spin bit
to any value"). Enabling is limited by `SpinUseAllowed`. -/
def SpinBitOk (role : Role) (enabled : Bool) (policy : SpinPolicy) (selector : Nat)
    (events : List SpinEvent) (bit : Bool) : Prop :=
  SpinUseAllowed enabled policy selector ∧ (enabled = true → bit = spinValueOf role events)

/-! ## Key update on the send side (RFC 9001 section 6) -/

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

/-- RFC 9001 section 6: "The Key Phase bit is initially set to 0 for the
first set of 1-RTT packets and toggled to signal each subsequent key
update." -/
def keyPhaseOf (gen : Nat) : Bool := decide (gen % 2 = 1)

/-! ## AEAD usage limits (RFC 9001 6.6, Appendix B) -/

/-- RFC 9001 section 5 and 5.2: "Initial packets use AEAD_AES_128_GCM";
every other packet type uses the AEAD of the cipher suite TLS selected. -/
def aeadFor (pt : PacketType) (suite : Aead) : Aead :=
  match pt with
  | .initial => .aes128gcm
  | _ => suite

/-- `n ≤ 2^(e/2)`, for the limits 6.6 and Appendix B state as half powers of
two (2^21.5, 2^26.5), written `n^2 ≤ 2^e`. -/
def AtMostHalfPow (n e : Nat) : Prop := n * n ≤ 2 ^ e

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

/-! ## Sender rules for packets and datagrams -/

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

def Frame.IsCrypto : Frame → Prop
  | .crypto .. => True
  | _ => False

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

/-- RFC 9001 Appendix B: an endpoint that uses the higher limits for small
packets sends no packet larger than 2^11 bytes ("Only endpoints that
strictly limit packet size can use the larger confidentiality and integrity
limits"). -/
def SmallPacketOk (small : Bool) (wire : Bytes) : Prop := small = true → wire.length ≤ 2 ^ 11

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
      -- 17.2.3: only clients send 0-RTT; "A client MUST NOT send 0-RTT
      -- packets once it starts processing 1-RTT packets from the server."
      c.role = .client ∧ ¬ c.processedOneRtt ∧ r = 0 ∧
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
      (c.role = .server → scid = c.firstScid) ∧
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

/-- The versions a server supports, as a set of wire values: version 1
and/or version 2. -/
def VersionSupported (supported : Version → Prop) (ver : Nat) : Prop :=
  ∃ v, Version.ofWire? ver = some v ∧ supported v

/-- RFC 9000 15: "Versions that follow the pattern 0x?a?a?a?a are reserved
for use in forcing version negotiation to be exercised -- that is, any
version number where the low four bits of all bytes is 1010 (in binary)." -/
def ReservedVersion (ver : Nat) : Prop :=
  ver < 2 ^ 32 ∧ ∀ i, i < 4 → (ver / 256 ^ i) % 16 = 10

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

/-- What a server may do with a long header packet whose version it does
not support (5.2.2). -/
inductive UnsupportedOutcome
  | drop
  | sendVersionNegotiation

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

/-- 17.2.5.1, RFC 9001 5.8, RFC 9369 4.1: a Retry in response to a client
Initial with connection IDs `cdcid`, `cscid` in version `orig`. -/
def RetrySendOk (gcm : AesGcm128) (orig : Version) (cdcid cscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  match p with
  | .retry v _ dcid scid token _ =>
      -- RFC 9369 4.1: "it MUST use the original version".
      v = orig ∧
      -- 17.2.5.1: DCID is the client's SCID; SCID MUST NOT equal the
      -- client's DCID.
      dcid = cscid ∧ scid ≠ cdcid ∧
      -- 17.2.5.2: clients must discard an empty Retry token.
      token ≠ [] ∧ PacketImage 0 p wire 0 ∧
      RetryTagValid gcm v cdcid wire
  | _ => False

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

/-- 17.2.1 and 17.2.5.1: "A server MUST NOT send more than one Version
Negotiation packet in response to a single UDP datagram", and likewise for
Retry. `responses` are the packets a server sends in response to one
datagram. -/
def ResponsesToDatagramOk (responses : List Packet) : Prop :=
  (responses.filter fun p => match p with | .versionNegotiation .. => true | _ => false).length ≤ 1 ∧
  (responses.filter fun p => match p with | .retry .. => true | _ => false).length ≤ 1

/-- 17.2.2: "The first packet sent by a client always includes a CRYPTO
frame that contains the start or all of the first cryptographic handshake
message. The first CRYPTO frame sent always begins at an offset of 0." -/
def ClientFirstInitialOk (frames : List Frame) : Prop :=
  (∃ d, d ≠ [] ∧ Frame.crypto 0 d ∈ frames) ∧
  ∃ before d after, frames = before ++ [.crypto 0 d] ++ after ∧
    ∀ f ∈ before, ¬ f.IsCrypto

/-- A packet as sent, with the frames its payload carries. -/
structure SentPacket where
  hdr : Packet
  frames : List Frame
  wire : Bytes

def SentPacket.isInitial (p : SentPacket) : Prop := p.hdr.packetType? = some .initial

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

/-- 8, 8.1: sending `n` more bytes keeps within the anti-amplification
limit ("servers MUST NOT send more than three times as many bytes as the
number of bytes they have received"). -/
def AmpAllows (c : DatagramSendCtx) (n : Nat) : Prop :=
  c.unvalidated → c.bytesSent + n ≤ 3 * c.bytesReceived

def SentPacket.HasPathChallenge (p : SentPacket) : Prop := ∃ d, Frame.pathChallenge d ∈ p.frames
def SentPacket.HasPathResponse (p : SentPacket) : Prop := ∃ d, Frame.pathResponse d ∈ p.frames

/-- 12.2, 14.1, 8, 8.2.1, 8.2.2: rules for a datagram a sender builds from
packets. -/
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
  (∀ p ∈ pkts, SmallPacketOk c.smallPackets p.wire)

/-- One datagram this endpoint sent on a network path, as the second path
validation rule reads it. -/
structure PathDatagram where
  /-- It carries a PATH_CHALLENGE frame. -/
  challenge : Bool
  /-- RFC 9000 8.2.1 and 19.17: the actual challenge values carried by
  this sent datagram, for matching subsequent responses. -/
  challengeData : List Bytes
  /-- Its length in bytes. -/
  len : Nat
  /-- When it was sent, the anti-amplification limit allowed a datagram of
  1200 bytes on the path (`AmpAllows c 1200`). -/
  ampAllows1200 : Prop

/-- RFC 9000 8.2.1 to 8.2.3: path validation observes incoming datagrams
as well as outgoing ones. Received sizes count bytes attributed to this
connection; responses are authenticated PATH_RESPONSE values. -/
inductive PathValidationEvent
  | sent (datagram : PathDatagram)
  | received (size : Nat) (responses : List Bytes)
  /-- RFC 9000 8.2.3: a response can arrive on any path. Such a response
  validates this challenge's path without adding bytes to its budget. -/
  | responseOnOtherPath (data : Bytes)

/-- RFC 9000 8 and 8.2: the path's byte budget, outstanding challenge
values, and requirement for a second validation at the minimum MTU. -/
structure PathValidationState where
  sentBytes : Nat
  receivedBytes : Nat
  addressValidated : Bool
  challenges : List Bytes
  expandedChallenges : List Bytes
  mtuValidated : Bool
  needsExpanded : Bool

/-- RFC 9000 8.2.1: whether the current path budget allows the expanded
challenge, including the lifting of the limit by a matching response. -/
def PathValidationState.CanExpand (s : PathValidationState) : Prop :=
  s.addressValidated = true ∨ s.sentBytes + 1200 ≤ 3 * s.receivedBytes

/-- RFC 9000 8.2.1 to 8.2.3: a matching response validates the address;
only sending a challenge in a datagram of at least 1200 bytes discharges
the obligation to initiate validation of the minimum MTU. -/
def PathValidationState.step (s : PathValidationState) : PathValidationEvent → PathValidationState
  | .sent d =>
      { s with
        sentBytes := s.sentBytes + d.len
        challenges := s.challenges ++ d.challengeData
        expandedChallenges := if 1200 ≤ d.len then s.expandedChallenges ++ d.challengeData else s.expandedChallenges
        needsExpanded := if d.challengeData = [] then s.needsExpanded
          else !s.mtuValidated && decide (d.len < 1200) }
  | .received size responses =>
      let mtu := s.mtuValidated || responses.any (fun d => decide (d ∈ s.expandedChallenges))
      { s with
        receivedBytes := s.receivedBytes + size
        addressValidated := s.addressValidated || responses.any (fun d => decide (d ∈ s.challenges))
        mtuValidated := mtu
        needsExpanded := s.needsExpanded && !mtu }
  | .responseOnOtherPath data =>
      let mtu := s.mtuValidated || decide (data ∈ s.expandedChallenges)
      { s with
        addressValidated := s.addressValidated || decide (data ∈ s.challenges)
        mtuValidated := mtu
        needsExpanded := s.needsExpanded && !mtu }

/-- RFC 9000 8.1 and 8.2: complete path history from its initial state;
the client's initial server address is already validated, whereas a new
unvalidated path starts with no amplification credit. -/
def pathValidationState (initiallyValidated : Bool) (h : List PathValidationEvent) : PathValidationState :=
  h.foldl PathValidationState.step ⟨0, 0, initiallyValidated, [], [], false, false⟩

/-- 8.2.1: "When an endpoint is unable to expand the datagram size to 1200
bytes due to the anti-amplification limit, the path MTU will not be
validated. To ensure that the path MTU is large enough, the endpoint MUST
perform a second path validation by sending a PATH_CHALLENGE frame in a
datagram of at least 1200 bytes. This additional validation can be performed
after a PATH_RESPONSE is successfully received or when enough bytes have
been received on the path that sending the larger datagram will not result
in exceeding the anti-amplification limit." 8.2.3: "the endpoint MUST
initiate another path validation with an expanded datagram to verify that
the path supports the required MTU."

`h` is the complete send and receive history of this path. Once the
address is validated or enough bytes have arrived, a pending second
validation requires a later expanded challenge even if the endpoint would
otherwise send nothing. A still-blocked budget cannot require an illegal
transmission. A successful response to an already sent expanded challenge
also satisfies the MTU requirement, including when that response arrives
after a later small probe (8.2.3). -/
def PathMtuRevalidated (initiallyValidated : Bool) (h : List PathValidationEvent) : Prop :=
  (∀ i d, h[i]? = some (.sent d) →
    (d.challenge = true ↔ d.challengeData ≠ []) ∧
    (∀ data ∈ d.challengeData, data.length = 8) ∧
    (d.ampAllows1200 ↔ (pathValidationState initiallyValidated (h.take i)).CanExpand)) ∧
  (∀ i, i ≤ h.length →
    (pathValidationState initiallyValidated (h.take i)).needsExpanded = true →
    (pathValidationState initiallyValidated (h.take i)).CanExpand →
    (∃ j d, i ≤ j ∧ h[j]? = some (.sent d) ∧ d.challengeData ≠ [] ∧ 1200 ≤ d.len) ∨
    (∃ j, i ≤ j ∧ j ≤ h.length ∧ (pathValidationState initiallyValidated (h.take j)).mtuValidated = true))

/-- RFC 9000 8.2.3: a response to a small challenge lifts amplification
limits but leaves the expanded validation due even with no later send. -/
example :
    let s := pathValidationState false [
      .received 40 [],
      .sent ⟨true, [ofHex "0000000000000000"], 100, False⟩,
      .received 100 [ofHex "0000000000000000"]]
    s.needsExpanded = true ∧ s.CanExpand := by
  dsimp only
  unfold PathValidationState.CanExpand
  decide

/-- RFC 9000 8.2.3: an expanded probe's delayed response validates the
MTU even if a small probe was sent in the meantime. -/
example :
    let s := pathValidationState false [
      .received 400 [],
      .sent ⟨true, [ofHex "0000000000000000"], 1200, True⟩,
      .received 100 [],
      .sent ⟨true, [ofHex "0100000000000000"], 100, False⟩,
      .received 100 [ofHex "0000000000000000"]]
    s.mtuValidated = true ∧ s.needsExpanded = false := by decide

/-! ## Receiving packets -/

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

/-- The long header packet type of `wire`, when it is a long header of
version 1 or 2. -/
def longTypeOf? (wire : Bytes) : Option (Version × LongType) :=
  if byte0 wire / 128 = 1 then
    match Version.ofWire? (longVersion wire) with
    | some v => some (v, LongType.ofBits v ((byte0 wire / 16) % 4))
    | none => none
  else none

/-- The Destination Connection ID of the protected packet `wire`: read from
the long header (17.2), or the `cidLen` bytes after the first byte of a short
header (17.3.1; the length is known to the receiver, 5.1). -/
def WireDcid (cidLen : Nat) (wire dcid : Bytes) : Prop :=
  (IsLong wire ∧ ∃ scid rest, LongPrefix wire (longVersion wire) dcid scid rest) ∨
  (¬ IsLong wire ∧ 1 + cidLen ≤ wire.length ∧ dcid = (wire.drop 1).take cidLen)

/-- 5.2: the packet is associated with this connection: its Destination
Connection ID is a non-empty connection ID of the connection, or it is empty
and the addressing information matches. -/
def DcidMatches (rc : RecvConn) (wire : Bytes) : Prop :=
  ∃ d, WireDcid rc.cidLen wire d ∧ ((d ≠ [] ∧ d ∈ rc.localCids) ∨ (d = [] ∧ rc.addrMatches))

/-- 19.16: the packet's Destination Connection ID sequence is looked up
from the IDs actually issued; it cannot be freely chosen by a caller. -/
def DcidSequenceMatches (rc : RecvConn) (wire : Bytes) (seq : Option Nat) : Prop :=
  ∃ d, WireDcid rc.cidLen wire d ∧
    match seq with
    | some n => (n, d) ∈ rc.issuedCidSeqs
    | none => ¬ ∃ n, (n, d) ∈ rc.issuedCidSeqs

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

/-- AEAD packet protection (RFC 9001 5.3; the AEAD and the key schedule are
primitives): given the packet type, the QUIC version (RFC 9369 3.3: Initial
keys and labels differ by version), the 1-RTT key generation (0 for other
types), the header bytes through the packet number as associated data, the
full packet number and the protected payload, removes protection with the
keys of the connection for that packet type, version and generation, and
returns the plaintext or nothing when authentication fails. Whether the
receiver holds those keys is `RecvConn.keysHeld`. -/
abbrev AeadOpen := PacketType → Version → Nat → Bytes → Nat → Bytes → Option Bytes

/-- Header protection keys of the connection, by packet type and QUIC version
(RFC 9001 5.4; RFC 9369 3.3.2: the "quicv2 hp" label). -/
abbrev HpKeys := PacketType → Version → Bytes

/-- Packet Number Length of a packet with a packet number. -/
def Packet.pnLen : Packet → Nat
  | .initial _ _ _ _ _ l _ _ | .zeroRtt _ _ _ _ l _ _ | .handshake _ _ _ _ l _ _
  | .oneRtt _ _ _ _ l _ _ => l
  | _ => 0

/-- The truncated Packet Number field. -/
def Packet.truncPn : Packet → Nat
  | .initial _ _ _ _ _ _ n _ | .zeroRtt _ _ _ _ _ n _ | .handshake _ _ _ _ _ n _
  | .oneRtt _ _ _ _ _ n _ => n
  | _ => 0

/-- The protected Packet Payload. -/
def Packet.payload : Packet → Bytes
  | .initial _ _ _ _ _ _ _ x | .zeroRtt _ _ _ _ _ _ x | .handshake _ _ _ _ _ _ x
  | .oneRtt _ _ _ _ _ _ x => x
  | _ => []

/-- The Token of an Initial packet. -/
def Packet.token : Packet → Bytes
  | .initial _ _ _ _ t _ _ _ => t
  | _ => []

/-- The Key Phase bit of a 1-RTT packet (17.3.1). -/
def Packet.keyPhase : Packet → Bool
  | .oneRtt _ _ kp _ _ _ _ => kp
  | _ => false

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

/-- RFC 9000 12.1 to 12.4, 14.1 and 17, RFC 9001 5.4: the complete
protected datagram sender relation. Datagram size and ack-eliciting tests
inspect the same frames that are encoded and authenticated in the bytes. -/
def ProtectedDatagramSendOk (dc : DatagramSendCtx) (c : PacketSendCtx) (fc : SendCtx) (ss : SendState)
    (P : HpPrims) (hpKey : HpKeys) (aead : AeadOpen)
    (packets : List (SentPacket × Nat × Nat)) (wire : Bytes) : Prop :=
  dc.role = c.role ∧ dc.smallPackets = c.smallPackets ∧
  ProtectedPacketsSendOk fc P hpKey aead c ss packets ∧
  DatagramSendOk dc (packets.map Prod.fst) wire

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

/-- RFC 9000 12.2 and 17.2.5: Retry is a complete, uncoalesced datagram
subject to the same path anti-amplification limit. -/
def RetryDatagramSendOk (dc : DatagramSendCtx) (gcm : AesGcm128) (orig : Version)
    (cdcid cscid : Bytes) (p : Packet) (wire : Bytes) : Prop :=
  dc.role = .server ∧ RetrySendOk gcm orig cdcid cscid p wire ∧
  DatagramSendOk dc [⟨p, [], wire⟩] wire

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
  keys"; 6.5: retained "to allow these packets to be successfully
  processed"). 6.5: "a recovered packet number that is higher than any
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
    KeyGenAllowed rc p pt gen ∧
    -- The associated data is the header through the packet number, after
    -- header protection is removed (RFC 9001 5.3).
    aead pt v gen ((hpUnprotect P (hpCipherFor pt suite) (hpKey pt v) pnOff wire).take (pnOff + p.pnLen))
      full p.payload = opened

/-- 12.3: "A receiver MUST discard a newly unprotected packet unless it is
certain that it has not processed another packet with the same packet number
from the same packet number space." The receiver is certain when the number
is not processed and not below its kept minimum. -/
def CertainNew (rc : RecvConn) (sp : Space) (n : Nat) : Prop :=
  ¬ rc.processed sp n ∧ rc.dropBelow sp ≤ n

/-- RFC 9001 6.4: "An endpoint that successfully removes protection with old
keys when newer keys were used for packets with lower packet numbers MUST
treat this as a connection error of type KEY_UPDATE_ERROR." -/
def OldKeysAfterNew (rc : RecvConn) (full gen : Nat) : Prop :=
  ∃ q h, q < full ∧ rc.pnGen q = some h ∧ h > gen

/-- RFC 9001 6.2: "If an endpoint detects a second update before it has sent
any packets with updated keys containing an acknowledgment for the packet
that initiated the key update ... An endpoint MAY treat such consecutive key
updates as a connection error of type KEY_UPDATE_ERROR." -/
def ConsecutiveUpdate (rc : RecvConn) (gen : Nat) : Prop :=
  gen > rc.curGen ∧ rc.peerUpdateUnacked

/-- 17.2.5.3: "A server MAY treat a packet that contains a different
cryptographic handshake message as a connection error or discard it." A
different message is a CRYPTO byte inside the range of the first message
that differs from it (`CryptoMatches`); data past that range, such as a
second ClientHello after a HelloRetryRequest (17.2.2), is not a change. -/
def HelloChanged (rc : RecvConn) (pt : PacketType) (plain : Bytes) : Prop :=
  rc.role = .server ∧ pt = .initial ∧
  ∃ h items, rc.helloBeforeRetry = some h ∧ PrefixParse plain items [] ∧
    ¬ CryptoMatches h (items.map Prod.fst)

/-- 14.1: a server MAY also close with PROTOCOL_VIOLATION on an Initial in a
datagram below 1200 bytes (in place of only discarding it). -/
def SmallInitialCloseAllowed (rc : RecvConn) (wire : Bytes) : Prop :=
  rc.role = .server ∧ (∃ v, longTypeOf? wire = some (v, .initial)) ∧ rc.datagramLen < 1200

/-- 10.3.1: "If the last 16 bytes of the datagram are identical in value to
a stateless reset token, the endpoint MUST enter the draining period";
"endpoints MUST treat any packet ending in a valid stateless reset token as
a Stateless Reset" (10.3). -/
def TailIsResetToken (rc : RecvConn) : Prop :=
  rc.datagramTail.length = 16 ∧ rc.datagramTail ∈ rc.resetTokens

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

/-- RFC 9001 6.6: the packet `wire` fails authentication: it is not
discarded on its header, it decodes, and removing packet protection fails
with every key tried. -/
def AuthFails (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ MustDiscardHeader rc gcm wire ∧
  (∃ p pt full gen, Decoded rc P suite hpKey aead wire p pt full gen none) ∧
  ¬ ∃ p pt full gen plain, Decoded rc P suite hpKey aead wire p pt full gen (some plain)

/-- RFC 9001 6.6: the integrity limit is exceeded, counting this packet
when it fails authentication. -/
def IntegrityExceeded (rc : RecvConn) (gcm : AesGcm128) (P : HpPrims) (suite : Aead)
    (hpKey : HpKeys) (aead : AeadOpen) (wire : Bytes) : Prop :=
  ¬ IntegWithin suite rc.smallRecv rc.authFailures ∨
  (AuthFails rc gcm P suite hpKey aead wire ∧ ¬ IntegWithin suite rc.smallRecv (rc.authFailures + 1))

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

/-- 8.2.1: "Unlike other cases where datagrams are expanded, endpoints MUST
NOT discard datagrams that appear to be too small when they contain
PATH_CHALLENGE or PATH_RESPONSE." The only datagram size rule in
`RecvAllowed` is the 14.1 rule for Initial packets, and PATH_CHALLENGE and
PATH_RESPONSE are never permitted in Initial packets (12.4, `Frame.pkts`).
So for every packet that is not an Initial, the datagram length does not
change whether discarding it is allowed. -/
theorem discard_ignores_datagram_len (rc : RecvConn) (n : Nat) (gcm : AesGcm128) (P : HpPrims)
    (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState)
    (dcidSeq : Option Nat) (wire : Bytes) (h : ¬ ∃ v, longTypeOf? wire = some (v, .initial)) :
    RecvAllowed { rc with datagramLen := n } gcm P suite hpKey aead st dcidSeq wire .discard ↔
      RecvAllowed rc gcm P suite hpKey aead st dcidSeq wire .discard := by
  have hm : MustDiscardHeader { rc with datagramLen := n } gcm wire ↔ MustDiscardHeader rc gcm wire := by
    simp only [MustDiscardHeader, h, false_and, and_false, false_or]
    exact Iff.rfl
  simp only [RecvAllowed, RecvOutcomeOk, RecvOutcomeExact, MustTreatAsReset, IntegrityCrossed, AuthFails, hm]
  exact Iff.rfl

/-- A client keeps a Retry exactly when none of the discard rules of
17.2.5.1, 17.2.5.2 and RFC 9369 4.1 applies (`MustDiscardHeader`). -/
def RetryAccepted (rc : RecvConn) (gcm : AesGcm128) (wire : Bytes) (p : Packet) : Prop :=
  rc.role = .client ∧ ¬ MustDiscardHeader rc gcm wire ∧
  (∃ v u d s token tag, p = .retry v u d s token tag) ∧ PacketImage rc.cidLen p wire 0

/-- 12.2: "Receivers SHOULD ignore any subsequent packets with a different
Destination Connection ID than the first packet in the datagram": a
receiver may ignore or process such a packet. Every packet in a datagram is
processed on its own (12.2 "MUST individually process each QUIC packet"),
including after an earlier one fails to decrypt. -/
def MayIgnoreCoalesced (firstDcid : Bytes) (p : Packet) : Prop := p.dcid ≠ firstDcid

/-- RFC 9000 12.2: packet boundaries, retaining an unparseable final suffix
as an attempted packet. A malformed later packet cannot erase earlier
complete packets or prevent their processing. -/
inductive DatagramSlices : Bytes → List Bytes → Prop
  | empty : DatagramSlices [] []
  | packet {bs packet rest packets} : bs ≠ [] → FirstPacket bs packet rest →
      DatagramSlices rest packets → DatagramSlices bs (packet :: packets)
  | malformed {bs} : bs ≠ [] → (¬ ∃ packet rest, FirstPacket bs packet rest) →
      DatagramSlices bs [bs]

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
  -- header carrying only ACKs. The engine locks the learned version.
  ((¬ ∃ f ∈ frames, f.IsCrypto) → before.negotiatedVersion = after.negotiatedVersion ∨
    before.role = .client ∧ ∃ v r d s len pn payload full,
      v ≠ before.originalVersion ∧ after.negotiatedVersion = v ∧
      (outcome = .accept (.initial v r d s [] len pn payload) full frames ∨
       outcome = .accept (.handshake v r d s len pn payload) full frames))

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

/-- RFC 9000 12.2: one actual packet-processing attempt, with the keys
available at that point. The context is not a replacement for processing:
the trace below requires the wire outcome and serial state transitions. -/
structure ReceiveAttempt where
  conn : RecvConn
  dcidSeq : Option Nat
  outcome : Outcome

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

/-- 5.2.1 and 5.2.2: the outcomes allowed for a packet `wire`, in a datagram
of `dgLen` bytes, that matches no existing connection and is not a long
header of an unsupported version (those are `UnsupportedRecvAllowed`).
Dropping is always allowed: at a client, packets that "do not match an
existing connection ... are discarded" (5.2.1); at a server, a refused
connection, a 0-RTT packet not buffered, and every other packet are dropped.
Sending a Stateless Reset for such a packet is also allowed (5.2, 10.3:
`StatelessResetSendOk`).
* 5.2.2: "If the packet is an Initial packet fully conforming with the
  specification, the server proceeds with the handshake". It must be in a
  datagram of at least 1200 bytes (14.1: "A server MUST discard an Initial
  packet that is carried in a UDP datagram with a payload that is smaller
  than the smallest allowed maximum datagram size of 1200 bytes").
* 5.2.2: "If the packet is a 0-RTT packet, the server MAY buffer a limited
  number of these packets in anticipation of a late-arriving Initial packet."
* 5.2.2: Handshake packets for no connection: "servers SHOULD ignore any
  such packets"; "Servers MUST drop incoming packets under all other
  circumstances." -/
def UnmatchedRecvAllowed (role : Role) (supported : Version → Prop) (dgLen : Nat) (wire : Bytes) :
    UnmatchedOutcome → Prop
  | .drop => True
  | .newConnection =>
      role = .server ∧ 1200 ≤ dgLen ∧ ∃ v, longTypeOf? wire = some (v, .initial) ∧ supported v
  | .buffer =>
      role = .server ∧ ∃ v, longTypeOf? wire = some (v, .zeroRtt) ∧ supported v

/-! ## Version Negotiation at the client (RFC 9000 6.2, 17.2.1) -/

/-- 17.2.1: a client reads a Version Negotiation packet (Version 0) whatever
the Unused bits and Fixed Bit hold. The remainder must be whole 32-bit
versions; RFC 9000 names no handling for a remainder that is not, so such a
packet is not a valid Version Negotiation packet. -/
def VnDecode (wire : Bytes) (p : Packet) : Prop :=
  IsLong wire ∧ longVersion wire = 0 ∧ PacketImage 0 p wire 0

/-- What a client may do with a Version Negotiation packet. -/
inductive VnOutcome
  | discard
  /-- 6.2: "abandon the current connection attempt". -/
  | abandon
  /-- Handle it by a version negotiation procedure of another document (RFC
  9368), which only a client supporting more than one version has. -/
  | negotiate

/-- 6.2: "A client MUST discard any Version Negotiation packet if it has
received and successfully processed any other packet, including an earlier
Version Negotiation packet. A client MUST discard a Version Negotiation
packet that lists the QUIC version selected by the client." 5.2.1: "Valid
packets sent to clients always include a Destination Connection ID that
matches a value the client selects"; packets that "do not match an existing
connection -- based on Destination Connection ID or, if this value is zero
length, local IP address and port -- are discarded". `dcidMatches d`: the
Destination Connection ID `d` matches the connection attempt in that sense
(17.2.1: the server copies the client's Source Connection ID into it).
RFC 8999 section 6 and RFC 9368 section 2.1 also require the echoed Source
Connection ID to equal the client's first Destination Connection ID. -/
def VnMustDiscard (processedAny : Prop) (selected : Version) (dcidMatches : Bytes → Prop)
    (firstDcid : Bytes) :
    Packet → Prop
  | .versionNegotiation _ dcid scid versions =>
      processedAny ∨ selected.wire ∈ versions ∨ ¬ dcidMatches dcid ∨ scid ≠ firstDcid
  | _ => True

/-- 6.2: the outcomes allowed for `wire` at a client. `processedAny`: the
client has received and successfully processed any other packet, or this
attempt was restarted after Version Negotiation (RFC 9368 section 4);
`onlyThisVersion`: the client supports only the version it selected ("A
client that supports only this version of QUIC MUST abandon the current
connection attempt if it receives a Version Negotiation packet", outside the
discard cases of `VnMustDiscard`). Version Negotiation is sent only by servers (17.2.1), so
only a client acts on one. -/
def VnRecvAllowed (role : Role) (processedAny onlyThisVersion : Prop) (selected : Version)
    (dcidMatches : Bytes → Prop) (firstDcid : Bytes)
    (wire : Bytes) : VnOutcome → Prop
  | .discard =>
      role = .server ∨ (¬ ∃ p, VnDecode wire p) ∨
      ∃ p, VnDecode wire p ∧ VnMustDiscard processedAny selected dcidMatches firstDcid p
  | .abandon =>
      role = .client ∧ ∃ p, VnDecode wire p ∧ ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p
  | .negotiate =>
      role = .client ∧ ¬ onlyThisVersion ∧
      ∃ p, VnDecode wire p ∧ ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p

/-! ## Stateless Reset (RFC 9000 10.3) -/

/-- 10.3, Figure 10: "Fixed Bits (2) = 1, Unpredictable Bits (38..),
Stateless Reset Token (128)". The first two bits are 0 and 1 ("Endpoints
MUST send Stateless Resets formatted as a packet with a short header"); at
least 38 unpredictable bits make at least 21 bytes; the last 16 bytes are
the token ("The last 16 bytes of the datagram contain a stateless reset
token"). The datagram is the whole Stateless Reset. -/
def StatelessResetEnc (token dg : Bytes) : Prop :=
  token.length = 16 ∧ 21 ≤ dg.length ∧ byte0 dg / 64 = 1 ∧ dg.drop (dg.length - 16) = token

/-- 10.3, 10.3.3: a Stateless Reset `dg` sent in response to the datagram
`trigger`.
* 10.3: "An endpoint MAY send a Stateless Reset in response to receiving a
  packet that it cannot associate with an active connection" (`unassociated`);
  "An endpoint that wishes to communicate a fatal connection error MUST use
  a CONNECTION_CLOSE frame if it is able."
* `token` is the stateless reset token of the connection ID the trigger
  carries (10.3: "A stateless reset token is specific to a connection ID").
* 10.3: "An endpoint MUST NOT send a Stateless Reset that is three times or
  more larger than the packet it receives".
* 10.3.3: "An endpoint MUST ensure that every Stateless Reset that it sends
  is smaller than the packet that triggered it, unless it maintains state
  sufficient to prevent looping" (`loopState`). -/
def StatelessResetSendOk (unassociated loopState : Prop) (trigger token dg : Bytes) : Prop :=
  unassociated ∧ StatelessResetEnc token dg ∧
  dg.length < 3 * trigger.length ∧
  (¬ loopState → dg.length < trigger.length)
/-! ## Transport parameter list (RFC 9000 sections 7.4 and 18)

The TLS extension that carries this list, and its authentication, are TLS's.
These relations specify the list inside it. -/

/-- RFC 9000 section 18, Figure 15: each transport parameter is an
identifier, a length and that many value bytes, in sequence; identifier and
length are varints. -/
inductive TransportParametersEnc : List (Nat × Bytes) → Bytes → Prop
  | nil : TransportParametersEnc [] []
  | cons {id : Nat} {value idEnc lenEnc restEnc : Bytes} {rest : List (Nat × Bytes)} :
      VarintEnc id idEnc → VarintEnc value.length lenEnc →
      TransportParametersEnc rest restEnc →
      TransportParametersEnc ((id, value) :: rest) (idEnc ++ lenEnc ++ value ++ restEnc)

/-- RFC 9000 section 7.4: "An endpoint MUST NOT send a parameter more than
once in a given transport parameters extension." -/
def TransportParametersSendOk (params : List (Nat × Bytes)) : Prop :=
  (params.map Prod.fst).Nodup

/-- RFC 9000 section 7.4: "An endpoint SHOULD treat receipt of duplicate
transport parameters as a connection error of type TRANSPORT_PARAMETER_ERROR";
the receiver may report this error (`Req.may`) or accept the list. -/
def TransportParametersDuplicate (params : List (Nat × Bytes)) :
    Option (TransportError × Req) :=
  if (params.map Prod.fst).Nodup then none else some (.transportParameterError, .may)

/-- RFC 9000 section 18: active_connection_id_limit (0x0e) of 2 encodes as
identifier, length one and the one-byte varint 2. -/
example : TransportParametersEnc [(0x0e, ofHex "02")] (ofHex "0e0102") :=
  .cons (idEnc := ofHex "0e") (lenEnc := ofHex "01") (restEnc := [])
    ⟨0, by decide⟩ ⟨0, by decide⟩ .nil

/-- RFC 9000 section 7.4: sending version_information (0x11) twice is not
allowed, and a receiver may treat it as TRANSPORT_PARAMETER_ERROR. -/
example : ¬ TransportParametersSendOk [(0x11, []), (0x0e, ofHex "02"), (0x11, [])] := by
  unfold TransportParametersSendOk; decide
example : TransportParametersSendOk [(0x11, []), (0x0e, ofHex "02")] := by
  unfold TransportParametersSendOk; decide
example : TransportParametersDuplicate [(0x11, []), (0x11, [])] =
    some (.transportParameterError, .may) := by decide

/-! ## Authenticated version information (RFC 9369 4; RFC 9368 3, 4, 8)

The parameter list is `TransportParametersEnc`; its TLS envelope and authentication are TLS's.
These relations specify the actual bytes inside version_information, its
mandatory emission by a version 2 capable endpoint even on version 1, and
the checks required before completing the handshake. -/

/-- RFC 9368 10.1: the transport parameter identifier. -/
def versionInformationParameter : Nat := 0x11

/-- RFC 9368 section 3, Figure 2: one chosen version followed by the
available versions; every version is an unsigned 32-bit wire value. -/
structure VersionInformation where
  chosen : Nat
  available : List Nat
  deriving DecidableEq, Repr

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

/-- RFC 9368 section 3 and RFC 9369 section 4: the sender's boundary
obligation. Server availability names exactly its fully deployed versions,
with optional reserved values. Client availability is its chosen ordered
offer of compatible versions; versions 1 and 2 are mutually compatible
(RFC 9369 section 4), and reserving an entry does not offer that version. -/
def VersionInformationSendOk (role : Role) (supportsV2 : Bool)
    (firstFlight negotiated : Version) (fullyDeployed : List Version)
    (parameter : Option Bytes) : Prop :=
  (supportsV2 = true → parameter.isSome = true) ∧
  ∀ payload, parameter = some payload → ∃ info,
    VersionInformationParsed role info payload ∧
    info.chosen = (if role = .client then firstFlight.wire else negotiated.wire) ∧
    (role = .client → ∀ v ∈ info.available,
      Version.ofWire? v ≠ none ∨ ReservedVersion v) ∧
    (role = .server →
      (∀ v, v ∈ fullyDeployed ↔ v.wire ∈ info.available) ∧
      (∀ v ∈ info.available, (∃ version ∈ fullyDeployed, v = version.wire) ∨ ReservedVersion v))

/-- RFC 9368 section 4: observations used for downgrade validation. The
selection policy is the same actual client policy used when acting on the
Version Negotiation packet, not a separate validation decision. Original
means the first attempt before incompatible negotiation; firstFlight is
the selected version of this attempt (RFC 9368 2.1). -/
structure VersionInformationCtx where
  role : Role
  original : Version
  firstFlight : Version
  negotiated : Version
  clientAvailable : List Nat
  actedOnVn : Option (List Nat)
  supported : Version → Prop
  selectVersion : List Nat → Option Version

/-- RFC 9368 sections 2.1 and 4: selection only chooses a supported listed
version. A list containing Original cannot cause a switch. The policy is
also checked against the actual Version Negotiation packet and actual
subsequent first flight, so validation cannot substitute another policy. -/
def VersionSelectionOk (c : VersionInformationCtx) : Prop :=
  (∀ offered selected, c.selectVersion offered = some selected →
    c.supported selected ∧ selected.wire ∈ offered) ∧
  -- RFC 9368 2.1: select a mutually supported version when one exists;
  -- otherwise abort. Returning none cannot fabricate a downgrade error.
  (∀ offered, (∃ v, c.supported v ∧ v.wire ∈ offered) ↔
    ∃ v, c.selectVersion offered = some v) ∧
  -- RFC 9368 3: server Available Versions ordering has no semantics;
  -- reserved and unsupported entries cannot affect the selected version.
  (∀ left right, (∀ v : Version, c.supported v →
      (v.wire ∈ left ↔ v.wire ∈ right)) →
    c.selectVersion left = c.selectVersion right) ∧
  (∀ offered, c.original.wire ∈ offered → c.selectVersion offered = some c.original) ∧
  match c.actedOnVn with
  | none => c.firstFlight = c.original
  | some versions => c.original.wire ∉ versions ∧
      c.selectVersion versions = some c.firstFlight

/-- RFC 9368 section 8: a client that acted on Version Negotiation and
started this attempt in version 1 substitutes the legacy singleton when
the server omits the parameter. A present but malformed payload is never
replaced by this exception. -/
def EffectiveVersionInformation (c : VersionInformationCtx) (parameter : Option Bytes)
    (info : VersionInformation) : Prop :=
  (∃ payload, parameter = some payload ∧
    VersionInformationParsed (if c.role = .client then .server else .client) info payload) ∨
  (parameter = none ∧ c.role = .client ∧ c.actedOnVn.isSome = true ∧ c.firstFlight = .v1 ∧
    info = ⟨Version.v1.wire, [Version.v1.wire]⟩)

/-- RFC 9368 sections 4 and 8, required by RFC 9369 section 4: concrete
parsing and downgrade errors. Version 2 inherits the version 1 error codes
(RFC 9369 section 3). -/
inductive VersionInformationViolation (c : VersionInformationCtx) (parameter : Option Bytes) :
    TransportError → Prop
  | malformed {payload} : parameter = some payload →
      (¬ ∃ info, VersionInformationParsed
        (if c.role = .client then .server else .client) info payload) →
      VersionInformationViolation c parameter .transportParameterError
  | serverChosen {info} : c.role = .server → EffectiveVersionInformation c parameter info →
      info.chosen ≠ c.firstFlight.wire →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientChosen {info} : c.role = .client → EffectiveVersionInformation c parameter info →
      info.chosen ≠ c.negotiated.wire →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientNotOffered {info} : c.role = .client → EffectiveVersionInformation c parameter info →
      info.chosen ∉ c.clientAvailable →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientDowngrade {info} : c.role = .client → c.actedOnVn.isSome = true →
      EffectiveVersionInformation c parameter info →
      (info.available = [] ∨
        c.selectVersion (info.available ++ [c.negotiated.wire]) ≠ some c.firstFlight) →
      VersionInformationViolation c parameter .versionNegotiationError
  | missingAfterVn : c.role = .client → c.actedOnVn.isSome = true →
      parameter = none → c.firstFlight ≠ .v1 →
      VersionInformationViolation c parameter .versionNegotiationError

/-- RFC 9368 section 4 with RFC 9000 section 11: allowed reported errors
for the authenticated transport parameter. -/
def VersionInformationErrorAllowed (c : VersionInformationCtx) (parameter : Option Bytes)
    (reported : TransportError) : Prop :=
  ∃ specified, VersionInformationViolation c parameter specified ∧ ErrorCodeAllowed specified reported

/-- RFC 9368 sections 4 and 8: the endpoint may finish version validation
only if none of the concrete required errors applies. Missing information
without incompatible negotiation is permitted by section 4. -/
def VersionInformationAcceptAllowed (c : VersionInformationCtx) (parameter : Option Bytes) : Prop :=
  ∀ e, ¬ VersionInformationViolation c parameter e

/-- RFC 9369 section 4 and RFC 9368 sections 3, 4 and 8: a complete
authenticated exchange boundary. The client offer used by receive checks
is extracted from the actual client parameter, and both endpoints' send
obligations are checked. A version 1 client that neither advertises this
mechanism nor acts on Version Negotiation is a legacy client; the new
validation procedure does not constrain that client's handling of an
unknown transport parameter. No separate "validation succeeded" input is
accepted. The TLS layer must supply the authenticated parameter payloads. -/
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
  (clientSupportsV2 = true ∨ clientParameter.isSome = true ∨ c.actedOnVn.isSome = true →
    VersionInformationAcceptAllowed { c with role := .client } serverParameter)

/-! RFC 9368 sections 3 and 4: the payload is just consecutive 32-bit
values. A server may omit its chosen version from an empty Available list;
a client may not omit its chosen version. Zero is never a usable version. -/

example : VersionInformationParsed .client ⟨1, [1, 0x6b3343cf]⟩
    (ofHex "00000001000000016b3343cf") := by
  simp [VersionInformationParsed, VersionInformationEnc] <;> decide

example : VersionInformationParsed .server ⟨0x6b3343cf, []⟩
    (ofHex "6b3343cf") := by
  simp [VersionInformationParsed, VersionInformationEnc] <;> decide

example : ¬ VersionInformationParsed .client ⟨1, [0x6b3343cf]⟩
    (ofHex "000000016b3343cf") := by
  simp [VersionInformationParsed]

example : ¬ VersionInformationParsed .server ⟨0, [1]⟩
    (ofHex "0000000000000001") := by
  simp [VersionInformationParsed]

example : ¬ VersionInformationParsed .server ⟨1, [0]⟩
    (ofHex "0000000100000000") := by
  simp [VersionInformationParsed]

example : ¬ VersionInformationParsed .server ⟨1, []⟩
    (ofHex "0000000100") := by
  simp [VersionInformationParsed, VersionInformationEnc] <;> decide

example : VnMustDiscard False .v1 (fun _ => True) [0]
    (.versionNegotiation 0 [] [1] [Version.v2.wire]) := by
  exact .inr (.inr (.inr (by decide)))

/-! ## RFC examples and rejected inputs

The varint and packet-number examples from RFC 9000 Appendix A are checked
beside their definitions above. The following vectors check QUIC's header
mask application and sampling against RFC 9001 and RFC 9369 Appendix A.
Their published masks and ciphertext are inputs: AES, ChaCha20, HKDF and
AEAD correctness remain outside this wire specification's scope.
-/

/-- RFC 9001 and RFC 9369 Appendix A.2: actual ClientHello CRYPTO data. -/
private def clientHelloExample : Bytes := ofHex
  ("010000ed0303ebf8fa56f12939b9584a3896472ec40bb863cfd3e868" ++
   "04fe3a47f06a2b69484c00000413011302010000c000000010000e00000b6578" ++
   "616d706c652e636f6dff01000100000a00080006001d00170018001000070005" ++
   "04616c706e000500050100000000003300260024001d00209370b2c9caa47fba" ++
   "baf4559fedba753de171fa71f50f1ce15d43e994ec74d748002b000302030400" ++
   "0d0010000e0403050306030203080408050806002d00020101001c0002400100" ++
   "3900320408ffffffffffffffff05048000ffff07048000ffff08011001048000" ++
   "75300901100f088394c8f03e51570806048000ffff")

example : FrameEnc True (.crypto 0 clientHelloExample)
    (ofHex "060040f1" ++ clientHelloExample) := by
  refine ⟨6, [6], ofHex "0040f1" ++ clientHelloExample, rfl,
    ⟨0, by decide⟩, by decide, rfl, ofHex "0040f1", ?_, rfl⟩
  exact .cons (b := [0]) (bs := [0x40, 0xf1]) (⟨0, by decide⟩)
    (.cons (v := clientHelloExample.length) (b := [0x40, 0xf1]) (⟨1, by decide +kernel⟩) .nil)

/-- RFC 9001 Appendix A.4: complete Retry image with the published tag. -/
example : PacketImage 0
    (.retry .v1 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")
      (ofHex "04a265ba2eff4d829058fb3f0f2496ba"))
    (ofHex "ff000000010008f067a5502a4262b5746f6b656e04a265ba2eff4d829058fb3f0f2496ba") 0 := by
  unfold PacketImage
  decide

/-- RFC 9369 Appendix A.4: complete version-two Retry image. -/
example : PacketImage 0
    (.retry .v2 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")
      (ofHex "c8646ce8bfe33952d955543665dcc7b6"))
    (ofHex "cf6b3343cf0008f067a5502a4262b5746f6b656ec8646ce8bfe33952d955543665dcc7b6") 0 := by
  unfold PacketImage
  decide

/-- RFC 9001 Appendix A.2: client Initial header protection. -/
example : hpApply (ofHex "437b9aec36") 18
    (ofHex "c300000001088394c8f03e5157080000449e00000002") =
    ofHex "c000000001088394c8f03e5157080000449e7b9aec34" := by decide

/-- RFC 9001 Appendix A.3: server Initial uses two packet-number bytes. -/
example : hpApply (ofHex "2ec0d8356a") 18
    (ofHex "c1000000010008f067a5502a4262b50040750001") =
    ofHex "cf000000010008f067a5502a4262b5004075c0d9" := by decide

/-- RFC 9001 Appendix A.4: Retry authenticates an original ID absent from the packet. -/
example : retryPseudoPacket (ofHex "8394c8f03e515708")
    (ofHex "ff000000010008f067a5502a4262b5746f6b656e") =
    ofHex "088394c8f03e515708ff000000010008f067a5502a4262b5746f6b656e" := by decide

/-- RFC 9001 Appendix A.5: the short header's three-byte packet number. -/
example : pnTruncate 654360564 3 = 49140 := by decide

example : hpApply (ofHex "aefefe7d03") 1 (ofHex "4200bff4") =
    ofHex "4cfe4189" := by decide

example : hpRemove (ofHex "aefefe7d03") 1
    (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5bfb") =
    ofHex "4200bff4655e5cd55c41f69080575d7999c25a5bfb" := by decide

example : hpSample 1 (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5bfb") =
    ofHex "5e5cd55c41f69080575d7999c25a5bfb" := by decide

example : SampleComplete 1 (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5bfb") := by
  unfold SampleComplete hpSampleLen
  decide

/-- RFC 9369 Appendix A.2 and A.3: version-two Initial headers. -/
example : hpApply (ofHex "94a0c95e80") 18
    (ofHex "d36b3343cf088394c8f03e5157080000449e00000002") =
    ofHex "d76b3343cf088394c8f03e5157080000449ea0c95e82" := by decide

example : hpApply (ofHex "4dd92e91ea") 18
    (ofHex "d16b3343cf0008f067a5502a4262b50040750001") =
    ofHex "dc6b3343cf0008f067a5502a4262b5004075d92f" := by decide

/-- RFC 9369 Appendix A.4 and A.5: Retry input and minimal short header. -/
example : retryPseudoPacket (ofHex "8394c8f03e515708")
    (ofHex "cf6b3343cf0008f067a5502a4262b5746f6b656e") =
    ofHex "088394c8f03e515708cf6b3343cf0008f067a5502a4262b5746f6b656e" := by decide

example : hpApply (ofHex "97580e32bf") 1 (ofHex "4200bff4") =
    ofHex "5558b1c6" := by decide

example : hpRemove (ofHex "97580e32bf") 1
    (ofHex "5558b1c60ae7b6b932bc27d786f4bc2bb20f2162ba") =
    ofHex "4200bff40ae7b6b932bc27d786f4bc2bb20f2162ba" := by decide

example : hpSample 1 (ofHex "5558b1c60ae7b6b932bc27d786f4bc2bb20f2162ba") =
    ofHex "e7b6b932bc27d786f4bc2bb20f2162ba" := by decide

/-- RFC 9000 section 19.11: a server with unidirectional limit three can
open streams three, seven and eleven, but not fifteen. -/
example : ([3, 7, 11].map streamInitiator = [.server, .server, .server]) ∧
    ([3, 7, 11].map streamDir = [.uni, .uni, .uni]) ∧
    ([3, 7, 11].map streamIndex = [0, 1, 2]) ∧ streamIndex 15 = 3 := by decide

/-- RFC 9000 section 19.3.1: a gap omits two plus Gap packet numbers. -/
example : ackIntervals 10 2 [⟨1, 1⟩] = [(8, 10), (4, 5)] := by decide

/-- RFC 9000 sections 12.4, 16 and 19.3.1, and RFC 9001 section 5.4.2:
reject a truncated varint, nonminimal sender frame type, negative ACK
range and incomplete header-protection sample. -/
example : ¬ VarintEnc 37 (ofHex "40") := by
  unfold VarintEnc
  decide

example : ¬ VarintMinEnc 1 (ofHex "4001") := by
  simp [VarintMinEnc, varintMinLen, ofHex, ofHex.go]

example : AckNegative 0 1 [] := by
  unfold AckNegative ackIntervals ackFollowing
  decide

example : ¬ SampleComplete 1 (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5b") := by
  unfold SampleComplete hpSampleLen
  decide

end QuicSpec
