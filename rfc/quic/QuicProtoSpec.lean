import WirePrelude
import SerialArithmetic
import WireVarint
import QuicProtoSpec.Version
import QuicProtoSpec.Types

/-
# QUIC wire format: a specification written from the RFCs

## MUST and MUST NOT coverage

Rows enumerate the mandatory rules in the scope below. Names are in
`QuicSpec` unless qualified; alternatives permitted by an RFC remain alternatives. State rules
live in `QuicPacketEngineSpec` and `QuicPathEngineSpec` in the connection package.
Cryptographic source security remains the external obligation described below;
rows that rely on it say "assumed external contract" and name the source.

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
| 9000 5.1 | Uncorrelated issued connection IDs; no duplicate issuance | No duplicate issuance: `FrameSendOk`. Uncorrelated: assumed external contract on the source `SendCtx.cidSource`, not stated in Lean; stated: a newly issued ID is `SendCtx.cidSource` of its sequence number, by `FrameSendOk` |
| 9000 5.1 | Concurrent zero-ID connections cannot share the same local tuple without excluding migration and reuse | `QuicEndpointSpec.Fresh`, `QuicEndpointSpec.ConfigValid` |
| 9000 5.1.1 | Increment each new ID sequence by one; respect peer active-ID limit | `FrameSendOk`, `ownActiveAfter` |
| 9000 5.1.1 | Accept every unretired issued ID; close on excessive active peer IDs | `RecvConnOk`, `FrameViolation.ncidOverLimit` |
| 9000 5.1.2 | Stop using and retire IDs below the increased cutoff; never forget without retirement | `RecvState.advanceFrame`, `ResponseDue`, `FrameResponsesOk`, `DcidSendOk` |
| 9000 5.2.1; 9369 4.1 | Discard wrong versions, except compatible original-version Initial and zero-RTT | `MustDiscardHeader`, `KeyGenAllowed` |
| 9000 5.2.2 | Drop undersized unsupported-version datagrams and other unmatched server packets | `UnsupportedRecvAllowed`, `UnmatchedRecvAllowed` |
| 9000 6.1 | Never answer Version Negotiation with Version Negotiation | `VnSendOk` |
| 8999 6 | Ignore a Version Negotiation packet with no Supported Version field or a truncated one | `VnMustDiscard` (empty list), `VnRecvAllowed` (no `VnDecode` reading), `vn_without_versions_discarded` |
| 9000 6.2 | Discard VN after processed traffic or containing selected version; otherwise abandon for a single-version client | `VnMustDiscard`, `VnRecvAllowed` |
| 9000 7.2 | First client destination ID at least eight bytes; retain it until first Initial or Retry | `DcidSendOk`, `PacketSendCtx.advance` |
| 9000 7.4.1 | 0-RTT frames use only the remembered limits; a server that accepts 0-RTT lowers none of them and rejects 0-RTT when it cannot restore them; seven parameters are never taken from an earlier connection | `ZeroRttLimits`, `ZeroRttSendCtxOk`, `ZeroRttLimitsKept`, `ZeroRttAcceptOk`, `HandshakeOnlyParameters`, `HandshakeOnlyParametersOk` |
| 9000 7.4.1, 17.2.3 | A server may treat 0-RTT past a remembered limit as an error of the limit's type, or as PROTOCOL_VIOLATION (SHOULD, MAY) | `ZeroRttExceeds`, `FrameViolation.zeroRttOverRemembered`, `FrameViolation.zeroRttUpdatedParameters` |
| 9000 7.2 | Change destination ID only for the first Initial or Retry, then use peer-issued IDs | `DcidSendOk`, `CoalescedIdentityProgress` |
| 9000 7.2 | Reject subsequent long headers with changed handshake source ID | `MustDiscardHeader`, `CoalescedIdentityProgress` |
| 9000 8, 8.1 | Unvalidated-address output at most three times attributed datagram bytes, including discarded packets | `AmpAllows`, `DatagramSendCtx.bytesReceived`, `DatagramSendOk` |
| 9000 8.2.1 | Unpredictable challenge data; expand to twelve hundred bytes unless amplification forbids it | Expansion: `DatagramSendOk`. Unpredictable: assumed external contract on the source `SendCtx.challengeSource`, not stated in Lean; stated: every PATH_CHALLENGE carries the next output of `SendCtx.challengeSource`, by `FrameSendOk` |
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
| 9000 10.3.1 | Check only used and unretired IDs; compare without leaking token values | Only used and unretired IDs: `RecvConn.resetTokens`, `TailIsResetToken`. Comparison without leaking token values: `SideChannelFree` (`ProtectionCost.tokenCompare`); at the endpoint `QuicEndpointSpec.Crypto.equalBlind` |
| 9000 10.3.2 | Unguessable reset tokens; no token shared across IDs | No token shared across IDs: `FrameSendOk`. Unguessable: assumed external contract on the source `SendCtx.resetTokenSource`, not stated in Lean; stated: a newly issued token is `SendCtx.resetTokenSource` of its sequence number and ID, by `FrameSendOk` |
| 9000 10.3.3 | Reset strictly shrinks unless retained state prevents loops | `StatelessResetSendOk` |
| 9000 12.2 | Never coalesce different destination IDs | `DatagramSendOk` |
| 9000 12.2 | Process coalesced packets individually, continuing after decryption failure | `CoalescedChecks`, `CoalescedRecvAllowed` |
| 9000 12.3 | Increase packet numbers without reuse; stop silently at exhaustion, with no packet numbered 2^62-1 | `PnSequenceOk`, `PnIncreasing`, `PacketSendOk`, `RecvOutcomeExact` |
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
| 9000 17.2.3; 9001 5.6 | New packet numbers after zero-RTT loss; never send zero-RTT after installing one-RTT keys or after processing a one-RTT packet | `PacketSendOk` (`PacketSendCtx.oneRttKeysInstalled`, `PacketSendCtx.processedOneRtt`), `PnSequenceOk` |
| 9000 17.2.4 | Handshake packets contain only permitted frames | `FrameViolation.notPermitted`, `FrameSendOk` |
| 9000 17.2.5.1 | At most one Retry per datagram; use original version and client source ID as destination | `ResponsesToDatagramOk`, `RetrySendOk` |
| 9000 17.2.5.2 | Discard Retry after processed traffic, second Retry, original-ID source, invalid tag or empty token; ignore unused bits | `MustDiscardHeader`, `RetryAccepted`, `RetryTagValid` |
| 9000 17.2.5.3 | Preserve client source ID, handshake message and all number spaces after Retry | `InitialAfterRetryOk`, `PnResetAfterRetry`, `RecvOutcomeExact` |
| 9000 17.4 | Unsupported or administratively disabled spin stays disabled; disable a random fraction of at least one in sixteen | `SpinPolicyOk`, `SpinUseAllowed` |
| 9000 17.4 | Ignore incoming spin when disabled | `SpinBitOk` |
| 9000 18 | Transport parameters are a sequence of identifier, length and value; the sequence has one reading | `TransportParameterEnc`, `TransportParametersEnc`, `transport_parameters_unique` |
| 9000 18.2 | Integer parameters are one varint; preferred_address has the Figure 22 layout; an all-zero family is not offered | `IntegerValue`, `integer_value_unique`, `PreferredAddressEnc`, `PreferredAddress.offered`; checks: `QuicConnSpec.ParametersDecode`, `QuicConnSpec.ParameterValues` |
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
| 9001 5.1, 5.2, 6.1; 9369 3.3 | Keys come from the level's secret by HKDF-Expand-Label with the "quic key", "quic iv", "quic hp" and "quic ku" labels; Initial secrets from the version's salt and the client's first Destination Connection ID with SHA-256, even where TLS 1.3 is not offered | `QuicSpec.KeySchedule.LevelKeysOk`, `QuicSpec.KeySchedule.InitialKeysOk`, `QuicSpec.KeySchedule.OneRttKeysOk` (QuicKeySchedule.lean in the connection package) |
| 9001 5.4, 5.4.1 | Apply header protection after payload protection with the cipher's key and prescribed bit mask | `HpProtected`, `hpMask`, `hpApply`, `hpRemove` |
| 9001 5.4.2 | Sample sixteen bytes at number offset plus four; discard incomplete sample | `hpSample`, `SampleComplete`, `RecvOutcomeExact` |
| 9001 6.3, 9.5; 9000 10.3.1 | No timing or other side channel says which stage of opening a packet failed, whether the Key Phase bit was valid, what a sent packet's number or its encoded size is, or what a reset token's value is | `SideChannelFree`, `ProtectionCost`, `OpeningFails`, `key_phase_cost_same`: a contract on the measure the implementation supplies for its packet protection code |
| 9001 5.5 | Discard unauthenticatable packets, including apparent key updates; higher numbers cannot use older generations | `AuthFails`, `KeyGenAllowed`, `RecvOutcomeExact` |
| 9001 5.6 | Server never sends zero-RTT; client never decrypts it | `PacketSendOk`, `MustDiscardHeader` |
| 9001 5.7 | Never decrypt one-RTT before TLS completion | `KeyGenAllowed` |
| 9001 6 | Never send TLS KeyUpdate; received complete message is CRYPTO_ERROR with unexpected_message | `FrameSendOk`, `FrameViolation.tlsKeyUpdate`, `TlsMsgWhole` |
| 9001 6.1 | No update before confirmation or before ACK of current phase; retain old keys until new-key success | `OneRttGenOk`, `RecvConnOk` |
| 9001 6.2 | Match send generation to successfully received new generation before acknowledging it | `OneRttGenOk`, `FrameSendOk` |
| 9001 6.3 | Hold current and next receive keys and try eligible generations | `RecvConnOk`, `MustTryGen` |
| 9001 6.4 | Increasing numbers use same or newer keys; old keys after newer lower-number success are KEY_UPDATE_ERROR | `PacketSendOk`, `OldKeysAfterNew`, `RecvOutcomeExact` |
| 9001 6.6 | Count sends per key, stop spent keys and update before exceeding confidentiality limit | `KeySendState`, `ConfWithin`, `PacketSendOk` |
| 9001 6.6 | Stop unusable connection; count failed authentication across keys and immediately close on integrity excess | `IntegWithin`, `IntegrityCrossed`, `RecvOutcomeExact` |
| 9001 Appendix B | Larger usage limits require packets bounded to two to the eleventh bytes | `SmallPacketOk`, `DatagramSendOk` |
| 9368 2.1, 4 | Clients never send VN; servers ignore VN; client discards VN containing original version or following acted-on VN | `VnSendOk`, `VnMustDiscard`, `VnRecvAllowed` |
| 9368 2.2, 2.3 | Only explicitly compatible, supported and advertised version can be selected | `VersionSelectionOk` |
| 9368 3 | Client includes chosen version in authenticated available versions | `VersionInformationParsed`, `VersionInformationExchangeOk` |
| 9368 4 | Parse both peers' information, at either role and whatever the endpoint itself sent; reject malformed length, any zero version, or client chosen version absent from available list | `VersionInformationParsed`, `VersionInformationViolation.malformed`, `VersionInformationExchangeOk` |
| 9368 4 | Server checks client's original chosen version; client checks negotiated version was offered | `VersionInformationViolation`, `VersionSelectionOk` |
| 9368 4, 8 | After acted-on VN require server information and validate available list against original selection; legacy substitution only for version one | `EffectiveVersionInformation`, `VersionInformationViolation`, `VersionInformationAcceptAllowed` |
| 9369 3 | Version two retains version-one requirements except the specified wire and crypto constants | `Version.wire`, `LongType.bits`, `initialSalt`, `retryKey`, `retryNonce`, `labelKey`, `labelIv`, `labelHp`, `labelKu` |
| 9369 4 | Version-two endpoints send, process and validate version information | `VersionInformationSendOk`, `VersionInformationExchangeOk` |
| 9369 4.1 | Retry and its continuation keep original version; server CRYPTO uses negotiated version | `RetrySendOk`, `InitialAfterRetryOk`, `PacketSendOk` |
| 9369 4.1 | Retain original Initial receive keys until negotiated Handshake succeeds; Handshake and one-RTT use negotiated version and others are dropped | `RecvConnOk`, `MustDiscardHeader`, `PacketKeysOk`, `KeyGenAllowed` |
| 9369 4.1 | Zero-RTT stays in original version | `PacketKeysOk`, `KeyGenAllowed` |
| 9369 5 | Validate originating version of address tokens and never reuse across versions | `ServerTokenAcceptOk`, `PacketSendOk` |

Rules the RFCs state with SHOULD, SHOULD NOT or RECOMMENDED, on what a
sender does. An endpoint that does not follow one is still within the rows
above. An engine spec that takes one as required states it over its own state.

| RFC section | Recommended rule | Definition |
| --- | --- | --- |
| 9000 3.5 | Send STOP_SENDING when the application aborts reading a stream in Recv or Size Known | `AbortReadingDue` |
| 9000 5.1.2 | No new Retire Prior To before the peer retired every ID under the previous one | `RetirePriorToUpdateOk` |
| 9000 8.2.1 | One PATH_CHALLENGE in a packet; probe a new path no more often than an Initial would be sent | `OnePathChallenge`, `PathProbeSpacingOk` |
| 9000 10.3 | Every packet at least 22 bytes longer than the shortest connection ID asked of the peer; a Stateless Reset for a trigger of 43 bytes or fewer is one byte shorter than it | `ResetCoverSizeOk`, `StatelessResetShortTriggerOk`, `StatelessResetSendRecommended`, `short_trigger_gets_no_reset` |
| 9000 12.2 | One packet of each type in a datagram | `OnePacketPerLevel` |
| 9000 17.2.3 | Resend 0-RTT data after a new Initial | `ZeroRttResent` |
| 9001 4 | Packets of different types go in one datagram when they can | `CoalescesWhenPossible` |
| 9001 4.1.4 | Buffer a packet whose keys TLS has yet to provide | `BufferWhileKeysComing`, `WirePacketType` |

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
  versions), 7.2 (connection IDs of the first packets), 8 (the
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

The wire and engine modules are independent of any implementation. They state:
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

Covered across those modules: every packet type of versions 1 and 2 (Version Negotiation, Initial,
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
* TLS extension contents other than quic_transport_parameters. The
  transport-parameter sequence of RFC 9000 section 18 and the value of each
  parameter of section 18.2 are stated (`TransportParametersEnc`,
  `IntegerValue`, `PreferredAddressEnc`), and so are the version_information
  payload and its validation, which RFC 9369 section 4 requires. Where the
  packet and frame rules use a parameter's value (ack_delay_exponent,
  active_connection_id_limit, stream and flow control limits,
  stateless_reset_token), it is a parameter here. RFC 9000 section 7.4's
  "MUST NOT send a parameter more than once" and its duplicate-receipt error
  are stated on the decoded identifier list by the connection spec
  (engines/quic-conn): `ParameterValues` (`identifiers.Nodup`), a premise of
  `Step.configure`, and `Step.badParameters`.
* The AEAD algorithms, AES, ChaCha20 and HKDF: cryptographic primitives
  defined by FIPS 197, RFC 8439, RFC 5869 and NIST SP 800-38D. They are
  parameters here. The key schedule of RFC 9001 5.1, 5.2 and 6.1 is stated
  over them in the connection package (`QuicSpec.KeySchedule.LevelKeysOk`,
  `InitialKeysOk`, `OneRttKeysOk`, QuicKeySchedule.lean), which says which
  keys the `HpKeys` and `AeadOpen` parameters of the packet rules are.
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

/-- The same octets as the shared prelude's `Wire.Bytes`. -/
def toWire (bs : Bytes) : Wire.Bytes := bs.map (fun b => ⟨b.toBitVec⟩)

/-- Big-endian value of a byte string (RFC 9000 section 17: "All numeric
values are encoded in network byte order"). -/
def beNat (bs : Bytes) : Nat := Wire.beNat (toWire bs)

/-- The `k`-byte big-endian encoding of `n` modulo `256^k` (exact when the
value is below `256^k`; callers state that bound). -/
def beBytes (k n : Nat) : Bytes := (Wire.beBytes k n).map (fun b => ⟨b.bv⟩)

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

/-! ## Variable-length integers (RFC 9000 section 16)

The integer is the shared one in `WireVarint` (`Wire.Varint`), which HTTP/3
uses too. Its definitions there are the ones that were here;
`QuicVarintEquivalence` proves each equal to its earlier text. -/

/-- Largest value a varint carries: 2^62-1 (section 16, Table 4). -/
abbrev varintMax : Nat := Wire.Varint.max

/-- Section 16: `bs` is a varint encoding of `v`. The two most significant
bits of the first byte are the base-2 logarithm `k` of the length
`2^k` (1, 2, 4 or 8 bytes); the value is the remaining `8*2^k - 2` bits in
network byte order. Values need not use the shortest length (section 16:
"Values do not need to be encoded on the minimum number of bytes"). -/
abbrev VarintEnc (v : Nat) (bs : Bytes) : Prop := Wire.Varint.Encodes v bs

/-- Section 16, Table 4: the shortest length that holds `v`. -/
abbrev varintMinLen (v : Nat) : Nat := Wire.Varint.minWidth v

/-- Shortest encoding; required for the Frame Type field (12.4). This is a
rule of the Frame Type field, not of the integer, so it stays here. -/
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


/-! ## Roles, streams, packet types -/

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

/-- The encoding of a frame sequence, as a sender writes it. -/
inductive FramesEnc : List Frame → Bytes → Prop
  | nil : FramesEnc [] []
  | cons {f fs enc rest} : FrameEnc (fs = []) f enc → FramesEnc fs rest →
      FramesEnc (f :: fs) (enc ++ rest)


/-! ## Versions (RFC 9000 17.2, RFC 9369 3.1, 3.2) -/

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

/-- RFC 9000 17.2.5, Figure 18: a Retry packet up to its Retry Integrity Tag:
Header Form and Fixed Bit 1, Long Packet Type, Unused (4), Version, the
connection ID lengths and IDs, then the Retry Token. RFC 9001 5.8 puts these
bytes after the original Destination Connection ID in the Retry
Pseudo-Packet. -/
def retryWithoutTag (v : Version) (unused : Nat) (dcid scid token : Bytes) : Bytes :=
  [UInt8.ofNat (0xC0 + 16 * LongType.bits v .retry + unused)] ++ beBytes 4 v.wire ++
    [UInt8.ofNat dcid.length] ++ dcid ++ [UInt8.ofNat scid.length] ++ scid ++ token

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
  | .chacha20 => P.chacha20 hpKey (Wire.leNat (toWire (sample.take 4))) (sample.drop 4) [0, 0, 0, 0, 0]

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

/-- 17.1 and A.3: Figure 47's recovered packet number, before the separate
packet-number range check. The overflow guard suppresses adding a window;
it does not subtract a window from an already out-of-range candidate.
`expected` is the largest successfully processed packet number plus one.
This is the shared sample reconstruction `SerialArithmetic.Quic.appendixCandidate`
(core/verification/serial-spec); `QuicSpec.PnEquivalence.pnDecode_eq` proves it
is the Figure 47 inequalities this spec stated before. -/
def PnDecode (expected pnLen truncated full : Nat) : Prop :=
  full = SerialArithmetic.Quic.appendixCandidate expected pnLen truncated

/-- A.3 example: largest 0xa82f30ea, 16-bit value 0x9b32 decodes to
0xa82f9b32. -/
example : PnDecode (0xa82f30ea + 1) 2 0x9b32 0xa82f9b32 := by unfold PnDecode; decide

-- At exhaustion the raw candidate is rejected by the range check, rather
-- than reinterpreted as an old packet one window below it.
example : PnDecode (2 ^ 62) 1 0 (2 ^ 62) := by unfold PnDecode; decide
example : ¬ PnDecode (2 ^ 62) 1 0 (2 ^ 62 - 256) := by unfold PnDecode; decide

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
Destination Connection ID, then the Retry packet without its tag
(`retryWithoutTag`). -/
def retryPseudoPacket (odcid untagged : Bytes) : Bytes :=
  [UInt8.ofNat odcid.length] ++ odcid ++ untagged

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

/-- The versions a server supports, as a set of wire values: version 1
and/or version 2. -/
def VersionSupported (supported : Version → Prop) (ver : Nat) : Prop :=
  ∃ v, Version.ofWire? ver = some v ∧ supported v

/-- RFC 9000 15: "Versions that follow the pattern 0x?a?a?a?a are reserved
for use in forcing version negotiation to be exercised -- that is, any
version number where the low four bits of all bytes is 1010 (in binary)." -/
def ReservedVersion (ver : Nat) : Prop :=
  ver < 2 ^ 32 ∧ ∀ i, i < 4 → (ver / 256 ^ i) % 16 = 10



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


/-! ## Version Negotiation at the client (RFC 9000 6.2, 17.2.1) -/

/-- 17.2.1: a client reads a Version Negotiation packet (Version 0) whatever
the Unused bits and Fixed Bit hold. The remainder must be whole 32-bit
versions; RFC 9000 names no handling for a remainder that is not, so such a
packet is not a valid Version Negotiation packet. -/
def VnDecode (wire : Bytes) (p : Packet) : Prop :=
  IsLong wire ∧ longVersion wire = 0 ∧ PacketImage 0 p wire 0


/-! ## Stateless Reset (RFC 9000 10.3) -/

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


/-! RFC 9368 sections 3 and 4: the payload is just consecutive 32-bit
values. A server may omit its chosen version from an empty Available list;
a client may not omit its chosen version. Zero is never a usable version. -/

example : VersionInformationParsed .client ⟨1, [1, 0x6b3343cf]⟩
    (ofHex "00000001000000016b3343cf") := by
  simp [VersionInformationParsed, VersionInformationEnc]; decide

example : VersionInformationParsed .server ⟨0x6b3343cf, []⟩
    (ofHex "6b3343cf") := by
  simp [VersionInformationParsed, VersionInformationEnc]; decide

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
  simp [VersionInformationParsed, VersionInformationEnc]; decide

/-! ## Transport parameters (RFC 9000 section 18)

"The extension_data field of the quic_transport_parameters extension defined
in [QUIC-TLS] contains the QUIC transport parameters. They are encoded as a
sequence of transport parameters" (section 18; RFC 9001 section 8.2). This
section states that sequence and the value of each parameter section 18.2
defines. The limits on the values ("Values below 1200 are invalid", the
server-only parameters, and the rest) and the defaults of absent parameters
are the connection's checks (`QuicConnSpec.ParameterValues`,
`QuicConnSpec.ParametersDecode`). Section 18.1: parameters with other
identifiers, reserved ones included, "have no semantics and can carry
arbitrary values". -/

/-- Section 18, Figure 21: "Transport Parameter { Transport Parameter ID (i),
Transport Parameter Length (i), Transport Parameter Value (..) }". "The
Transport Parameter Length field contains the length of the Transport
Parameter Value field in bytes." Both integers are varints of any valid
length (section 16). -/
def TransportParameterEnc (id : Nat) (value : Bytes) (bs : Bytes) : Prop :=
  ∃ h, VarintsEnc [id, value.length] h ∧ bs = h ++ value

/-- Section 18, Figure 20: "Transport Parameters { Transport Parameter (..)
..., }": the parameters in their order, and nothing after the last. -/
inductive TransportParametersEnc : List (Nat × Bytes) → Bytes → Prop
  | nil : TransportParametersEnc [] []
  | cons {id : Nat} {value b : Bytes} {ps : List (Nat × Bytes)} {bs : Bytes} :
      TransportParameterEnc id value b → TransportParametersEnc ps bs →
      TransportParametersEnc ((id, value) :: ps) (b ++ bs)

/-- Section 18.2: "Those transport parameters that are identified as integers
use a variable-length integer encoding": the value is one varint, of any
valid length, and nothing else. -/
def IntegerValue (v : Nat) (value : Bytes) : Prop := VarintEnc v value

/-- Section 18.2, Figure 22: the fields of preferred_address. -/
structure PreferredAddress where
  ipv4 : Bytes
  ipv4Port : Nat
  ipv6 : Bytes
  ipv6Port : Nat
  connectionId : Bytes
  resetToken : Bytes
  deriving DecidableEq

/-- Section 18.2, Figure 22: "IPv4 Address (32), IPv4 Port (16), IPv6
Address (128), IPv6 Port (16), Connection ID Length (8), Connection ID (..),
Stateless Reset Token (128)", in network byte order. -/
def PreferredAddressEnc (a : PreferredAddress) (value : Bytes) : Prop :=
  a.ipv4.length = 4 ∧ a.ipv4Port < 2 ^ 16 ∧ a.ipv6.length = 16 ∧ a.ipv6Port < 2 ^ 16 ∧
  a.connectionId.length < 2 ^ 8 ∧ a.resetToken.length = 16 ∧
  value = a.ipv4 ++ beBytes 2 a.ipv4Port ++ a.ipv6 ++ beBytes 2 a.ipv6Port ++
    [UInt8.ofNat a.connectionId.length] ++ a.connectionId ++ a.resetToken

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

/-- Section 16: a varint is never empty. -/
theorem varint_nonempty {v : Nat} {bs : Bytes} (h : VarintEnc v bs) : 0 < bs.length := by
  obtain ⟨k, length, _, _⟩ := h
  rw [length]
  exact Nat.two_pow_pos k.val

/-- Section 16: a varint at the front of a byte string reads back as its
value, whatever follows it. Two encodings at the front of the same bytes are
the same encoding of the same value. -/
theorem varint_front {v v' : Nat} {b b' r r' : Bytes} (h : VarintEnc v b) (h' : VarintEnc v' b')
    (same : b ++ r = b' ++ r') : v = v' ∧ b = b' ∧ r = r' := by
  have d := Wire.Varint.encodes_decode h r
  rw [same, Wire.Varint.encodes_decode h' r'] at d
  obtain ⟨values, rests⟩ := Prod.mk.inj (Option.some.inj d)
  subst values rests
  exact ⟨rfl, List.append_cancel_right same, rfl⟩

/-- Section 18.2: an integer value has one meaning. -/
theorem integer_value_unique {v v' : Nat} {value : Bytes} (h : IntegerValue v value)
    (h' : IntegerValue v' value) : v = v' :=
  (varint_front (r := []) (r' := []) h h' rfl).1

/-- Section 18: a parameter is never empty (its identifier is a varint). -/
theorem parameter_nonempty {id : Nat} {value b : Bytes} (h : TransportParameterEnc id value b) :
    0 < b.length := by
  obtain ⟨hd, enc, rfl⟩ := h
  cases enc with
  | cons first _ =>
    have := varint_nonempty first
    simp only [List.length_append]
    omega

/-- Section 18, Figure 21: the identifier and the Length field at the front
fix the parameter, and with it the bytes that follow. -/
theorem parameter_front {id id' : Nat} {value value' b b' r r' : Bytes}
    (h : TransportParameterEnc id value b) (h' : TransportParameterEnc id' value' b')
    (same : b ++ r = b' ++ r') : id = id' ∧ value = value' ∧ r = r' := by
  obtain ⟨hd, enc, rfl⟩ := h
  obtain ⟨hd', enc', rfl⟩ := h'
  cases enc with
  | cons first rest =>
    cases rest with
    | cons length done =>
      cases done
      cases enc' with
      | cons first' rest' =>
        cases rest' with
        | cons length' done' =>
          cases done'
          simp only [List.append_nil, List.append_assoc] at same
          obtain ⟨ids, -, afterId⟩ := varint_front first first' same
          obtain ⟨lengths, -, afterLength⟩ := varint_front length length' afterId
          obtain ⟨values, rests⟩ := List.append_inj afterLength lengths
          exact ⟨ids, values, rests⟩

/-- Section 18, Figures 20 and 21: the extension_data of
quic_transport_parameters has one reading as a parameter sequence. -/
theorem transport_parameters_unique {ps qs : List (Nat × Bytes)} {bs : Bytes}
    (h : TransportParametersEnc ps bs) (h' : TransportParametersEnc qs bs) : ps = qs := by
  induction h generalizing qs with
  | nil =>
    generalize e : ([] : Bytes) = x at h'
    cases h' with
    | nil => rfl
    | cons first _ =>
      have := congrArg List.length e
      have := parameter_nonempty first
      simp only [List.length_nil, List.length_append] at *
      omega
  | @cons _ _ b _ bs0 first _ ih =>
    generalize e : b ++ bs0 = x at h'
    cases h' with
    | nil =>
      have := congrArg List.length e
      have := parameter_nonempty first
      simp only [List.length_nil, List.length_append] at *
      omega
    | cons first' rest' =>
      obtain ⟨rfl, rfl, rests⟩ := parameter_front first first' e
      subst rests
      rw [ih rest']

/-! Section 18: initial_max_data (0x04) of 1000 in a two-byte varint, then
initial_source_connection_id (0x0f) of two bytes. The same value with a
byte after its varint is no integer value: the Length must be the varint's. -/

example : TransportParametersEnc [(0x04, ofHex "43e8"), (0x0f, ofHex "0102")]
    (ofHex "040243e80f020102") := by
  have split : ofHex "040243e80f020102" = (ofHex "0402" ++ ofHex "43e8") ++
      ((ofHex "0f02" ++ ofHex "0102") ++ []) := by decide
  rw [split]
  exact .cons ⟨ofHex "0402", .cons (b := ofHex "04") ⟨0, by decide⟩
      (.cons (b := ofHex "02") ⟨0, by decide⟩ .nil), rfl⟩
    (.cons ⟨ofHex "0f02", .cons (b := ofHex "0f") ⟨0, by decide⟩
      (.cons (b := ofHex "02") ⟨0, by decide⟩ .nil), rfl⟩ .nil)

example : IntegerValue 1000 (ofHex "43e8") := ⟨1, by decide⟩

example : ¬ ∃ v, IntegerValue v (ofHex "43e800") := by
  intro ⟨v, k, length, _⟩
  have widths : ∀ k : Fin 4, (ofHex "43e800").length ≠ 2 ^ k.val := by decide
  exact widths k length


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
    (retryWithoutTag .v1 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")) =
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
    (retryWithoutTag .v2 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")) =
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
  simp [VarintMinEnc, varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag, ofHex, ofHex.go]

example : AckNegative 0 1 [] := by
  unfold AckNegative ackIntervals ackFollowing
  decide

example : ¬ SampleComplete 1 (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5b") := by
  unfold SampleComplete hpSampleLen
  decide

end QuicSpec
