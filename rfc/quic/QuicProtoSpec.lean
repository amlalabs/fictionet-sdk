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
live in `QuicPacketRules.lean` and `QuicPathValidation.lean` beside this file.
Cryptographic source security remains the external obligation described below;
rows that rely on it say "assumed external contract" and name the source.

| RFC section | Mandatory obligation | Definition |
| --- | --- | --- |
| 9000 2.1 | Never reuse a stream identifier | `FrameSendOk`, `RecvState.advance`; stream lifetime: `QuicSpec.Streams.SendStep`, `QuicSpec.Streams.RecvStep` (QuicStreams.lean) |
| 9000 2.2 | Offer ordered byte-stream delivery and buffer out-of-order bytes | `QuicSpec.Streams.OrderedDelivery`, `QuicSpec.Streams.DeliveryAvailable`, `QuicSpec.Streams.OutOfOrderBuffered` (QuicStreams.lean) |
| 9000 2.2 | Preserve bytes at repeated offsets; stay within peer credit | `FrameSendOk` |
| 9000 3.2 | Create lower streams of the same type first | `RecvState.advance`, `RecvState.advanceFrame` |
| 9000 3.3 | No sends from terminal sender states; no STREAM or STREAM_DATA_BLOCKED after reset | `FrameSendOk` |
| 9000 3.5 | Answer STOP_SENDING in Ready or Send with RESET_STREAM | `ResponseDue`, `FrameResponsesOk` |
| 9000 4.1 | Never exceed connection or stream credit; close on excess | `FrameSendOk`, `FrameViolation.streamOverStreamLimit`, `FrameViolation.streamOverConnLimit`, `FrameViolation.resetOverStreamLimit`, `FrameViolation.resetOverConnLimit` |
| 9000 4.1, 4.6 | Ignore non-increasing MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS | `peerLimitAfter`, `RecvState.advanceFrame` |
| 9000 4.2, 4.6 | Never wait for BLOCKED frames before extending credit | `QuicSpec.Streams.NoWaitForBlocked` (QuicStreams.lean) |
| 9000 4.4 | Preserve opposite direction's flow-control state after reset | `RecvState.advanceFrame`; stream lifetime: `QuicSpec.Streams.BidiStep` (QuicStreams.lean) |
| 9000 4.5 | Account final sizes at connection level; never send beyond final size | `RecvState.advanceFrame`, `SendState.advance`, `FrameSendOk` |
| 9000 4.6 | Stream counts at most two to the sixtieth; never exceed advertised count; close on excess | `FrameSendOk`, `FrameViolation.maxStreamsTooBig`, `FrameViolation.overStreamLimit` |
| 9000 5.1 | Uncorrelated issued connection IDs; no duplicate issuance | No duplicate issuance: `FrameSendOk`. Uncorrelated: assumed external contract on the source `SendCtx.cidSource`, not stated in Lean; stated: a newly issued ID is `SendCtx.cidSource` of its sequence number, by `FrameSendOk` |
| 9000 5.1 | Concurrent zero-ID connections cannot share the same local tuple without excluding migration and reuse | `QuicSpec.Endpoint.ZeroLengthAddressOk` (QuicEndpoint.lean) |
| 9000 5.1.1 | Increment each new ID sequence by one; respect peer active-ID limit | `FrameSendOk`, `ownActiveAfter` |
| 9000 5.1.1 | Accept every unretired issued ID; close on excessive active peer IDs | `RecvConnOk`, `FrameViolation.ncidOverLimit` |
| 9000 5.1.2 | Stop using and retire IDs below the increased cutoff; never forget without retirement | `RecvState.advanceFrame`, `ResponseDue`, `FrameResponsesOk`, `DcidSendOk` |
| 9000 5.2.1; 9369 4.1 | Discard wrong versions, except compatible original-version Initial and zero-RTT | `MustDiscardHeader`, `KeyGenAllowed` |
| 9000 5.2.2 | Drop undersized unsupported-version datagrams and other unmatched server packets | `UnsupportedRecvAllowed`, `UnmatchedRecvAllowed` |
| 9000 6.1 | Never answer Version Negotiation with Version Negotiation | `VnSendOk` |
| 8999 6 | Ignore a Version Negotiation packet with no Supported Version field or a truncated one | `VnMustDiscard` (empty list), `VnRecvAllowed` (no `VnDecode` reading), `vn_without_versions_discarded` |
| 9000 6.2; 9368 2.1 | Discard VN after processed traffic or containing selected version; otherwise abandon for a single-version client, and for a client of several versions abort when no listed version is supported and otherwise select one | `VnMustDiscard`, `VnRecvAllowed`, `VnListsSupported`, `vn_single_version_abandons` |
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
| 9000 8.2.2 | Do not delay PATH_RESPONSE except for congestion control; receiver cannot require response arrival on challenge path | `ResponseDue`, `FrameSendOk`; `PathValidationState.step` |
| 9000 8.2.2 | Expand response datagrams unless amplification forbids expansion; never exceed that allowance | `DatagramSendOk`, `AmpAllows` |
| 9000 8.2.3 | Match the actual challenge and validate its path even if the response arrives elsewhere | `PathValidationState.step`, `PathMtuRevalidated` |
| 9000 10.2.3 | Confirmed close uses one-RTT; convert early application close to transport close and clear reason | `FrameSendOk`, `Frame.PermittedIn` |
| 9000 10.3, 11 | Use CONNECTION_CLOSE for stateful fatal errors; never reset an associated connection | `StatelessResetSendOk` |
| 9000 10.3 | Reset shorter than three times trigger; discard packets too short to be valid | `StatelessResetSendOk`, `RecvOutcomeExact` |
| 9000 10.3 | Emit short-header reset; recognize reset tokens on either header form | `StatelessResetEnc`, `MustTreatAsReset` |
| 9000 10.3.1 | Compare tokens when first packet is unmatched or cannot decrypt; drain on match and stop sending | `MustTreatAsReset`, `RecvOutcomeExact`, `UnmatchedRecvAllowed` |
| 9000 10.3.1 | Check only used and unretired IDs; compare without leaking token values | Only used and unretired IDs: `RecvConn.resetTokens`, `TailIsResetToken`. Comparison without leaking token values: `SideChannelFree` (`ProtectionCost.tokenCompare`) |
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
| 9000 14, 14.2 | Cease sending on a path whose PMTU cannot carry a 1200-byte datagram, except PMTU probes and packets with CONNECTION_CLOSE | `DatagramSendOk`, `DatagramSendCtx.pmtuTooSmall`, `DatagramSendCtx.maxDatagramSize` |
| 9000 14 | No fragmentation at the IP layer; Don't Fragment set in IPv4 | `IpSendOk` (QuicNoFragment.lean, on the shared SEND request `StackBoundary.IpSend`) |
| 9000 14.2.1 | Ignore ICMP claims below 1200 bytes; never increase the PMTU on ICMP; validation includes addresses, ports and, when possible, connection IDs | `MaxDatagramAfterIcmpOk`, `IcmpValidationOk` (QuicPmtu.lean) |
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
| 9000 18.2 | Integer parameters are one varint; preferred_address has the Figure 22 layout; an all-zero family is not offered | `IntegerValue`, `integer_value_unique`, `PreferredAddressEnc`, `PreferredAddress.offered`; checks: `QuicSpec.Connection.InvalidValue`, `QuicSpec.Connection.ParametersError`, `QuicSpec.Connection.ParametersSendOk` (QuicConnection.lean) |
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
| 9001 4.1.2; 9000 13.3 | The server sends HANDSHAKE_DONE as soon as the handshake is complete, and retransmits it until it is acknowledged | `QuicSpec.Connection.HandshakeDoneSent` (QuicConnection.lean) |
| 9001 5.1, 5.2, 6.1; 9369 3.3 | Keys come from the level's secret by HKDF-Expand-Label with the "quic key", "quic iv", "quic hp" and "quic ku" labels; Initial secrets from the version's salt and the client's first Destination Connection ID with SHA-256, even where TLS 1.3 is not offered | `QuicSpec.KeySchedule.LevelKeysOk`, `QuicSpec.KeySchedule.InitialKeysOk`, `QuicSpec.KeySchedule.OneRttKeysOk` (keys/QuicKeySchedule.lean beside this file) |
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
above.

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
| 9000 14.2.1 | Ignore ICMP messages that fail validation | `IcmpUnvalidatedIgnored` |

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
  retransmissions), 13.4.1 (ECN feedback), 14, 14.1 and 14.2
  (datagram size and the PMTU), 14.2.1 (ICMP messages), 15 (reserved versions), 17.2.5.3 (packet numbers after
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

The modules here are independent of any implementation. They state:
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

The rules above single packets and frames are in the modules beside this
file: QuicConnection.lean (RFC 9000 7.3, 7.4, 7.5, 10.1, 10.2, 13.2.1, 13.2.2,
18.1, 18.2; RFC 9001 4.1.2, 4.9, 6.6; RFC 9368 2.1 to 2.4 and 6),
QuicRecovery.lean (RFC 9002), QuicMigration.lean (RFC 9000 9), QuicStreams.lean
(RFC 9000 2 to 4), QuicEndpoint.lean (RFC 9000 5.1, 5.1.1, 5.1.2, 5.2.2, 5.2.3,
8.1), and tls/QuicTls.lean (RFC 9001 4.2, 4.4, 4.5, 4.6.1, 4.8, 5.3, 8).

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
  are stated on the decoded parameter list in QuicConnection.lean
  (`ParametersSendOk`, `ParametersRecommendedError`).
* The AEAD algorithms, AES, ChaCha20 and HKDF: cryptographic primitives
  defined by FIPS 197, RFC 8439, RFC 5869 and NIST SP 800-38D. They are
  parameters here. The key schedule of RFC 9001 5.1, 5.2 and 6.1 is stated
  over them in keys/QuicKeySchedule.lean beside this file (`QuicSpec.KeySchedule.LevelKeysOk`,
  `InitialKeysOk`, `OneRttKeysOk`), which says which
  keys the `HpKeys` and `AeadOpen` parameters of the packet rules are.
* The contents of the TLS messages carried in CRYPTO frames (RFC 8446 and
  RFC 9001 section 4): they belong to the TLS spec. CRYPTO frames are
  covered as byte streams. The one QUIC rule on those messages, the RFC 9001
  section 6 ban on TLS KeyUpdate messages, is covered: the spec reads only
  the message framing of RFC 8446 section 4 to find message boundaries.
* RFC 9368 sections 2.1 to 2.4 and 6 require connection history for
  handshake conversion, version learning and restart. Those transitions
  are stated in QuicConnection.lean (`IncompatibleNegotiationOk`,
  `Compatible`, `CompatibleNegotiationOk`, `ConvertedFlightValidated`,
  `AlpnRestartOk`). This file owns packet encodings, per-packet version
  validity and authenticated version-information payloads and errors.
* Extension frames (19.21): no extension is in scope, so every type outside
  0x00..0x1e is unknown and is a FRAME_ENCODING_ERROR (12.4).
* Loss recovery and congestion control (RFC 9002): stated in
  QuicRecovery.lean beside this file.
* The contents of TLS session tickets: TLS messages belong to the TLS spec.
  The version a ticket was issued from is a parameter, and the RFC 9369
  section 5 rules on it are stated.
-/

namespace QuicSpec

/-! ## Bytes -/

abbrev Bytes := List UInt8

/-- The same octets as the shared prelude's `Wire.Bytes`. -/
def toWire (bs : Bytes) : Wire.Bytes := bs.map (fun b => ⟨b.toBitVec⟩)

/- RFC 9000 §17, verbatim:

   All numeric values are encoded in network byte order (that is, big
   endian), and all field sizes are in bits.  Hexadecimal notation is
   used for describing the value of fields.
-/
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

/- RFC 9000 §16, verbatim:

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.

          +======+========+=============+=======================+
          | 2MSB | Length | Usable Bits | Range                 |
          +======+========+=============+=======================+
          | 00   | 1      | 6           | 0-63                  |
          +------+--------+-------------+-----------------------+
          | 01   | 2      | 14          | 0-16383               |
          +------+--------+-------------+-----------------------+
          | 10   | 4      | 30          | 0-1073741823          |
          +------+--------+-------------+-----------------------+
          | 11   | 8      | 62          | 0-4611686018427387903 |
          +------+--------+-------------+-----------------------+

                   Table 4: Summary of Integer Encodings
-/
/-- Largest value a varint carries: 2^62-1 (section 16, Table 4). -/
abbrev varintMax : Nat := Wire.Varint.max

/- RFC 9000 §16, verbatim:

   Values do not need to be encoded on the minimum number of bytes
   necessary, with the sole exception of the Frame Type field; see
   Section 12.4.
-/
/-- Section 16: `bs` is a varint encoding of `v`. The two most significant
bits of the first byte are the base-2 logarithm `k` of the length
`2^k` (1, 2, 4 or 8 bytes); the value is the remaining `8*2^k - 2` bits in
network byte order. Values need not use the shortest length (section 16:
"Values do not need to be encoded on the minimum number of bytes"). -/
abbrev VarintEnc (v : Nat) (bs : Bytes) : Prop := Wire.Varint.Encodes v bs

/- RFC 9000 §16, verbatim:

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.

          +======+========+=============+=======================+
          | 2MSB | Length | Usable Bits | Range                 |
          +======+========+=============+=======================+
          | 00   | 1      | 6           | 0-63                  |
          +------+--------+-------------+-----------------------+
          | 01   | 2      | 14          | 0-16383               |
          +------+--------+-------------+-----------------------+
          | 10   | 4      | 30          | 0-1073741823          |
          +------+--------+-------------+-----------------------+
          | 11   | 8      | 62          | 0-4611686018427387903 |
          +------+--------+-------------+-----------------------+

                   Table 4: Summary of Integer Encodings
-/
/-- Section 16, Table 4: the shortest length that holds `v`. -/
abbrev varintMinLen (v : Nat) : Nat := Wire.Varint.minWidth v

/- RFC 9000 §16, verbatim:

   Values do not need to be encoded on the minimum number of bytes
   necessary, with the sole exception of the Frame Type field; see
   Section 12.4.
-/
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
/-- Shortest encoding; required for the Frame Type field (12.4). This is a
rule of the Frame Type field, not of the integer, so it stays here. -/
def VarintMinEnc (v : Nat) (bs : Bytes) : Prop :=
  VarintEnc v bs ∧ bs.length = varintMinLen v

/- RFC 9000 §16, verbatim:

   Values do not need to be encoded on the minimum number of bytes
   necessary, with the sole exception of the Frame Type field; see
   Section 12.4.
-/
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

/- RFC 9000 §20.1, verbatim:

   This section lists the defined QUIC transport error codes that can be
   used in a CONNECTION_CLOSE frame with a type of 0x1c.  These errors
   apply to the entire connection.

   NO_ERROR (0x00):  An endpoint uses this with CONNECTION_CLOSE to
      signal that the connection is being closed abruptly in the absence
      of any error.

   INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
      and cannot continue with the connection.

   CONNECTION_REFUSED (0x02):  The server refused to accept a new
      connection.

   FLOW_CONTROL_ERROR (0x03):  An endpoint received more data than it
      permitted in its advertised data limits; see Section 4.

   STREAM_LIMIT_ERROR (0x04):  An endpoint received a frame for a stream
      identifier that exceeded its advertised stream limit for the
      corresponding stream type.

   STREAM_STATE_ERROR (0x05):  An endpoint received a frame for a stream
      that was not in a state that permitted that frame; see Section 3.

   FINAL_SIZE_ERROR (0x06):  (1) An endpoint received a STREAM frame
      containing data that exceeded the previously established final
      size, (2) an endpoint received a STREAM frame or a RESET_STREAM
      frame containing a final size that was lower than the size of
      stream data that was already received, or (3) an endpoint received
      a STREAM frame or a RESET_STREAM frame containing a different
      final size to the one already established.

   FRAME_ENCODING_ERROR (0x07):  An endpoint received a frame that was
      badly formatted -- for instance, a frame of an unknown type or an
      ACK frame that has more acknowledgment ranges than the remainder
      of the packet could carry.

   TRANSPORT_PARAMETER_ERROR (0x08):  An endpoint received transport
      parameters that were badly formatted, included an invalid value,
      omitted a mandatory transport parameter, included a forbidden
      transport parameter, or were otherwise in error.

   CONNECTION_ID_LIMIT_ERROR (0x09):  The number of connection IDs
      provided by the peer exceeds the advertised
      active_connection_id_limit.

   PROTOCOL_VIOLATION (0x0a):  An endpoint detected an error with
      protocol compliance that was not covered by more specific error
      codes.

   INVALID_TOKEN (0x0b):  A server received a client Initial that
      contained an invalid Token field.

   APPLICATION_ERROR (0x0c):  The application or application protocol
      caused the connection to be closed.

   CRYPTO_BUFFER_EXCEEDED (0x0d):  An endpoint has received more data in
      CRYPTO frames than it can buffer.

   KEY_UPDATE_ERROR (0x0e):  An endpoint detected errors in performing
      key updates; see Section 6 of [QUIC-TLS].

   AEAD_LIMIT_REACHED (0x0f):  An endpoint has reached the
      confidentiality or integrity limit for the AEAD algorithm used by
      the given connection.

   NO_VIABLE_PATH (0x10):  An endpoint has determined that the network
      path is incapable of supporting QUIC.  An endpoint is unlikely to
      receive a CONNECTION_CLOSE frame carrying this code except when
      the path does not support a large enough MTU.

   CRYPTO_ERROR (0x0100-0x01ff):  The cryptographic handshake failed.  A
      range of 256 values is reserved for carrying error codes specific
      to the cryptographic handshake that is used.  Codes for errors
      occurring when TLS is used for the cryptographic handshake are
      described in Section 4.8 of [QUIC-TLS].
-/
/- RFC 9368 §10.2, verbatim:

   IANA has registered the following value in the "QUIC Transport Error
   Codes" registry maintained at <https://www.iana.org/assignments/
   quic>.

   Value:  0x11
   Code:  VERSION_NEGOTIATION_ERROR
   Description:  Error negotiating version
   Status:  permanent
   Specification:  RFC 9368
-/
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

/- RFC 9000 §20.1, verbatim:

   NO_ERROR (0x00):  An endpoint uses this with CONNECTION_CLOSE to
      signal that the connection is being closed abruptly in the absence
      of any error.

   INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
      and cannot continue with the connection.

   CONNECTION_REFUSED (0x02):  The server refused to accept a new
      connection.

   FLOW_CONTROL_ERROR (0x03):  An endpoint received more data than it
      permitted in its advertised data limits; see Section 4.

   STREAM_LIMIT_ERROR (0x04):  An endpoint received a frame for a stream
      identifier that exceeded its advertised stream limit for the
      corresponding stream type.

   STREAM_STATE_ERROR (0x05):  An endpoint received a frame for a stream
      that was not in a state that permitted that frame; see Section 3.

   FINAL_SIZE_ERROR (0x06):  (1) An endpoint received a STREAM frame
      containing data that exceeded the previously established final
      size, (2) an endpoint received a STREAM frame or a RESET_STREAM
      frame containing a final size that was lower than the size of
      stream data that was already received, or (3) an endpoint received
      a STREAM frame or a RESET_STREAM frame containing a different
      final size to the one already established.

   FRAME_ENCODING_ERROR (0x07):  An endpoint received a frame that was
      badly formatted -- for instance, a frame of an unknown type or an
      ACK frame that has more acknowledgment ranges than the remainder
      of the packet could carry.

   TRANSPORT_PARAMETER_ERROR (0x08):  An endpoint received transport
      parameters that were badly formatted, included an invalid value,
      omitted a mandatory transport parameter, included a forbidden
      transport parameter, or were otherwise in error.

   CONNECTION_ID_LIMIT_ERROR (0x09):  The number of connection IDs
      provided by the peer exceeds the advertised
      active_connection_id_limit.

   PROTOCOL_VIOLATION (0x0a):  An endpoint detected an error with
      protocol compliance that was not covered by more specific error
      codes.

   INVALID_TOKEN (0x0b):  A server received a client Initial that
      contained an invalid Token field.

   APPLICATION_ERROR (0x0c):  The application or application protocol
      caused the connection to be closed.

   CRYPTO_BUFFER_EXCEEDED (0x0d):  An endpoint has received more data in
      CRYPTO frames than it can buffer.

   KEY_UPDATE_ERROR (0x0e):  An endpoint detected errors in performing
      key updates; see Section 6 of [QUIC-TLS].

   AEAD_LIMIT_REACHED (0x0f):  An endpoint has reached the
      confidentiality or integrity limit for the AEAD algorithm used by
      the given connection.

   NO_VIABLE_PATH (0x10):  An endpoint has determined that the network
      path is incapable of supporting QUIC.  An endpoint is unlikely to
      receive a CONNECTION_CLOSE frame carrying this code except when
      the path does not support a large enough MTU.

   CRYPTO_ERROR (0x0100-0x01ff):  The cryptographic handshake failed.  A
      range of 256 values is reserved for carrying error codes specific
      to the cryptographic handshake that is used.  Codes for errors
      occurring when TLS is used for the cryptographic handshake are
      described in Section 4.8 of [QUIC-TLS].
-/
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

/- RFC 9000 §20.1, verbatim:

   This section lists the defined QUIC transport error codes that can be
   used in a CONNECTION_CLOSE frame with a type of 0x1c.  These errors
   apply to the entire connection.

   CRYPTO_ERROR (0x0100-0x01ff):  The cryptographic handshake failed.  A
      range of 256 values is reserved for carrying error codes specific
      to the cryptographic handshake that is used.  Codes for errors
      occurring when TLS is used for the cryptographic handshake are
      described in Section 4.8 of [QUIC-TLS].
-/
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
/-- RFC 9000 section 11 permits generic connection errors in place of the
specific code named by a rule. This changes the reported code, never
whether a mandatory error may be accepted. -/
def ErrorCodeAllowed (specified reported : TransportError) : Prop :=
  reported = specified ∨ reported = .protocolViolation ∨ reported = .internalError

/- RFC 9000 §20.1, verbatim:

   CRYPTO_ERROR (0x0100-0x01ff):  The cryptographic handshake failed.  A
      range of 256 values is reserved for carrying error codes specific
      to the cryptographic handshake that is used.  Codes for errors
      occurring when TLS is used for the cryptographic handshake are
      described in Section 4.8 of [QUIC-TLS].
-/
/-- RFC 9000 20.1: the CRYPTO_ERROR constructor represents precisely a
single TLS alert byte, not arbitrary integers beyond its allocated range. -/
def TransportError.Valid : TransportError → Prop
  | .cryptoError alert => alert < 256
  | _ => True


/-! ## Roles, streams, packet types -/

/- RFC 9000 §2.1, verbatim:

   The least significant bit (0x01) of the stream ID identifies the
   initiator of the stream.  Client-initiated streams have even-numbered
   stream IDs (with the bit set to 0), and server-initiated streams have
   odd-numbered stream IDs (with the bit set to 1).
-/
/-- RFC 9000 2.1 (used by the stream rules of section 19): bit 0x01 of a
stream ID is the initiator (0 client, 1 server). -/
def streamInitiator (s : Nat) : Role := if s % 2 = 0 then .client else .server

/- RFC 9000 §2.1, verbatim:

   The second least significant bit (0x02) of the stream ID
   distinguishes between bidirectional streams (with the bit set to 0)
   and unidirectional streams (with the bit set to 1).
-/
/-- RFC 9000 2.1: bit 0x02 of a stream ID is the direction (0 bidirectional,
1 unidirectional). -/
def streamDir (s : Nat) : Dir := if (s / 2) % 2 = 0 then .bidi else .uni

/- RFC 9000 §2.1, verbatim:

   The stream space for each type begins at the minimum value (0x00
   through 0x03, respectively); successive streams of each type are
   created with numerically increasing stream IDs.  A stream ID that is
   used out of order results in all streams of that type with lower-
   numbered stream IDs also being opened.
-/
/-- Position of a stream among streams of its type: 19.11 example, a
unidirectional limit of 3 lets a server open 3, 7, 11 (indices 0, 1, 2) and
not 15 (index 3). -/
def streamIndex (s : Nat) : Nat := s / 4

/- RFC 9000 §2.1, verbatim:

   Streams can be unidirectional or bidirectional.  Unidirectional
   streams carry data in one direction: from the initiator of the stream
   to its peer.  Bidirectional streams allow for data to be sent in both
   directions.

   The second least significant bit (0x02) of the stream ID
   distinguishes between bidirectional streams (with the bit set to 0)
   and unidirectional streams (with the bit set to 1).

   The two least significant bits from a stream ID therefore identify a
   stream as one of four types, as summarized in Table 1.

                +======+==================================+
                | Bits | Stream Type                      |
                +======+==================================+
                | 0x00 | Client-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x01 | Server-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x02 | Client-Initiated, Unidirectional |
                +------+----------------------------------+
                | 0x03 | Server-Initiated, Unidirectional |
                +------+----------------------------------+

                          Table 1: Stream ID Types
-/
/-- A stream on which endpoint `r` only sends: unidirectional, opened by `r`. -/
def SendOnly (r : Role) (s : Nat) : Prop := streamDir s = .uni ∧ streamInitiator s = r

/- RFC 9000 §2.1, verbatim:

   Streams can be unidirectional or bidirectional.  Unidirectional
   streams carry data in one direction: from the initiator of the stream
   to its peer.  Bidirectional streams allow for data to be sent in both
   directions.

   The second least significant bit (0x02) of the stream ID
   distinguishes between bidirectional streams (with the bit set to 0)
   and unidirectional streams (with the bit set to 1).

   The two least significant bits from a stream ID therefore identify a
   stream as one of four types, as summarized in Table 1.

                +======+==================================+
                | Bits | Stream Type                      |
                +======+==================================+
                | 0x00 | Client-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x01 | Server-Initiated, Bidirectional  |
                +------+----------------------------------+
                | 0x02 | Client-Initiated, Unidirectional |
                +------+----------------------------------+
                | 0x03 | Server-Initiated, Unidirectional |
                +------+----------------------------------+

                          Table 1: Stream ID Types
-/
/-- A stream on which endpoint `r` only receives: unidirectional, opened by
the peer. -/
def RecvOnly (r : Role) (s : Nat) : Prop := streamDir s = .uni ∧ streamInitiator s ≠ r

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
/-- Packet types that carry frames (12.4, Table 3 "Pkts" letters I H 0 1). -/
inductive PacketType | initial | zeroRtt | handshake | oneRtt
  deriving DecidableEq, Repr

/- RFC 9000 §12.3, verbatim:

   Packet numbers are divided into three spaces in QUIC:

   Initial space:  All Initial packets (Section 17.2.2) are in this
      space.

   Handshake space:  All Handshake packets (Section 17.2.4) are in this
      space.

   Application data space:  All 0-RTT (Section 17.2.3) and 1-RTT
      (Section 17.3.1) packets are in this space.

   Conceptually, a packet number space is the context in which a packet
   can be processed and acknowledged.  Initial packets can only be sent
   with Initial packet protection keys and acknowledged in packets that
   are also Initial packets.  Similarly, Handshake packets are sent at
   the Handshake encryption level and can only be acknowledged in
   Handshake packets.

   This enforces cryptographic separation between the data sent in the
   different packet number spaces.  Packet numbers in each space start
   at packet number 0.  Subsequent packets sent in the same packet
   number space MUST increase the packet number by at least one.
-/
/-- RFC 9000 12.3: packet number spaces. -/
inductive Space | initial | handshake | appData
  deriving DecidableEq, Repr

/- RFC 9000 §12.3, verbatim:

   Packet numbers are divided into three spaces in QUIC:

   Initial space:  All Initial packets (Section 17.2.2) are in this
      space.

   Handshake space:  All Handshake packets (Section 17.2.4) are in this
      space.

   Application data space:  All 0-RTT (Section 17.2.3) and 1-RTT
      (Section 17.3.1) packets are in this space.
-/
def PacketType.space : PacketType → Space
  | .initial => .initial
  | .handshake => .handshake
  | .zeroRtt => .appData
  | .oneRtt => .appData

/-! ## Frames (RFC 9000 section 19): the decoded meaning -/

/- RFC 9000 §12.4, verbatim:

   Table 3 lists and summarizes information about each frame type that
   is defined in this specification.  A description of this summary is
   included after the table.

    +============+======================+===============+======+======+
    | Type Value | Frame Type Name      | Definition    | Pkts | Spec |
    +============+======================+===============+======+======+
    | 0x00       | PADDING              | Section 19.1  | IH01 | NP   |
    +------------+----------------------+---------------+------+------+
    | 0x01       | PING                 | Section 19.2  | IH01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x02-0x03  | ACK                  | Section 19.3  | IH_1 | NC   |
    +------------+----------------------+---------------+------+------+
    | 0x04       | RESET_STREAM         | Section 19.4  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x05       | STOP_SENDING         | Section 19.5  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x06       | CRYPTO               | Section 19.6  | IH_1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x07       | NEW_TOKEN            | Section 19.7  | ___1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x08-0x0f  | STREAM               | Section 19.8  | __01 | F    |
    +------------+----------------------+---------------+------+------+
    | 0x10       | MAX_DATA             | Section 19.9  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x11       | MAX_STREAM_DATA      | Section 19.10 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x12-0x13  | MAX_STREAMS          | Section 19.11 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x14       | DATA_BLOCKED         | Section 19.12 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x15       | STREAM_DATA_BLOCKED  | Section 19.13 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x16-0x17  | STREAMS_BLOCKED      | Section 19.14 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x18       | NEW_CONNECTION_ID    | Section 19.15 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x19       | RETIRE_CONNECTION_ID | Section 19.16 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x1a       | PATH_CHALLENGE       | Section 19.17 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1b       | PATH_RESPONSE        | Section 19.18 | ___1 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1c-0x1d  | CONNECTION_CLOSE     | Section 19.19 | ih01 | N    |
    +------------+----------------------+---------------+------+------+
    | 0x1e       | HANDSHAKE_DONE       | Section 19.20 | ___1 |      |
    +------------+----------------------+---------------+------+------+

                            Table 3: Frame Types
-/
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

/- RFC 9000 §12.4, verbatim:

    +============+======================+===============+======+======+
    | Type Value | Frame Type Name      | Definition    | Pkts | Spec |
    +============+======================+===============+======+======+
    | 0x00       | PADDING              | Section 19.1  | IH01 | NP   |
    +------------+----------------------+---------------+------+------+
    | 0x01       | PING                 | Section 19.2  | IH01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x02-0x03  | ACK                  | Section 19.3  | IH_1 | NC   |
    +------------+----------------------+---------------+------+------+
    | 0x04       | RESET_STREAM         | Section 19.4  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x05       | STOP_SENDING         | Section 19.5  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x06       | CRYPTO               | Section 19.6  | IH_1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x07       | NEW_TOKEN            | Section 19.7  | ___1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x08-0x0f  | STREAM               | Section 19.8  | __01 | F    |
    +------------+----------------------+---------------+------+------+
    | 0x10       | MAX_DATA             | Section 19.9  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x11       | MAX_STREAM_DATA      | Section 19.10 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x12-0x13  | MAX_STREAMS          | Section 19.11 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x14       | DATA_BLOCKED         | Section 19.12 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x15       | STREAM_DATA_BLOCKED  | Section 19.13 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x16-0x17  | STREAMS_BLOCKED      | Section 19.14 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x18       | NEW_CONNECTION_ID    | Section 19.15 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x19       | RETIRE_CONNECTION_ID | Section 19.16 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x1a       | PATH_CHALLENGE       | Section 19.17 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1b       | PATH_RESPONSE        | Section 19.18 | ___1 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1c-0x1d  | CONNECTION_CLOSE     | Section 19.19 | ih01 | N    |
    +------------+----------------------+---------------+------+------+
    | 0x1e       | HANDSHAKE_DONE       | Section 19.20 | ___1 |      |
    +------------+----------------------+---------------+------+------+

                            Table 3: Frame Types

   The "Pkts" column in Table 3 lists the types of packets that each
   frame type could appear in, indicated by the following characters:

   I:   Initial (Section 17.2.2)

   H:   Handshake (Section 17.2.4)

   0:   0-RTT (Section 17.2.3)

   1:   1-RTT (Section 17.3.1)
   ih:  Only a CONNECTION_CLOSE frame of type 0x1c can appear in Initial
        or Handshake packets.

   For more details about these restrictions, see Section 12.5.  Note
   that all frames can appear in 1-RTT packets.  An endpoint MUST treat
   receipt of a frame in a packet type that is not permitted as a
   connection error of type PROTOCOL_VIOLATION.
-/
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

/- RFC 9000 §12.4, verbatim:

   For more details about these restrictions, see Section 12.5.  Note
   that all frames can appear in 1-RTT packets.  An endpoint MUST treat
   receipt of a frame in a packet type that is not permitted as a
   connection error of type PROTOCOL_VIOLATION.
-/
def Frame.PermittedIn (f : Frame) (pt : PacketType) : Prop := pt ∈ f.pkts

/- RFC 9000 §12.4, verbatim:

   The "Spec" column in Table 3 summarizes any special rules governing
   the processing or generation of the frame type, as indicated by the
   following characters:

   N:   Packets containing only frames with this marking are not ack-
        eliciting; see Section 13.2.
-/
/- RFC 9000 §13.2, verbatim:

   Endpoints acknowledge all packets they receive and process.  However,
   only ack-eliciting packets cause an ACK frame to be sent within the
   maximum ack delay.  Packets that are not ack-eliciting are only
   acknowledged when an ACK frame is sent for other reasons.

   In general, frequent feedback from a receiver improves loss and
   congestion response, but this has to be balanced against excessive
   load generated by a receiver that sends an ACK frame in response to
   every ack-eliciting packet.  The guidance offered below seeks to
   strike this balance.
-/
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

/- RFC 9000 §19.3.1, verbatim:

   Each ACK Range consists of alternating Gap and ACK Range Length
   values in descending packet number order.  ACK Ranges can be
   repeated.  The number of Gap and ACK Range Length values is
   determined by the ACK Range Count field; one of each value is present
   for each value in the ACK Range Count field.

   ACK Ranges are structured as shown in Figure 26.

   ACK Range {
     Gap (i),
     ACK Range Length (i),
   }

                           Figure 26: ACK Ranges

   The fields that form each ACK Range are:

   Gap:  A variable-length integer indicating the number of contiguous
      unacknowledged packets preceding the packet number one lower than
      the smallest in the preceding ACK Range.

   ACK Range Length:  A variable-length integer indicating the number of
      contiguous acknowledged packets preceding the largest packet
      number, as determined by the preceding Gap.

   Gap and ACK Range Length values use a relative integer encoding for
   efficiency.  Though each encoded value is positive, the values are
   subtracted, so that each ACK Range describes progressively lower-
   numbered packets.

   Each ACK Range acknowledges a contiguous range of packets by
   indicating the number of acknowledged packets that precede the
   largest packet number in that range.  A value of 0 indicates that
   only the largest packet number is acknowledged.  Larger ACK Range
   values indicate a larger range, with corresponding lower values for
   the smallest packet number in the range.  Thus, given a largest
   packet number for the range, the smallest value is determined by the
   following formula:

      smallest = largest - ack_range

   An ACK Range acknowledges all packets between the smallest packet
   number and the largest, inclusive.

   The largest value for an ACK Range is determined by cumulatively
   subtracting the size of all preceding ACK Range Lengths and Gaps.

   Each Gap indicates a range of packets that are not being
   acknowledged.  The number of packets in the gap is one higher than
   the encoded value of the Gap field.

   The value of the Gap field establishes the largest packet number
   value for the subsequent ACK Range using the following formula:

      largest = previous_smallest - gap - 2

   If any computed packet number is negative, an endpoint MUST generate
   a connection error of type FRAME_ENCODING_ERROR.
-/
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

/- RFC 9000 §19.3.1, verbatim:

   Each ACK Range consists of alternating Gap and ACK Range Length
   values in descending packet number order.  ACK Ranges can be
   repeated.  The number of Gap and ACK Range Length values is
   determined by the ACK Range Count field; one of each value is present
   for each value in the ACK Range Count field.

   ACK Ranges are structured as shown in Figure 26.

   ACK Range {
     Gap (i),
     ACK Range Length (i),
   }

                           Figure 26: ACK Ranges

   The fields that form each ACK Range are:

   Gap:  A variable-length integer indicating the number of contiguous
      unacknowledged packets preceding the packet number one lower than
      the smallest in the preceding ACK Range.

   ACK Range Length:  A variable-length integer indicating the number of
      contiguous acknowledged packets preceding the largest packet
      number, as determined by the preceding Gap.

   Gap and ACK Range Length values use a relative integer encoding for
   efficiency.  Though each encoded value is positive, the values are
   subtracted, so that each ACK Range describes progressively lower-
   numbered packets.

   Each ACK Range acknowledges a contiguous range of packets by
   indicating the number of acknowledged packets that precede the
   largest packet number in that range.  A value of 0 indicates that
   only the largest packet number is acknowledged.  Larger ACK Range
   values indicate a larger range, with corresponding lower values for
   the smallest packet number in the range.  Thus, given a largest
   packet number for the range, the smallest value is determined by the
   following formula:

      smallest = largest - ack_range

   An ACK Range acknowledges all packets between the smallest packet
   number and the largest, inclusive.

   The largest value for an ACK Range is determined by cumulatively
   subtracting the size of all preceding ACK Range Lengths and Gaps.

   Each Gap indicates a range of packets that are not being
   acknowledged.  The number of packets in the gap is one higher than
   the encoded value of the Gap field.

   The value of the Gap field establishes the largest packet number
   value for the subsequent ACK Range using the following formula:

      largest = previous_smallest - gap - 2

   If any computed packet number is negative, an endpoint MUST generate
   a connection error of type FRAME_ENCODING_ERROR.
-/
/-- 19.3: the First ACK Range covers `largest - firstRange ..= largest`. -/
def ackIntervals (largest firstRange : Nat) (ranges : List AckRange) : List (Int × Int) :=
  let sm : Int := (largest : Int) - (firstRange : Int)
  (sm, (largest : Int)) :: ackFollowing sm ranges

/- RFC 9000 §19.3.1, verbatim:

   If any computed packet number is negative, an endpoint MUST generate
   a connection error of type FRAME_ENCODING_ERROR.
-/
/-- 19.3.1: "If any computed packet number is negative". -/
def AckNegative (largest firstRange : Nat) (ranges : List AckRange) : Prop :=
  ∃ iv ∈ ackIntervals largest firstRange ranges, iv.1 < 0

/- RFC 9000 §19.3.1, verbatim:

   An ACK Range acknowledges all packets between the smallest packet
   number and the largest, inclusive.
-/
/-- 19.3.1: the packet numbers an ACK frame acknowledges ("all packets
between the smallest packet number and the largest, inclusive"). -/
def AckAcknowledges (largest firstRange : Nat) (ranges : List AckRange) (pn : Nat) : Prop :=
  ∃ iv ∈ ackIntervals largest firstRange ranges, iv.1 ≤ (pn : Int) ∧ (pn : Int) ≤ iv.2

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
/-- 19.3: ACK Delay in microseconds is the field times
2^ack_delay_exponent (a transport parameter of the ACK's sender). -/
def ackDelayMicros (ackDelayExponent field : Nat) : Nat := field * 2 ^ ackDelayExponent


/-! ## Frame encoding (RFC 9000 section 19) -/

/- RFC 9000 §12.4, verbatim:

   Each frame begins with a Frame Type, indicating its type, followed by
   additional type-dependent fields:

   Frame {
     Frame Type (i),
     Type-Dependent Fields (..),
   }

   The Frame Type in ACK, STREAM, MAX_STREAMS, STREAMS_BLOCKED, and
   CONNECTION_CLOSE frames is used to carry other frame-specific flags.
   For all other frames, the Frame Type field simply identifies the
   frame.
-/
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

/- RFC 9000 §12.4, verbatim:

   An endpoint MUST treat the receipt of a frame of unknown type as a
   connection error of type FRAME_ENCODING_ERROR.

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
/-- A frame on the wire, as a receiver reads it: the Frame Type is a varint
in any length (a longer-than-needed type is still the same frame; 12.4 lets
the receiver treat it as an error, which `ItemsViolation` states), and
`minimal` records whether the type used the shortest encoding. -/
def FrameWire (atEnd : Prop) (f : Frame) (minimal : Bool) (bs : Bytes) : Prop :=
  ∃ t tb body,
    bs = tb ++ body ∧ VarintEnc t tb ∧
    (minimal = true ↔ tb.length = varintMinLen t) ∧
    BodyEnc atEnd f t body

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
/-- A frame as a sender must write it: 12.4 "a frame type MUST use the
shortest possible encoding" (for the types of RFC 9000, one byte). -/
def FrameEnc (atEnd : Prop) (f : Frame) (bs : Bytes) : Prop := FrameWire atEnd f true bs

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.

   Packet Payload {
     Frame (8..) ...,
   }

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- 12.4: a payload is a sequence of complete frames. `PrefixParse bs items
rest` says that `bs` starts with the complete frames `items` (with their
type-minimality flags) and `rest` follows them. A frame counts as last when
nothing follows it in `bs`. -/
inductive PrefixParse : Bytes → List (Frame × Bool) → Bytes → Prop
  | here {bs} : PrefixParse bs [] bs
  | step {f m enc r items rest} :
      FrameWire (r = []) f m enc → PrefixParse r items rest →
      PrefixParse (enc ++ r) ((f, m) :: items) rest

/- RFC 9001 §6, verbatim:

   This mechanism replaces the key update mechanism of TLS, which relies
   on KeyUpdate messages sent using 1-RTT encryption keys.  Endpoints
   MUST NOT send a TLS KeyUpdate message.  Endpoints MUST treat the
   receipt of a TLS KeyUpdate message as a connection error of type
   0x010a, equivalent to a fatal TLS alert of unexpected_message; see
   Section 4.8.
-/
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

/- RFC 8446 §4, verbatim:

      enum {
          client_hello(1),
          server_hello(2),
          new_session_ticket(4),
          end_of_early_data(5),
          encrypted_extensions(8),
          certificate(11),
          certificate_request(13),
          certificate_verify(15),
          finished(20),
          key_update(24),
          message_hash(254),
          (255)
      } HandshakeType;
-/
/-- RFC 8446 section 4: `enum { ... key_update(24), ... } HandshakeType`. -/
def tlsKeyUpdateType : Nat := 24

/- RFC 8446 §4, verbatim:

      struct {
          HandshakeType msg_type;    /* handshake type */
          uint24 length;             /* remaining bytes in message */
          select (Handshake.msg_type) {
              case client_hello:          ClientHello;
              case server_hello:          ServerHello;
              case end_of_early_data:     EndOfEarlyData;
              case encrypted_extensions:  EncryptedExtensions;
              case certificate_request:   CertificateRequest;
              case certificate:           Certificate;
              case certificate_verify:    CertificateVerify;
              case finished:              Finished;
              case new_session_ticket:    NewSessionTicket;
              case key_update:            KeyUpdate;
          };
      } Handshake;
-/
/-- RFC 8446 section 4: a handshake message is `HandshakeType msg_type;
uint24 length; body`, where length is the number of body bytes.
`TlsMsgAt s o`: a message starts at offset `o` of the in-order CRYPTO stream
bytes `s`. The first starts at 0, and each later one right after the body of
the one before it. -/
inductive TlsMsgAt (s : Bytes) : Nat → Prop
  | first : TlsMsgAt s 0
  | next {o} : TlsMsgAt s o → o + 4 ≤ s.length →
      TlsMsgAt s (o + 4 + beNat ((s.drop (o + 1)).take 3))

/- RFC 8446 §4, verbatim:

      struct {
          HandshakeType msg_type;    /* handshake type */
          uint24 length;             /* remaining bytes in message */
          select (Handshake.msg_type) {
              case client_hello:          ClientHello;
              case server_hello:          ServerHello;
              case end_of_early_data:     EndOfEarlyData;
              case encrypted_extensions:  EncryptedExtensions;
              case certificate_request:   CertificateRequest;
              case certificate:           Certificate;
              case certificate_verify:    CertificateVerify;
              case finished:              Finished;
              case new_session_ticket:    NewSessionTicket;
              case key_update:            KeyUpdate;
          };
      } Handshake;
-/
/-- The msg_type byte of a message of type `t` is in `s`. -/
def TlsMsgStarted (t : Nat) (s : Bytes) : Prop :=
  ∃ o, TlsMsgAt s o ∧ o < s.length ∧ (s.getD o 0).toNat = t

/- RFC 8446 §4, verbatim:

      struct {
          HandshakeType msg_type;    /* handshake type */
          uint24 length;             /* remaining bytes in message */
          select (Handshake.msg_type) {
              case client_hello:          ClientHello;
              case server_hello:          ServerHello;
              case end_of_early_data:     EndOfEarlyData;
              case encrypted_extensions:  EncryptedExtensions;
              case certificate_request:   CertificateRequest;
              case certificate:           Certificate;
              case certificate_verify:    CertificateVerify;
              case finished:              Finished;
              case new_session_ticket:    NewSessionTicket;
              case key_update:            KeyUpdate;
          };
      } Handshake;
-/
/-- A whole message of type `t` (header and body) is in `s`. -/
def TlsMsgWhole (t : Nat) (s : Bytes) : Prop :=
  ∃ o, TlsMsgAt s o ∧ o + 4 ≤ s.length ∧ (s.getD o 0).toNat = t ∧
    o + 4 + beNat ((s.drop (o + 1)).take 3) ≤ s.length

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.

   Packet Payload {
     Frame (8..) ...,
   }

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- The encoding of a frame sequence, as a sender writes it. -/
inductive FramesEnc : List Frame → Bytes → Prop
  | nil : FramesEnc [] []
  | cons {f fs enc rest} : FrameEnc (fs = []) f enc → FramesEnc fs rest →
      FramesEnc (f :: fs) (enc ++ rest)


/-! ## Versions (RFC 9000 17.2, RFC 9369 3.1, 3.2) -/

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
inductive LongType | initial | zeroRtt | handshake | retry
  deriving DecidableEq, Repr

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
/- RFC 9369 §3.2, verbatim:

   All version 2 Long Header packet types are different.  The Type field
   values are:

   *  Initial: 0b01

   *  0-RTT: 0b10

   *  Handshake: 0b11

   *  Retry: 0b00
-/
/-- RFC 9000 17.2 Table 5 (version 1) and RFC 9369 3.2 (version 2): the Long
Packet Type bits. -/
def LongType.bits : Version → LongType → Nat
  | .v1, .initial => 0 | .v1, .zeroRtt => 1 | .v1, .handshake => 2 | .v1, .retry => 3
  | .v2, .initial => 1 | .v2, .zeroRtt => 2 | .v2, .handshake => 3 | .v2, .retry => 0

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
/- RFC 9369 §3.2, verbatim:

   All version 2 Long Header packet types are different.  The Type field
   values are:

   *  Initial: 0b01

   *  0-RTT: 0b10

   *  Handshake: 0b11

   *  Retry: 0b00
-/
/-- The long packet type a pair of type bits names in a version. -/
def LongType.ofBits : Version → Nat → LongType
  | .v1, 0 => .initial | .v1, 1 => .zeroRtt | .v1, 2 => .handshake | .v1, _ => .retry
  | .v2, 1 => .initial | .v2, 2 => .zeroRtt | .v2, 3 => .handshake | .v2, _ => .retry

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

/-! ## Header protection (RFC 9001 section 5.4) -/

/- RFC 9001 §5.4.2, verbatim:

   The header protection algorithm uses both the header protection key
   and a sample of the ciphertext from the packet Payload field.
-/
/-- 5.4.2: the sample is 16 bytes starting 4 bytes after the start of the
Packet Number field. -/
def hpSampleLen : Nat := 16

/- RFC 9001 §5.4.2, verbatim:

   The header protection algorithm uses both the header protection key
   and a sample of the ciphertext from the packet Payload field.
-/
def hpSample (pnOff : Nat) (pkt : Bytes) : Bytes := (pkt.drop (pnOff + 4)).take hpSampleLen

/- RFC 9001 §5.4.2, verbatim:

   An endpoint MUST discard packets that are not long enough to contain
   a complete sample.
-/
/-- 5.4.2: "An endpoint MUST discard packets that are not long enough to
contain a complete sample." -/
def SampleComplete (pnOff : Nat) (pkt : Bytes) : Prop := pnOff + 4 + hpSampleLen ≤ pkt.length

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].
-/
/- RFC 9001 §Appendix B, verbatim:

   k:  The size of the key in bits.  This is 128 for AEAD_AES_128_GCM
      and AEAD_AES_128_CCM; 256 for AEAD_AES_256_GCM.
-/
/-- Header protection ciphers (5.4.3, 5.4.4). -/
inductive HpCipher | aes128 | aes256 | chacha20
  deriving DecidableEq, Repr

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].
-/
/-- 5.4.3: "AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES ...
AEAD_AES_256_GCM uses 256-bit AES"; 5.4.4: ChaCha20 "uses a 256-bit key".
The header protection key length in bytes. -/
def HpCipher.keyLen : HpCipher → Nat
  | .aes128 => 16
  | .aes256 => 32
  | .chacha20 => 32

/- RFC 9001 §5.3, verbatim:

   The Authenticated Encryption with Associated Data (AEAD) function
   (see [AEAD]) used for QUIC packet protection is the AEAD that is
   negotiated for use with the TLS connection.  For example, if TLS is
   using the TLS_AES_128_GCM_SHA256 cipher suite, the AEAD_AES_128_GCM
   function is used.
-/
/-- The AEADs RFC 9001 defines header protection for (5.4.1). -/
inductive Aead | aes128gcm | aes128ccm | aes256gcm | chacha20poly1305
  deriving DecidableEq, Repr

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].

   This algorithm samples 16 bytes from the packet ciphertext.  This
   value is used as the input to AES-ECB.  In pseudocode, the header
   protection function is defined as:

   header_protection(hp_key, sample):
     mask = AES-ECB(hp_key, sample)
-/
/- RFC 9001 §5.4.4, verbatim:

   When AEAD_CHACHA20_POLY1305 is in use, header protection uses the raw
   ChaCha20 function as defined in Section 2.4 of [CHACHA].  This uses a
   256-bit key and 16 bytes sampled from the packet protection output.

   The first 4 bytes of the sampled ciphertext are the block counter.  A
   ChaCha20 implementation could take a 32-bit integer in place of a
   byte sequence, in which case, the byte sequence is interpreted as a
   little-endian value.

   The remaining 12 bytes are used as the nonce.  A ChaCha20
   implementation might take an array of three 32-bit integers in place
   of a byte sequence, in which case, the nonce bytes are interpreted as
   a sequence of 32-bit little-endian integers.

   The encryption mask is produced by invoking ChaCha20 to protect 5
   zero bytes.  In pseudocode, the header protection function is defined
   as:

   header_protection(hp_key, sample):
     counter = sample[0..3]
     nonce = sample[4..15]
     mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0})
-/
/-- 5.4.3, 5.4.4: the header protection cipher of each AEAD. -/
def Aead.hpCipher : Aead → HpCipher
  | .aes128gcm | .aes128ccm => .aes128
  | .aes256gcm => .aes256
  | .chacha20poly1305 => .chacha20

/- RFC 9001 §5.4.1, verbatim:

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4.1: "Prior to TLS selecting a cipher suite, AES header protection is
used (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection."
Initial packets are protected before (and independently of) the cipher
suite TLS selects; every other packet type uses the selected suite's AEAD
`suite`. -/
def hpCipherFor (pt : PacketType) (suite : Aead) : HpCipher :=
  match pt with
  | .initial => .aes128
  | _ => suite.hpCipher

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].

   This algorithm samples 16 bytes from the packet ciphertext.  This
   value is used as the input to AES-ECB.  In pseudocode, the header
   protection function is defined as:

   header_protection(hp_key, sample):
     mask = AES-ECB(hp_key, sample)
-/
/- RFC 9001 §5.4.4, verbatim:

   When AEAD_CHACHA20_POLY1305 is in use, header protection uses the raw
   ChaCha20 function as defined in Section 2.4 of [CHACHA].  This uses a
   256-bit key and 16 bytes sampled from the packet protection output.

   The first 4 bytes of the sampled ciphertext are the block counter.  A
   ChaCha20 implementation could take a 32-bit integer in place of a
   byte sequence, in which case, the byte sequence is interpreted as a
   little-endian value.

   The remaining 12 bytes are used as the nonce.  A ChaCha20
   implementation might take an array of three 32-bit integers in place
   of a byte sequence, in which case, the nonce bytes are interpreted as
   a sequence of 32-bit little-endian integers.

   The encryption mask is produced by invoking ChaCha20 to protect 5
   zero bytes.  In pseudocode, the header protection function is defined
   as:

   header_protection(hp_key, sample):
     counter = sample[0..3]
     nonce = sample[4..15]
     mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0})
-/
/-- Primitives defined outside these RFCs (FIPS 197, RFC 8439 2.4). -/
structure HpPrims where
  /-- AES in ECB mode on one 16-byte block, with a 16- or 32-byte key. -/
  aesEcb : Bytes → Bytes → Bytes
  /-- Raw ChaCha20 (RFC 8439 2.4): key, 32-bit block counter, 12-byte
  nonce, plaintext; returns the ciphertext. -/
  chacha20 : Bytes → Nat → Bytes → Bytes → Bytes

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].

   This algorithm samples 16 bytes from the packet ciphertext.  This
   value is used as the input to AES-ECB.  In pseudocode, the header
   protection function is defined as:

   header_protection(hp_key, sample):
     mask = AES-ECB(hp_key, sample)
-/
/- RFC 9001 §5.4.4, verbatim:

   When AEAD_CHACHA20_POLY1305 is in use, header protection uses the raw
   ChaCha20 function as defined in Section 2.4 of [CHACHA].  This uses a
   256-bit key and 16 bytes sampled from the packet protection output.

   The first 4 bytes of the sampled ciphertext are the block counter.  A
   ChaCha20 implementation could take a 32-bit integer in place of a
   byte sequence, in which case, the byte sequence is interpreted as a
   little-endian value.

   The remaining 12 bytes are used as the nonce.  A ChaCha20
   implementation might take an array of three 32-bit integers in place
   of a byte sequence, in which case, the nonce bytes are interpreted as
   a sequence of 32-bit little-endian integers.

   The encryption mask is produced by invoking ChaCha20 to protect 5
   zero bytes.  In pseudocode, the header protection function is defined
   as:

   header_protection(hp_key, sample):
     counter = sample[0..3]
     nonce = sample[4..15]
     mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0})
-/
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

/- RFC 9001 §5.4, verbatim:

   This protection applies to the least significant bits of the first
   byte, plus the Packet Number field.  The four least significant bits
   of the first byte are protected for packets with long headers; the
   five least significant bits of the first byte are protected for
   packets with short headers.  For both header forms, this covers the
   reserved bits and the Packet Number Length field; the Key Phase bit
   is also protected for packets with a short header.
-/
/-- 5.4.1: the first-byte bits header protection covers: 4 for long headers,
5 for short headers. -/
def hpByte0Mask (long : Bool) : UInt8 := if long then 0x0f else 0x1f

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.

   The output of this algorithm is a 5-byte mask that is applied to the
   protected header fields using exclusive OR.  The least significant
   bits of the first byte of the packet are masked by the least
   significant bits of the first mask byte, and the packet number is
   masked with the remaining bytes.  Any unused bytes of mask that might
   result from a shorter packet number encoding are unused.

   Figure 6 shows a sample algorithm for applying header protection.
   Removing header protection only differs in the order in which the
   packet number length (pn_length) is determined (here "^" is used to
   represent exclusive OR).

   mask = header_protection(hp_key, sample)
   pn_length = (packet[0] & 0x03) + 1
   if (packet[0] & 0x80) == 0x80:
      # Long header: 4 bits masked
      packet[0] ^= mask[0] & 0x0f
   else:
      # Short header: 5 bits masked
      packet[0] ^= mask[0] & 0x1f

   # pn_offset is the start of the Packet Number field.
   packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]

                   Figure 6: Header Protection Pseudocode

   Specific header protection functions are defined based on the
   selected cipher suite; see Section 5.4.3 and Section 5.4.4.

   Figure 7 shows an example long header packet (Initial) and a short
   header packet (1-RTT).  Figure 7 shows the fields in each header that
   are covered by header protection and the portion of the protected
   packet payload that is sampled.

   Initial Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 0,
     Reserved Bits (2),         # Protected
     Packet Number Length (2),  # Protected
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Token Length (i),
     Token (..),
     Length (i),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..)     # Remainder
   }

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),         # Protected
     Key Phase (1),             # Protected
     Packet Number Length (2),  # Protected
     Destination Connection ID (0..160),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..),    # Remainder
   }

             Figure 7: Header Protection and Ciphertext Sample

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4.1, Figure 6: apply header protection to an unprotected packet whose
Packet Number field starts at `pnOff`. `pn_length` comes from the
unprotected first byte. -/
def hpApply (mask : Bytes) (pnOff : Nat) (pkt : Bytes) : Bytes :=
  let long := (pkt.headD 0) &&& 0x80 == 0x80
  let pnLen := ((pkt.headD 0) &&& 0x03).toNat + 1
  let p1 := xorAt pkt 0 [(mask.getD 0 0) &&& hpByte0Mask long]
  xorAt p1 pnOff ((mask.drop 1).take pnLen)

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.

   The output of this algorithm is a 5-byte mask that is applied to the
   protected header fields using exclusive OR.  The least significant
   bits of the first byte of the packet are masked by the least
   significant bits of the first mask byte, and the packet number is
   masked with the remaining bytes.  Any unused bytes of mask that might
   result from a shorter packet number encoding are unused.

   Figure 6 shows a sample algorithm for applying header protection.
   Removing header protection only differs in the order in which the
   packet number length (pn_length) is determined (here "^" is used to
   represent exclusive OR).

   mask = header_protection(hp_key, sample)
   pn_length = (packet[0] & 0x03) + 1
   if (packet[0] & 0x80) == 0x80:
      # Long header: 4 bits masked
      packet[0] ^= mask[0] & 0x0f
   else:
      # Short header: 5 bits masked
      packet[0] ^= mask[0] & 0x1f

   # pn_offset is the start of the Packet Number field.
   packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]

                   Figure 6: Header Protection Pseudocode

   Specific header protection functions are defined based on the
   selected cipher suite; see Section 5.4.3 and Section 5.4.4.

   Figure 7 shows an example long header packet (Initial) and a short
   header packet (1-RTT).  Figure 7 shows the fields in each header that
   are covered by header protection and the portion of the protected
   packet payload that is sampled.

   Initial Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 0,
     Reserved Bits (2),         # Protected
     Packet Number Length (2),  # Protected
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Token Length (i),
     Token (..),
     Length (i),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..)     # Remainder
   }

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),         # Protected
     Key Phase (1),             # Protected
     Packet Number Length (2),  # Protected
     Destination Connection ID (0..160),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..),    # Remainder
   }

             Figure 7: Header Protection and Ciphertext Sample

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4.1: removal differs only in that `pn_length` is read after unmasking
the first byte. -/
def hpRemove (mask : Bytes) (pnOff : Nat) (pkt : Bytes) : Bytes :=
  let long := (pkt.headD 0) &&& 0x80 == 0x80
  let p1 := xorAt pkt 0 [(mask.getD 0 0) &&& hpByte0Mask long]
  let pnLen := ((p1.headD 0) &&& 0x03).toNat + 1
  xorAt p1 pnOff ((mask.drop 1).take pnLen)

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.
-/
/-- 5.4: the protected packet a sender puts on the wire, from the image with
the packet number in the clear and the payload already AEAD-protected
(5.4.1: "Header protection is applied after packet protection"). The sample
lies past the packet number field, so it is the same before and after. -/
def HpProtected (P : HpPrims) (pt : PacketType) (suite : Aead) (hpKey : Bytes) (pnOff : Nat)
    (image wire : Bytes) : Prop :=
  hpKey.length = (hpCipherFor pt suite).keyLen ∧
  SampleComplete pnOff image ∧
  wire = hpApply (hpMask P (hpCipherFor pt suite) hpKey (hpSample pnOff image)) pnOff image

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.

   The output of this algorithm is a 5-byte mask that is applied to the
   protected header fields using exclusive OR.  The least significant
   bits of the first byte of the packet are masked by the least
   significant bits of the first mask byte, and the packet number is
   masked with the remaining bytes.  Any unused bytes of mask that might
   result from a shorter packet number encoding are unused.

   Figure 6 shows a sample algorithm for applying header protection.
   Removing header protection only differs in the order in which the
   packet number length (pn_length) is determined (here "^" is used to
   represent exclusive OR).

   mask = header_protection(hp_key, sample)
   pn_length = (packet[0] & 0x03) + 1
   if (packet[0] & 0x80) == 0x80:
      # Long header: 4 bits masked
      packet[0] ^= mask[0] & 0x0f
   else:
      # Short header: 5 bits masked
      packet[0] ^= mask[0] & 0x1f

   # pn_offset is the start of the Packet Number field.
   packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]

                   Figure 6: Header Protection Pseudocode

   Specific header protection functions are defined based on the
   selected cipher suite; see Section 5.4.3 and Section 5.4.4.

   Figure 7 shows an example long header packet (Initial) and a short
   header packet (1-RTT).  Figure 7 shows the fields in each header that
   are covered by header protection and the portion of the protected
   packet payload that is sampled.

   Initial Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 0,
     Reserved Bits (2),         # Protected
     Packet Number Length (2),  # Protected
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Token Length (i),
     Token (..),
     Length (i),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..)     # Remainder
   }

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),         # Protected
     Key Phase (1),             # Protected
     Packet Number Length (2),  # Protected
     Destination Connection ID (0..160),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..),    # Remainder
   }

             Figure 7: Header Protection and Ciphertext Sample

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4: what a receiver recovers. -/
def hpUnprotect (P : HpPrims) (c : HpCipher) (hpKey : Bytes) (pnOff : Nat) (wire : Bytes) : Bytes :=
  hpRemove (hpMask P c hpKey (hpSample pnOff wire)) pnOff wire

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
/-- 5.4.2: offset of the Packet Number field in a long header (Initial
adds Token Length and Token); computable from the protected packet. -/
def pnOffsetLong (dcidLen scidLen lengthFieldLen : Nat) (initialTokenFields : Nat) : Nat :=
  7 + dcidLen + scidLen + lengthFieldLen + initialTokenFields

/-! ## Packet numbers (RFC 9000 12.3, 17.1, Appendix A.2, A.3) -/

/- RFC 9000 §12.3, verbatim:

   The packet number is an integer in the range 0 to 2^62-1.  This
   number is used in determining the cryptographic nonce for packet
   protection.  Each endpoint maintains a separate packet number for
   sending and receiving.
-/
/-- 12.3: packet numbers are in 0..2^62-1. -/
def pnMax : Nat := 2 ^ 62 - 1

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
/- RFC 9000 §Appendix A.3, verbatim:

   The pseudocode in Figure 47 includes an example algorithm for
   decoding packet numbers after header protection has been removed.

   The DecodePacketNumber function takes three arguments:

   *  largest_pn is the largest packet number that has been successfully
      processed in the current packet number space.

   *  truncated_pn is the value of the Packet Number field.

   *  pn_nbits is the number of bits in the Packet Number field (8, 16,
      24, or 32).

   DecodePacketNumber(largest_pn, truncated_pn, pn_nbits):
      expected_pn  = largest_pn + 1
      pn_win       = 1 << pn_nbits
      pn_hwin      = pn_win / 2
      pn_mask      = pn_win - 1
      // The incoming packet number should be greater than
      // expected_pn - pn_hwin and less than or equal to
      // expected_pn + pn_hwin
      //
      // This means we cannot just strip the trailing bits from
      // expected_pn and add the truncated_pn because that might
      // yield a value outside the window.
      //
      // The following code calculates a candidate value and
      // makes sure it's within the packet number window.
      // Note the extra checks to prevent overflow and underflow.
      candidate_pn = (expected_pn & ~pn_mask) | truncated_pn
      if candidate_pn <= expected_pn - pn_hwin and
         candidate_pn < (1 << 62) - pn_win:
         return candidate_pn + pn_win
      if candidate_pn > expected_pn + pn_hwin and
         candidate_pn >= pn_win:
         return candidate_pn - pn_win
      return candidate_pn

             Figure 47: Sample Packet Number Decoding Algorithm

   For example, if the highest successfully authenticated packet had a
   packet number of 0xa82f30ea, then a packet containing a 16-bit value
   of 0x9b32 will be decoded as 0xa82f9b32.
-/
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

/- RFC 9000 §17.1, verbatim:

   After an acknowledgment is received for a packet number space, the
   sender MUST use a packet number size able to represent more than
   twice as large a range as the difference between the largest
   acknowledged packet number and the packet number being sent.  A peer
   receiving the packet will then correctly decode the packet number,
   unless the packet is delayed in transit such that it arrives after
   many higher-numbered packets have been received.  An endpoint SHOULD
   use a large enough packet number encoding to allow the packet number
   to be recovered even if the packet arrives after packets that are
   sent afterwards.
-/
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

/- RFC 9000 §17.1, verbatim:

   Packet numbers are integers in the range 0 to 2^62-1 (Section 12.3).
   When present in long or short packet headers, they are encoded in 1
   to 4 bytes.  The number of bits required to represent the packet
   number is reduced by including only the least significant bits of the
   packet number.
-/
/-- The truncated value written in the header: the low `8*pnLen` bits. -/
def pnTruncate (pn pnLen : Nat) : Nat := pn % 2 ^ (8 * pnLen)


/-! ## Retry integrity (RFC 9001 5.8, RFC 9369 3.3.3) -/

/- RFC 9001 §5.8, verbatim:

   *  The secret key, K, is 128 bits equal to
      0xbe0c690b9f66575a1d766b54e368c84e.
-/
/- RFC 9369 §3.3.3, verbatim:

   The key and nonce used for the Retry Integrity Tag (Section 5.8 of
   [QUIC-TLS]) change to:

   secret =
     0xc4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f
   key = 0x8fb4b01b56ac48e260fbcbcead7ccc92
   nonce = 0xd86969bc2d7c6d9990efb04a

   The secret is the sha256sum of "QUICv2 retry secret".  The key and
   nonce are derived from this secret with the labels "quicv2 key" and
   "quicv2 iv", respectively.
-/
/-- RFC 9001 5.8 (v1) and RFC 9369 3.3.3 (v2): the AES-128-GCM key. -/
def retryKey : Version → Bytes
  | .v1 => ofHex "be0c690b9f66575a1d766b54e368c84e"
  | .v2 => ofHex "8fb4b01b56ac48e260fbcbcead7ccc92"

/- RFC 9001 §5.8, verbatim:

   *  The nonce, N, is 96 bits equal to 0x461599d35d632bf2239825bb.
-/
/- RFC 9369 §3.3.3, verbatim:

   The key and nonce used for the Retry Integrity Tag (Section 5.8 of
   [QUIC-TLS]) change to:

   secret =
     0xc4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f
   key = 0x8fb4b01b56ac48e260fbcbcead7ccc92
   nonce = 0xd86969bc2d7c6d9990efb04a

   The secret is the sha256sum of "QUICv2 retry secret".  The key and
   nonce are derived from this secret with the labels "quicv2 key" and
   "quicv2 iv", respectively.
-/
/-- The 96-bit nonce. -/
def retryNonce : Version → Bytes
  | .v1 => ofHex "461599d35d632bf2239825bb"
  | .v2 => ofHex "d86969bc2d7c6d9990efb04a"

/- RFC 9001 §5.8, verbatim:

   *  The associated data, A, is the contents of the Retry Pseudo-
      Packet, as illustrated in Figure 8:

   Retry Pseudo-Packet {
     ODCID Length (8),
     Original Destination Connection ID (0..160),
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 3,
     Unused (4),
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Retry Token (..),
   }
-/
/-- RFC 9001 Figure 8: the Retry Pseudo-Packet is ODCID Length, Original
Destination Connection ID, then the Retry packet without its tag
(`retryWithoutTag`). -/
def retryPseudoPacket (odcid untagged : Bytes) : Bytes :=
  [UInt8.ofNat odcid.length] ++ odcid ++ untagged

/-- AES-128-GCM (NIST SP 800-38D): key, nonce, associated data, plaintext;
returns ciphertext followed by the 16-byte tag. -/
abbrev AesGcm128 := Bytes → Bytes → Bytes → Bytes → Bytes

/- RFC 9001 §5.8, verbatim:

   The Retry Integrity Tag is a 128-bit field that is computed as the
   output of AEAD_AES_128_GCM [AEAD] used with the following inputs:

   *  The secret key, K, is 128 bits equal to
      0xbe0c690b9f66575a1d766b54e368c84e.

   *  The nonce, N, is 96 bits equal to 0x461599d35d632bf2239825bb.

   *  The plaintext, P, is empty.

   *  The associated data, A, is the contents of the Retry Pseudo-
      Packet, as illustrated in Figure 8:

   Retry Pseudo-Packet {
     ODCID Length (8),
     Original Destination Connection ID (0..160),
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 3,
     Unused (4),
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Retry Token (..),
   }
-/
/-- RFC 9001 5.8: the tag is the AES-128-GCM output for the empty plaintext
with the pseudo-packet as associated data. `retryBytes` is the whole Retry
packet as received. -/
def RetryTagValid (gcm : AesGcm128) (v : Version) (odcid retryBytes : Bytes) : Prop :=
  16 ≤ retryBytes.length ∧
  retryBytes.drop (retryBytes.length - 16) =
    gcm (retryKey v) (retryNonce v) (retryPseudoPacket odcid (retryBytes.take (retryBytes.length - 16))) []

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

/- RFC 9000 §18, verbatim:

   The extension_data field of the quic_transport_parameters extension
   defined in [QUIC-TLS] contains the QUIC transport parameters.  They
   are encoded as a sequence of transport parameters, as shown in
   Figure 20:
-/
example : ¬ VersionInformationParsed .server ⟨1, []⟩
    (ofHex "0000000100") := by
  simp [VersionInformationParsed, VersionInformationEnc]; decide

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

/- RFC 9000 §16, verbatim:

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.
-/
/-- Section 16: a varint is never empty. -/
theorem varint_nonempty {v : Nat} {bs : Bytes} (h : VarintEnc v bs) : 0 < bs.length := by
  obtain ⟨k, length, _, _⟩ := h
  rw [length]
  exact Nat.two_pow_pos k.val

/- RFC 9000 §16, verbatim:

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.
-/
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

/- RFC 9000 §18.2, verbatim:

   Many transport parameters listed here have integer values.  Those
   transport parameters that are identified as integers use a variable-
   length integer encoding; see Section 16.  Transport parameters have a
   default value of 0 if the transport parameter is absent, unless
   otherwise stated.
-/
/-- Section 18.2: an integer value has one meaning. -/
theorem integer_value_unique {v v' : Nat} {value : Bytes} (h : IntegerValue v value)
    (h' : IntegerValue v' value) : v = v' :=
  (varint_front (r := []) (r' := []) h h' rfl).1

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
/-- Section 18: a parameter is never empty (its identifier is a varint). -/
theorem parameter_nonempty {id : Nat} {value b : Bytes} (h : TransportParameterEnc id value b) :
    0 < b.length := by
  obtain ⟨hd, enc, rfl⟩ := h
  cases enc with
  | cons first _ =>
    have := varint_nonempty first
    simp only [List.length_append]
    omega

/- RFC 9000 §18, verbatim:

   The Transport Parameter Length field contains the length of the
   Transport Parameter Value field in bytes.
-/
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

/- RFC 9000 §18, verbatim:

   The extension_data field of the quic_transport_parameters extension
   defined in [QUIC-TLS] contains the QUIC transport parameters.  They
   are encoded as a sequence of transport parameters, as shown in
   Figure 20:

   Transport Parameters {
     Transport Parameter (..) ...,
   }

                Figure 20: Sequence of Transport Parameters

   Each transport parameter is encoded as an (identifier, length, value)
   tuple, as shown in Figure 21:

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
