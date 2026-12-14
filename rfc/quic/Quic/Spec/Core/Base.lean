import Quic.Spec.Types
import Quic.Spec.Version
import SerialArithmetic
import WirePrelude
import WireVarint

section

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


end QuicSpec

end
