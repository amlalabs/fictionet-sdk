import Std.Tactic
import SerialArithmetic
import QuicProtoSpec.Version
import QuicProtoSpec.Types
import TlsProtoSpec
import RttSpec.Reference

/-!
Connection obligations from RFC 9000, RFC 9001, RFC 9002, RFC 9368 and RFC 9369.

## MUST and MUST NOT coverage

Names below are in this module's `QuicConnSpec` namespace unless marked
"protocol" (`QuicSpec` in protocols/quic/verification/spec/QuicProtoSpec.lean)
or "endpoint" (engines/quic-endpoint/verification/QuicEndpointEngineSpec.lean). Names starting with `Tls.` are in the TLS protocol spec (protocols/tls/verification/spec/TlsProtoSpec.lean); "engine tls" names are in engines/tls/verification/TlsEngineSpec.lean.
TLS obligations are `TlsContract` and `TicketExecution`; the security of cryptographic sources is
assumed, not proved.

| RFC section | Mandatory obligation | Definition |
| --- | --- | --- |
| 9000 5.1 | Never issue a connection ID twice; issued IDs carry nothing an observer can correlate | Never twice: `Step.issue` (`unique`) against the IDs still stored; over the connection's life `BoundaryContract.issueFresh`, discharged by the endpoint's `QuicEndpointSpec.issue_fresh_discharge` from `fresh_never_repeats` (quic-endpoint QuicEndpointIssue.lean) for the IDs it hands to this connection. Uncorrelated: assumed external contract on the ID supplied with `Event.issue`, not stated in Lean; the endpoint draws it from its source `QuicEndpointSpec.Crypto.connectionId`, whose contract is assumed there too |
| 9000 5.1.1 | Increment issued sequence; retain routing until retirement; respect peer active limit | `Step.issue`, `AcceptsDestination`, `SendFrame` |
| 9000 5.1.1 | Excess active peer IDs closes with CONNECTION_ID_LIMIT_ERROR | `FrameFail.idLimit`, `FrameStep.newConnectionId` |
| 9000 5.1.2 | Stop using IDs below cutoff; retain and transmit retirement obligations; limit their backlog to twice the active ID limit; never forget an ID without retiring it | `addPeerId`, `retirePeer`, `preferredPeer`, `UsableDestination`, `QueueDuty`, `FrameStep.newConnectionId`, `FrameFail.retireBacklog`, `Step.retire` |
| 9000 5.2 | Failed provisional Initial processing either rolls back or closes | `Step.discardPacket`, `Step.badPacket` |
| 9000 5.2.1; 9369 4.1 | Discard wrong-version packets with the negotiated original-Initial exception | `PacketVersionAllowed`, `Routable` |
| 9000 6.2; 9368 2.1, 4 | Ignore VN after processed traffic or containing original version; otherwise restart or abandon | `VersionIgnored`, `Step.versionAbandon`, `Restart` |
| 9000 7, 7.4 | Explicit application negotiation; reject invalid peer parameters | `Step.noProtocol`, `ParameterValues`, `Step.badParameters` |
| 9000 7.2 | First destination ID at least eight bytes; preserve until first Initial or Retry; reject changed peer source IDs afterward | `InitialChoice`, `ChosenId`, `recordReceive`, `Routable`, `Step.retry` |
| 9000 7.3 | Authenticate matching Initial, original and Retry connection IDs; reject missing or inconsistent values | `IdsMatch`, `ParameterValues`, `Step.badParameters` |
| 9000 7.4 | Never send a parameter more than once in one transport parameters extension; duplicates received SHOULD be TRANSPORT_PARAMETER_ERROR | `ParameterValues` (`identifiers.Nodup`), a premise of `Step.configure`; `Step.badParameters` |
| 9000 7.4.2 | Ignore unsupported transport parameters | `Parameters.identifiers`, `ParameterValues` (no condition on unknown identifiers) |
| 9000 7.5 | Buffer at least four kilobytes of out-of-order CRYPTO; handshake overflow closes unless expanded | `initial`, `BeyondWindow`, `CryptoRoom` (out-of-order and in-order bytes each within the configured buffer, at least 4096 bytes by `LocalValid`), `CryptoFull`, `FrameFail.crypto`, `crypto_minimum` |
| 9000 7.5 | Acknowledge packets even when CRYPTO is discarded after completion | `FrameStep.cryptoDiscard`, `Step.receive`, `AckDuty` |
| 9000 8, 8.1 | Three-times anti-amplification bound; count all uniquely attributed datagram bytes before processing | `Step.datagram`, `SendPermit`, `Step.flush`; across forgetting an address: `forgetAddress`, `Step.forgetAddress` |
| 9000 8.1 | Client PTO sends Handshake if keys exist, otherwise a padded Initial | `RecoveryContract.antiDeadlock`, `ProbeDuty`, `Step.probe`, `Step.flush` |
| 9000 8.2.1 | Unpredictable challenge bytes; pad challenge datagrams unless allowance prevents it | Padding: `ExpansionBlocked`, `Step.flush`; challenge data never used before on any address: `SendFrame`. Unpredictable: assumed external contract on the data the sender chooses, not stated in Lean; entropy spec `pathChallengeData` (core/verification/entropy-spec/EntropySpec.lean) states the draw |
| 9000 8.2.1 | Do not discard a valid PATH_CHALLENGE or PATH_RESPONSE because its datagram is small | `SmallInitial`, `MayDiscard`, `Step.receive` |
| 9000 8.2.2 | Prompt single response with identical challenge bytes on the incoming path | `FrameStep.pathChallenge`, `SendFrame`, `sendFrameState`, `PathResponseDuty`, `PromptDuty` |
| 9000 8.2.2 | Pad responses to twelve hundred bytes only within amplification allowance | `Step.flush`, `ExpansionBlocked` |
| 9000 8.2.3 | Match challenge bytes and validate its path, independent of response arrival path; repeat validation if first exchange was small | `FrameStep.pathValidated`, `validatePath`, `ChallengeDuty` |
| 9000 9 | No deliberate migration before handshake confirmation | `MigrationAllowed`, `Step.preferred` |
| 9000 9.1, 9.3 | Validate new paths and obey per-path amplification; no fresh non-probing migration while disabled | `MigrationAllowed`, `observePath`, `SendPermit`, `ChallengeDuty` |
| 9000 9.3 | Migrate only on fresh authenticated non-probing traffic; keep path identity and validation | `observePath`, `Step.receive` |
| 9000 9.3.2 | Revert to last validated address on validation failure; retain that address as recovery state | `Step.abandon`, `expirePaths`, `Machine.lastValidated` |
| 9000 9.3.3 | Revalidate the previously active path on apparent migration | `observePath`, `ChallengeDuty` |
| 9000 9.4 | Old-path packets do not affect new congestion accounting; reset congestion and RTT except allowed same-IP port changes | `CurrentBytes`, `ResetChoice`, `validatePath`, `RecoveryContract.reset` |
| 9000 9.4 | Path-validation timers no more aggressive than PTO | `SendFrame`, `ChallengeDuty`, `expirePaths` |
| 9000 9.5 | Never reuse destination ID across paths except authenticated NAT rebinding | `IdOnPath`, `SendFrame`, `Step.send`; an address is forgotten only when no ID sent to it is usable: `Evictable` |
| 9000 9.6.1, 9.6.2; 21.5.3 | Validate preferred address before non-probing migration; retain original path on failure | `Step.preferred`, `validatePath`, `expirePaths`, `SendFrame` |
| 9000 9.6.3 | Successful preferred-path validation supersedes original-address validation | `validatePath` |
| 9000 9.7 | Apply an IPv6 flow label unless the local API cannot set one (SHOULD, required); flow label generation minimizes linkability with previously used labels | On IPv6 paths with endpoint `QuicEndpointSpec.Config.canSetFlowLabel`, every datagram carries the endpoint source `QuicEndpointSpec.Crypto.flowLabel` for the path and Destination Connection ID, a nonzero label (RFC 6437 2: zero marks an unlabeled packet; endpoint `QuicEndpointSpec.Crypto.flowLabelNonzero`), and any label applied is that one: endpoint `QuicEndpointSpec.UdpSendOk` (premise of endpoint `Operation.network`, `Operation.networkControl`, `Operation.resetOutput`). Minimal linkability: assumed external contract on that source, not stated in Lean |
| 9000 10.1 | Idle timeout at least three current PTOs | `EffectiveIdle`, `IdleDue`, `Step.idle` |
| 9000 10.2.1 | Closing output remains amplification limited even after key discard and on new addresses | `Step.send`, `Step.replayClose`, `SendPermit` |
| 9000 10.2.2 | Draining sends no further packets beyond the single response allowed before entering it | `draining`, `Step.drainingPacket`, `Step.send`, `Step.flush` |
| 9000 10.2.3 | Confirmed close uses one-RTT; early application close becomes transport close with empty reason | `CloseFrame`, `Step.send` |
| 9000 10.3, 11, 11.1 | Stateful fatal errors use close frames, not reset; queued closes actually transmit when possible | `Step.close`, `Step.badPacket`, `CloseDuty` |
| 9000 10.3.1 | Only compare used, unretired tokens; a match enters draining and stops output | `ResetMatches`, `Step.reset` |
| 9000 10.3.2 | Tokens unguessable and unique per issued ID | Unique: `Step.issue` (`uniqueToken`) against stored tokens; over the connection's life `BoundaryContract.issueFresh`, discharged by the endpoint's `QuicEndpointSpec.issue_fresh_discharge` from `fresh_never_repeats` (quic-endpoint QuicEndpointIssue.lean). Unguessable: assumed external contract on the token supplied with `Event.issue`, not stated in Lean; the endpoint draws it from its source `QuicEndpointSpec.Crypto.resetToken`, whose contract is assumed there too |
| 9000 12.2 | Individually process coalesced packets; continue after authentication failure; one destination ID in each outgoing datagram | `Step.forged`, `Step.receive`, `Step.send`, `BoundaryContract.flush`, `BoundaryContract.flushed` |
| 9000 12.3 | Start number spaces independently; strictly increase without reuse; exhaust silently | `initial`, `Reserve`, `recordSend`, `Step.exhaust` |
| 9000 12.3 | Suppress duplicates only after authentication; never process an uncertain duplicate | `Fresh`, `Step.duplicate`, `Step.receive` |
| 9000 12.4 | Nonempty payload; reject forbidden frame types, malformed fields and reserved bits | `PacketError`, `FrameAllowed`, `WellFormedFrame`, `Step.badPacket` |
| 9000 12.5, 13.2.6 | ACK only within its number space; application close only at application level | `FrameAllowed`, `TruthfulAck`, `FrameStep.ack`, `CloseFrame` |
| 9000 13.1 | Acknowledge only authenticated, completely processed packets, including synchronous stream validation | `recordReceive`, `TruthfulAck`, `Step.streamProcessed`, `BoundaryContract.streams` |
| 9000 13.2.1 | ACK Initial and Handshake promptly; application packets within advertised delay | `ImmediateAck`, `ackDue`, `AckDuty` |
| 9000 13.2.1 | No ACK-only response to non-eliciting traffic or more than one per eliciting packet; no unconditional eliciting ACK loop | `SendPermit`, `recordSend` |
| 9000 13.2.3 | Retain ACK ranges until covered numbers cannot be accepted; always retain largest processed number | `Step.forget` (never past a number owed an ACK), `recordReceive` (`WindowFloor`), `WindowBlocked`, `Expected` |
| 9000 12.3, 13.1, 13.2.4, 21.9; 9368 2.3; 9001 4.3 | Bound peer-driven receive state; drop, unprocessed and unacknowledged, a packet that would exceed it | `ReceiveFull`, `MayDiscard`, `Step.receive`; the bound is `Bounded` and `reachable_bounded` (QuicConnBound.lean) |
| 9000 13.2.5 | Exclude uncontrolled host delay from ACK Delay | `AckDelay`, `SendFrame` |
| 9000 13.3 | Retransmit HANDSHAKE_DONE until ACK; retransmit outstanding CRYPTO, ID and token information | `DoneDuty`, `CryptoDuty`, `QueueDuty`, `lose`, `acknowledge` |
| 9000 13.3 | Accept stale control frames; stream reset retransmission is immutable at stream boundary | `FrameStep`, `StreamFrame`, `BoundaryContract.streams` |
| 9000 13.3; 9002 7 | Loss invokes congestion control | `RecoveryContract`, `Step.lost`, `Effect.recoveryReset` |
| 9000 13.4.1 | ECN feedback even when not sending ECN; counts per successfully processed packet and number space | `countEcn`, `recordReceive`, `SendFrame` |
| 9000 14 | Stop ordinary traffic on paths below twelve hundred bytes; do not close merely on undersized received datagram | `Step.minimumMtuFailed`, `SendPermit`, `MayDiscard` |
| 9000 14 | Datagrams never fragmented at the IP layer; IPv4 DF set where possible | endpoint `QuicEndpointSpec.UdpSendOk`, `QuicEndpointSpec.DontFragmentPossible` (premise of endpoint `Operation.network`, `Operation.networkControl`, `Operation.resetOutput`) |
| 9000 14.1 | Pad client Initial and ack-eliciting server Initial; server discards small Initial, optionally closes | `Step.flush`, `SmallInitial`, `MayDiscard`, `Step.badPacket` |
| 9000 14.2, 14.2.1 | Validate ICMP quote and tuple; ignore subminimum MTU and ICMP increases; stop on unusable route | `BoundaryContract`, `Step.mtu`, `Step.routeMtu`, `Step.minimumMtuFailed` |
| 9000 17.1 | Encode full number before ACK, then sufficient range; recover against largest plus one | `NumberEncoding`, `Expected`, `DecodeNumber` |
| 9000 17.2.2 | Server Initial token empty; client discards or closes on token-bearing server Initial | `Step.send`, `ClientToken`, `MayDiscard`, `PacketError.token` |
| 9000 17.2.5.2, 17.2.5.3; 14.1 | Only first Retry before authenticated traffic; token fits receive datagram limit; preserve source ID, handshake and packet numbers; update Initial keys | `Step.retry`, `Step.noRetry`, `Restart` |
| 9000 17.4 | Disabled spin ignores incoming values; administrative and random disabling belongs to wire sender | `Packet`, `Step.send`; protocol `SpinPolicyOk`, `SpinUseAllowed`, `SpinBitOk` |
| 9000 18.2 | No client server-only parameters; active ID limit at least two; validate bounds and preferred address IDs | `ParameterValues`, `LocalValid`, `Step.badParameters` |
| 9000 16, 19.3--19.16 | Every numeric frame field and vector length fits its wire varint | `WellFormedFrame`, `PacketError.encoding` |
| 9000 19.3.1 | Reject ACK arithmetic underflow | `AckTailValid`, `WellFormedFrame`, `PacketError.encoding` |
| 9000 19.6 | Reject CRYPTO extent overflow | `WellFormedFrame`, `PacketError.encoding`, `FrameFail.cryptoLimit` |
| 9000 19.7 | Clients never send NEW_TOKEN; reject empty tokens and server reception | `FrameAllowed`, `SendFrame`, `FrameFail.emptyToken` |
| 9000 19.15 | Reject zero-ID NEW_CONNECTION_ID, invalid cutoff and excessive active IDs; ignore stale cutoff; retire a late or below-cutoff ID unless its retirement is in flight | `WellFormedFrame`, `FrameFail.idZero`, `FrameFail.idLimit`, `addPeerId` |
| 9000 19.16 | Reject retirement of unsent sequence or zero-length local ID; do not retire current packet's destination | `FrameFail.retireUnsent`, `FrameFail.retireZero`, `SendFrame` |
| 9000 19.17 | Echo PATH_CHALLENGE data | `FrameStep.pathChallenge`, `SendFrame`, `PathResponseDuty` |
| 9000 19.20; 9001 4.1.2 | Server sends HANDSHAKE_DONE only after completion and retransmits; server rejects receipt | `FrameAllowed`, `Step.completeServer`, `DoneDuty`, `PromptDuty` |
| 9001 4, 4.1.3 | CRYPTO retransmits at original encryption level with the same keys; reject extension of an old receive level and unconsumed old data on level change | `OldLevelFrame`, `FrameFail.oldLevel`, `Step.unreadRead`, `Step.unreadWrite` |
| 9001 4.8, 8.1, 8.2 | Every TLS alert is fatal; the close carries the alert or handshake_failure (40), never a substitute for missing_extension (0x016d) or no_application_protocol (0x0178) | `Step.alert`, `CloseFrame` |
| 9001 4.9 | New CRYPTO at highest available level; old level only ACK, PADDING and CRYPTO retransmission | `OldLevelFrame`, `Step.write`, `Step.send` |
| 9001 4.9.1 | Client discards Initial keys on first Handshake send; server on Handshake success; no later Initial sends; a later Retry cannot restore them | `recordSend`, `recordReceive`, `discard`, `Step.retry` (`initialKept`); proved: `TlsFit.run_discarded_keys` (QuicTlsFit.lean) |
| 9001 4.9.2 | Discard Handshake keys on confirmation | `Step.completeServer`, `FrameStep.handshakeDone`, `FrameStep.ackConfirms` |
| 9001 5.6, 5.7 | Never decrypt zero-RTT or decrypt one-RTT before completion | `Routable` |
| 9001 4.6.2, 4.9.3, 9.2 | No 0-RTT is offered, accepted or processed, so no 0-RTT keys are held and its replay and stream-reset duties never arise | `Space` (no 0-RTT space), `Routable`, `Step.send` |
| 9001 6 | No TLS KeyUpdate sent; a received one is CRYPTO_ERROR | `TlsSendOk`, `TlsContract.sends`, `PacketError.encoding`; protocol `FrameViolation.tlsKeyUpdate`, `TlsMsgWhole` |
| 9001 6.1 | No update before confirmation or ACK of current phase; retain old keys until new-key success | `UpdatePermitted`, `Step.keyUpdate`, `Step.dropOldKeys` |
| 9001 6.2 | Update send keys before acknowledging next-generation success | `applyGeneration`, `SendFrame` |
| 9001 6.3 | Current and next receive generations remain available | `Routable`, `Step.dropOldKeys` |
| 9001 6.4 | Packet numbers increase with same or newer keys; old keys on higher numbers close with KEY_UPDATE_ERROR | `recordSend`, `OldKeysAfterNew`, `PacketError.oldKeys` |
| 9001 5.3, 6.6 | Only cipher suites with header protection (never TLS_AES_128_CCM_8_SHA256); count sends per key; update before confidentiality exhaustion; stop if update impossible | `Aead`, `recordSend`, `KeysSpent`, `Unusable`, `Step.keysExhausted` |
| 9001 6.6 | Count authentication failures over connection; close immediately on integrity excess | `recordFailure`, `AuthenticationLimit`, `Step.integrityLimit` |
| 9001 4.2 | Client offers no TLS version below one point three; terminate if one is negotiated; complete only with TLS 1.3 or later | `TlsSendOk`, `OlderTls`, `TlsContract.sends`, `TlsNegotiates`, `ServerHelloAt`, `TlsContract.oldVersion`, `EndsNow`, `TlsContract.completeVersion` |
| 9001 4.4 | Client authenticates the server; no post-handshake CertificateRequest; client rejects it as PROTOCOL_VIOLATION | `TlsContract.serverAuthenticated` (validation: engine tls `certificateChecks`, `cvChecks`), `TlsSendOk`, `TlsContract.sends`, `TlsReceiveViolation`, `TlsContract.violation`, `EndsNow` |
| 9001 4.6.1 | NEW_SESSION_TICKET early-data limit is the full four-byte unsigned maximum; reject other values as PROTOCOL_VIOLATION | `TlsSendOk`, `TlsContract.sends`, `TlsReceiveViolation`, `TlsContract.violation`, `EndsNow` |
| 9001 8.1 | Negotiate compatible ALPN or close with no_application_protocol at either role | `Step.noProtocol`, `Step.completeClient`, `Step.completeServer`, `LocalValid` |
| 9001 8.2 | Send transport parameter extension; close on its absence | `Step.configure`, `Step.missingParameters`, `BoundaryContract.configured`, `BoundaryContract.configuredSecrets` |
| 9001 8.3 | Client never sends EndOfEarlyData; server rejects CRYPTO in 0-RTT | `TlsSendOk`, `TlsContract.sends`; protocol `FrameViolation.notPermitted` |
| 9001 8.4 | Client never requests TLS middlebox compatibility mode (empty legacy_session_id); server treats a ClientHello with a nonempty legacy_session_id as PROTOCOL_VIOLATION (SHOULD, required) | `TlsSendOk`, `TlsContract.sends`, `TlsReceiveViolation`, `TlsContract.violation`, `EndsNow` |
| 9002 5.1 | RTT sample only for newly ACKed eliciting packets, using largest ACKed send time | `RttSample`, `RecoveryContract.estimator` |
| 9002 5.2 | First min RTT equals sample; every later minimum is the lesser of old minimum and sample | `RttUpdate.first`, `RttUpdate.later`, `RttUpdate.skip` (DISAGREEMENT with the section 5.3 MAY to ignore a sample; see `RttUpdate`) |
| 9002 5.3 | Cap confirmed ACK Delay; never subtract below min RTT; initialize and update estimator in prescribed order | `RttUpdate`, `RecoveryContract.initialEstimate`, `RecoveryContract.estimator` |
| 9002 6.1 | Loss needs a later ACK in same number space; use packet or time threshold | `LossAllowed`, `RecoveryContract.loss` |
| 9002 6.1.2 | Time loss threshold no smaller than local granularity | `LossDelay` |
| 9002 6.2 | PTO expiry alone marks nothing lost, except the section 6.2.4 alternative of declaring in-flight packets lost instead of probing | `RecoveryContract.loss`, `RecoveryContract.fires` |
| 9002 6.2.1 | PTO at least granularity; exponential backoff doubles periods; application ACK Delay only after confirmation | `PtoPeriod` |
| 9002 6.2.1 | Arm eligible PTO, omit application delay before confirmation; exponential backoff persists until ACK | `PtoPeriod`, `RecoveryContract.pto`, `RecoveryContract.ptoArmed`, `RecoveryContract` |
| 9002 6.2.1 | Never arm application PTO before confirmation; ACK-only traffic does not start PTO | `ElicitingInFlight`, `RecoveryContract` |
| 9002 6.2.2; 6.3 | Reset PTO and loss timers when Initial or Handshake keys are discarded; after a Retry reset loss recovery state, including timers | `discard` (clears the timer), `RecoveryContract.discardReset`, `ResetDeadline` (after a key discard any PTO backoff; after `Step.retry` none) |
| 9002 6.2.2.1 | Server PTO unarmed when amplification prevents sending; client anti-deadlock probe until validated | `RecoveryContract.ptoAmplification`, `RecoveryContract.ptoArmed`, `RecoveryContract` |
| 9002 6.2.4 | Expired PTO sends an eliciting probe in the indicated space, or the explicitly allowed loss alternative; PTO alone never closes | `ProbeDuty`, `PromptDuty`, `RecoveryContract.loss`, `RecoveryContract` |
| 9002 6.4 | Key discard removes recovery and flight state | `discard`, `OutstandingBytes`, `SpaceFlight` |
| 9002 7, 7.5 | Congestion controls in-flight bytes except PTO probes; probes still count and obey amplification | `SendPermit`, `FlightBytes`, `Step.probe`, `Step.send`, `RecoveryContract` |
| 9002 7.3.1, 7.3.2, 7.3.3 | Reference NewReno: leave slow start on loss, halve on recovery entry, additive increase; section 7 permits other controllers | `RenoAckWindow`, `RenoLossWindow` |
| 9002 7.4 | Never ignore loss of packets sent after the earliest acknowledged one in their space | `RecoveryContract.unignored`, `LossAllowed` |
| 9002 7.6.2 | Persistent congestion reduces window to minimum | `PersistentCongestion`, `PersistentWindow`, `RecoveryContract.persistent` |
| 9002 7.7 | Pace or limit bursts, to the initial window at one clock value plus one millisecond of pacing | `RecoveryContract.paced`, `FlightSentFrom`, `FlightSent` |
| 9368 2.2, 2.3 | Explicitly compatible supported offered selection; convert entire actual first flight and abort if conversion fails | `CompatibleSelection`, `CompatibleFirstFlight`, `Step.convert`, `Step.conversionFailed` |
| 9368 3, 4, 8; 9369 4 | Send and validate authenticated version information, malformed and downgrade errors, and legacy fallback | `LocalVersionInformation`, `PeerVersionError`, `Step.parameters`, `Step.badParameters` |
| 9368 6; 9369 7 | Compatible ALPN; fresh application negotiation on incompatible restart | `LocalValid`, `Restart`, `VersionNegotiatedExecution` |
| 9369 4.1 | Original-version Retry and continuation; authenticated Retry IDs; negotiated CRYPTO, Handshake and one-RTT; retain original Initial keys until negotiated Handshake success | `PacketVersionAllowed`, `recordReceive`, `Step.send`, `Step.retry`, `IdsMatch` |
| 9369 5 | Session tickets resume only in their originating QUIC version; servers accept no other | `TicketExecution`, `TicketOffered`, `TicketAccepted`, `TicketIssued`, `TicketReceived`, `EndpointExecution`, `Restart` |

Version negotiation obligations:
| RFC section | Obligation | Definition |
| --- | --- | --- |
| 9368 2.1, 2.4, 4 | ignore, abort or restart after Version Negotiation | VersionIgnored, Step.versionAbandon, Restart |
| 9368 2.2, 2.3 | supported, advertised, explicitly compatible selection | CompatibleSelection |
| 9368 2.3 | convert the actual first flight or abort; validate its entirety | CompatibleFirstFlight, Step.convert, Step.conversionFailed |
| 9368 3, 4, 8; 9369 4 | authenticated emission, downgrade checks and legacy fallback | LocalVersionInformation, PeerVersionError, Step.parameters |
| 9368 6; 9369 7 | compatible ALPN, fresh ALPN on restart | LocalValid, Restart |
| 9369 4.1 | learn and lock version, retain Initial keys, Retry continuity | PacketVersionAllowed, recordReceive, Step.send, Step.retry |

Wire encodings and malformed version-information bytes belong to the protocol
spec. Parameters below carry that decoder's result, including parsing failure;
they do not define a second codec. The version-one and version-two conversion
preserves the CRYPTO stream, frame meanings, packet numbers, connection IDs and
TLS transcript. Only the version-specific packet representation and protection
change (RFC 9369 sections 3 and 4.1). It is performed within one Machine.

INTERFACE
Inputs: decoded QUIC packets and complete attributed UDP datagrams; TLS read
and write secrets, handshake bytes, transport parameters, completion and alerts;
application close requests; recovery acknowledgments, losses, congestion state
and probe requests; monotone clock ticks in milliseconds. Outputs are ordered
queues of packets and UDP datagrams, TLS byte deliveries, stream frames,
application notifications, endpoint token requests and recovery notifications.
`Step` appends its effect list to the output queue; consuming that queue does
not change protocol state. `Run` together with `EngineDuties`,
`RecoveryContract`, `BoundaryContract` and `TlsContract` defines a conforming
connection. `EndpointExecution` gathers every connection of an endpoint and adds
`TicketExecution` across them.
`VersionNegotiatedExecution` also requires every requested incompatible restart
to start a fresh connection and TLS/ALPN negotiation.

Protocol correspondence: Frame constructors correspond to QuicSpec.Frame in
protocols/quic/verification/spec/QuicProtoSpec.lean; ACK fields retain the same shape; recovery receives their expanded
closed intervals. Packet/Header are the connection metadata projection of
QuicSpec.Packet and PacketSendCtx, not another wire codec. The protocol layer
performs parsing, packet protection, Retry integrity, reserved-bit checks after
authentication and constant-time reset token comparison. It must use the keys,
packet number spaces and generations prescribed here, and never decrypt 1-RTT
before TLS completion. TLS implements RFC 9001 sections 4.2, 4.4, 4.6.1,
8.1 to 8.4 and RFC 9369 section 5 (`TlsContract` and `TicketExecution`; ALPN and the parameter
extension are `Step.noProtocol` and `Step.missingParameters`):
TLS 1.3 or later, server identity authentication, version-compatible ALPN,
transport parameter extension, no post-handshake CertificateRequest,
EndOfEarlyData, compatibility records or TLS KeyUpdate. NewSessionTicket's
early_data limit, if present, is 0xffffffff even when early data is not used;
any other value is reported through close as PROTOCOL_VIOLATION. Other peer violations
are delivered as fatal alerts, including unexpected_message for KeyUpdate.
Streams owns RFC 9000 sections 2 to 4 and the associated frame semantics;
it must accept or reject a frame before its enclosing packet is acknowledged.
UDP/IP never fragments outgoing datagrams and sets DF on every IPv4 path
(endpoint `QuicEndpointSpec.UdpSendOk`, a premise of every endpoint operation that hands UDP a datagram).
If available, IP applies the endpoint's IPv6 flow label; its unlinkability (RFC 9000
section 9.7) is an assumed contract on endpoint `QuicEndpointSpec.Crypto.flowLabel`.
The endpoint supplies unlinkable connection IDs, unpredictable challenge data,
unique protected address-bound NEW_TOKEN values with expiry and replay limits,
and validates Retry and connection attribution. These are source obligations,
not caller-selected booleans that waive connection rules. PMTUD is provided
by IP under the explicit contract below. No Rust or proof implementation is
assumed.
The packet-protection layer MUST buffer protected packets that might become
processable while TLS is working asynchronously (RFC 9001 section 4.1.4),
retry them once keys are available, and continue processing other packets.
Raw packets awaiting keys are owned there; the connection's Packet event is
the resulting decoded metadata, not an invitation to decrypt before completion.

This specification has no dependency on a Rust translation. Packet protection
and TLS authentication are input facts, not implementations of cryptography:
a packet event says which key generation authenticated it, and TLS events say
which secrets and which handshake outcome TLS produced. Recovery is a
neighboring machine: its notifications are constrained below (RecoveryContract)
and its RTT estimator and controller are given as reference definitions.
Stream frames are delivered to the stream machine without interpreting them.
Times and durations are milliseconds. ACK Delay alone is a wire quantity in
microseconds scaled by ack_delay_exponent, converted on delivery to recovery.

Scope. The parts of RFC 9000, RFC 9001 and RFC 9002 that a stock QUIC version 1 or 2
client or server connection uses: the handshake over Initial and Handshake
packets, separate TLS read and write levels, CRYPTO buffering, transport
parameters, ALPN outcome, connection IDs (NEW_CONNECTION_ID,
RETIRE_CONNECTION_ID and the preferred_address connection ID), path validation
(PATH_CHALLENGE and PATH_RESPONSE), responding to a peer's address change
(NAT rebinding or peer migration) with per-address anti-amplification and the
congestion reset of section 9.4, NEW_TOKEN, a client's handling of a received
Version Negotiation packet (section 6.2), key update, AEAD confidentiality and
integrity limits, packet number encoding and decoding, ACK generation, idle
timeout, immediate close with its closing and draining states, detection of
stateless resets, datagram size rules, congestion admission, PTO probes and the
recovery interface.

Left out, with reasons:
* 0-RTT (RFC 9001 sections 4.6 and 4.7): this engine never offers or accepts
  early data. It holds no 0-RTT keys, so 0-RTT packets are never decrypted.
* Changing this connection's local address is an application option
  (RFC 9000 section 9.1 MAY), not a requirement for a single local socket.
  Peer migration and the client's preferred-address procedure are included.
  A server advertising a preferred local address needs a separate socket
  binding and endpoint routing to that connection, as section 9.6.2 requires.
  This engine does not advertise one; accepting a peer's preferred address
  does not depend on that optional server feature.
* Sending stateless resets, Version Negotiation and Retry, and Retry integrity
  checking (RFC 9000 sections 6.1, 10.3 and 17.2.5; RFC 9001 section 5.8):
  these are endpoint duties performed without connection state. A client
  connection takes a Retry the endpoint has already validated. A server
  connection learns from the endpoint whether the client's Initial carried a
  token the endpoint validated (a Retry token, section 8.1.2, or a NEW_TOKEN
  token, section 8.1.3); see `initial`. Receiving a Version Negotiation packet
  depends on connection state and is in scope.
* DPLPMTUD (RFC 9000 sections 14.3 and 14.4) is the alternative to PMTUD.
  This engine uses IP PMTUD (section 14.2.1); IP owns the ICMP codec and
  routing details. The connection enforces size bounds and validated updates.
* Requesting retirement of local connection IDs with a nonzero Retire Prior To
  (RFC 9000 sections 5.1.2 and 19.15): optional ("An endpoint might need to
  stop accepting previously issued connection IDs ... can cause its peer to
  retire connection IDs"). This engine keeps accepting every connection ID it
  issued until the peer retires it, so it always sends Retire Prior To 0 and
  never exceeds the peer's active_connection_id_limit.
* Sending ECT markings and validating ECN paths (RFC 9000 section 13.4.2)
  are optional and disabled. Required receiver feedback (section 13.4.1) is
  included whenever IP supplies ECN metadata; peer counts reach recovery.
* Bursts above the initial window on a path known to absorb them (RFC 9002
  section 7.7 MAY): this engine has no such knowledge of a path, so it limits
  bursts as the section's SHOULD says (`RecoveryContract.paced`).
* Extension frames (DATAGRAM, ACK frequency) are defined by other documents.
  Versions one and two and RFC 9368 negotiation are included.
* Stream, flow-control and stream-limit frames: the stream machine.

MUST and MUST NOT are premises or fixed results; SHOULD is required here.
MAY and unspecified policies remain permitted alternatives. Optional features
disabled above impose no requirement to offer those features. The spin bit is
disabled: incoming values are ignored and the protocol sender chooses random
outgoing values (RFC 9000 section 17.4).
-/

namespace QuicConnSpec

open QuicSpec

/-- RFC 9000 section 7: the role of the other endpoint. -/
def _root_.QuicSpec.Role.peer : Role → Role
  | .client => .server
  | .server => .client

/-- RFC 9001 sections 4.1.1 and 4.1.2; RFC 9000 section 10: handshaking until
TLS completes, active (complete, not confirmed), confirmed, then the closing,
draining and discarded states. -/
inductive State where
  | handshaking | active | confirmed | closing | draining | closed
  deriving DecidableEq

/-- RFC 9000 section 12.3: independent Initial, Handshake and Application spaces. -/
inductive Space where
  | initial | handshake | application
  deriving DecidableEq

/-- RFC 9001 section 4.1.4: encryption levels progress from Initial through
Handshake to 1-RTT (0-RTT is not used by this engine). -/
def Space.rank : Space → Nat
  | .initial => 0
  | .handshake => 1
  | .application => 2

/-- RFC 9000 sections 8, 9 and 9.4: a peer's network address, its IP address
and UDP port. A change of `port` alone is the case section 9.4 lets an
endpoint treat as NAT rebinding. -/
structure Address where
  host : List UInt8
  port : Nat
  deriving DecidableEq

/-- RFC 9000 section 10: states in which the connection still processes frames. -/
def Live (s : State) : Prop :=
  s = .handshaking ∨ s = .active ∨ s = .confirmed

instance : DecidablePred Live := fun s => by unfold Live; infer_instance

/-- RFC 9000 section 10.2: closing and draining retain state until a deadline. -/
def Retiring (s : State) : Prop := s = .closing ∨ s = .draining

/-- RFC 9000 section 20; RFC 9001 sections 4.8 and 6: transport error codes,
TLS alerts (CRYPTO_ERROR), unknown transport codes and application codes. -/
inductive Error where
  | noError | internal | connectionRefused | flowControl | streamLimit | streamState
  | finalSize | frameEncoding | transportParameter | connectionIdLimit | protocolViolation
  | invalidToken | applicationError | cryptoBuffer | keyUpdate | aeadLimit | noViablePath
  | versionNegotiation
  | crypto (alert : Nat) | other (code : Nat) | application (code : Nat)
  deriving DecidableEq

/-- RFC 9000 sections 20.1 and 20.2; RFC 9001 section 4.8: wire codes. -/
def Error.code : Error → Nat
  | .noError => 0x00
  | .internal => 0x01
  | .connectionRefused => 0x02
  | .flowControl => 0x03
  | .streamLimit => 0x04
  | .streamState => 0x05
  | .finalSize => 0x06
  | .frameEncoding => 0x07
  | .transportParameter => 0x08
  | .connectionIdLimit => 0x09
  | .protocolViolation => 0x0a
  | .invalidToken => 0x0b
  | .applicationError => 0x0c
  | .cryptoBuffer => 0x0d
  | .keyUpdate => 0x0e
  | .aeadLimit => 0x0f
  | .noViablePath => 0x10
  | .versionNegotiation => 0x11
  | .crypto alert => 0x100 + alert
  | .other code => code
  | .application code => code

/-- RFC 9000 section 19.19: type 0x1c carries transport codes, 0x1d application codes. -/
def Error.Transport : Error → Prop
  | .application _ => False
  | _ => True

/-- RFC 9000 sections 6.2, 10.1, 10.3.1 and 12.3; RFC 9001 section 6.6: ways
the connection ends without sending CONNECTION_CLOSE. -/
inductive Silent where
  | idle | numbers | keys | reset | version
  deriving DecidableEq

/-- RFC 9001 section 5.3: AEAD functions QUIC version 1 can negotiate.
TLS_AES_128_CCM_8_SHA256 "MUST NOT be negotiated" and is absent. -/
inductive Aead where
  | aes128Gcm | aes256Gcm | chacha20Poly1305 | aes128Ccm
  deriving DecidableEq

/-- RFC 9001 section 6.6: n packets protected with one key exceed the
confidentiality limit: 2^23 for AES-GCM, 2^21.5 for AES-CCM (n^2 > 2^43),
and none for ChaCha20-Poly1305 ("can be disregarded"). "Endpoints that limit
the size of packets MAY use higher confidentiality and integrity limits"
(section 6.6): with `small`, the limits for packets of at most 2^11 bytes from
Appendix B apply instead, 2^28 for AES-GCM (B.1.1) and 2^26.5 for AES-CCM
(n^2 > 2^53, B.2). -/
def ExceedsConfidentiality (small : Bool) : Aead → Nat → Prop
  | .aes128Gcm, n => if small then 2^28 < n else 2^23 < n
  | .aes256Gcm, n => if small then 2^28 < n else 2^23 < n
  | .chacha20Poly1305, _ => False
  | .aes128Ccm, n => if small then 2^53 < n * n else 2^43 < n * n

/-- RFC 9001 section 5: "Initial packets use AEAD_AES_128_GCM"; the other
spaces use the AEAD of the negotiated cipher suite. -/
def SpaceAead (negotiated : Aead) : Space → Aead
  | .initial => .aes128Gcm
  | _ => negotiated

/-- RFC 9001 section 6.6: n failed decryptions exceed the integrity limit:
2^52 for AES-GCM, 2^36 for ChaCha20-Poly1305, 2^21.5 for AES-CCM. With
`small`, for an endpoint that does not "attempt to remove protection from
packets larger than 2^11 bytes" (Appendix B.1.2), the Appendix B limits apply:
2^57 for AES-GCM (B.1.2, the AES-128 value, which the RFC recommends for
AES-256 as well) and 2^26.5 for AES-CCM (B.2). Appendix B gives no
size-dependent limit for ChaCha20-Poly1305. -/
def ExceedsIntegrity (small : Bool) : Aead → Nat → Prop
  | .aes128Gcm, n => if small then 2^57 < n else 2^52 < n
  | .aes256Gcm, n => if small then 2^57 < n else 2^52 < n
  | .chacha20Poly1305, n => 2^36 < n
  | .aes128Ccm, n => if small then 2^53 < n * n else 2^43 < n * n

/-- RFC 9368 sections 3 and 4: the protocol decoder's result. This is
metadata, not a second encoding or parsing relation. -/
inductive VersionParameter where
  | malformed
  | parsed (chosen : Nat) (available : List Nat)
  deriving DecidableEq

/-- RFC 9000 sections 7.3, 7.4 and 18.2: decoded peer values, with defaults
for absent parameters. Unknown parameters are ignored after the identifier
list is checked. The preferred address is its connection ID and reset token. -/
structure Parameters where
  identifiers : List Nat
  sourceId : Option (List UInt8)
  originalId : Option (List UInt8)
  retryId : Option (List UInt8)
  resetToken : Option (List UInt8)
  preferredAddress : Option (List UInt8 × List UInt8)
  preferredAddresses : List Address
  disableActiveMigration : Bool
  maxIdleTimeout : Nat
  maxUdpPayload : Nat
  ackDelayExponent : Nat
  maxAckDelay : Nat
  activeIdLimit : Nat
  bidiStreams : Nat
  uniStreams : Nat
  initialMaxData : Nat
  initialMaxStreamDataBidiLocal : Nat
  initialMaxStreamDataBidiRemote : Nat
  initialMaxStreamDataUni : Nat
  /-- RFC 9368 sections 3 and 4: absent, malformed, or the authenticated
  protocol decoder's chosen version and ordered available versions. -/
  versionInformation : Option VersionParameter := none
  deriving DecidableEq

/-- RFC 9000 sections 7.3, 7.4.1 and 18.2: values whose violation MUST be a
TRANSPORT_PARAMETER_ERROR: presence matches decoded values, defaults, the
presence of initial_source_connection_id and (from a server)
original_destination_connection_id, server-only parameters from a client,
sizes and numeric limits, and no preferred address with a zero-length ID. -/
def ParameterValues (receiver : Role) (p : Parameters) : Prop :=
  (∀ id ∈ p.identifiers, id < 2^62) ∧
  (15 ∈ p.identifiers ↔ p.sourceId.isSome = true) ∧
  (0 ∈ p.identifiers ↔ p.originalId.isSome = true) ∧
  (16 ∈ p.identifiers ↔ p.retryId.isSome = true) ∧
  (17 ∈ p.identifiers ↔ p.versionInformation.isSome = true) ∧
  (2 ∈ p.identifiers ↔ p.resetToken.isSome = true) ∧
  (13 ∈ p.identifiers ↔ p.preferredAddress.isSome = true) ∧
  (1 ∉ p.identifiers → p.maxIdleTimeout = 0) ∧
  (3 ∉ p.identifiers → p.maxUdpPayload = 65527) ∧
  (10 ∉ p.identifiers → p.ackDelayExponent = 3) ∧
  (11 ∉ p.identifiers → p.maxAckDelay = 25) ∧
  (14 ∉ p.identifiers → p.activeIdLimit = 2) ∧
  (8 ∉ p.identifiers → p.bidiStreams = 0) ∧
  (9 ∉ p.identifiers → p.uniStreams = 0) ∧
  p.sourceId.isSome = true ∧
  p.identifiers.Nodup ∧
  (12 ∈ p.identifiers ↔ p.disableActiveMigration = true) ∧
  (p.preferredAddress = none → p.preferredAddresses = []) ∧
  (p.preferredAddress.isSome = true → p.preferredAddresses ≠ []) ∧
  (∀ address ∈ p.preferredAddresses,
    address.host.length ∈ [4, 16] ∧ 0 < address.port ∧ address.port < 65536) ∧
  (receiver = .client → p.originalId.isSome = true) ∧
  (receiver = .server → p.originalId = none ∧ p.retryId = none ∧
    p.resetToken = none ∧ p.preferredAddress = none) ∧
  (∀ cid, p.sourceId = some cid → cid.length ≤ 20) ∧
  (∀ cid, p.originalId = some cid → cid.length ≤ 20) ∧
  (∀ cid, p.retryId = some cid → cid.length ≤ 20) ∧
  (∀ token, p.resetToken = some token → token.length = 16) ∧
  (∀ cid token, p.preferredAddress = some (cid, token) →
    1 ≤ cid.length ∧ cid.length ≤ 20 ∧ token.length = 16 ∧ p.sourceId ≠ some []) ∧
  p.maxIdleTimeout < 2^62 ∧
  1200 ≤ p.maxUdpPayload ∧ p.maxUdpPayload < 2^62 ∧
  p.ackDelayExponent ≤ 20 ∧ p.maxAckDelay < 2^14 ∧
  2 ≤ p.activeIdLimit ∧ p.activeIdLimit < 2^62 ∧
  p.bidiStreams ≤ 2^60 ∧ p.uniStreams ≤ 2^60 ∧
  (4 ∉ p.identifiers → p.initialMaxData = 0) ∧
  (5 ∉ p.identifiers → p.initialMaxStreamDataBidiLocal = 0) ∧
  (6 ∉ p.identifiers → p.initialMaxStreamDataBidiRemote = 0) ∧
  (7 ∉ p.identifiers → p.initialMaxStreamDataUni = 0) ∧
  p.initialMaxData < 2^62 ∧ p.initialMaxStreamDataBidiLocal < 2^62 ∧
  p.initialMaxStreamDataBidiRemote < 2^62 ∧ p.initialMaxStreamDataUni < 2^62

/-- RFC 9000 section 7.3: the authenticated connection IDs match those used in
Initial packets, and retry_source_connection_id is present exactly after a
Retry. A violation is TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION. -/
def IdsMatch (receiver : Role) (original peer : List UInt8)
    (retry : Option (List UInt8)) (p : Parameters) : Prop :=
  p.sourceId = some peer ∧
  (receiver = .client → p.originalId = some original ∧ p.retryId = retry)

/-- RFC 9000 section 18.2: the values this endpoint advertises in its own
transport parameters. Times are milliseconds; 0 disables the idle timeout.
RFC 9001 section 8.1: `protocols` are the ALPN protocols a client offers or a
server accepts. RFC 9001 section 6.6 and Appendix B: the AEAD limit choices.
The large confidentiality allowance requires every protected packet to be
at most 2^11 bytes, enforced by Step.send even when PMTUD allows larger
datagrams. `largeConfidentiality` selects that allowance. `smallPackets` says the endpoint never attempts to remove protection
from a packet larger than 2^11 bytes (such packets are dropped, see
`Routable`), which permits the higher integrity limits. -/
structure Local where
  maxIdleTimeout : Nat
  maxAckDelay : Nat
  activeIdLimit : Nat
  protocols : List (List UInt8)
  largeConfidentiality : Bool
  smallPackets : Bool
  ackDelayExponent : Nat := 3
  closeResponseInterval : Nat := 1
  maxIssuedIds : Nat := 2^62
  maxUdpPayload : Nat := 65527
  idEntropy : Nat := 0
  /-- RFC 9000 section 7.5: the CRYPTO bytes held per encryption level and
  not yet delivered to TLS. At least the 4096 bytes the RFC requires
  (`LocalValid`); exceeding it is CRYPTO_BUFFER_EXCEEDED or, after the
  handshake, discarding CRYPTO frames. -/
  cryptoBuffer : Nat := 65536
  /-- RFC 9000 sections 12.3 and 13.2.3: how many packet numbers below the
  next expected one each number space tracks for duplicate detection and
  acknowledgment. The receive floor follows the largest received number. -/
  receiveWindow : Nat := 65536
  /-- RFC 9368 section 2.3; RFC 9001 section 4.3: Initial packets a server
  retains for conversion before it knows the version. Further ones are dropped
  (RFC 9000 section 21.9). -/
  firstFlightLimit : Nat := 64
  /-- RFC 9000 sections 13.1 and 21.9: received packets whose stream frames the
  stream engine has not yet accepted or rejected. A packet that would exceed it
  is dropped before processing and is not acknowledged. -/
  pendingLimit : Nat := 64
  /-- RFC 9000 sections 8.2.2 and 21.9: queued PATH_RESPONSE data. A packet
  whose PATH_CHALLENGE frames would exceed it is dropped before processing. -/
  responseLimit : Nat := 64
  /-- RFC 9000 sections 8, 9 and 21.9: peer addresses the connection holds state
  for (`Known`). A packet from a further new address is dropped before
  processing. -/
  pathLimit : Nat := 8
  /-- RFC 9002 section 2: sent packets the connection tracks as outstanding
  (`SentHeld`: neither acknowledged nor declared lost). The sender's own
  refusal: with this many outstanding, a live connection sends nothing more
  until an acknowledgment or a loss frees one (`Step.send`'s `room`). -/
  sentLimit : Nat := 128
  /-- RFC 9368 sections 2.1 and 4: actual preference order, retained across
  attempts and used again for the authenticated downgrade check. -/
  versions : List Nat := [1]
  parseVersions : List Nat := [1]
  offeredVersions : List Nat := [1]
  startVersion : Nat := 1
  originalVersion : Nat := 1
  actedOnVn : Option (List Nat) := none
  /-- RFC 9368 section 3: the client's ordered compatible offer. The
  singleton disables conversion. All configured ALPNs work over both
  versions (RFC 9369 section 7); no unknown version is presumed compatible. -/
  compatibleVersions : List Nat := [1]
  fullyDeployed : List Nat := [1]

/-- RFC 9368 sections 2.2 and 2.3; RFC 9369 section 4: compatibility is
explicitly specified in both directions only for these two versions. -/
def KnownVersion (v : Nat) : Prop := (Version.ofWire? v).isSome = true

/-- RFC 9368 sections 2.1 and 4: the actual client selection policy.
An offer containing Original is ignored, including in the later downgrade
counterfactual. Otherwise the first mutually supported preference is used. -/
def SelectVersion (config : Local) (offered : List Nat) : Option Nat :=
  if config.originalVersion ∈ offered then some config.originalVersion
  else config.versions.find? (fun v => offered.contains v)

/-- RFC 9000 sections 7.4 and 18.2: a locally supplied configuration must
be encodable and valid before a connection is created. -/
def LocalValid (config : Local) : Prop :=
  config.maxIdleTimeout < 2^62 ∧ config.maxAckDelay < 2^14 ∧
  2 ≤ config.activeIdLimit ∧ config.activeIdLimit < 2^62 ∧
  config.ackDelayExponent ≤ 20 ∧ 0 < config.closeResponseInterval ∧ 2 ≤ config.maxIssuedIds ∧
  1200 ≤ config.maxUdpPayload ∧ config.maxUdpPayload < 2^62 ∧
  config.versions.Nodup ∧ config.startVersion ∈ config.parseVersions ∧
  (∀ v ∈ config.parseVersions, KnownVersion v) ∧
  (∀ v ∈ config.versions, v ∈ config.parseVersions) ∧
  (∀ v ∈ config.offeredVersions, v ∈ config.versions) ∧
  config.startVersion ∈ config.compatibleVersions ∧
  (∀ v ∈ config.compatibleVersions, v ∈ config.parseVersions) ∧
  (∀ v ∈ config.fullyDeployed, v ∈ config.versions) ∧
  4096 ≤ config.cryptoBuffer ∧ 1 ≤ config.receiveWindow ∧ 1 ≤ config.firstFlightLimit ∧
  1 ≤ config.pendingLimit ∧ 1 ≤ config.responseLimit ∧ 1 ≤ config.pathLimit ∧
  2 ≤ config.sentLimit ∧
  (match config.actedOnVn with
   | none => config.startVersion = config.originalVersion
   | some offered => config.originalVersion ∉ offered ∧
       SelectVersion config offered = some config.startVersion)

/-- RFC 9000 sections 12.3 and 17.1: a reservation takes any unused number at
or above the counter, below 2^62-1, and consumes it even if sealing fails. -/
inductive Reserve : Nat → Nat → Nat → Prop where
  | next (above : n ≤ number) (room : number + 1 < 2^62) (first : n = 0 → number = 0) :
      Reserve n number (number + 1)

/-- RFC 9000 section 17.1 and Appendix A.3: closest candidate, with the higher
candidate chosen at the half-window tie, subject to the packet number bound.
The shared sample reconstruction `SerialArithmetic.Quic.appendixCandidate`,
which counts the field in octets; `Routable` admits only whole-octet fields
of 8, 16, 24 or 32 bits (`QuicConnSpec.SerialEquivalence.routable_iff`). -/
def DecodeNumber (truncated bits expected : Nat) : Nat :=
  SerialArithmetic.Quic.appendixCandidate expected (bits / 8) truncated

/-- RFC 9001 section 4.1.3; RFC 9000 section 19.6: per-level CRYPTO data,
not flow controlled, with no FIN or final size. -/
structure Crypto where
  bytes : Nat → Option UInt8
  delivered : Nat

/-- RFC 9000 sections 7.5 and 19.6: retain the first accepted byte on
overlap; the stream end stays below 2^62. Accepting more than the minimum
buffer is the RFC's permitted expansion. -/
def Insert (s : Crypto) (offset : Nat) (data : List UInt8) (t : Crypto) : Prop :=
  offset + data.length < 2^62 ∧ t.delivered = s.delivered ∧
  ∀ i, t.bytes i = match s.bytes i with
    | some b => some b
    | none => if offset ≤ i then data[i - offset]? else none

/-- RFC 9001 section 4.1.3: k is reachable from the delivery cursor without a gap;
bytes up to k are in order, and bytes past the end of such a run are out of order. -/
def Frontier (c : Crypto) (k : Nat) : Prop :=
  c.delivered ≤ k ∧ ∀ i, c.delivered ≤ i → i < k → c.bytes i ≠ none

/-- RFC 9000 section 7.5: count distinct received bytes beyond every
gap-free prefix, not absent bytes in offset gaps. TLS owns in-order buffering.
Only more than 4096 actual out-of-order bytes can exceed the minimum capacity;
FrameStep.crypto accepts more, up to the configured buffer (`CryptoFull`). -/
def BeyondWindow (c : Crypto) (offset : Nat) (data : List UInt8) : Prop :=
  ∀ t k, Insert c offset data t → Frontier t k →
    ∃ buffered : List Nat, buffered.Nodup ∧ 4096 < buffered.length ∧
      ∀ i ∈ buffered, k ≤ i ∧ t.bytes i ≠ none

/-- Memory accounting: at most `n` things satisfy `P`. Every list of distinct
things satisfying `P` has at most `n` entries, so the set is finite with at
most `n` elements. -/
def AtMost (P : α → Prop) (n : Nat) : Prop :=
  ∀ items : List α, items.Nodup → (∀ x ∈ items, P x) → items.length ≤ n

/-- RFC 9000 section 7.5: the CRYPTO bytes the connection holds for TLS: received
and not yet delivered, in order or not. Delivered bytes are TLS's. -/
def CryptoHeld (c : Crypto) (i : Nat) : Prop := c.delivered ≤ i ∧ c.bytes i ≠ none

/-- The held CRYPTO bytes that are in order: contiguous from the delivery
cursor, waiting only for TLS to take them (`Step.deliver`, read credit). -/
def CryptoPending (c : Crypto) (i : Nat) : Prop := c.delivered ≤ i ∧ Frontier c (i + 1)

/-- The held CRYPTO bytes that are out of order: past a gap. RFC 9000 section
7.5: "Implementations MUST support buffering at least 4096 bytes of data
received in out-of-order CRYPTO frames." -/
def CryptoAhead (c : Crypto) (i : Nat) : Prop :=
  c.delivered ≤ i ∧ c.bytes i ≠ none ∧ ¬ Frontier c (i + 1)

/-- RFC 9000 section 7.5: the buffer limit, counted separately for
out-of-order bytes (the section's minimum is about these) and for in-order
bytes TLS has not taken yet. -/
def CryptoRoom (limit : Nat) (c : Crypto) : Prop :=
  AtMost (CryptoAhead c) limit ∧ AtMost (CryptoPending c) limit

/-- RFC 9000 section 7.5: inserting the frame would exceed the buffer at this
level ("If an endpoint's buffer is exceeded"). -/
def CryptoFull (limit : Nat) (c : Crypto) (offset : Nat) (data : List UInt8) : Prop :=
  ∀ t, Insert c offset data t → ¬ CryptoRoom limit t

/-- RFC 9001 sections 4.1.3 and 4.1.4: only contiguous bytes at the current
cursor can reach TLS, once, in order, under their original encryption level. -/
def Deliver (s : Crypto) (data : List UInt8) (t : Crypto) : Prop :=
  t.bytes = s.bytes ∧ t.delivered = s.delivered + data.length ∧
  ∀ i b, data[i]? = some b → s.bytes (s.delivered + i) = some b

/-- RFC 9000 section 19.3: closed ACK ranges, highest first. -/
def AckRanges : List (Nat × Nat) → Prop
  | [] => False
  | [(lo, hi)] => lo ≤ hi ∧ hi < 2^62
  | (lo, hi) :: (nextLo, nextHi) :: rest =>
      lo ≤ hi ∧ hi < 2^62 ∧ nextHi + 2 ≤ lo ∧
      AckRanges ((nextLo, nextHi) :: rest)

/-- RFC 9000 section 19.3: the packet numbers covered by a range list. -/
def Covers (ranges : List (Nat × Nat)) (n : Nat) : Prop :=
  ∃ lo hi, (lo, hi) ∈ ranges ∧ lo ≤ n ∧ n ≤ hi

/-- RFC 9000 section 13.4.1: IP metadata, not part of a QUIC packet. -/
inductive EcnMark where
  | notEct | ect0 | ect1 | ce
  deriving DecidableEq

/-- RFC 9000 section 13.4.1: count each processed QUIC packet once in its
own number space, including each packet in a coalesced datagram. -/
def countEcn (counts : EcnCounts) : Option EcnMark → EcnCounts
  | some .ect0 => { counts with ect0 := counts.ect0 + 1 }
  | some .ect1 => { counts with ect1 := counts.ect1 + 1 }
  | some .ce => { counts with ce := counts.ce + 1 }
  | _ => counts

/-- RFC 9000 section 19.3.1: semantic expansion of decoded ACK fields to
closed packet number intervals; this is not a wire parser. -/
def AckTail (previous : Nat) : List AckRange → List (Nat × Nat)
  | [] => []
  | r :: rest =>
      let high := previous - r.gap - 2
      let low := high - r.len
      (low, high) :: AckTail low rest

/-- RFC 9000 section 19.3.1: combine the first and subsequent ACK ranges. -/
def AckIntervals (largest first : Nat) (ranges : List AckRange) : List (Nat × Nat) :=
  (largest - first, largest) :: AckTail (largest - first) ranges

/-- RFC 9000 section 19.3.1: subtraction must not underflow. The protocol
decoder checks these bounds; the connection uses the resulting intervals. -/
def AckTailValid (previous : Nat) : List AckRange → Prop
  | [] => True
  | r :: rest => r.gap + 2 + r.len ≤ previous ∧
      AckTailValid (previous - r.gap - 2 - r.len) rest

/-- RFC 9000 section 19: corresponds to protocol QuicSpec.Frame. Stream
frames retain their complete fields for delivery to the stream engine. -/
inductive Frame where
  | padding | ping
  | ack (largest ackDelay firstRange : Nat) (ranges : List AckRange) (ecn : Option EcnCounts)
  | crypto (offset : Nat) (data : List UInt8)
  | newToken (token : List UInt8)
  | newConnectionId (sequence retirePriorTo : Nat) (cid resetToken : List UInt8)
  | retireConnectionId (sequence : Nat)
  | pathChallenge (data : List UInt8)
  | pathResponse (data : List UInt8)
  | connectionCloseQuic (errorCode frameType : Nat) (reason : List UInt8)
  | connectionCloseApp (code : Nat) (reason : List UInt8)
  | handshakeDone
  | resetStream (streamId appError finalSize : Nat)
  | stopSending (streamId appError : Nat)
  | stream (streamId offset : Nat) (data : List UInt8) (fin : Bool)
  | maxData (maximum : Nat)
  | maxStreamData (streamId maximum : Nat)
  | maxStreams (dir : Dir) (maximum : Nat)
  | dataBlocked (maximum : Nat)
  | streamDataBlocked (streamId maximum : Nat)
  | streamsBlocked (dir : Dir) (maximum : Nat)
  | unknown (kind : Nat)
  deriving DecidableEq

/-- RFC 9000 sections 13.1 and 19.3: an ACK frame's expanded intervals. -/
def Frame.ackRanges : Frame → List (Nat × Nat)
  | .ack largest _ first ranges _ => AckIntervals largest first ranges
  | _ => []

/-- RFC 9000 sections 13.2.1 and 19.3: whether this ACK covers a packet. -/
def Frame.ackCovers (frame : Frame) (number : Nat) : Bool :=
  frame.ackRanges.any (fun r => decide (r.1 ≤ number ∧ number ≤ r.2))

/-- RFC 9000 Table 3 and sections 12.5, 19.7 and 19.20: frames allowed in each
packet number space for a sender role. Only CONNECTION_CLOSE 0x1c, PADDING,
PING, ACK and CRYPTO may appear in Initial and Handshake packets; NEW_TOKEN and
HANDSHAKE_DONE are server-only. -/
def FrameAllowed (sender : Role) (space : Space) : Frame → Prop
  | .padding | .ping | .ack .. | .crypto .. | .connectionCloseQuic .. => True
  | .connectionCloseApp .. | .stream .. | .resetStream .. | .stopSending ..
  | .maxData .. | .maxStreamData .. | .maxStreams .. | .dataBlocked ..
  | .streamDataBlocked .. | .streamsBlocked .. | .newConnectionId .. | .retireConnectionId ..
  | .pathChallenge .. | .pathResponse .. => space = .application
  | .newToken .. | .handshakeDone => space = .application ∧ sender = .server
  | .unknown _ => False

/-- RFC 9000 sections 2 to 4: frames whose state belongs to the stream engine. -/
def StreamFrame : Frame → Prop
  | .resetStream .. | .stopSending .. | .stream .. | .maxData .. | .maxStreamData ..
  | .maxStreams .. | .dataBlocked .. | .streamDataBlocked .. | .streamsBlocked .. => True
  | _ => False

/-- RFC 9000 section 9.1: "PATH_CHALLENGE, PATH_RESPONSE, NEW_CONNECTION_ID,
and PADDING frames are "probing frames", and all other frames are "non-probing
frames"." -/
def ProbingFrame : Frame → Bool
  | .pathChallenge _ | .pathResponse _ | .newConnectionId .. | .padding => true
  | _ => false

/-- RFC 9000 section 9.1: "A packet containing only probing frames is a
"probing packet"". -/
def Probing (frames : List Frame) : Prop := frames.all ProbingFrame = true

/-- RFC 9000 section 13.2 and Table 3: PADDING, ACK and CONNECTION_CLOSE do
not elicit ACKs; every other frame does. -/
def Eliciting : Frame → Bool
  | .padding | .ack .. | .connectionCloseQuic .. | .connectionCloseApp .. => false
  | _ => true

/-- RFC 9002 section 2; RFC 9000 Table 3: ack-eliciting frames and PADDING
count toward bytes in flight. -/
def CountsInFlight (frames : List Frame) : Bool :=
  frames.any (fun f => Eliciting f || f == .padding)

/-- RFC 9002 section 2: a packet is in flight when it counts toward bytes in flight. -/
def InFlight (frames : List Frame) : Prop := CountsInFlight frames = true

/-- RFC 9000 sections 16 and 19: decoded fields stay in range. NEW_CONNECTION_ID
lengths outside 1..20 and Retire Prior To above the sequence number are
FRAME_ENCODING_ERROR (section 19.15); path data is 8 bytes (19.17, 19.18);
a CRYPTO frame ends at or below 2^62-1 (19.6). -/
def WellFormedFrame : Frame → Prop
  | .ack largest delay first ranges ecn => first ≤ largest ∧
      AckTailValid (largest - first) ranges ∧ AckRanges (AckIntervals largest first ranges) ∧
      delay < 2^62 ∧ (∀ counts, ecn = some counts →
        counts.ect0 < 2^62 ∧ counts.ect1 < 2^62 ∧ counts.ce < 2^62) ∧
      largest < 2^62 ∧ ranges.length < 2^62 ∧
      ∀ range ∈ ranges, range.gap < 2^62 ∧ range.len < 2^62
  | .crypto offset data => offset + data.length < 2^62
  | .newToken token => token.length < 2^62
  | .newConnectionId sequence retire cid token => sequence < 2^62 ∧ retire ≤ sequence ∧
      1 ≤ cid.length ∧ cid.length ≤ 20 ∧ token.length = 16
  | .retireConnectionId sequence => sequence < 2^62
  | .pathChallenge data | .pathResponse data => data.length = 8
  | .connectionCloseQuic error frameType reason => error < 2^62 ∧
      frameType < 2^62 ∧ reason.length < 2^62
  | .connectionCloseApp code reason => code < 2^62 ∧ reason.length < 2^62
  -- RFC 9000 sections 16 and 19.4--19.14: every numeric field must fit
  -- its varint. Semantic stream-count errors belong to the stream engine.
  | .resetStream id error size => id < 2^62 ∧ error < 2^62 ∧ size < 2^62
  | .stopSending id error => id < 2^62 ∧ error < 2^62
  | .stream id offset data _ => id < 2^62 ∧ offset + data.length < 2^62
  | .maxData maximum | .dataBlocked maximum => maximum < 2^62
  | .maxStreamData id maximum | .streamDataBlocked id maximum =>
      id < 2^62 ∧ maximum < 2^62
  | .maxStreams _ maximum | .streamsBlocked _ maximum => maximum < 2^62
  | .unknown _ => False
  | _ => True

/-- RFC 9000 sections 5.2, 12, 17 and 17.1; RFC 9001 sections 5 and 6:
packet metadata after header protection removal. `number` is the recovered
packet number from `bits` and `truncated`. For 1-RTT packets `generation` is
the key generation whose AEAD check the packet was tried against (the key phase
bit selects among previous, current and next keys). `authenticated` says whether
the AEAD check passed. `leadId` is the Destination Connection ID of the first
packet in the same UDP datagram, and `source` the peer address the datagram
came from. Each coalesced packet is its own event. -/
structure Packet where
  source : Address
  space : Space
  number : Nat
  bits : Nat
  truncated : Nat
  bytes : Nat
  datagramBytes : Nat
  version : Nat
  destinationId : List UInt8
  leadId : List UInt8
  sourceId : Option (List UInt8)
  token : List UInt8
  generation : Nat
  fixedBit : Bool
  reservedZero : Bool
  authenticated : Bool
  frames : List Frame
  ecn : Option EcnMark := none
  controlledReceiveTime : Nat := 0

/-- RFC 9000 sections 17.2 and 17.3.1: header fields the sender chooses.
`sourceId` is used in long headers, `token` in Initial packets and `keyPhase`
in short headers. `address` is the peer address the datagram goes to. -/
structure Header where
  address : Address
  destinationId : List UInt8
  sourceId : List UInt8
  token : List UInt8
  bits : Nat
  truncated : Nat
  keyPhase : Bool
  /-- RFC 9369 section 4.1: also selects protection for short headers,
  where the version has no wire field. -/
  version : Nat := 1
  deriving DecidableEq

/-- RFC 9000 sections 12.3, 13.3 and 9.4; RFC 9002 section 2: retained send
data, with the 1-RTT key generation that protected the packet and the
congestion epoch (path) it was sent in. -/
structure Sent where
  bytes : Nat
  time : Nat
  generation : Nat
  epoch : Nat
  frames : List Frame
  acknowledged : Bool
  lost : Bool
  address : Address

/-- RFC 9000 sections 8.2.1, 8.2.2, 12.2 and 14.1: a packet placed in the UDP
datagram being built, with the PATH_CHALLENGE data it carries. -/
structure Outgoing where
  space : Space
  bytes : Nat
  eliciting : Bool
  pathResponse : Bool
  challenges : List (List UInt8)
  destinationId : List UInt8
  address : Address

/-- RFC 9000 sections 5, 7, 8, 10, 12 and 13; RFC 9001 sections 4, 5 and 6:
connection state. `received` is a monotone history, even when an implementation
evicts records; `receiveFloor` allows bounded duplicate suppression. Peer
connection IDs other than sequence number 0 (the handshake ID, `peerId`) are
in `peerIds`; local ones other than 0 (`localId`) are in `localIds`.
Section 13.2.1: `ackOwed` maps each received ack-eliciting packet number that
no sent ACK frame has covered yet to the time by which one must.
Section 9: `peerAddress` is where non-probing packets go, `lastValidated` the
last validated peer address, `validating` the addresses with path validation
underway and `challenges` the PATH_CHALLENGE data sent to each. Section 8:
amplification is counted per peer address. Section 9.5: `sentPaths` and
`receivedPaths` pair connection IDs with the addresses they were used with.
Section 9.4: `pathEpoch` counts congestion resets. -/
structure Machine where
  role : Role
  phase : State
  version : Nat
  /-- RFC 9369 section 4.1: false until the server converts the first
  flight or the client learns the version from an authenticated packet. -/
  versionKnown : Bool := false
  firstFlight : List Packet := []
  handshakePeer : Address
  initialSealed : Nat → Nat := fun _ => 0
  initialFailures : Nat → Nat := fun _ => 0
  aead : Aead
  config : Local
  localId : List UInt8
  initialId : List UInt8
  originalId : List UInt8
  peerId : List UInt8
  retryId : Option (List UInt8)
  token : List UInt8
  authenticated : Bool
  parameters : Option Parameters
  localParameters : Option Parameters := none
  streamQueue : List Frame := []
  pendingStreamPackets : List (Space × Nat) := []
  next : Space → Nat
  readKeys : Space → Bool
  writeKeys : Space → Bool
  discarded : Space → Bool
  sealed : Space → Nat
  authFailures : Nat
  generation : Nat
  phaseFirstSent : Option Nat
  phaseFirstReceived : Option Nat
  updateTrigger : Option Nat := none
  previousKeys : Bool
  newKeysReceivedAt : Option Nat := none
  updateAcknowledgedAt : Option Nat := none
  updateUnacked : Bool
  received : Space → Nat → Bool
  receivedAt : Space → Nat → Nat := fun _ _ => 0
  largestEliciting : Space → Option Nat := fun _ => none
  ecnCounts : Space → EcnCounts := fun _ => ⟨0, 0, 0⟩
  ecnSeen : Space → Bool := fun _ => false
  largestReceived : Space → Option Nat
  largestNonProbing : Option Nat := none
  receiveFloor : Space → Nat
  crypto : Space → Crypto
  receiveHigh : Space → Nat
  cryptoDiscarding : Bool
  tlsReadLevel : Space
  tlsWriteLevel : Space
  readCredit : Space → Nat
  sendOffset : Space → Nat
  sendData : Space → Nat → Option UInt8
  sendAcked : Space → Nat → Bool
  peerAcked : Space → Nat → Bool
  sent : Space → Nat → Option Sent
  ackOwed : Space → Nat → Option Nat
  peerIds : Nat → Option (List UInt8 × List UInt8)
  peerSeqBound : Nat
  retirePriorTo : Nat
  retireQueue : Nat → Bool
  retireInFlight : Nat → Bool
  localIds : Nat → Option (List UInt8 × List UInt8)
  localIssued : Nat
  localSentBound : Nat
  localQueue : Nat → Bool
  /-- RFC 9000 section 13.3: a NEW_CONNECTION_ID frame for this sequence
  number was sent and not yet acknowledged, so a loss requeues it. -/
  localInFlight : Nat → Bool := fun _ => false
  /-- RFC 9000 section 19.16: the peer retired the handshake connection ID
  (sequence 0). Other retired local IDs are forgotten (`Machine.localRetired`). -/
  localZeroRetired : Bool := false
  tokenQueue : List (List UInt8)
  /-- RFC 9000 sections 8.1.3 and 13.3: NEW_TOKEN tokens sent and not yet
  acknowledged, so a loss requeues them. -/
  tokensInFlight : List (List UInt8) := []
  /-- Acknowledged HANDSHAKE_DONE (RFC 9000 section 13.3): its only member. -/
  controlAcked : List Frame := []
  pathResponses : List (Address × List UInt8)
  peerAddress : Address
  lastValidated : Address
  validating : Address → Bool
  mtuValidated : Address → Bool := fun _ => false
  challenges : List (Address × List UInt8)
  challengeAt : Address → Option Nat := fun _ => none
  challengeCount : Address → Nat := fun _ => 0
  validationDeadline : Address → Option Nat := fun _ => none
  preferredTarget : Option Address := none
  preferredAttempted : Bool := false
  routeMtuKnown : Address → Bool := fun _ => false
  smallChallenges : List (List UInt8)
  sentPaths : List (List UInt8 × Address)
  receivedPaths : List (List UInt8 × Address)
  pathEpoch : Nat
  receivedBytes : Address → Nat
  sentBytes : Address → Nat
  validated : Address → Bool
  now : Nat
  idleStart : Nat
  idleArmed : Bool
  pto : Nat
  closeDeadline : Option Nat
  closeError : Error
  closeReason : List UInt8
  closePending : Bool
  closeDatagram : Option (Nat × Address) := none
  closeResponseAt : Option Nat := none
  donePending : Bool
  maxDatagram : Nat
  pathMtu : Address → Nat := fun _ => 1200
  pathTooSmall : Address → Bool := fun _ => false
  window : Nat
  inFlight : Nat
  recoveryDeadline : Option Nat
  recoveryCredit : Bool
  probeOwed : Option Space
  probeBudget : Nat
  datagram : List Outgoing
  datagramProbe : Bool

/-- RFC 9368 sections 4 and 8: the legacy substitution is only for an
absent server parameter after a restart into version one. -/
def PeerVersionInformation (s : Machine) (p : Parameters) : Option (Nat × List Nat) :=
  match p.versionInformation with
  | some (.parsed chosen available) =>
      if chosen = 0 ∨ 2^32 ≤ chosen ∨
          available.any (fun v => v == 0 || decide (2^32 ≤ v)) = true ∨
          (s.role = .server ∧ chosen ∉ available)
      then none else some (chosen, available)
  | none => if s.role = .client ∧ s.config.actedOnVn.isSome ∧ s.config.startVersion = 1
      then some (1, [1]) else none
  | some .malformed => none

/-- RFC 9368 sections 3 and 4; RFC 9369 section 4: sender duties at the
TLS boundary. The client's first-flight offer remains unchanged even after
the server selects a different version. Server order has no semantics. -/
def LocalVersionInformation (s : Machine) (p : Parameters) : Prop :=
  (0x6b3343cf ∈ s.config.versions → p.versionInformation.isSome = true) ∧
  match p.versionInformation with
  | none => True
  | some .malformed => False
  | some (.parsed chosen available) =>
      chosen = (if s.role = .client then s.config.startVersion else s.version) ∧
      (s.role = .client → available = s.config.compatibleVersions) ∧
      (s.role = .server → ∀ v, v ∈ available ↔ v ∈ s.config.fullyDeployed)

/-- RFC 9368 sections 4 and 8: these are errors computed from actual
authenticated peer parameters and the retained client policy and offer. -/
inductive PeerVersionError (s : Machine) (p : Parameters) : Error → Prop where
  | malformed : p.versionInformation = some .malformed → PeerVersionError s p .transportParameter
  | invalid {chosen available} : p.versionInformation = some (.parsed chosen available) →
      (chosen = 0 ∨ 2^32 ≤ chosen ∨
        (∃ v ∈ available, v = 0 ∨ 2^32 ≤ v) ∨
        (s.role = .server ∧ chosen ∉ available)) → PeerVersionError s p .transportParameter
  | serverChosen {chosen available} : s.role = .server →
      PeerVersionInformation s p = some (chosen, available) → chosen ≠ s.config.startVersion →
      PeerVersionError s p .versionNegotiation
  | clientChosen {chosen available} : s.role = .client →
      PeerVersionInformation s p = some (chosen, available) → chosen ≠ s.version →
      PeerVersionError s p .versionNegotiation
  | notOffered {chosen available ownParameters} : s.role = .client →
      PeerVersionInformation s p = some (chosen, available) → s.localParameters = some ownParameters →
      (∃ own offer, ownParameters.versionInformation = some (.parsed own offer) ∧ chosen ∉ offer) →
      PeerVersionError s p .versionNegotiation
  | downgrade {chosen available} : s.role = .client → s.config.actedOnVn.isSome = true →
      PeerVersionInformation s p = some (chosen, available) →
      (available = [] ∨ SelectVersion s.config (available ++ [s.version]) ≠ some s.config.startVersion) →
      PeerVersionError s p .versionNegotiation
  | missing : s.role = .client → s.config.actedOnVn.isSome = true →
      p.versionInformation = none → s.config.startVersion ≠ 1 →
      PeerVersionError s p .versionNegotiation

/-- RFC 9368 sections 2.2 and 2.3: a server may choose its own preference,
but only from supported versions that this concrete client flight offers.
Without the parameter only identity conversion is available. -/
def CompatibleSelection (s : Machine) (v : Nat) : Prop :=
  v ∈ s.config.versions ∧ KnownVersion s.config.startVersion ∧ KnownVersion v ∧
  ∃ p, s.parameters = some p ∧
    (match p.versionInformation with
     | some (.parsed _ available) => v ∈ available
     | none => v = s.config.startVersion
     | some .malformed => False)

/-- RFC 9368 section 2.3; RFC 9369 sections 3 and 4.1: conversion on the
decoded packet projection. Header bits and protection are re-encoded using
the selected version by the protocol layer. No TLS bytes are regenerated. -/
def ConvertFirstFlight (version : Nat) (packets : List Packet) : List Packet :=
  packets.map (fun p => { p with version := version })

/-- RFC 9368 section 2.3 and RFC 9369 sections 3 and 4.1: conversion of
the actual retained first flight preserves its frame contents, CRYPTO offsets,
packet numbers and TLS transcript. Version one and two have identical frame
semantics; their header type mapping, salt and labels are the protocol
encoder's responsibility. Revalidate every retained packet under the selected
version, including the handshake address (the local socket never changes).
No caller-supplied conversion-success flag can waive these checks. -/
def CompatibleFirstFlight (s : Machine) (v : Nat) : Prop :=
  KnownVersion v ∧ (∀ p ∈ s.firstFlight, p.version = s.config.startVersion) ∧
  ∀ p ∈ ConvertFirstFlight v s.firstFlight,
    p.version = v ∧ p.space = .initial ∧
    (p.source = s.handshakePeer ∨ s.validated p.source = true ∨ s.validating p.source = true) ∧
    p.authenticated = true ∧ p.reservedZero = true ∧
    (∀ f ∈ p.frames, FrameAllowed .client .initial f ∧ WellFormedFrame f)

/-- RFC 9369 section 4.1: the first differing authenticated long header
learns the negotiated version; CRYPTO in the starting version locks it too.
Old-version Initials remain decryptable until Initial keys are discarded.
Handshake packets in any other version are always dropped after learning. -/
def PacketVersionAllowed (s : Machine) (p : Packet) : Prop :=
  p.space = .application ∨
  (p.version = s.version ∨
    (p.space = .initial ∧ p.version = s.config.startVersion) ∨
    (s.role = .client ∧ s.versionKnown = false ∧
      p.version ∈ s.config.compatibleVersions))

/-- RFC 9368 sections 2.1 and 4; RFC 9000 section 6.2. This event has
already passed both echoed connection-ID checks in the protocol layer. -/
def VersionIgnored (s : Machine) (versions : List Nat) : Prop :=
  ¬ (s.role = .client ∧ s.phase = .handshaking ∧ s.authenticated = false ∧
    s.retryId = none ∧ s.config.actedOnVn = none ∧ s.config.originalVersion ∉ versions)

/-- RFC 9000 section 5.1: the peer connection ID with a sequence number. -/
def PeerCid (s : Machine) (seq : Nat) : Option (List UInt8) :=
  if seq = 0 then some s.peerId else (s.peerIds seq).map Prod.fst

/-- RFC 9000 sections 10.3 and 18.2: the stateless reset token for a peer
connection ID; sequence 0 takes the server's stateless_reset_token. -/
def PeerToken (s : Machine) (seq : Nat) : Option (List UInt8) :=
  if seq = 0 then s.parameters.bind (·.resetToken) else (s.peerIds seq).map Prod.snd

/-- RFC 9000 sections 5.1.1 and 5.1.2: a peer connection ID is active when it
is known and not below `retirePriorTo`. As at the endpoint
(`QuicEndpointSpec.PeerUpdate`), retirement works by prefix: `retirePriorTo`
is the larger of the peer's largest Retire Prior To and one past the largest
sequence number this endpoint retired itself (`Step.retire`), and an ID below
it is forgotten together with its queued retirement. -/
def ActivePeer (s : Machine) (seq : Nat) : Bool :=
  (PeerCid s seq).isSome && decide (s.retirePriorTo ≤ seq)

/-- RFC 9000 section 5.1.1: the number of active peer connection IDs. -/
def ActivePeerCount (s : Machine) : Nat :=
  ((List.range s.peerSeqBound).filter (ActivePeer s)).length

/-- RFC 9000 section 5.1.2: connection IDs "retired locally for which
RETIRE_CONNECTION_ID frames have not yet been acknowledged": queued to send,
or sent and not yet acknowledged. -/
def RetireBacklog (s : Machine) : Nat :=
  ((List.range s.peerSeqBound).filter (fun n => s.retireQueue n || s.retireInFlight n)).length

/-- RFC 9000 sections 5.1.2 and 7.2: a Destination Connection ID the endpoint
may send with: any active peer connection ID. During the handshake that is
only `peerId`, which a client sets from the first Initial or Retry. -/
def UsableDestination (s : Machine) (cid : List UInt8) : Prop :=
  ∃ seq, ActivePeer s seq = true ∧ PeerCid s seq = some cid

/-- `UsableDestination` as a Bool, over the sequence numbers below
`peerSeqBound`. -/
def usableCid (s : Machine) (cid : List UInt8) : Bool :=
  (List.range s.peerSeqBound).any (fun seq => ActivePeer s seq && PeerCid s seq == some cid)

/-- RFC 9000 section 5.1.1: a local connection ID with a sequence number. -/
def LocalCid (s : Machine) (seq : Nat) : Option (List UInt8) :=
  if seq = 0 then some s.localId else (s.localIds seq).map Prod.fst

/-- RFC 9000 sections 5.1.2 and 19.16: the peer retired local sequence number
`n`. A retired ID other than the handshake ID (sequence 0) is forgotten
(`FrameStep.retireConnectionId`), as at the endpoint (`LocalId`): it is
issued (below `localIssued`) and no longer stored. -/
def Machine.localRetired (s : Machine) (n : Nat) : Bool :=
  if n = 0 then s.localZeroRetired else decide (n < s.localIssued) && (s.localIds n).isNone

/-- RFC 9000 section 5.1.1: issued and not retired by the peer. -/
def ActiveLocal (s : Machine) (seq : Nat) : Bool :=
  (LocalCid s seq).isSome && !s.localRetired seq

/-- RFC 9000 section 5.1.1: the number of active local connection IDs. -/
def ActiveLocalCount (s : Machine) : Nat :=
  ((List.range s.localIssued).filter (ActiveLocal s)).length

/-- RFC 9000 section 5.1.1: an endpoint "MUST accept packets that carry" any
active connection ID it issued; a server also accepts the client's original
Destination Connection ID during the handshake (section 7.2). -/
def AcceptsDestination (s : Machine) (cid : List UInt8) : Prop :=
  (∃ seq, ActiveLocal s seq = true ∧ LocalCid s seq = some cid) ∨
  (s.role = .server ∧ s.phase = .handshaking ∧ cid = s.initialId)

/-- RFC 9002 section 2: a sent packet the connection tracks as outstanding:
neither acknowledged nor declared lost. At most `config.sentLimit` of them
(`Step.send`'s `room`). -/
def SentHeld (s : Machine) (k : Space × Nat) : Prop :=
  ∃ r, s.sent k.1 k.2 = some r ∧ r.acknowledged = false ∧ r.lost = false

/-- RFC 9002 sections 2, 7 and 6.4: only outstanding ack-eliciting or padded
packets contribute to bytes in flight; loss and ACK remove a packet once. -/
def OutstandingBytes (record : Sent) : Nat :=
  if record.acknowledged || record.lost then 0
  else if CountsInFlight record.frames then record.bytes else 0

/-- RFC 9000 section 9.4: "Packets sent on the old path MUST NOT contribute to
congestion control or RTT estimation for the new path": only packets of the
current congestion epoch count. -/
def CurrentBytes (s : Machine) (record : Sent) : Nat :=
  if record.epoch = s.pathEpoch then OutstandingBytes record else 0

/-- RFC 9002 sections 4.1 and 6.4: flight accounting for one number space. -/
def SpaceFlight (s : Machine) (space : Space) : Nat :=
  ((List.range (s.next space)).map (fun n =>
    ((s.sent space n).map (CurrentBytes s)).getD 0)).sum

/-- RFC 9002 section 7: congestion control uses a path-wide flight total,
even though loss and acknowledgment are tracked in separate number spaces. -/
def FlightBytes (s : Machine) : Nat :=
  SpaceFlight s .initial + SpaceFlight s .handshake + SpaceFlight s .application

/-- RFC 9000 sections 14.2 and 18.2: congestion accounting uses the current
path limit capped by the peer's maximum UDP payload size. -/
def DatagramLimit (s : Machine) (address : Address) : Nat :=
  min (s.pathMtu address) ((s.parameters.map (·.maxUdpPayload)).getD 65527)

/-- RFC 9000 section 17.1: "Prior to receiving an acknowledgment for a packet
number space, the full packet number MUST be included"; afterwards the encoding
represents "more than twice as large a range as the difference between the
largest acknowledged packet number and the packet number being sent". -/
def NumberEncoding (s : Machine) (space : Space) (number bits truncated : Nat) : Prop :=
  bits ∈ [8, 16, 24, 32] ∧ truncated = number % 2^bits ∧
  ((∀ k, s.peerAcked space k = false) → number < 2^bits) ∧
  ∀ largest, s.peerAcked space largest = true →
    (∀ k, s.peerAcked space k = true → k ≤ largest) → 2 * (number - largest) < 2^bits

/-- RFC 9000 section 17.1: "The next expected packet is the highest received
packet number plus one." -/
def Expected (s : Machine) (space : Space) : Nat :=
  ((s.largestReceived space).map (· + 1)).getD 0

/-- RFC 9001 sections 5 and 6.6: the next packet under this key would exceed
the confidentiality limit of the space's AEAD, so these keys can protect no
more packets. -/
def KeysSpent (s : Machine) (space : Space) : Prop :=
  ExceedsConfidentiality s.config.largeConfidentiality (SpaceAead s.aead space)
    ((if space = .initial then s.initialSealed s.version else s.sealed space) + 1)

/-- RFC 9001 section 6.6; RFC 9369 section 3.3: Initial authentication
attempts use independent version-specific AES keys, irrespective of the TLS
cipher suite. The protocol protection layer reports the actual attempted key. -/
def AuthenticationLimit (s : Machine) (p : Packet) : Prop :=
  ExceedsIntegrity s.config.smallPackets (SpaceAead s.aead p.space)
    ((if p.space = .initial then s.initialFailures p.version else s.authFailures) + 1)

/-- RFC 9001 sections 6.1 and 6.6: a key update is possible once confirmed and,
after an earlier update, once a packet sent in the current phase is acknowledged. -/
def UpdatePermitted (s : Machine) : Prop :=
  s.phase = .confirmed ∧
  (s.generation = 0 ∨ ∃ first, s.phaseFirstSent = some first ∧
    ∃ k, first ≤ k ∧ s.peerAcked .application k = true) ∧
  (s.generation ≠ 0 → ∃ time, s.updateAcknowledgedAt = some time ∧ time + 3 * s.pto ≤ s.now)

/-- RFC 9001 section 6.6: "If a key update is not possible or integrity limits
are reached, the endpoint MUST stop using the connection." Keys of Initial and
Handshake packets are never updated (section 6.1). -/
def Unusable (s : Machine) : Prop :=
  ∃ space, s.writeKeys space = true ∧ KeysSpent s space ∧
    (space ≠ .application ∨ ¬ UpdatePermitted s)

/-- RFC 9000 section 10.1: the effective idle timeout in milliseconds, the
minimum of the advertised values, or the sole non-zero one. -/
def EffectiveIdle (s : Machine) : Option Nat :=
  let peer := (s.parameters.map (·.maxIdleTimeout)).getD 0
  let mine := s.config.maxIdleTimeout
  if mine = 0 ∧ peer = 0 then none
  else if mine = 0 then some peer
  else if peer = 0 then some mine
  else some (min mine peer)

/-- RFC 9000 section 10.1: the connection "remains idle for longer than" the
timeout, raised to at least three times the current PTO. -/
def IdleDue (s : Machine) (time : Nat) : Prop :=
  Live s.phase ∧ ∃ timeout, EffectiveIdle s = some timeout ∧
    s.idleStart + max timeout (3 * s.pto) < time

/-- RFC 9000 section 10.3.1: "An endpoint remembers all stateless reset tokens
associated with the connection IDs and remote addresses for datagrams it has
recently sent", excluding unused or retired connection IDs, and compares the
tail "with all stateless reset tokens associated with the remote address on
which the datagram was received". A datagram tail from `source` is a stateless
reset when it equals the token of an active peer connection ID this endpoint
has sent with to `source`. -/
def ResetMatches (s : Machine) (source : Address) (tail : List UInt8) : Prop :=
  ∃ seq cid, ActivePeer s seq = true ∧ PeerCid s seq = some cid ∧ (cid, source) ∈ s.sentPaths ∧
    PeerToken s seq = some tail

/-- RFC 9000 sections 5.3 and 10.2; RFC 9001 section 4.1; RFC 9002
Appendix A: outputs to UDP, TLS, streams, the application, the endpoint
(tokens for future connections) and recovery. -/
inductive Effect where
  | transmit (space : Space) (number bytes : Nat) (header : Header) (frames : List Frame)
  | datagram (bytes : Nat) (address : Address)
  | authenticated
  | established
  | closed (error : Error)
  | silent (reason : Silent)
  | streamClosed
  | crypto (space : Space) (offset : Nat) (data : List UInt8)
  | stream (frame : Frame)
  | token (token : List UInt8)
  | recoverySent (space : Space) (number bytes : Nat) (eliciting flight : Bool)
  | recoveryAck (space : Space) (ranges : List (Nat × Nat)) (delay : Nat)
      (ecn : Option EcnCounts)
  | recoveryDiscard (space : Space)
  | recoveryHandshakeKeys
  | recoveryConfirmed
  | recoveryTime
  | recoveryReset
  | requestToken (address : Address)
  | requestConnectionId
  | pmtud (address : Address)
  | tlsParameters (parameters : Parameters)
  | streamParameters (parameters : Parameters)
  | replayClose (bytes : Nat) (address : Address)
  | restartVersion (version : Nat) (offered : List Nat)
  | incompatibleVersion (offered : List Nat)
  | feedback (space : Space) (number : Nat) (acknowledged : Bool)
  deriving DecidableEq

/-- RFC 9000 sections 7, 10 and 13; RFC 9001 sections 4.1 and 6; RFC 9002
Appendix A: stimuli at the boundaries of the connection. `datagram` names the
peer address a UDP datagram came from. `reset` carries the last 16 bytes of a
datagram whose first packet could not be decrypted, and the address it came
from. `versionNegotiation` is a received Version Negotiation packet addressed
to this connection, with its Supported Version list (RFC 9000 sections 6.2 and
17.2.1). `complete` carries the
application protocol ALPN negotiated, if any (RFC 9001 section 8.1).
`flush` closes the UDP datagram built from the preceding sends. `abandon`
ends path validation for an address (RFC 9000 section 8.2.4). -/
inductive Event where
  | clock (now : Nat)
  | datagram (bytes : Nat) (source : Address)
  | packet (packet : Packet)
  | reset (tail : List UInt8) (source : Address)
  | versionNegotiation (versions : List Nat)
  | convert (version : Nat)
  | incompatible
  | readSecret (space : Space)
  | writeSecret (space : Space)
  | parameters (parameters : Parameters)
  | complete (sentFinished verifiedFinished : Bool) (protocol : Option (List UInt8))
  | read (space : Space) (more : Nat)
  | write (space : Space) (data : List UInt8)
  | deliver (space : Space) (data : List UInt8)
  | send (space : Space) (number bytes : Nat) (header : Header) (frames : List Frame)
  | flush (bytes : Nat)
  | sealFailure (space : Space) (number : Nat)
  | close (error : Error) (reason : List UInt8)
  | alert (alert : Nat)
  | recovery (deadline : Option Nat) (window flight pto : Nat) (entering : Bool)
  | acked (space : Space) (number : Nat)
  | lost (space : Space) (number : Nat)
  | probe (space : Space)
  | retry (peerId token : List UInt8)
  | forget (space : Space) (floor : Nat)
  | keyUpdate
  | dropOldKeys
  | issue (cid resetToken : List UInt8)
  | retire (sequence : Nat)
  | newToken (token : List UInt8)
  | abandon (address : Address)
  | forgetAddress (address : Address)
  | buffer
  | preferred (address : Address)
  | mtu (address : Address) (payload : Nat) (quotedNumber : Nat) (space : Space)
  | routeMtu (address : Address) (payload : Nat)
  | minimumMtuFailed (address : Address)
  | discoverMtu (address : Address)
  | serverRetry (original retry : List UInt8)
  | configure (parameters : Parameters)
  | streamReady (frames : List Frame)
  | streamProcessed (space : Space) (number : Nat) (result : Except Error Unit)
  | replayClose
  | socketClosed

/-- RFC 9000 section 12.3: updating one number space leaves others independent. -/
def setAt [DecidableEq ι] (f : ι → α) (key : ι) (value : α) : ι → α :=
  fun i => if i = key then value else f i

/-- RFC 9001 section 6.6: count against the key actually attempted. -/
def recordFailure (s : Machine) (p : Packet) : Machine :=
  { s with authFailures := if p.space = .initial then s.authFailures else s.authFailures + 1,
           initialFailures := if p.space = .initial then
             setAt s.initialFailures p.version (s.initialFailures p.version + 1) else s.initialFailures }

/-- RFC 9001 section 4.9; RFC 9002 section 6.4: remove keys and pending
retransmissions without resetting the space's packet number counter. RFC 9002
section 6.2.2: "When Initial or Handshake keys are discarded, the PTO and loss
detection timers MUST be reset": the timer is cleared, so a deadline armed for
the discarded space cannot fire, and recovery reports a new one
(`RecoveryContract.discardReset`). -/
def discard (s : Machine) (space : Space) : Machine :=
  { s with readKeys := setAt s.readKeys space false,
           writeKeys := setAt s.writeKeys space false,
           discarded := setAt s.discarded space true,
           sent := setAt s.sent space (fun _ => none),
           inFlight := s.inFlight - SpaceFlight s space,
           ackOwed := setAt s.ackOwed space (fun _ => none),
           probeOwed := if s.probeOwed = some space then none else s.probeOwed,
           recoveryDeadline := none }

/-- RFC 9000 section 10.2: entering closing records the close to send and a
deadline. "These states SHOULD persist for at least three times the current
PTO interval": the step chooses `period`, and this specification adopts the
SHOULD by requiring `3 * pto ≤ period` at each closing step. -/
def closing (s : Machine) (error : Error) (reason : List UInt8) (period : Nat) : Machine :=
  { s with phase := .closing, closeError := error, closeReason := reason,
           closePending := true, closeDeadline := some (s.now + period) }

/-- RFC 9000 section 10.2.2: receiving a close enters draining, keeping any
earlier closing deadline. The endpoint "MAY send a single packet containing a
CONNECTION_CLOSE frame before entering the draining state"; `response` is that
optional close, normally NO_ERROR. -/
def draining (s : Machine) (response : Option Error) (period : Nat) : Machine :=
  { s with phase := .draining, closeError := response.getD .noError, closeReason := [],
           closePending := response.isSome,
           closeDeadline := some (s.closeDeadline.getD (s.now + period)) }

/-- RFC 9000 section 10.1: the connection ends silently and discards its keys. -/
def silence (s : Machine) : Machine :=
  { s with phase := .closed, closePending := false,
           readKeys := fun _ => false, writeKeys := fun _ => false }

/-- RFC 9000 sections 12.4, 16 and 19: a lower bound on the bytes a frame
occupies on the wire: its type byte, at least one byte for each variable-length
integer, and its data, connection ID, token and reason bytes. An ACK frame has
at least two integers per additional range (section 19.3.1). -/
def FrameCost : Frame → Nat
  | .padding | .ping | .handshakeDone => 1
  | .ack _ _ _ ranges ecn => 5 + 2 * ranges.length + if ecn.isSome then 3 else 0
  | .crypto _ data => 3 + data.length
  | .newToken token => 2 + token.length
  | .newConnectionId _ _ cid token => 4 + cid.length + token.length
  | .retireConnectionId _ => 2
  | .pathChallenge data | .pathResponse data => 1 + data.length
  | .connectionCloseQuic _ _ reason => 4 + reason.length
  | .connectionCloseApp _ reason => 3 + reason.length
  | .resetStream .. => 4
  | .stopSending .. => 3
  | .stream _ _ data _ => 2 + data.length
  | .maxData _ | .dataBlocked _ | .maxStreams .. | .streamsBlocked .. => 2
  | .maxStreamData .. | .streamDataBlocked .. => 3
  | .unknown _ => 1

/-- RFC 9000 sections 12.3, 17.2 and 17.2.2: header checks before packet
processing. Failure means the decoded input is dropped. Buffering protected
packets awaiting keys belongs to the required lower-layer contract in INTERFACE
(RFC 9001 section 4.1.4). The packet number must be
the recovery of the header bits (section 17.1). A client accepts any Source
Connection ID in Initial packets until it processes one (section 7.2). 1-RTT
packets are not processed before handshake completion (RFC 9001 section 5.7),
and only previous, current or next keys are tried (RFC 9001 section 6.3).
"If a client receives packets from an unknown server address, the client MUST
discard these packets" (RFC 9000 section 9); this client never migrates, so its
only known server address is `peerAddress`. An endpoint that chose
`smallPackets` does not attempt to remove protection from packets larger than
2^11 bytes (RFC 9001 Appendix B.1.2). The decoded frames fit in the packet
(`FrameCost`, RFC 9000 sections 12.4 and 19): the protocol decoder produces
them from bytes that are there. -/
def Routable (s : Machine) (p : Packet) : Prop :=
  (s.role = .client → p.source = s.peerAddress ∨ s.preferredTarget = some p.source) ∧
  (s.config.smallPackets = true → p.bytes ≤ 2^11) ∧
  PacketVersionAllowed s p ∧
  AcceptsDestination s p.destinationId ∧
  p.destinationId = p.leadId ∧
  (p.space = .application ∨ p.sourceId = some s.peerId ∨
    s.role = .client ∧ p.space = .initial ∧ s.authenticated = false) ∧
  p.fixedBit = true ∧ s.readKeys p.space = true ∧
  p.destinationId.length ≤ 20 ∧ (∀ cid, p.sourceId = some cid → cid.length ≤ 20) ∧
  p.bits ∈ [8, 16, 24, 32] ∧ p.truncated < 2^p.bits ∧
  p.number = DecodeNumber p.truncated p.bits (Expected s p.space) ∧ p.number < 2^62 ∧
  21 ≤ p.bytes ∧ p.bytes ≤ p.datagramBytes ∧
  p.controlledReceiveTime ≤ s.now ∧
  (p.space = .application → s.phase ≠ .handshaking) ∧
  (p.space = .application → s.generation ≤ p.generation + 1 ∧ p.generation ≤ s.generation + 1 ∧
    (p.generation + 1 = s.generation → s.previousKeys = true)) ∧
  (p.frames.map FrameCost).sum ≤ p.bytes

/-- RFC 9000 sections 12.3 and 13.1: duplicate suppression follows AEAD and
includes all packet numbers forgotten below the receive floor. -/
def Fresh (s : Machine) (p : Packet) : Prop :=
  s.receiveFloor p.space ≤ p.number ∧ s.received p.space p.number = false

/-- RFC 9000 section 14.1: "A server MUST discard an Initial packet that is
carried in a UDP datagram with a payload that is smaller than" 1200 bytes. -/
def SmallInitial (s : Machine) (p : Packet) : Prop :=
  s.role = .server ∧ p.space = .initial ∧ p.datagramBytes < 1200

/-- RFC 9000 section 17.2.2: a client receiving an Initial with a token. -/
def ClientToken (s : Machine) (p : Packet) : Prop :=
  s.role = .client ∧ p.space = .initial ∧ p.token ≠ []

/-- RFC 9001 section 6.4: "An endpoint that successfully removes protection
with old keys when newer keys were used for packets with lower packet numbers
MUST treat this as a connection error of type KEY_UPDATE_ERROR." -/
def OldKeysAfterNew (s : Machine) (p : Packet) : Prop :=
  p.space = .application ∧ p.generation + 1 = s.generation ∧
  ∃ first, s.phaseFirstReceived = some first ∧ first < p.number

/-- RFC 9001 section 6.2: a second update before this endpoint acknowledged
the first in a packet with updated keys; this MAY be KEY_UPDATE_ERROR. -/
def ConsecutiveUpdate (s : Machine) (p : Packet) : Prop :=
  p.space = .application ∧ p.generation = s.generation + 1 ∧ s.updateUnacked = true

/-- RFC 9001 sections 6.1, 6.2 and 6.5: a packet authenticated with the next
keys is a peer-initiated update; the endpoint updates its send keys before
acknowledging it. Packets in the current phase record the lowest number seen. -/
def applyGeneration (s : Machine) (p : Packet) : Machine :=
  if p.space = .application ∧ p.generation = s.generation + 1 then
    { s with generation := s.generation + 1, sealed := setAt s.sealed .application 0,
             phaseFirstSent := none, phaseFirstReceived := some p.number,
             updateTrigger := some p.number,
             newKeysReceivedAt := some s.now, updateAcknowledgedAt := none,
             previousKeys := true, updateUnacked := true }
  else if p.space = .application ∧ p.generation = s.generation then
    { s with phaseFirstReceived := some ((s.phaseFirstReceived.map (min p.number)).getD p.number),
             newKeysReceivedAt := some (s.newKeysReceivedAt.getD s.now) }
  else s

/-- RFC 9000 sections 12.3, 13.1, 13.2.3 and 19.3: ACKs report processed
packets in their own space and include the largest received packet. -/
def TruthfulAck (s : Machine) (space : Space) (ranges : List (Nat × Nat)) : Prop :=
  AckRanges ranges ∧ (∀ n, Covers ranges n → s.received space n = true) ∧
  (∀ n, Covers ranges n → (space, n) ∉ s.pendingStreamPackets) ∧
  ∀ largest, s.largestReceived space = some largest → Covers ranges largest

/-- RFC 9000 sections 13.2.5, 18.2 and 19.3: report intentional delay from
the largest acknowledged packet, in microseconds, with quantization downward.
The receive timestamp starts when the connection controls processing, so OS
delay is never included. Buffered decryption time is supplied by the endpoint
as the original controlled receive time (BoundaryContract). -/
def AckDelay (s : Machine) (space : Space) (ranges : List (Nat × Nat)) (delay : Nat) : Prop :=
  ∀ lo largest rest, ranges = (lo, largest) :: rest →
    delay = (s.now - s.receivedAt space largest) * 1000 / 2^s.config.ackDelayExponent

/-- RFC 9000 sections 10.2.3 and 19.19: the CONNECTION_CLOSE frames that carry
a close. Outside 1-RTT an application close "MUST be replaced by a
CONNECTION_CLOSE of type 0x1c" with a cleared reason phrase; APPLICATION_ERROR is
the code it SHOULD use, and any transport code is permitted. A transport error
may also go out as PROTOCOL_VIOLATION or INTERNAL_ERROR, except the two codes
RFC 9001 fixes: a missing quic_transport_parameters "MUST close the connection
with an error of type 0x016d" (section 8.2, alert 109), and a failed ALPN
negotiation MUST use 0x0178 (section 8.1, alert 120). -/
def CloseFrame (space : Space) (error : Error) (reason : List UInt8) : Frame → Prop
  | .connectionCloseApp code phrase =>
      space = .application ∧ error = .application code ∧ ∃ tail, reason = phrase ++ tail
  | .connectionCloseQuic code _ phrase =>
      ((error.Transport ∧
        (code = error.code ∨ ((code = Error.protocolViolation.code ∨ code = Error.internal.code) ∧
          error ≠ .crypto 109 ∧ error ≠ .crypto 120)) ∧
        (∃ tail, reason = phrase ++ tail)) ∨
       (∃ app, error = .application app ∧ space ≠ .application ∧
          code = Error.applicationError.code ∧ phrase = []))
  | _ => False

/-- RFC 9000 sections 10.2, 12.5, 13.3, 19.7, 19.15 to 19.18; RFC 9001
sections 4.1.2 and 4.1.3: what the endpoint may put in a packet. ACKs are
truthful; CRYPTO bytes are the level's own bytes; NEW_TOKEN, NEW_CONNECTION_ID,
RETIRE_CONNECTION_ID and PATH_RESPONSE carry queued information; HANDSHAKE_DONE
comes from a confirmed server; a terminating connection sends only its
CONNECTION_CLOSE and PADDING (section 14.1 padding for Initial datagrams).
`address` is where the datagram goes: a PATH_RESPONSE "MUST be sent on the
network path where the PATH_CHALLENGE frame was received" (section 8.2.2), and
a PATH_CHALLENGE goes to an address under validation with data never used
before. That the data is unpredictable ("MUST use unpredictable data in every
PATH_CHALLENGE frame", section 8.2.1) is an assumed contract on where the
sender takes it from, not stated here. -/
def SendFrame (s : Machine) (space : Space) (address : Address) (frame : Frame) : Prop :=
  FrameAllowed s.role space frame ∧
  (Retiring s.phase → frame = .padding ∨ CloseFrame space s.closeError s.closeReason frame) ∧
  match frame with
  | .ack largest delay first ranges ecn =>
      TruthfulAck s space (AckIntervals largest first ranges) ∧
      AckDelay s space (AckIntervals largest first ranges) delay ∧
      (if s.ecnSeen space then ecn = some (s.ecnCounts space)
       else ecn = none ∨ ecn = some (s.ecnCounts space))
  | .crypto offset data => offset + data.length < 2^62 ∧
      ∀ i b, data[i]? = some b → s.sendData space (offset + i) = some b
  | .handshakeDone => s.role = .server ∧ s.phase = .confirmed ∧ s.donePending = true
  | .stream .. | .resetStream .. | .stopSending .. | .maxData .. | .maxStreamData ..
  | .maxStreams .. | .dataBlocked .. | .streamDataBlocked .. | .streamsBlocked .. =>
      Live s.phase ∧ (s.phase ≠ .handshaking ∨ s.role = .server) ∧ frame ∈ s.streamQueue
  | .newToken token => s.role = .server ∧ token ≠ [] ∧ token ∈ s.tokenQueue
  | .newConnectionId sequence retire cid token =>
      1 ≤ sequence ∧ s.localIds sequence = some (cid, token) ∧ retire = 0 ∧
      s.localQueue sequence = true ∧ s.localRetired sequence = false
  | .retireConnectionId sequence => s.peerId ≠ [] ∧ sequence < s.retirePriorTo ∧
      s.retireQueue sequence = true
  | .pathResponse data => (address, data) ∈ s.pathResponses
  | .pathChallenge data => s.validating address = true ∧ ∀ a, (a, data) ∉ s.challenges
  | .connectionCloseQuic _ _ reason | .connectionCloseApp _ reason =>
      Retiring s.phase ∧ s.closePending = true ∧ ∃ text : String, text.toUTF8.toList = reason
  | _ => True

/-- RFC 9001 section 4.9: "Only ACK frames and retransmissions of data in
CRYPTO frames are sent at a previous encryption level. These packets MAY also
include PADDING frames." CRYPTO bytes always travel at their own level
(section 4.1.3). RFC 9000 section 10.2.3 permits closing at lower levels, and
RFC 9002 section 6.2.4 permits a PING probe in the space whose PTO expired. -/
def OldLevelFrame (s : Machine) (space : Space) (frame : Frame) : Prop :=
  ∀ higher, space.rank < higher.rank → s.writeKeys higher = true →
    match frame with
    | .padding | .ack .. | .crypto .. | .connectionCloseQuic .. => True
    | .ping => s.probeOwed = some space
    | _ => False

/-- RFC 9000 sections 8.1, 8.2 and 9.3.1; RFC 9002 sections 6.2.4 and 7: all
sends to an address not yet validated, including probes and close, obey the
anti-amplification limit for that address ("Until a peer's address is deemed
valid, an endpoint limits the amount of data it sends to that address"); an
in-flight packet fits the window unless it is an ack-eliciting PTO probe or the
one packet allowed when entering recovery. -/
def SendPermit (s : Machine) (address : Address) (bytes : Nat) (frames : List Frame) : Prop :=
  (s.validated address = false → s.sentBytes address + bytes ≤ 3 * s.receivedBytes address) ∧
  (InFlight frames → s.inFlight + bytes ≤ s.window ∨
    (frames.any Eliciting = true ∧ 0 < s.probeBudget) ∨ s.recoveryCredit = true)

/-- RFC 9000 sections 5.1.2 and 13.3; RFC 9001 section 4.1.2: an acknowledged
frame's information is delivered and no longer queued. Retransmitted copies
can be acknowledged independently, so completion records are stored once. -/
def acknowledgeFrame (s : Machine) (space : Space) : Frame → Machine
  | .crypto offset data =>
      { s with sendAcked := setAt s.sendAcked space (fun n =>
          if offset ≤ n ∧ n < offset + data.length then true else s.sendAcked space n) }
  | .handshakeDone => { s with donePending := false, controlAcked := s.controlAcked.insert .handshakeDone }
  | .retireConnectionId sequence =>
      { s with retireQueue := setAt s.retireQueue sequence false,
               retireInFlight := setAt s.retireInFlight sequence false }
  | .newConnectionId sequence .. =>
      { s with localQueue := setAt s.localQueue sequence false,
               localInFlight := setAt s.localInFlight sequence false }
  | .newToken token =>
      { s with tokenQueue := s.tokenQueue.filter (· != token),
               tokensInFlight := s.tokensInFlight.filter (· != token) }
  | _ => s

/-- RFC 9000 section 13.3: each frame in an acknowledged packet contributes its
information, rather than retransmitting packet bytes. -/
def acknowledge (s : Machine) (space : Space) (frames : List Frame) : Machine :=
  frames.foldl (fun current frame => acknowledgeFrame current space frame) s

/-- RFC 9000 section 13.3: lost information is queued again: HANDSHAKE_DONE
"MUST be retransmitted until it is acknowledged"; NEW_CONNECTION_ID,
RETIRE_CONNECTION_ID and NEW_TOKEN are retransmitted when lost while they
are unacknowledged (`retireInFlight`, `localInFlight`, `tokensInFlight`), and a
NEW_CONNECTION_ID for an ID the peer already retired is not; PATH_RESPONSE
is "sent just once"; CRYPTO bytes stay at their offsets and level. -/
def loseFrame (s : Machine) : Frame → Machine
  | .handshakeDone => { s with donePending := decide (.handshakeDone ∉ s.controlAcked) }
  | .retireConnectionId sequence =>
      { s with retireQueue := setAt s.retireQueue sequence
                 (s.retireQueue sequence || s.retireInFlight sequence) }
  | .newConnectionId sequence .. =>
      { s with localQueue := setAt s.localQueue sequence
                 (s.localInFlight sequence && !s.localRetired sequence) }
  | .newToken token =>
      { s with tokenQueue := if token ∈ s.tokensInFlight then s.tokenQueue ++ [token] else s.tokenQueue,
               tokensInFlight := s.tokensInFlight.erase token }
  | _ => s

/-- RFC 9000 section 13.3: requeue the information of a lost packet. -/
def lose (s : Machine) (record : Sent) : Machine :=
  record.frames.foldl loseFrame s

/-- RFC 9000 sections 13.2.1 and 18.2: ack-eliciting Initial and Handshake
packets are acknowledged immediately, 1-RTT ones within this endpoint's
advertised max_ack_delay. -/
def ackDue (s : Machine) (space : Space) : Nat :=
  if space = .application then s.now + s.config.maxAckDelay
  else s.now

/-- RFC 9000 sections 13.2.1 and 13.2.2: ACK immediately for reordered
ack-eliciting packets, gaps and the second outstanding ack-eliciting packet.
An ECN CE mark also makes the endpoint schedule an immediate ACK; the packet
layer supplies that mark even when this endpoint does not send ECN probes. -/
def ImmediateAck (s : Machine) (p : Packet) : Bool :=
  p.space != .application || p.ecn == some .ce ||
  (s.largestEliciting p.space).any (fun highest => decide (p.number < highest) ||
    (List.range (p.number - (highest + 1))).any (fun delta =>
      decide (s.receiveFloor p.space ≤ highest + 1 + delta) &&
        !s.received p.space (highest + 1 + delta))) ||
  (List.range (Expected s p.space)).any (fun n => (s.ackOwed p.space n).isSome)

/-- RFC 9000 section 8.1: "an endpoint MAY consider the peer address validated
if the peer uses a connection ID chosen by the endpoint and the connection ID
contains at least 64 bits of entropy." The entropy is a property of how the
endpoint generated its IDs; what the connection can check is that the ID is one
of its own active IDs and is at least 8 bytes long. The endpoint supplies `config.idEntropy` as the
actual minimum entropy of its ID source, not a policy switch; length alone
never establishes that entropy. -/
def ChosenId (s : Machine) (cid : List UInt8) : Prop :=
  64 ≤ s.config.idEntropy ∧ 8 ≤ cid.length ∧
    ∃ seq, ActiveLocal s seq = true ∧ LocalCid s seq = some cid

/-- RFC 9000 section 8.1: a processed packet may validate its source address:
"Once an endpoint has successfully processed a Handshake packet from the peer,
it can consider the peer address to have been validated", or by the chosen
connection ID rule. Both are permissions, so not validating is also allowed.
The other ways a server validates the address are a token the endpoint
validated before creating the connection (sections 8.1.2 and 8.1.3, see
`initial`) and handshake completion (`Step.completeServer`). -/
def MayValidate (s : Machine) (p : Packet) : Prop :=
  p.source = s.peerAddress ∧ s.phase = .handshaking ∧
    (p.space = .handshake ∨ ChosenId s p.destinationId)

/-- RFC 9000 sections 2 to 4 and 13.1: the packet carries a frame whose state
belongs to the stream engine, which must accept or reject it before the packet
is acknowledged. -/
def CarriesStreamFrame (frames : List Frame) : Bool :=
  frames.any (fun f => match f with
    | .resetStream .. | .stopSending .. | .stream .. | .maxData .. | .maxStreamData ..
    | .maxStreams .. | .dataBlocked .. | .streamDataBlocked .. | .streamsBlocked .. => true
    | _ => false)

/-- RFC 9000 sections 12.3 and 13.2.3: the receive floor after processing
packet `p`. The space tracks at most `config.receiveWindow` packet numbers
below the next expected one: "The data required for detecting duplicates can
be limited by maintaining a minimum packet number below which all packets are
immediately dropped" (section 12.3), and "A receiver limits the number of ACK
Ranges (Section 19.3.1) it remembers" (section 13.2.4). -/
def WindowFloor (s : Machine) (p : Packet) : Nat :=
  max (s.receiveFloor p.space)
    (max (Expected s p.space) (p.number + 1) - s.config.receiveWindow)

/-- RFC 9000 sections 13.2.1 and 21.9: processing `p` would move the receive
floor past a packet still owed an acknowledgment. Every ack-eliciting packet
"MUST be acknowledged at least once", so the floor cannot pass it; the packet
is instead dropped before processing and not acknowledged, which RFC 9000
section 21.9 allows ("Endpoints MAY respond to this condition with a
connection error or by dropping packets"). -/
def WindowBlocked (s : Machine) (p : Packet) : Prop :=
  ∃ n, n < WindowFloor s p ∧ s.ackOwed p.space n ≠ none

/-- RFC 9000 sections 7.2, 8.1, 9.5, 10.1, 13.2 and 17.1: record successful
processing, restart the idle timer, owe an acknowledgment of an ack-eliciting
packet by its deadline, take the server's Source Connection ID at a client, track the largest number,
remember which connection ID last arrived from each address (section 9.5 lets
an endpoint keep using a connection ID on a new address only on that
evidence; forgetting an older pairing only narrows that permission), and
validate the source address when the step chooses to (`validates`, see
`MayValidate`). -/
def recordReceive (s : Machine) (p : Packet) (validates : Bool) : Machine :=
  let eliciting := p.frames.any Eliciting
  { s with authenticated := true,
           version := if s.role = .client ∧ s.versionKnown = false ∧ p.space ≠ .application
             then p.version else s.version,
           versionKnown := s.versionKnown || decide (s.role = .client ∧ p.space ≠ .application ∧
             (p.version ≠ s.config.startVersion ∨ p.frames.any (fun f => match f with
               | .crypto .. => true | _ => false))),
           firstFlight := if s.role = .server ∧ s.versionKnown = false
             then s.firstFlight ++ [p] else s.firstFlight,
           peerId := if s.role = .client ∧ p.space = .initial then p.sourceId.getD s.peerId else s.peerId,
           received := setAt s.received p.space (setAt (s.received p.space) p.number true),
           ecnCounts := setAt s.ecnCounts p.space (countEcn (s.ecnCounts p.space) p.ecn),
           ecnSeen := setAt s.ecnSeen p.space
             (s.ecnSeen p.space || p.ecn.any (· != .notEct)),
           pendingStreamPackets := if CarriesStreamFrame p.frames
             then (p.space, p.number) :: s.pendingStreamPackets else s.pendingStreamPackets,
           receivedAt := setAt s.receivedAt p.space
             (setAt (s.receivedAt p.space) p.number p.controlledReceiveTime),
           largestEliciting := if eliciting then setAt s.largestEliciting p.space
             (some (((s.largestEliciting p.space).map (max p.number)).getD p.number))
             else s.largestEliciting,
           largestReceived := setAt s.largestReceived p.space
             (some (((s.largestReceived p.space).map (max p.number)).getD p.number)),
           receiveFloor := setAt s.receiveFloor p.space (WindowFloor s p),
           largestNonProbing := if p.space = .application ∧ p.frames.all ProbingFrame = false
             then some ((s.largestNonProbing.map (max p.number)).getD p.number)
             else s.largestNonProbing,
           ackOwed := setAt s.ackOwed p.space
             (if eliciting then setAt
               (fun n => if ImmediateAck s p then (s.ackOwed p.space n).map (min s.now)
                 else s.ackOwed p.space n) p.number
               (some (if ImmediateAck s p then s.now else ackDue s p.space))
              else s.ackOwed p.space),
           idleStart := s.now, idleArmed := false,
           receivedPaths := (p.destinationId, p.source) ::
             s.receivedPaths.filter (fun entry => entry.2 != p.source),
           validated := if validates then setAt s.validated p.source true else s.validated }

/-- RFC 9000 section 5.3: report the first successfully unprotected packet
once. This transport observation does not assert TLS peer authentication. -/
def authenticationEffect (s : Machine) : List Effect :=
  if s.authenticated then [] else [.authenticated]

/-- RFC 9000 sections 5.1.2, 8.2.1, 8.2.2 and 13.3: sending a frame removes
its information from the send queues until a loss puts it back; a retirement
stays in the backlog until acknowledged; PATH_CHALLENGE data is remembered. -/
def sendFrameState (address : Address) (s : Machine) (frame : Frame) : Machine :=
  match frame with
  | .pathResponse data => { s with pathResponses := s.pathResponses.erase (address, data) }
  | .pathChallenge data =>
      { s with challenges := s.challenges ++ [(address, data)],
               challengeAt := setAt s.challengeAt address (some s.now),
               challengeCount := setAt s.challengeCount address (s.challengeCount address + 1) }
  | .retireConnectionId sequence =>
      { s with retireQueue := setAt s.retireQueue sequence false,
               retireInFlight := setAt s.retireInFlight sequence true }
  | .newConnectionId sequence .. =>
      { s with localQueue := setAt s.localQueue sequence false,
               localInFlight := setAt s.localInFlight sequence true,
               localSentBound := max s.localSentBound (sequence + 1) }
  | .newToken token =>
      { s with tokenQueue := s.tokenQueue.erase token,
               tokensInFlight :=
                 if token ∈ s.tokenQueue then s.tokensInFlight.insert token else s.tokensInFlight }
  | .handshakeDone => { s with donePending := false }
  | .stream .. | .resetStream .. | .stopSending .. | .maxData .. | .maxStreamData ..
  | .maxStreams .. | .dataBlocked .. | .streamDataBlocked .. | .streamsBlocked .. =>
      { s with streamQueue := s.streamQueue.erase frame }
  | _ => s

/-- RFC 9002 sections 2, 6.1 and 7; RFC 9000 section 10.2.1: a packet the
connection keeps a row for: an in-flight packet of a live connection. -/
def Tracked (s : Machine) (frames : List Frame) : Bool :=
  decide (Live s.phase) && CountsInFlight frames

/-- RFC 9000 sections 10.1, 12.2, 12.3 and 13; RFC 9001 sections 4.9.1, 6.1
and 6.2: recording a sent packet. The client's first Handshake packet discards
Initial keys. An owed acknowledgment is met only for the packet numbers an ACK
frame in this packet covers (section 13.2.1: each ack-eliciting packet "MUST be
acknowledged"); numbers it leaves out stay owed with their deadlines.
The first ack-eliciting packet since the last receipt restarts the idle timer.
RFC 9000 section 10.2.1: a closing or draining endpoint "retains only enough
information to generate a packet containing a CONNECTION_CLOSE frame", and
loss recovery is "not expected to be relevant for a closed connection", so
its close packets are not tracked as sent packets.
RFC 9002 section 7: "packets containing only ACK frames do not count toward
bytes in flight and are not congestion controlled"; section 6.1 declares loss
only for packets in flight, and RFC 9000 section 13.3 never retransmits an ACK
frame. So an ACK-only packet gets no row either. The row, the bytes in flight
and the recovery credit all follow `Tracked`.
RFC 9000 section 9.5: the connection ID and address pairs kept are this one
and those whose connection ID is still usable (`usableCid`); a retired ID can
never be sent again, so its pairings no longer constrain anything. -/
def recordSend (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) : Machine :=
  let eliciting := frames.any Eliciting
  let covered : Nat → Bool := fun n => frames.any (fun f => f.ackCovers n)
  let acksTrigger := match s.updateTrigger with
    | some first => frames.any (fun f => f.ackCovers first)
    | none => false
  let base := frames.foldl (sendFrameState header.address) s
  let target := { base with
    next := setAt s.next space (number + 1),
    sealed := setAt s.sealed space (s.sealed space + 1),
    initialSealed := if space = .initial then
      setAt s.initialSealed header.version (s.initialSealed header.version + 1) else s.initialSealed,
    sentBytes := setAt s.sentBytes header.address (s.sentBytes header.address + bytes),
    sentPaths := (header.destinationId, header.address) ::
      s.sentPaths.filter (fun e => usableCid s e.1 && e != (header.destinationId, header.address)),
    sent := if Tracked s frames then setAt s.sent space (setAt (s.sent space) number
      (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
      else s.sent,
    inFlight := if Tracked s frames then s.inFlight + bytes else s.inFlight,
    ackOwed := setAt s.ackOwed space (fun n => if covered n then none else s.ackOwed space n),
    closePending := if s.phase = .draining then false else s.closePending,
    phaseFirstSent := if space = .application ∧ s.phaseFirstSent = none then some number
      else s.phaseFirstSent,
    updateUnacked := if space = .application ∧ acksTrigger = true then false else s.updateUnacked,
    idleStart := if eliciting ∧ s.idleArmed = false then s.now else s.idleStart,
    idleArmed := s.idleArmed || eliciting,
    probeOwed := if s.probeOwed = some space ∧ eliciting then none else s.probeOwed,
    recoveryCredit := if Tracked s frames then false else s.recoveryCredit,
    datagram := s.datagram ++
      [⟨space, bytes, eliciting, frames.any (fun f => match f with | .pathResponse _ => true | _ => false),
        frames.filterMap (fun f => match f with | .pathChallenge data => some data | _ => none),
        header.destinationId, header.address⟩],
    datagramProbe := s.datagramProbe || (eliciting && decide (0 < s.probeBudget)) }
  if s.role = .client ∧ space = .handshake then discard target .initial else target

/-- RFC 9002 section 5: the path-wide RTT quantities consumed by loss
detection. These belong to the recovery neighbor, not the connection's storage. -/
structure Rtt where
  sampled : Bool
  latest : Nat
  minimum : Nat
  smoothed : Nat
  variance : Nat

/-- RFC 9002 section 4.1: a packet number space, as the shared RTT
specification (core's `rtt-spec`) names it. -/
def Space.shared : Space → RttSpec.Quic.Space
  | .initial => .initial
  | .handshake => .handshake
  | .application => .application

/-- The shared RTT state, `RttSpec.Quic.State`, of these estimates with PTO
backoff `count`. This engine keeps the backoff apart from the estimates. -/
def Rtt.shared (rtt : Rtt) (count : Nat) : RttSpec.Quic.State :=
  { sampled := rtt.sampled, latest := rtt.latest, minimum := rtt.minimum,
    smoothed := rtt.smoothed, variation := rtt.variance, count }

/-- The estimates of a shared RTT state, without its backoff. -/
def Rtt.ofShared (state : RttSpec.Quic.State) : Rtt :=
  ⟨state.sampled, state.latest, state.minimum, state.smoothed, state.variation⟩

/-- RFC 9002 sections 6.1.2 and 6.2.2: the shared RTT configuration this
engine uses, a 333 ms initial RTT and a 1 ms timer granularity. -/
def rttConfig : RttSpec.Quic.Config := {}

/-- RFC 9002 sections 5.3 and 6.2.2: "the initial RTT SHOULD be set to 333
milliseconds", with rttvar half of it rounded up to the millisecond (section
5.3). It is the shared `RttSpec.Quic.initial`. -/
def initialRtt : Rtt := Rtt.ofShared (RttSpec.Quic.initial rttConfig)

/-- RFC 9002 sections 6.2.1 and 6.2.2: PTO includes ACK delay only for
Application data after confirmation, and backs off exponentially. It is the
shared `RttSpec.Quic.pto` with this engine's granularity. -/
def PtoPeriod (rtt : Rtt) (space : Space) (confirmed : Bool) (maxAckDelay count : Nat) : Nat :=
  RttSpec.Quic.pto rttConfig (rtt.shared count) space.shared confirmed maxAckDelay

theorem Space.shared_eq_application (space : Space) :
    space.shared = .application ↔ space = .application := by
  cases space <;> simp [Space.shared]

/-- RFC 9002 section 6.2.2: the initial RTT "results in handshakes starting
with a PTO of 1 second" approximately. Millisecond rounding gives 1001 ms.
This is the current PTO until
the recovery neighbor first reports one. -/
def InitialPto : Nat := PtoPeriod initialRtt .initial false 0 0

/-- RFC 9002 section 7.2: the recommended initial window in terms of the
sender's maximum datagram size. -/
def InitialWindow (maxDatagram : Nat) : Nat :=
  min (10 * maxDatagram) (max (2 * maxDatagram) 14720)

/-- RFC 9000 sections 5.1.2 and 19.15: add a peer connection ID, with the
endpoint's prefix semantics (`QuicEndpointSpec.PeerUpdate`, `Retirements`).
`floor` is the larger of `retirePriorTo` and the frame's Retire Prior To.
* A new sequence number at or above `floor` is stored; a repeated or
  conflicting one keeps the first value.
* Every stored ID below `floor` is forgotten and its retirement queued, and so
  is the handshake ID (sequence 0) when `floor` first passes it. Section 5.1.2:
  "An endpoint MUST NOT forget a connection ID without retiring it".
* A frame whose own sequence number is below `floor` is a late copy, or an ID
  retired before it arrived. Section 19.15: the endpoint "MUST send a
  corresponding RETIRE_CONNECTION_ID frame that retires the newly received
  connection ID, unless it has already done so"; it queues one unless one is
  already in flight. -/
def addPeerId (s : Machine) (seq retire : Nat) (cid token : List UInt8) : Machine :=
  let floor := max s.retirePriorTo retire
  let store := decide (floor ≤ seq) && seq != 0 && (s.peerIds seq).isNone
  { s with peerIds := fun n =>
             if n < floor then none
             else if store && n == seq then some (cid, token) else s.peerIds n,
           peerSeqBound := max s.peerSeqBound (seq + 1),
           retirePriorTo := floor,
           retireQueue := fun n => s.retireQueue n ||
             (decide (n < floor) && (s.peerIds n).isSome) ||
             (n == 0 && decide (s.retirePriorTo = 0) && decide (0 < floor)) ||
             (n == seq && decide (seq < floor) && !s.retireInFlight seq) }

/-- RFC 9000 sections 5.1.1 and 18.2: the connection ID in the server's
preferred_address parameter has sequence number 1. It joins the peer's IDs as
a NEW_CONNECTION_ID frame with that number and no Retire Prior To would: kept
only if sequence 1 is new and not yet below `retirePriorTo`, and otherwise
retired (section 19.15). -/
def preferredPeer (s : Machine) (p : Parameters) : Machine :=
  match p.preferredAddress with
  | some (cid, token) => addPeerId s 1 0 cid token
  | none => s

/-- RFC 9000 sections 7.4, 14 and 18.2: take the peer's transport parameters,
its preferred-address connection ID, and its maximum UDP payload size. Only
the peer ID fields come from `preferredPeer`. -/
def takeParameters (s : Machine) (p : Parameters) : Machine :=
  { s with parameters := some p,
           maxDatagram := min (s.pathMtu s.peerAddress) p.maxUdpPayload,
           peerIds := (preferredPeer s p).peerIds,
           peerSeqBound := (preferredPeer s p).peerSeqBound,
           retirePriorTo := (preferredPeer s p).retirePriorTo,
           retireQueue := (preferredPeer s p).retireQueue }

/-- RFC 9000 section 5.1.2: retire every active peer connection ID at or
below `seq` (`Step.retire`): each one's retirement is queued and the ID
forgotten, and `retirePriorTo` moves past `seq`. -/
def retirePeer (s : Machine) (seq : Nat) : Machine :=
  { s with peerIds := fun n => if n ≤ seq then none else s.peerIds n,
           retirePriorTo := seq + 1,
           retireQueue := fun n => s.retireQueue n || (decide (n ≤ seq) && ActivePeer s n) }

/-- RFC 9000 section 19.15: a NEW_CONNECTION_ID frame that conflicts with an
earlier one; the receiver MAY treat this as PROTOCOL_VIOLATION. -/
def IdConflict (s : Machine) (seq : Nat) (cid token : List UInt8) : Prop :=
  (∃ old, PeerCid s seq = some old ∧ old ≠ cid) ∨
  (∃ old, PeerToken s seq = some old ∧ old ≠ token) ∨
  (∃ other, other ≠ seq ∧ PeerCid s other = some cid)

/-- RFC 9000 sections 7, 12.3 and 18.2; RFC 9001 section 5.2; RFC 9002
sections 6.2.2 and 7.2: initial connection state. Initial keys are derived
from `original`. `localId` is this endpoint's connection ID with sequence 0,
`peer` the peer's (for a client, the original Destination Connection ID until
a server packet arrives), `token` the address validation token a client sends
in Initial packets (empty, or one from a NEW_TOKEN frame of an earlier
connection, section 8.1.3), and the window starts at the recommended initial
window for the starting maximum datagram size of 1200 bytes; IP PMTUD can
subsequently update it (RFC 9000 section 14.2; RFC 9002 section 7.2). `address` is the
peer's handshake address. A client chose it, so it needs no validation (section
8.1 limits only servers before validation). A server has validated it only when
the endpoint validated a token in the client's Initial packet
(`validatedToken`): a token from a Retry "proves to the server that it received
the token" (section 8.1.2), and "Including a token might allow the server to
validate the client address without an additional round trip" (section 8.1.3).
The current PTO starts at approximately one second (RFC 9002 section 6.2.2). -/
def initial (role : Role) (aead : Aead) (config : Local) (localId original peer token : List UInt8)
    (address : Address) (validatedToken : Bool) : Machine :=
  { role, phase := .handshaking, version := config.startVersion, handshakePeer := address, aead,
    config,
    localId, initialId := original, originalId := original, peerId := peer, retryId := none,
    token := if role = .client then token else [], authenticated := false,
    parameters := none, next := fun _ => 0,
    readKeys := fun space => space == .initial, writeKeys := fun space => space == .initial,
    discarded := fun _ => false, sealed := fun _ => 0, authFailures := 0,
    generation := 0, phaseFirstSent := none, phaseFirstReceived := none,
    previousKeys := false, updateUnacked := false,
    received := fun _ _ => false, largestReceived := fun _ => none,
    receiveFloor := fun _ => 0,
    crypto := fun _ => ⟨fun _ => none, 0⟩,
    receiveHigh := fun _ => 0, cryptoDiscarding := false,
    tlsReadLevel := .initial, tlsWriteLevel := .initial,
    readCredit := fun _ => 0, sendOffset := fun _ => 0, sendData := fun _ _ => none,
    sendAcked := fun _ _ => false, sent := fun _ _ => none,
    peerAcked := fun _ _ => false,
    ackOwed := fun _ _ => none,
    peerIds := fun _ => none, peerSeqBound := 1, retirePriorTo := 0,
    retireQueue := fun _ => false,
    retireInFlight := fun _ => false,
    localIds := fun _ => none, localIssued := 1, localSentBound := 1,
    localQueue := fun _ => false,
    tokenQueue := [], pathResponses := [],
    peerAddress := address, lastValidated := address, validating := fun _ => false,
    challenges := [], smallChallenges := [], sentPaths := [], receivedPaths := [],
    pathEpoch := 0,
    receivedBytes := fun _ => 0, sentBytes := fun _ => 0,
    validated := fun a => (role == .client || validatedToken) && a == address, now := 0,
    idleStart := 0, idleArmed := false, pto := InitialPto,
    closeDeadline := none, closeError := .noError, closeReason := [],
    closePending := false, donePending := false, maxDatagram := 1200,
    window := InitialWindow 1200, inFlight := 0, recoveryDeadline := none, recoveryCredit := false,
    probeOwed := none, probeBudget := 0, datagram := [], datagramProbe := false }

/-- RFC 9000 sections 5.1 and 7.2; RFC 9001 section 5.2: a client's first
Destination Connection ID "MUST be at least 8 bytes in length", and it is the
value the client sends, derives Initial keys from and expects back as
original_destination_connection_id, so a client's `peer` equals `original`.
Connection IDs are at most 20 bytes. -/
def InitialChoice (role : Role) (localId original peer : List UInt8) : Prop :=
  localId.length ≤ 20 ∧ original.length ≤ 20 ∧ peer.length ≤ 20 ∧
  (role = .client → 8 ≤ original.length ∧ peer = original)

/-- RFC 9000 section 9.4: "On confirming a peer's ownership of its new address,
an endpoint MUST immediately reset the congestion controller and round-trip
time estimator for the new path to initial values ... unless the only change in
the peer's address is its port number", where it "MAY instead retain" them.
`reset` is the step's choice; it is required for a migrated-to address whose
host differs from the last validated one, and allowed only for a migrated-to
address. -/
def ResetChoice (s : Machine) (address : Address) (reset : Bool) : Prop :=
  (address = s.peerAddress ∨ s.preferredTarget = some address → address ≠ s.lastValidated →
    address.host ≠ s.lastValidated.host → reset = true) ∧
  (reset = true → (address = s.peerAddress ∨ s.preferredTarget = some address) ∧
    address ≠ s.lastValidated)

/-- RFC 9000 section 8.2.1: the small-datagram challenge data that is still a
remembered challenge. A challenge the connection forgot can no longer be
matched by a PATH_RESPONSE (`FrameStep.pathValidated`), so neither can its
small-datagram mark. -/
def keepSmall (challenges : List (Address × List UInt8)) (small : List (List UInt8)) :
    List (List UInt8) :=
  small.filter (fun d => challenges.any (·.2 == d))

/-- RFC 9000 section 8.2.1: remember challenge data sent in a datagram under
1200 bytes, once, if it is still a remembered challenge. -/
def addSmall (challenges : List (Address × List UInt8)) (small new : List (List UInt8)) :
    List (List UInt8) :=
  new.foldl (fun acc d => if challenges.any (·.2 == d) then acc.insert d else acc) small

/-- RFC 9000 sections 8.2.1, 8.2.3, 9.3.2 and 9.4: a PATH_RESPONSE with the
data of an earlier PATH_CHALLENGE "validates the path on which the
PATH_CHALLENGE was sent". A challenge sent in a datagram under 1200 bytes
validates the address but not the path MTU, and the endpoint "MUST initiate
another path validation with an expanded datagram", so validation stays
underway. The validated current address becomes the last validated one. A
congestion reset starts a new epoch with the initial window and nothing in
flight. The address's challenges are forgotten: section 8.2.1 permits
repeated challenges and does not require remembering old ones, and a further
validation sends a new one. -/
def validatePath (s : Machine) (address : Address) (data : List UInt8) (reset : Bool) : Machine :=
  { s with challenges := s.challenges.filter (fun entry => entry.1 != address),
           smallChallenges := keepSmall (s.challenges.filter (fun entry => entry.1 != address))
             s.smallChallenges,
           validated := setAt s.validated address true,
           mtuValidated := setAt s.mtuValidated address
             (s.mtuValidated address || decide (data ∉ s.smallChallenges)),
           validating := setAt s.validating address
             (!s.mtuValidated address && decide (data ∈ s.smallChallenges)),
           peerAddress := if s.preferredTarget = some address then address else s.peerAddress,
           preferredTarget := if s.preferredTarget = some address then none else s.preferredTarget,
           lastValidated := if address = s.peerAddress ∨ s.preferredTarget = some address
             then address else s.lastValidated,
           maxDatagram := if address = s.peerAddress ∨ s.preferredTarget = some address
             then DatagramLimit s address else s.maxDatagram,
           pathEpoch := if reset then s.pathEpoch + 1 else s.pathEpoch,
           window := if reset then InitialWindow (DatagramLimit s address) else s.window,
           inFlight := if reset then 0 else s.inFlight,
           recoveryCredit := if reset then false else s.recoveryCredit }

/-- RFC 9000 sections 9, 9.3 and 9.3.3: what a processed packet from a peer
address teaches the connection. "An endpoint MUST perform path validation
(Section 8.2) if it detects any change to a peer's address, unless it has
previously validated that address." When the step chooses to follow a
migration (`migrate`, see `MigrationAllowed`), the endpoint "MUST send
subsequent packets to the new peer address", and "In response to an apparent
migration, endpoints MUST validate the previously active path using a
PATH_CHALLENGE frame." -/
def observePath (s : Machine) (p : Packet) (migrate : Bool) : Machine :=
  let start := fun a => s.validating a = false ∧
    ((a = p.source ∧ p.source ≠ s.peerAddress ∧ s.validated p.source = false) ∨
      (migrate = true ∧ a = s.peerAddress))
  let reset := migrate && s.validated p.source && decide (p.source.host ≠ s.lastValidated.host)
  { s with
    peerAddress := if migrate then p.source else s.peerAddress,
    lastValidated := if migrate && s.validated p.source then p.source else s.lastValidated,
    pathEpoch := if reset then s.pathEpoch + 1 else s.pathEpoch,
    window := if reset then InitialWindow (DatagramLimit s p.source) else s.window,
    inFlight := if reset then 0 else s.inFlight,
    maxDatagram := if migrate then DatagramLimit s p.source else s.maxDatagram,
    validationDeadline := fun a =>
      if start a
      then some (s.now + 3 * max s.pto InitialPto) else s.validationDeadline a,
    challengeAt := fun a => if start a then none else s.challengeAt a,
    challengeCount := fun a => if start a then 0 else s.challengeCount a,
    validating := fun a => s.validating a ||
      (decide (a = p.source) && decide (p.source ≠ s.peerAddress) && !s.validated p.source) ||
      (migrate && decide (a = s.peerAddress)) }

/-- RFC 9000 sections 9 and 9.3: a packet "from a new peer address containing a
non-probing frame indicates that the peer has migrated", and "An endpoint only
changes the address to which it sends packets in response to the
highest-numbered non-probing packet". Clients are responsible for initiating
all migrations, and not before the handshake is confirmed. Whether the server
permits the migration is its choice ("If the recipient permits the migration"). -/
def MigrationAllowed (s : Machine) (p : Packet) : Prop :=
  s.role = .server ∧ s.phase = .confirmed ∧ p.space = .application ∧
  p.source ≠ s.peerAddress ∧ ¬ Probing p.frames ∧
  (∀ highest, s.largestNonProbing = some highest → highest < p.number)

/-- RFC 9000 sections 8.2.4, 9.3.2 and 9.6.1: expire path validation after
three times the larger PTO, revert to the retained validated address, and
stop accepting a failed preferred address. An expired old challenge cannot
keep a failed validation alive: an expired address's challenges are
forgotten. -/
def expirePaths (s : Machine) (now : Nat) : Machine :=
  let expired := fun a => s.validating a &&
    (s.validationDeadline a).any (fun d => decide (d ≤ now))
  { s with challenges := s.challenges.filter (fun entry => !expired entry.1),
           smallChallenges := keepSmall (s.challenges.filter (fun entry => !expired entry.1))
             s.smallChallenges,
           validating := fun a => s.validating a && !expired a,
           validationDeadline := fun a => if expired a then none else s.validationDeadline a,
           peerAddress := if expired s.peerAddress then s.lastValidated else s.peerAddress,
           preferredTarget := s.preferredTarget.filter (fun a => !expired a),
           previousKeys := s.previousKeys &&
             !s.newKeysReceivedAt.any (fun time => decide (time + 3 * s.pto ≤ now)) }

/-- RFC 9001 sections 6.1 and 6.5: remember the first acknowledgment of a
packet protected with the current updated keys, so repeated ACKs cannot restart
the recommended three-PTO interval before the next locally initiated update. -/
def updateAckTime (s : Machine) (space : Space) (ranges : List (Nat × Nat)) : Option Nat :=
  if space = .application ∧ s.generation ≠ 0 then
    match s.phaseFirstSent with
    | some first => if ranges.any (fun r => decide (first ≤ r.2)) then
        some (s.updateAcknowledgedAt.getD s.now) else s.updateAcknowledgedAt
    | none => s.updateAcknowledgedAt
  else s.updateAcknowledgedAt

/-- RFC 9000 sections 12.5, 13.2.6 and 19; RFC 9001 sections 4.1 and 4.1.2:
processing one frame of a fresh authenticated packet. CRYPTO data at a
previously installed level "MUST NOT contain data that extends past the end of
previously received data". After completion an endpoint that cannot buffer a
CRYPTO frame "MAY discard that CRYPTO frame and all CRYPTO frames received in
the future" (RFC 9000 section 7.5). A client MAY confirm on an acknowledgment of
a 1-RTT packet (RFC 9001 section 4.1.2). ACK Delay is decoded with the peer's
ack_delay_exponent, or its default 3 before the peer's parameters are known
(RFC 9000 sections 18.2 and 19.3). -/
inductive FrameStep : Machine → Packet → Frame → List Effect → Machine → Prop where
  | padding : FrameStep s p .padding [] s
  | ping : FrameStep s p .ping [] s
  | crypto (keep : s.cryptoDiscarding = false)
      (insert : Insert (s.crypto p.space) offset data target)
      (room : CryptoRoom s.config.cryptoBuffer target)
      (oldLevel : p.space.rank < s.tlsReadLevel.rank → offset + data.length ≤ s.receiveHigh p.space) :
      FrameStep s p (.crypto offset data) []
        { s with
          crypto := setAt s.crypto p.space target,
          receiveHigh := setAt s.receiveHigh p.space (max (s.receiveHigh p.space) (offset + data.length)) }
  | cryptoDiscard (complete : s.phase ≠ .handshaking)
      (unable : s.cryptoDiscarding = true ∨ BeyondWindow (s.crypto p.space) offset data ∨
        CryptoFull s.config.cryptoBuffer (s.crypto p.space) offset data)
      (oldLevel : p.space.rank < s.tlsReadLevel.rank → offset + data.length ≤ s.receiveHigh p.space) :
      FrameStep s p (.crypto offset data) [] { s with cryptoDiscarding := true }
  /- RFC 9000 section 13.1 and RFC 9002 sections 5.1 and 6.1: an ACK may cover
  any number below the next one to send, also an ACK-only packet that has no
  row. Such a number counts as acknowledged (`peerAcked`), as Appendix A.7's
  largest_acked_packet does; it gives no RTT sample, since `RttSample` needs a
  row, and RFC 9002 5.1 only forbids samples. -/
  | ack (expanded : ranges = AckIntervals largest first encodedRanges) (valid : AckRanges ranges)
      (sent : ∀ n, Covers ranges n → n < s.next p.space) :
      FrameStep s p (.ack largest delay first encodedRanges ecn)
        [.recoveryAck p.space ranges
          (delay * 2^((s.parameters.map (·.ackDelayExponent)).getD 3) / 1000) ecn]
        { s with peerAcked := setAt s.peerAcked p.space (fun n => s.peerAcked p.space n ||
            (ranges.any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2)) &&
              decide (n < s.next p.space))),
                 updateAcknowledgedAt := updateAckTime s p.space ranges }
  | ackConfirms (expanded : ranges = AckIntervals largest first encodedRanges) (valid : AckRanges ranges)
      (sent : ∀ n, Covers ranges n → n < s.next p.space) (client : s.role = .client)
      (active : s.phase = .active) (level : p.space = .application)
      (oneRtt : ∃ n record, Covers ranges n ∧ s.sent .application n = some record) :
      FrameStep s p (.ack largest delay first encodedRanges ecn)
        [.recoveryAck p.space ranges
          (delay * 2^((s.parameters.map (·.ackDelayExponent)).getD 3) / 1000) ecn,
         .recoveryConfirmed, .recoveryDiscard .handshake]
        (discard
          { s with
            phase := .confirmed,
            updateAcknowledgedAt := updateAckTime s p.space ranges,
            peerAcked := setAt s.peerAcked p.space (fun n => s.peerAcked p.space n ||
              (ranges.any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2)) &&
                decide (n < s.next p.space))) } .handshake)
  | newToken (client : s.role = .client) (nonempty : token ≠ []) :
      FrameStep s p (.newToken token) [.token token] s
  | newConnectionId (nonzero : s.peerId ≠ [])
      (limit : ActivePeerCount (addPeerId s seq retire cid token) ≤ s.config.activeIdLimit)
      (backlog : RetireBacklog (addPeerId s seq retire cid token) ≤ 2 * s.config.activeIdLimit) :
      FrameStep s p (.newConnectionId seq retire cid token) [] (addPeerId s seq retire cid token)
  | retireConnectionId (nonzero : s.localId ≠ []) (issued : seq < s.localSentBound) :
      FrameStep s p (.retireConnectionId seq)
        (if s.localRetired seq then [] else [.requestConnectionId])
        { s with localIds := if seq = 0 then s.localIds else setAt s.localIds seq none,
                 localZeroRetired := s.localZeroRetired || seq == 0,
                 localQueue := setAt s.localQueue seq false }
  | pathChallenge : FrameStep s p (.pathChallenge data) []
      { s with pathResponses := s.pathResponses ++ [(p.source, data)] }
  | pathResponse (unmatched : ∀ a, (a, data) ∉ s.challenges) :
      FrameStep s p (.pathResponse data) [] s
  | pathValidated (sent : (address, data) ∈ s.challenges) (choice : ResetChoice s address reset) :
      FrameStep s p (.pathResponse data)
        ((if reset then [.recoveryReset] else []) ++
          if s.role = .server ∧ s.validated address = false then [.requestToken address] else [])
        (validatePath s address data reset)
  | transportClose (lasting : 3 * s.pto ≤ period) :
      FrameStep s p (.connectionCloseQuic error frameType reason)
        [.closed (.other error), .streamClosed] (draining s response period)
  | applicationClose (level : p.space = .application) (lasting : 3 * s.pto ≤ period) :
      FrameStep s p (.connectionCloseApp code reason)
        [.closed (.application code), .streamClosed] (draining s response period)
  | handshakeDone (client : s.role = .client)
      (complete : s.phase = .active ∨ s.phase = .confirmed) :
      FrameStep s p .handshakeDone [.recoveryConfirmed, .recoveryDiscard .handshake]
        (discard { s with phase := .confirmed } .handshake)
  | stream (kind : StreamFrame frame) (complete : s.phase = .active ∨ s.phase = .confirmed) :
      FrameStep s p frame [.stream frame] s

/-- RFC 9000 sections 5.1, 7.5, 13.1, 19.7, 19.15, 19.16 and 19.18; RFC 9001
sections 4.1.3 and 6.2: errors found while processing a frame. Errors marked
"MAY" in the RFC have a FrameStep alternative; the others do not. -/
inductive FrameFail : Machine → Packet → Frame → Error → Prop where
  /- RFC 9000 section 13.1: an ACK for an unsent packet SHOULD be
  PROTOCOL_VIOLATION "if it is able to detect the condition". ACK-only
  packets have no row (`Tracked`), so the test is against the next number to
  send; an ACK for a number that was reserved but never sent (a gap in
  `Reserve`, a failed seal) is not detected, which the conditional SHOULD
  allows. -/
  | ackUnsent (expanded : ranges = AckIntervals largest first encodedRanges) (valid : AckRanges ranges)
      (unsent : ∃ n, Covers ranges n ∧ s.next p.space ≤ n) :
      FrameFail s p (.ack largest delay first encodedRanges ecn) .protocolViolation
  /- RFC 9001 section 6.2: MAY treat an ACK under old keys for newer-key packets
  as KEY_UPDATE_ERROR. -/
  | ackOldKeys (expanded : ranges = AckIntervals largest first encodedRanges)
      (level : p.space = .application) (covered : Covers ranges n)
      (sent : s.sent .application n = some record) (newer : p.generation < record.generation) :
      FrameFail s p (.ack largest delay first encodedRanges ecn) .keyUpdate
  /- RFC 9000 section 7.5: during the handshake an exceeded buffer that is not
  expanded MUST close; afterwards closing is one permitted choice. -/
  | crypto (beyond : BeyondWindow (s.crypto p.space) offset data ∨
        CryptoFull s.config.cryptoBuffer (s.crypto p.space) offset data)
      (keep : s.cryptoDiscarding = false) :
      FrameFail s p (.crypto offset data) .cryptoBuffer
  /- RFC 9000 section 19.6: beyond 2^62-1, FRAME_ENCODING_ERROR (a malformed
  frame) or CRYPTO_BUFFER_EXCEEDED. -/
  | cryptoLimit (large : 2^62 ≤ offset + data.length) :
      FrameFail s p (.crypto offset data) .cryptoBuffer
  /- RFC 9000 sections 2.2 and 19.6: CRYPTO frames "are functionally identical
  to STREAM frames", and "an endpoint MAY treat receipt of different data at the
  same offset ... as a connection error of type PROTOCOL_VIOLATION". -/
  | cryptoConflict (differs : data[i]? = some b) (held : (s.crypto p.space).bytes (offset + i) = some b')
      (unequal : b ≠ b') :
      FrameFail s p (.crypto offset data) .protocolViolation
  /- RFC 9001 section 4.1.3: MUST be PROTOCOL_VIOLATION. -/
  | oldLevel (old : p.space.rank < s.tlsReadLevel.rank)
      (extension : s.receiveHigh p.space < offset + data.length) :
      FrameFail s p (.crypto offset data) .protocolViolation
  /- RFC 9000 section 19.7: a client MUST treat an empty token as FRAME_ENCODING_ERROR. -/
  | emptyToken (client : s.role = .client) : FrameFail s p (.newToken []) .frameEncoding
  /- RFC 9000 section 19.15: MUST be PROTOCOL_VIOLATION when sending with a
  zero-length Destination Connection ID. -/
  | idZero (zero : s.peerId = []) :
      FrameFail s p (.newConnectionId seq retire cid token) .protocolViolation
  /- RFC 9000 section 19.15: MAY be PROTOCOL_VIOLATION. -/
  | idConflict (conflict : IdConflict s seq cid token) :
      FrameFail s p (.newConnectionId seq retire cid token) .protocolViolation
  /- RFC 9000 section 5.1.1: MUST close with CONNECTION_ID_LIMIT_ERROR. -/
  | idLimit (over : s.config.activeIdLimit < ActivePeerCount (addPeerId s seq retire cid token)) :
      FrameFail s p (.newConnectionId seq retire cid token) .connectionIdLimit
  /- RFC 9000 section 5.1.2: MAY treat retirements beyond the tracking limit
  (at least twice active_connection_id_limit) as CONNECTION_ID_LIMIT_ERROR. -/
  | retireBacklog (over : 2 * s.config.activeIdLimit < RetireBacklog (addPeerId s seq retire cid token)) :
      FrameFail s p (.newConnectionId seq retire cid token) .connectionIdLimit
  /- RFC 9000 section 19.16: MUST be PROTOCOL_VIOLATION. -/
  | retireUnsent (unsent : s.localSentBound ≤ seq) :
      FrameFail s p (.retireConnectionId seq) .protocolViolation
  /- RFC 9000 section 19.16: MUST be PROTOCOL_VIOLATION. -/
  | retireZero (zero : s.localId = []) :
      FrameFail s p (.retireConnectionId seq) .protocolViolation
  /- RFC 9000 section 19.16: MAY be PROTOCOL_VIOLATION. -/
  | retireCurrent (current : LocalCid s seq = some p.destinationId) :
      FrameFail s p (.retireConnectionId seq) .protocolViolation
  /- RFC 9000 section 19.18: a PATH_RESPONSE that "does not match the content
  of a PATH_CHALLENGE frame previously sent" MAY be PROTOCOL_VIOLATION. -/
  | unmatchedResponse (unmatched : ∀ a, (a, data) ∉ s.challenges) :
      FrameFail s p (.pathResponse data) .protocolViolation

/-- The result of processing the frames of a packet. -/
inductive Outcome where
  | ok (out : List Effect) (target : Machine)
  | error (error : Error)

/-- RFC 9000 sections 12.4, 12.5 and 10.2.2: process complete frames in order;
after CONNECTION_CLOSE no remaining frame is delivered; a frame error ends
processing with that error. -/
inductive Frames : Machine → Packet → List Frame → Outcome → Prop where
  | nil : Frames s p [] (.ok [] s)
  | cons (live : Live s.phase) (frame : FrameStep s p f out middle)
      (rest : Frames middle p fs (.ok tail target)) :
      Frames s p (f :: fs) (.ok (out ++ tail) target)
  | later (live : Live s.phase) (frame : FrameStep s p f out middle)
      (rest : Frames middle p fs (.error error)) : Frames s p (f :: fs) (.error error)
  | fail (live : Live s.phase) (bad : FrameFail s p f error) : Frames s p (f :: fs) (.error error)
  | stop (retiring : Retiring s.phase) : Frames s p fs (.ok [] s)

/-- RFC 9000 sections 12.4, 14.1, 17.2.2 and 19; RFC 9001 sections 6.2 and 6.4:
errors of the packet as a whole. A packet with no frames, a frame of unknown
type or malformed fields, or a frame not permitted in its packet type MUST be
a connection error, as MUST nonzero reserved bits and old keys after new ones;
a client Initial with a token, a small server Initial and consecutive key
updates may instead be discarded or accepted as the RFC allows. -/
inductive PacketError : Machine → Packet → Error → Prop where
  | reserved (bad : p.reservedZero = false) : PacketError s p .protocolViolation
  | empty (none : p.frames = []) : PacketError s p .protocolViolation
  | encoding (member : f ∈ p.frames) (bad : ¬ WellFormedFrame f) :
      PacketError s p .frameEncoding
  | wrongLevel (member : f ∈ p.frames) (encoded : WellFormedFrame f)
      (bad : ¬ FrameAllowed s.role.peer p.space f) : PacketError s p .protocolViolation
  | token (bad : ClientToken s p) : PacketError s p .protocolViolation
  | small (bad : SmallInitial s p) : PacketError s p .protocolViolation
  | oldKeys (bad : OldKeysAfterNew s p) : PacketError s p .keyUpdate
  | consecutive (bad : ConsecutiveUpdate s p) : PacketError s p .keyUpdate

/-- RFC 9000 sections 8, 9 and 14.2: the connection holds state for peer
address `a`: it is the current, last validated or handshake address, the
preferred address being probed or the address of a cached close, it carries a
datagram under construction, a queued response or a sent challenge, connection
IDs were used with it, or one of the per-address values differs from its
initial value (no bytes counted, not validated, no validation, the minimum path
MTU). Only `Step.receive` (a packet from `a`) and `Step.preferred` (the
client's single probe of an offered address) add an address. -/
def Known (s : Machine) (a : Address) : Prop :=
  a = s.peerAddress ∨ a = s.lastValidated ∨ a = s.handshakePeer ∨ s.preferredTarget = some a ∨
  (∃ bytes, s.closeDatagram = some (bytes, a)) ∨ (∃ q ∈ s.datagram, q.address = a) ∨
  (∃ data, (a, data) ∈ s.pathResponses) ∨ (∃ data, (a, data) ∈ s.challenges) ∨
  (∃ cid, (cid, a) ∈ s.receivedPaths) ∨ (∃ cid, (cid, a) ∈ s.sentPaths) ∨
  s.receivedBytes a ≠ 0 ∨ s.sentBytes a ≠ 0 ∨ s.validated a = true ∨ s.mtuValidated a = true ∨
  s.validating a = true ∨ s.challengeAt a ≠ none ∨ s.challengeCount a ≠ 0 ∨
  s.validationDeadline a ≠ none ∨ s.routeMtuKnown a = true ∨ s.pathMtu a ≠ 1200 ∨
  s.pathTooSmall a = true

/-- RFC 9000 sections 8, 9 and 10.2: an address the connection cannot forget:
the current, last validated or handshake address, the preferred address being
probed, the address of a cached close, of the datagram under construction or
of a queued PATH_RESPONSE, or one under path validation. -/
def Pinned (s : Machine) (a : Address) : Prop :=
  a = s.peerAddress ∨ a = s.lastValidated ∨ a = s.handshakePeer ∨ s.preferredTarget = some a ∨
  (∃ bytes, s.closeDatagram = some (bytes, a)) ∨ (∃ q ∈ s.datagram, q.address = a) ∨
  (∃ data, (a, data) ∈ s.pathResponses) ∨ s.validating a = true

/-- RFC 9000 sections 8 and 9.5: an address the connection may forget: it
holds state for it, the address is not pinned, and no connection ID it sent
to the address is still usable, so forgetting the pairing cannot let that ID
reach a second address ("an endpoint MUST NOT reuse a connection ID when
sending to more than one destination address", section 9.5). -/
def Evictable (s : Machine) (a : Address) : Prop :=
  Known s a ∧ ¬ Pinned s a ∧ ∀ cid, (cid, a) ∈ s.sentPaths → ¬ UsableDestination s cid

/-- RFC 9000 sections 8.1, 8.2 and 14.2.1: forget address `a`: every
per-address value returns to its initial one and the address leaves the
challenge and connection ID lists. Forgetting is safe:
* section 8.1: an unvalidated address's forgotten sends were within three
  times its forgotten receipts, and both counts restart at zero;
* section 8.2: forgetting that the address was validated only means it is
  validated again before more than three times the bytes received go to it;
* section 14.2.1: its path MTU returns to the 1200-byte minimum. -/
def forgetAddress (s : Machine) (a : Address) : Machine :=
  { s with receivedBytes := setAt s.receivedBytes a 0,
           sentBytes := setAt s.sentBytes a 0,
           validated := setAt s.validated a false,
           mtuValidated := setAt s.mtuValidated a false,
           validating := setAt s.validating a false,
           challengeAt := setAt s.challengeAt a none,
           challengeCount := setAt s.challengeCount a 0,
           validationDeadline := setAt s.validationDeadline a none,
           routeMtuKnown := setAt s.routeMtuKnown a false,
           pathMtu := setAt s.pathMtu a 1200,
           pathTooSmall := setAt s.pathTooSmall a false,
           challenges := s.challenges.filter (fun entry => entry.1 != a),
           smallChallenges := keepSmall (s.challenges.filter (fun entry => entry.1 != a))
             s.smallChallenges,
           receivedPaths := s.receivedPaths.filter (fun entry => entry.2 != a),
           sentPaths := s.sentPaths.filter (fun entry => entry.2 != a) }

/-- RFC 9000 section 8.1: count the bytes of a datagram whose first packet is
the first processed from a new address (no datagram event credited that
address before), so the amplification limit for that address counts them
once. A datagram event from a new address with room credits it itself
(`Step.datagramNew`) and makes it known. -/
noncomputable def creditBytes (s : Machine) (p : Packet) (t : Machine) : Address → Nat :=
  haveI := Classical.propDecidable (Known s p.source)
  if Known s p.source then t.receivedBytes
  else setAt t.receivedBytes p.source (t.receivedBytes p.source + p.datagramBytes)

/-- The state after receiving `p`, with that count. -/
noncomputable def creditNew (s : Machine) (p : Packet) (t : Machine) : Machine :=
  { t with receivedBytes := creditBytes s p t }

/-- RFC 9000 section 8.2.2: the PATH_CHALLENGE frames of a packet, each owing
one PATH_RESPONSE. -/
def ChallengeFrames (frames : List Frame) : Nat :=
  (frames.filter (fun f => match f with | .pathChallenge _ => true | _ => false)).length

/-- RFC 9000 sections 12.3, 13.1, 13.2.1 and 21.9; RFC 9368 section 2.3;
RFC 9001 section 4.3: processing the packet would take peer-driven state past a
configured limit, so the packet is dropped before processing. Dropping is
allowed ("Endpoints MAY respond to this condition with a connection error or by
dropping packets", RFC 9000 section 21.9), and a dropped packet is neither
processed nor acknowledged (section 13.1). The limits:
* the receive floor would pass a packet still owed an acknowledgment
  (`WindowBlocked`);
* a server that has not yet chosen the version already retains
  `firstFlightLimit` Initial packets for conversion (RFC 9001 section 4.3:
  buffering for an unvalidated client "could consume excessive resources");
* `pendingLimit` packets already wait for the stream engine's verdict on their
  stream frames, and this packet carries stream frames;
* the packet's PATH_CHALLENGE frames would queue more than `responseLimit`
  PATH_RESPONSE frames;
* the packet comes from an address the connection holds no state for
  (`Known`), and it already holds state for `pathLimit` addresses (RFC 9000
  sections 8.2 and 9: each new address needs path validation and its own
  amplification count). -/
def ReceiveFull (s : Machine) (p : Packet) : Prop :=
  WindowBlocked s p ∨
  (s.role = .server ∧ s.versionKnown = false ∧ s.config.firstFlightLimit ≤ s.firstFlight.length) ∨
  (CarriesStreamFrame p.frames = true ∧ s.config.pendingLimit ≤ s.pendingStreamPackets.length) ∨
  s.config.responseLimit < s.pathResponses.length + ChallengeFrames p.frames ∨
  (¬ Known s p.source ∧ ¬ AtMost (Known s) (s.config.pathLimit - 1))

/-- RFC 9000 sections 10.2.3, 12.2, 14.1 and 17.2.2: packets the endpoint may
discard after authentication: a packet that would exceed a configured limit
(`ReceiveFull`, sections 12.3 and 21.9), a small server Initial (MUST discard), a client
Initial carrying a token, a packet whose Destination Connection ID differs from
the first in its datagram ("SHOULD ignore"), Initial packets with errors,
since Initial packets lack authentication, and packets from a new peer address
before the handshake is confirmed (section 9: "The design of QUIC relies on
endpoints retaining a stable address for the duration of the handshake", and a
peer "MUST NOT initiate connection migration before the handshake is
confirmed"). -/
def MayDiscard (s : Machine) (p : Packet) : Prop :=
  ReceiveFull s p ∨ SmallInitial s p ∨ ClientToken s p ∨ p.destinationId ≠ p.leadId ∨
  (p.source ≠ s.peerAddress ∧ s.phase ≠ .confirmed) ∨
  (p.source ≠ s.peerAddress ∧ (s.localParameters.map (·.disableActiveMigration)).getD false = true) ∨
  (p.space = .initial ∧
    ((∃ error, PacketError s p error) ∨ ∃ error, Frames (applyGeneration s p) p p.frames (.error error)))

/-- RFC 9000 sections 8.1, 8.2.1 and 8.2.2: a datagram carrying PATH_CHALLENGE
or PATH_RESPONSE need not reach 1200 bytes when expanding it would exceed the
anti-amplification limit for its address. -/
def ExpansionBlocked (s : Machine) (address : Address) (bytes : Nat) : Prop :=
  s.validated address = false ∧ 3 * s.receivedBytes address < s.sentBytes address + (1200 - bytes)

/-- RFC 9000 sections 17.2 and 17.3.1; RFC 9001 section 5.4.2: a lower bound
on the size of a protected packet with this header. A long header has a first
byte, a 4-byte version, two connection ID lengths with the IDs, a Length field
of at least one byte and, for Initial packets, a Token Length of at least one
byte with the token; a short header has a first byte and the Destination
Connection ID. "packets are padded so that the combined lengths of the encoded
packet number and protected payload is at least 4 bytes longer than the
sample" of 16 bytes, so 20 bytes follow the header. -/
def MinPacketBytes (space : Space) (destinationId sourceId token : List UInt8) : Nat :=
  20 + match space with
    | .application => 1 + destinationId.length
    | .handshake => 8 + destinationId.length + sourceId.length
    | .initial => 9 + destinationId.length + sourceId.length + token.length

/-- RFC 9000 section 9.5: "an endpoint MUST NOT reuse a connection ID when
sending to more than one destination address", except that when it receives
"packets from a new source address with the same Destination Connection ID
field value ... it MAY continue to use the current connection ID with the new
remote address while still sending from the same local address" (this
connection never changes its local address). -/
def IdOnPath (s : Machine) (cid : List UInt8) (address : Address) : Prop :=
  ∀ other, (cid, other) ∈ s.sentPaths → other = address ∨
    ∃ own, (own, other) ∈ s.receivedPaths ∧ (own, address) ∈ s.receivedPaths

/-- RFC 9000 sections 10, 12, 13, 14 and 17; RFC 9001 sections 4, 5 and 6; RFC
9002 sections 6 and 7: one connection transition and its observable effects.
Invalid local scheduling (no keys, no credit, no window) is not an enabled
transition. Buffer and clock events give progress in every retained state;
closed has no steps. Implementation conformance is not asserted here. -/
inductive Step : Machine → Event → List Effect → Machine → Prop where
  | buffer (retained : s.phase ≠ .closed) : Step s .buffer [] s
  -- RFC 9000 sections 8.1 and 9.3.1: count each attributed UDP datagram once,
  -- against the address it came from, before its packet events, including
  -- datagrams that cannot be decrypted.
  -- Section 8.1: "servers MUST count all of the payload bytes received in
  -- datagrams that are uniquely attributed to a single connection. This
  -- includes ... datagrams that contain packets that are all discarded." So a
  -- server counts a datagram whether or not anything in it decrypts, also
  -- from an address it holds no state for yet (`Known`), which it then starts
  -- holding (`datagramNew`). Section 21.9 lets an endpoint drop
  -- non-productive packets; it does not exempt their bytes from the count.
  -- The one refusal is the connection's address limit (`pathLimit`, the same
  -- refusal point as `ReceiveFull`): with no room for another address, the
  -- datagram is dropped as a whole and nothing is sent to its address, so
  -- the amplification limit there stays at zero (`datagramUnknown`).
  -- A client drops a datagram from an unknown address: "Clients are only
  -- constrained by the congestion controller" (section 8.1), and "If a client
  -- receives packets from a new server address when the client has not
  -- initiated a migration to that address, the client SHOULD discard these
  -- packets" (section 9.6).
  | datagram (retained : s.phase ≠ .closed) (known : Known s source) :
      Step s (.datagram bytes source) []
        { s with receivedBytes := setAt s.receivedBytes source (s.receivedBytes source + bytes) }
  | datagramNew (retained : s.phase ≠ .closed) (server : s.role = .server)
      (unknown : ¬ Known s source) (room : AtMost (Known s) (s.config.pathLimit - 1)) :
      Step s (.datagram bytes source) []
        { s with receivedBytes := setAt s.receivedBytes source (s.receivedBytes source + bytes) }
  | datagramUnknown (retained : s.phase ≠ .closed) (unknown : ¬ Known s source)
      (refused : s.role = .client ∨ ¬ AtMost (Known s) (s.config.pathLimit - 1)) :
      Step s (.datagram bytes source) [] s
  | clock (retained : s.phase ≠ .closed)
      (notDue : ¬ (Retiring s.phase ∧ ∃ d, s.closeDeadline = some d ∧ d ≤ max s.now now))
      (notIdle : ¬ IdleDue s (max s.now now)) :
      Step s (.clock now)
        (if (s.recoveryDeadline.isSome && decide (s.recoveryDeadline.getD 0 ≤ max s.now now))
         then [.recoveryTime] else []) { expirePaths s (max s.now now) with now := max s.now now }
  | expire (retiring : Retiring s.phase) (deadline : s.closeDeadline = some d)
      (due : d ≤ max s.now now) :
      Step s (.clock now) [] { silence s with now := max s.now now }
  -- RFC 9000 section 10.1: idle connections are "silently closed".
  | idle (due : IdleDue s (max s.now now)) :
      Step s (.clock now) [.silent .idle, .streamClosed] { silence s with now := max s.now now }
  | close (live : Live s.phase) (code : error.code < 2^62) (phrase : reason.length < 2^62)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.close error reason) [.closed error, .streamClosed] (closing s error reason period)
  -- RFC 9001 section 4.8: every alert is fatal. Endpoints MAY replace "any
  -- alert with a generic alert, such as handshake_failure (0x0128 in QUIC)";
  -- handshake_failure (40) is the one generic alert the RFC names, so the
  -- close carries the alert TLS raised or 40. Sections 8.2 and 8.1 fix the
  -- codes for missing_extension (109, "MUST close the connection with an
  -- error of type 0x016d") and no_application_protocol (120, 0x0178), so
  -- those two are never replaced.
  | alert (live : Live s.phase) (valid : alert < 256)
      (generic : sent = alert ∨ (sent = 40 ∧ alert ≠ 109 ∧ alert ≠ 120))
      (lasting : 3 * s.pto ≤ period) :
      Step s (.alert alert) [.closed (.crypto sent), .streamClosed] (closing s (.crypto sent) [] period)
  | parameters (live : Live s.phase) (once : s.parameters = none)
      (values : ParameterValues s.role p)
      (versions : ∀ error, ¬ PeerVersionError s p error)
      (ids : IdsMatch s.role s.originalId s.peerId s.retryId p) :
      Step s (.parameters p)
        ([.streamParameters p] ++ if s.localId ≠ [] ∧ ActiveLocalCount s < p.activeIdLimit
          then [.requestConnectionId] else [])
        (takeParameters s p)
  -- RFC 9000 sections 7.3, 7.4 and 18.2: invalid values are
  -- TRANSPORT_PARAMETER_ERROR, including "the absence of the
  -- initial_source_connection_id transport parameter from either endpoint or
  -- the absence of the original_destination_connection_id transport parameter
  -- from the server" (section 7.3). Only with both of those present may
  -- mismatched connection IDs, or a retry_source_connection_id absent after a
  -- Retry or present without one, be PROTOCOL_VIOLATION instead. Duplicates
  -- SHOULD be an error.
  | badParameters (live : Live s.phase)
      (bad : (s.parameters ≠ none ∨ ¬ ParameterValues s.role p ∨ ¬ p.identifiers.Nodup) ∧
          error = .transportParameter ∨
        p.sourceId.isSome = true ∧ (s.role = .client → p.originalId.isSome = true) ∧
          ¬ IdsMatch s.role s.originalId s.peerId s.retryId p ∧
          (error = .transportParameter ∨ error = .protocolViolation) ∨
        PeerVersionError s p error)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.parameters p) [.closed error, .streamClosed] (closing s error [] period)
  -- RFC 9368 sections 2.2 to 2.4: one connection, one conversion, no
  -- packet-number, CRYPTO, TLS or recovery reset. Selection can happen only
  -- after the authenticated client offer has been parsed. Before it, only
  -- Initial acknowledgments in the starting version can be sent.
  | convert (server : s.role = .server) (phase : s.phase = .handshaking)
      (once : s.versionKnown = false) (empty : s.datagram = [])
      (selection : CompatibleSelection s version)
      (conversion : CompatibleFirstFlight s version) :
      Step s (.convert version) [] { s with version := version, versionKnown := true }
  | conversionFailed (server : s.role = .server) (phase : s.phase = .handshaking)
      (once : s.versionKnown = false) (selection : CompatibleSelection s version)
      (failed : ¬ CompatibleFirstFlight s version) (lasting : 3 * s.pto ≤ period) :
      Step s (.convert version) [.closed .protocolViolation, .streamClosed]
        (closing s .protocolViolation [] period)
  -- RFC 9368 section 2.3: parsing a version need not imply support for it.
  -- If no compatible supported candidate exists, the endpoint emits the
  -- Version Negotiation packet containing every Offered Version.
  | incompatible (server : s.role = .server) (phase : s.phase = .handshaking)
      (once : s.versionKnown = false) (parameters : s.parameters.isSome = true)
      (none : ¬ ∃ version, CompatibleSelection s version) :
      Step s .incompatible [.incompatibleVersion s.config.offeredVersions] (silence s)
  -- RFC 9001 sections 4.1.3 and 4.1.4: the receiving level moves to Handshake
  -- with Handshake read keys and to 1-RTT at completion; 1-RTT read keys may
  -- come earlier (section 5.7) without moving TLS's receiving level.
  | readSecret (live : Live s.phase) (notInitial : space ≠ .initial)
      (fresh : s.discarded space = false ∧ s.readKeys space = false)
      (consumed : ∀ older, older.rank < space.rank → (s.crypto older).delivered = s.receiveHigh older) :
      Step s (.readSecret space) []
        { s with readKeys := setAt s.readKeys space true,
                 tlsReadLevel := if space = .handshake then .handshake else s.tlsReadLevel }
  | writeSecret (live : Live s.phase) (notInitial : space ≠ .initial)
      (fresh : s.discarded space = false ∧ s.writeKeys space = false)
      (increasing : s.tlsWriteLevel.rank < space.rank)
      (consumed : ∀ older, older.rank < space.rank → (s.crypto older).delivered = s.receiveHigh older) :
      Step s (.writeSecret space) (if space = .handshake then [.recoveryHandshakeKeys] else [])
        { s with writeKeys := setAt s.writeKeys space true, tlsWriteLevel := space }
  -- RFC 9001 section 4.1.3: "When TLS provides keys for a higher encryption
  -- level, if there is data from a previous encryption level that TLS has not
  -- consumed, this MUST be treated as a connection error of type PROTOCOL_VIOLATION."
  | unreadRead (live : Live s.phase) (old : older.rank < space.rank)
      (unread : (s.crypto older).delivered < s.receiveHigh older)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.readSecret space) [.closed .protocolViolation, .streamClosed]
        (closing s .protocolViolation [] period)
  | unreadWrite (live : Live s.phase) (old : older.rank < space.rank)
      (unread : (s.crypto older).delivered < s.receiveHigh older)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.writeSecret space) [.closed .protocolViolation, .streamClosed]
        (closing s .protocolViolation [] period)
  -- RFC 9001 section 8.1: completion needs a negotiated application protocol
  -- this endpoint offered (client) or accepts (server).
  | completeClient (client : s.role = .client) (phase : s.phase = .handshaking)
      (version : s.versionKnown = true)
      (parameters : ∃ p, s.parameters = some p)
      (alpn : ∃ name, protocol = some name ∧ name ∈ s.config.protocols)
      (keys : s.writeKeys .handshake = true ∧ s.writeKeys .application = true ∧
        s.readKeys .application = true) :
      Step s (.complete true true protocol) [.established]
        { s with phase := .active, tlsReadLevel := .application }
  -- RFC 9001 sections 4.1.2 and 4.9.2: the server is confirmed at completion,
  -- MUST send HANDSHAKE_DONE and discards its Handshake keys. RFC 9000
  -- section 8.1: the handshake address is validated once the handshake completes.
  | completeServer (server : s.role = .server) (phase : s.phase = .handshaking)
      (version : s.versionKnown = true)
      (parameters : ∃ p, s.parameters = some p)
      (alpn : ∃ name, protocol = some name ∧ name ∈ s.config.protocols)
      (keys : s.writeKeys .handshake = true ∧ s.writeKeys .application = true ∧
        s.readKeys .application = true) :
      Step s (.complete true true protocol) [.established, .recoveryConfirmed, .recoveryDiscard .handshake]
        (discard
          { s with
            phase := .confirmed, validated := setAt s.validated s.peerAddress true,
            lastValidated := s.peerAddress, donePending := true,
            tlsReadLevel := .application } .handshake)
  -- RFC 9001 section 8.2: a ClientHello or EncryptedExtensions without
  -- quic_transport_parameters "MUST close the connection with an error of type 0x016d".
  | missingParameters (phase : s.phase = .handshaking) (absent : s.parameters = none)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.complete true true protocol) [.closed (.crypto 109), .streamClosed]
        (closing s (.crypto 109) [] period)
  -- RFC 9001 section 8.1: "endpoints MUST immediately close a connection ...
  -- with a no_application_protocol TLS alert (QUIC error code 0x0178) if an
  -- application protocol is not negotiated", and "a client MUST treat the
  -- selection of an incompatible application protocol by a server as a
  -- connection error of type 0x0178".
  | noProtocol (phase : s.phase = .handshaking)
      (failed : protocol = none ∨ ∃ name, protocol = some name ∧ name ∉ s.config.protocols)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.complete true true protocol) [.closed (.crypto 120), .streamClosed]
        (closing s (.crypto 120) [] period)
  | read (live : Live s.phase) : Step s (.read space more) []
      { s with readCredit := setAt s.readCredit space (s.readCredit space + more) }
  -- RFC 9001 section 4.1.3: TLS bytes join the current sending level.
  | write (live : Live s.phase) (level : space = s.tlsWriteLevel) (keys : s.writeKeys space = true)
      (negotiated : s.role = .server → s.versionKnown = true)
      (bound : s.sendOffset space + data.length < 2^62) :
      Step s (.write space data) []
        { s with
          sendOffset := setAt s.sendOffset space (s.sendOffset space + data.length),
          sendData := setAt s.sendData space (fun n =>
            if s.sendOffset space ≤ n then data[n - s.sendOffset space]? else s.sendData space n) }
  | deliver (live : Live s.phase) (credit : data.length ≤ s.readCredit space)
      (level : space = s.tlsReadLevel)
      (delivery : Deliver (s.crypto space) data target) :
      Step s (.deliver space data) [.crypto space (s.crypto space).delivered data]
        { s with
          crypto := setAt s.crypto space target,
          readCredit := setAt s.readCredit space (s.readCredit space - data.length) }
  | drop (live : Live s.phase) (bad : ¬ Routable s p) : Step s (.packet p) [] s
  -- RFC 9001 section 6.6: "endpoints MUST count the number of received packets
  -- that fail authentication"; beyond the integrity limit the endpoint "MUST
  -- immediately close the connection with a connection error of type
  -- AEAD_LIMIT_REACHED and not process any more packets".
  | forged (live : Live s.phase) (routable : Routable s p) (failed : p.authenticated = false)
      (within : ¬ AuthenticationLimit s p) :
      Step s (.packet p) [] (recordFailure s p)
  | integrityLimit (live : Live s.phase) (routable : Routable s p) (failed : p.authenticated = false)
      (exceeded : AuthenticationLimit s p)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.packet p) [.closed .aeadLimit, .streamClosed]
        (closing (recordFailure s p) .aeadLimit [] period)
  | duplicate (live : Live s.phase) (routable : Routable s p) (authentic : p.authenticated = true)
      (reserved : p.reservedZero = true) (ordered : ¬ OldKeysAfterNew s p)
      (old : ¬ Fresh s p) : Step s (.packet p) [] s
  | discardPacket (live : Live s.phase) (routable : Routable s p)
      (authentic : p.authenticated = true) (fresh : Fresh s p) (allowed : MayDiscard s p) :
      Step s (.packet p) [] s
  | receive (live : Live s.phase) (routable : Routable s p) (authentic : p.authenticated = true)
      (fresh : Fresh s p) (reserved : p.reservedZero = true) (nonempty : p.frames ≠ [])
      (allowed : ∀ f ∈ p.frames, FrameAllowed s.role.peer p.space f)
      (encoded : ∀ f ∈ p.frames, WellFormedFrame f)
      (noToken : ¬ ClientToken s p) (notSmall : ¬ SmallInitial s p)
      (keysInOrder : ¬ OldKeysAfterNew s p)
      (lead : p.destinationId = p.leadId)
      (capacity : ¬ ReceiveFull s p)
      (frames : Frames (applyGeneration s p) p p.frames (.ok out target))
      (validation : validates = true → MayValidate s p)
      (migration : migrate = true ↔ MigrationAllowed s p) :
      Step s (.packet p)
        (authenticationEffect s ++ out ++
          (if migrate && target.validated p.source && decide (p.source.host ≠ target.lastValidated.host)
            then [.recoveryReset] else []) ++
          (if s.role = .server ∧ p.space = .handshake then [.recoveryDiscard .initial] else []))
        (creditNew s p (observePath
          (if s.role = .server ∧ p.space = .handshake
           then discard (recordReceive target p validates) .initial
           else recordReceive target p validates) p migrate))
  | badPacket (live : Live s.phase) (routable : Routable s p) (authentic : p.authenticated = true)
      (fresh : Fresh s p ∨ p.reservedZero = false ∨ OldKeysAfterNew s p)
      (bad : PacketError s p error ∨ Frames (applyGeneration s p) p p.frames (.error error))
      (lasting : 3 * s.pto ≤ period) :
      Step s (.packet p) (authenticationEffect s ++ [.closed error, .streamClosed])
        (closing { s with authenticated := true } error [] period)
  -- RFC 9000 section 10.2.1: a closing endpoint "sends a packet containing a
  -- CONNECTION_CLOSE frame in response to any incoming packet" and "SHOULD
  -- limit the rate", so each packet may or may not queue a response.
  | closingPacket (phase : s.phase = .closing) :
      Step s (.packet p) [] { s with closePending := s.closePending || respond }
  | closingPeer (phase : s.phase = .closing) (routable : Routable s p)
      (authentic : p.authenticated = true)
      (close : (∃ error frameType reason, Frame.connectionCloseQuic error frameType reason ∈ p.frames) ∨
        (∃ code reason, Frame.connectionCloseApp code reason ∈ p.frames)) :
      Step s (.packet p) [] (draining s none 0)
  | drainingPacket (phase : s.phase = .draining) : Step s (.packet p) [] s
  -- RFC 9000 section 10.3.1: a matching token "MUST enter the draining
  -- period and not send any further packets"; tokens of unused or retired IDs
  -- MUST NOT match. The draining period follows the adopted section 10.2
  -- SHOULD of at least three times the current PTO.
  | reset (receiving : Live s.phase ∨ s.phase = .closing) (found : ResetMatches s source tail)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.reset tail source) [.silent .reset, .streamClosed] (draining s none period)
  | noReset (retained : s.phase ≠ .closed)
      (ignored : ¬ ResetMatches s source tail ∨ s.phase = .draining) :
      Step s (.reset tail source) [] s
  -- RFC 9000 section 6.2: "A client that supports only this version of QUIC
  -- MUST abandon the current connection attempt if it receives a Version
  -- Negotiation packet", except that it "MUST discard any Version Negotiation
  -- packet if it has received and successfully processed any other packet,
  -- including an earlier Version Negotiation packet" (an authenticated packet
  -- or a Retry; an earlier one would have ended the attempt) and "MUST discard
  -- a Version Negotiation packet that lists the QUIC version selected by the
  -- client". Version Negotiation packets are sent only by servers (section
  -- 17.2.1), so a server discards any it receives. The attempt ends without
  -- CONNECTION_CLOSE.
  | versionAbandon (first : ¬ VersionIgnored s versions) :
      Step s (.versionNegotiation versions)
        ([.silent .version, .streamClosed] ++
          match SelectVersion s.config versions with
          | none => []
          | some v => [.restartVersion v versions]) (silence s)
  | versionDiscard (retained : s.phase ≠ .closed)
      (ignored : VersionIgnored s versions) :
      Step s (.versionNegotiation versions) [] s
  | send (sending : Live s.phase ∨ Retiring s.phase ∧ s.closePending = true)
      (keys : s.writeKeys space = true) (reserve : Reserve (s.next space) number after)
      (applicationReady : space = .application → s.phase ≠ .handshaking ∨ s.role = .server)
      (fresh : ¬ KeysSpent s space) (usable : ¬ Unusable s)
      (nonempty : frames ≠ [])
      (version : header.version = s.version)
      (negotiated : (space ≠ .initial → s.versionKnown = true) ∧
        (s.role = .server → (∃ offset data, Frame.crypto offset data ∈ frames) →
          s.versionKnown = true))
      (framesValid : ∀ f ∈ frames, SendFrame s space header.address f)
      (encoded : ∀ f ∈ frames, WellFormedFrame f)
      (oldLevel : ∀ f ∈ frames, OldLevelFrame s space f)
      (headerOk : UsableDestination s header.destinationId ∧
        (space ≠ .application → header.sourceId = s.localId) ∧
        (space = .initial → header.token = s.token) ∧
        (space = .application → header.keyPhase = decide (s.generation % 2 = 1)) ∧
        NumberEncoding s space number header.bits header.truncated)
      -- RFC 9000 sections 9.3 and 9.5: non-probing packets go to the current
      -- peer address; probing packets may also go to an address under
      -- validation or one owed a PATH_RESPONSE; connection IDs are not reused
      -- across destination addresses.
      (path : (¬ Probing frames → header.address = s.peerAddress) ∧
        (header.address = s.peerAddress ∨ s.validating header.address = true ∨
          ∃ data, (header.address, data) ∈ s.pathResponses) ∧
        IdOnPath s header.destinationId header.address)
      (preferredId : s.role = .client → s.preferredTarget = some header.address →
        ∀ other, (header.destinationId, other) ∈ s.sentPaths → other = header.address)
      (closingRate : Retiring s.phase → s.datagram = [] →
        ∀ time, s.closeResponseAt = some time → time + s.config.closeResponseInterval ≤ s.now)
      (noAckLoop : Live s.phase → frames.any Eliciting = false →
        ∃ owed deadline frame, s.ackOwed space owed = some deadline ∧
          frame ∈ frames ∧ frame.ackCovers owed = true)
      (ackOnly : Live s.phase → frames.any Eliciting = false →
        ∃ largest delay first ranges ecn, Frame.ack largest delay first ranges ecn ∈ frames)
      (ackPiggyback : Live s.phase → frames.any Eliciting = true →
        (∃ owed deadline, s.ackOwed space owed = some deadline) →
        ∃ largest delay first ranges ecn, Frame.ack largest delay first ranges ecn ∈ frames)
      (closeContents : Retiring s.phase → ∃ f ∈ frames, CloseFrame space s.closeError s.closeReason f)
      (closeLevel : Retiring s.phase → s.discarded .handshake = true → space = .application)
      (pathUsable : s.pathTooSmall header.address = true →
        ∃ f ∈ frames, CloseFrame space s.closeError s.closeReason f)
      (oneChallenge : (frames.filter (fun f => match f with
        | .pathChallenge _ => true | _ => false)).length ≤ 1)
      (challengeRate : (∃ data, Frame.pathChallenge data ∈ frames) →
        ∀ time, s.challengeAt header.address = some time →
          time + s.pto * 2^(s.challengeCount header.address - 1) ≤ s.now)
      -- RFC 9000 section 8.2.1: repeated challenges are permitted and old
      -- ones need not be remembered; at most `responseLimit` are.
      (challengeRoom : (∃ data, Frame.pathChallenge data ∈ frames) →
        s.challenges.length < s.config.responseLimit)
      -- RFC 9002 section 2: a live connection tracks at most `sentLimit`
      -- outstanding packets and sends no further in-flight one without room.
      -- Close and ACK-only packets are not tracked (`recordSend`, `Tracked`).
      -- An in-flight packet that is not ack-eliciting (ACK and PADDING) leaves
      -- one row free, so a full table always holds an ack-eliciting packet
      -- whose PTO is armed.
      (room : Live s.phase → InFlight frames →
        AtMost (SentHeld s) (s.config.sentLimit - (if frames.any Eliciting then 1 else 2)))
      (responseCount : ∀ data, (frames.filter (· == .pathResponse data)).length ≤
        (s.pathResponses.filter (· == (header.address, data))).length)
      -- RFC 9001 section 4.1.2: HANDSHAKE_DONE is sent "as soon as the
      -- handshake is complete": every ack-eliciting 1-RTT packet carries it
      -- while it is pending. ACK-only packets stay exempt, since "packets
      -- containing only ACK frames do not count toward bytes in flight and are
      -- not congestion controlled" (RFC 9002 section 7).
      (doneFirst : s.donePending = true → space = .application →
        Live s.phase → frames.any Eliciting = true → Frame.handshakeDone ∈ frames)
      (firstCrypto : s.role = .client → space = .initial → (∀ k, s.sent .initial k = none) →
        Live s.phase → ∃ data, Frame.crypto 0 data ∈ frames ∧ data ≠ [])
      (lastShort : ∀ q ∈ s.datagram, q.space ≠ .application)
      (onePerLevel : ∀ q ∈ s.datagram, q.space ≠ space)
      (sameId : ∀ q ∈ s.datagram, q.destinationId = header.destinationId ∧ q.address = header.address)
      (packetSize : 0 < bytes ∧
        (s.config.largeConfidentiality = true → bytes ≤ 2^11) ∧
        MinPacketBytes space header.destinationId header.sourceId header.token ≤ bytes ∧
        (s.datagram.map (·.bytes)).sum + bytes ≤ s.pathMtu header.address ∧
        (s.datagram.map (·.bytes)).sum + bytes ≤ (s.parameters.map (·.maxUdpPayload)).getD 65527)
      (permit : SendPermit s header.address bytes frames) :
      Step s (.send space number bytes header frames)
        ([.transmit space number bytes header frames,
          .recoverySent space number bytes (frames.any Eliciting) (CountsInFlight frames)] ++
          (if s.role = .client ∧ space = .handshake then [.recoveryDiscard .initial] else []))
        (recordSend s space number bytes header frames)
  -- RFC 9000 sections 8.2.2, 10.2.3, 12.2 and 14.1: a closing endpoint answers
  -- with one datagram, which may coalesce CONNECTION_CLOSE at several levels
  -- (a draining endpoint sends at most a single packet). A client's datagrams carrying
  -- Initial packets, a server's carrying ack-eliciting Initial packets and any
  -- carrying PATH_CHALLENGE or PATH_RESPONSE (unless amplification forbids)
  -- reach 1200 bytes. Challenge data sent in a smaller datagram is remembered
  -- (section 8.2.1: the path MTU is then not validated).
  | flush (sending : s.phase ≠ .closed) (built : s.datagram ≠ [])
      (singleResponse : s.phase = .draining → s.datagram.length = 1)
      (size : bytes = (s.datagram.map (·.bytes)).sum)
      (to : ∀ q ∈ s.datagram, q.address = address)
      (clientInitial : s.role = .client → (∃ q ∈ s.datagram, q.space = .initial) → 1200 ≤ bytes)
      (serverInitial : s.role = .server →
        (∃ q ∈ s.datagram, q.space = .initial ∧ q.eliciting = true) → 1200 ≤ bytes)
      (pathFrames : (∃ q ∈ s.datagram, q.pathResponse = true ∨ q.challenges ≠ []) →
        1200 ≤ bytes ∨ ExpansionBlocked s address bytes) :
      Step s (.flush bytes) [.datagram bytes address]
        { s with datagram := [], datagramProbe := false,
                 closeDatagram := if s.phase = .closing then some (bytes, address) else s.closeDatagram,
                 closeResponseAt := if s.phase = .closing then some s.now else s.closeResponseAt,
                 smallChallenges := if bytes < 1200
                   then addSmall s.challenges s.smallChallenges (s.datagram.map (·.challenges)).flatten
                   else s.smallChallenges,
                 closePending := if s.phase = .closing then false else s.closePending,
                 probeBudget := if s.datagramProbe then s.probeBudget - 1 else s.probeBudget }
  | sealFailure (live : Live s.phase) (keys : s.writeKeys space = true)
      (reserve : Reserve (s.next space) number after) (fresh : ¬ KeysSpent s space) :
      Step s (.sealFailure space number) []
        { s with next := setAt s.next space after }
  -- RFC 9000 section 12.3: "If the packet number for sending reaches 2^62-1,
  -- the sender MUST close the connection without sending a CONNECTION_CLOSE frame".
  | exhaust (live : Live s.phase) (exhausted : 2^62 - 1 ≤ s.next space) :
      Step s (.send space number bytes header frames) [.silent .numbers, .streamClosed] (silence s)
  -- RFC 9001 section 6.6: spent keys that cannot be updated end the connection.
  | keysExhausted (retained : s.phase ≠ .closed) (spent : Unusable s) :
      Step s (.send space number bytes header frames) [.silent .keys, .streamClosed] (silence s)
  -- RFC 9002 sections 6.2.1 and 7: recovery reports its timer, window, flight,
  -- current PTO, and whether a recovery period has just begun.
  | recovery (live : Live s.phase) (minimum : 2 * s.maxDatagram ≤ window)
      (accounting : flight = FlightBytes s) :
      Step s (.recovery deadline window flight pto entering) []
        { s with recoveryDeadline := deadline, window := window, inFlight := flight, pto := pto,
                 recoveryCredit := entering }
  -- RFC 9000 section 9.4: packets of an earlier congestion epoch give the
  -- controller no feedback and no longer count in flight.
  -- RFC 9002 Appendix A.7: only newly acknowledged packets are processed, so
  -- an acknowledgment is reported once (`first`); a first acknowledgment
  -- after a loss declaration is still one.
  | acked (live : Live s.phase) (sent : s.sent space number = some record)
      (observed : s.peerAcked space number = true) (first : record.acknowledged = false) :
      Step s (.acked space number)
        (if record.epoch = s.pathEpoch then [.feedback space number true] else [])
        (acknowledge { s with
          inFlight := s.inFlight - CurrentBytes s record,
          sent := setAt s.sent space
            (setAt (s.sent space) number (some { record with acknowledged := true })) }
          space record.frames)
  | lost (live : Live s.phase) (sent : s.sent space number = some record)
      (unacked : record.acknowledged = false) (once : record.lost = false) :
      Step s (.lost space number)
        (if record.epoch = s.pathEpoch then [.feedback space number false] else [])
        (lose { s with
          inFlight := s.inFlight - CurrentBytes s record,
          sent := setAt s.sent space
            (setAt (s.sent space) number (some { record with lost := true })) } record)
  -- RFC 9002 sections 6.2.1 and 6.2.4: no Application PTO before confirmation;
  -- a PTO owes one ack-eliciting probe and allows two probe datagrams.
  | probe (live : Live s.phase) (keys : s.writeKeys space = true)
      (confirmation : space = .application → s.phase = .confirmed) :
      Step s (.probe space) [] { s with probeOwed := some space, probeBudget := 2 }
  -- RFC 9000 sections 7.2, 8.1.2, 17.2.5.1 and 17.2.5.2: at most one Retry,
  -- before any server packet, with a nonempty token and a Source Connection ID
  -- different from the Destination Connection ID of the client's Initial ("A
  -- client MUST discard a Retry packet that contains a Source Connection ID
  -- field that is identical"); the client takes the new connection ID and
  -- token, keeps its packet numbers and derives new Initial keys. The token
  -- alone must fit the locally supported UDP payload (section 14.1); the
  -- endpoint additionally checks the complete Retry packet and integrity tag.
  -- RFC 9001 section 4.9.1: once a client has sent a Handshake packet it has
  -- discarded its Initial keys and ignores outstanding Initial packets, so a
  -- Retry can no longer bring Initial keys back (`initialKept`).
  | retry (client : s.role = .client) (phase : s.phase = .handshaking)
      (first : s.retryId = none) (beforeServer : s.authenticated = false)
      (nonemptyToken : token ≠ []) (cid : peer.length ≤ 20) (distinct : peer ≠ s.originalId)
      (tokenFits : token.length ≤ s.config.maxUdpPayload)
      (initialKept : s.discarded .initial = false) :
      Step s (.retry peer token) [.recoveryDiscard .initial]
        { s with
          peerId := peer, initialId := peer, retryId := some peer, token := token,
          readKeys := setAt s.readKeys .initial true, writeKeys := setAt s.writeKeys .initial true,
          sealed := setAt s.sealed .initial 0, sent := setAt s.sent .initial (fun _ => none),
          initialSealed := setAt s.initialSealed s.config.startVersion 0,
          initialFailures := setAt s.initialFailures s.config.startVersion 0,
          inFlight := s.inFlight - SpaceFlight s .initial, recoveryDeadline := none }
  -- RFC 9000 section 17.2.5.2: a Retry that fails any of these conditions is
  -- discarded.
  | noRetry (retained : s.phase ≠ .closed)
      (ignored : ¬ (s.role = .client ∧ s.phase = .handshaking ∧ s.retryId = none ∧
        s.authenticated = false ∧ token ≠ [] ∧ peer.length ≤ 20 ∧ peer ≠ s.originalId ∧
        token.length ≤ s.config.maxUdpPayload ∧ s.discarded .initial = false)) :
      Step s (.retry peer token) [] s
  -- RFC 9000 sections 8.2.4 and 9.3.2: path validation for an address may be
  -- abandoned (a timer of three PTOs is RECOMMENDED); the endpoint "MUST revert
  -- to using the last validated peer address when validation of a new peer
  -- address fails".
  | abandon (live : Live s.phase) (underway : s.validating address = true)
      (reason : (∃ deadline, s.validationDeadline address = some deadline ∧ deadline ≤ s.now) ∨
        address ≠ s.peerAddress ∧ s.preferredTarget ≠ some address) :
      Step s (.abandon address) []
        { s with validating := setAt s.validating address false,
                 challenges := s.challenges.filter (fun entry => entry.1 != address),
                 smallChallenges := keepSmall (s.challenges.filter (fun entry => entry.1 != address))
                   s.smallChallenges,
                 peerAddress := if s.peerAddress = address then s.lastValidated else s.peerAddress,
                 preferredTarget := s.preferredTarget.filter (· != address) }
  -- RFC 9000 sections 8, 8.1, 8.2, 9.5 and 14.2.1: forget an address the
  -- connection no longer needs, so a client that rebinds its NAT more than
  -- `pathLimit` times, or spoofed sources that took slots, cannot exhaust the
  -- address state (see `forgetAddress`).
  | forgetAddress (live : Live s.phase) (evictable : Evictable s address) :
      Step s (.forgetAddress address) [] (forgetAddress s address)
  -- RFC 9000 section 12.3: "maintaining a minimum packet number below which
  -- all packets are immediately dropped", never above the next expected number.
  | forget (live : Live s.phase) (raise : s.receiveFloor space ≤ floor)
      (seen : floor ≤ Expected s space)
      -- RFC 9000 section 13.2.1: an ack-eliciting packet "MUST be
      -- acknowledged at least once", so its number stays tracked until then.
      (owed : ∀ n, n < floor → s.ackOwed space n = none) :
      Step s (.forget space floor) [] { s with receiveFloor := setAt s.receiveFloor space floor }
  -- RFC 9001 section 6.1: initiating a key update toggles the key phase and
  -- updates both send and receive keys; old receive keys are retained.
  | keyUpdate (live : Live s.phase) (permitted : UpdatePermitted s) :
      Step s .keyUpdate []
        { s with generation := s.generation + 1, sealed := setAt s.sealed .application 0,
                 phaseFirstSent := none, phaseFirstReceived := none,
                 updateTrigger := none,
                 newKeysReceivedAt := none, updateAcknowledgedAt := none,
                 previousKeys := true, updateUnacked := false }
  -- RFC 9001 section 6.1: "An endpoint MUST retain old keys until it has
  -- successfully unprotected a packet sent using the new keys."
  | dropOldKeys (live : Live s.phase) (retained : s.previousKeys = true)
      (unprotected : ∃ time, s.newKeysReceivedAt = some time ∧ time < s.now) :
      Step s .dropOldKeys [] { s with previousKeys := false }
  -- RFC 9000 sections 5.1.1 and 19.15: a new local connection ID, sequence
  -- numbers increase by one, never more than the peer's limit, never from an
  -- endpoint using a zero-length connection ID.
  | issue (live : Live s.phase) (nonzero : s.localId ≠ []) (parameters : s.parameters = some p)
      (total : s.localIssued < s.config.maxIssuedIds)
      (encodable : s.localIssued < 2^62)
      (length : 1 ≤ cid.length ∧ cid.length ≤ 20) (tokenLength : token.length = 16)
      (unique : ∀ seq, LocalCid s seq ≠ some cid)
      (uniqueToken : (∀ seq old, s.localIds seq = some old → old.2 ≠ token) ∧
        (s.localParameters.bind (·.resetToken)) ≠ some token)
      (limit : ActiveLocalCount s + 1 ≤ p.activeIdLimit) :
      Step s (.issue cid token) []
        { s with localIds := setAt s.localIds s.localIssued (some (cid, token)),
                 localQueue := setAt s.localQueue s.localIssued true,
                 localIssued := s.localIssued + 1 }
  -- RFC 9000 section 5.1.2: retiring peer connection IDs by prefix, as the
  -- endpoint does (`QuicEndpointSpec.Operation.retirePeerId`): every active
  -- ID at or below `seq` is forgotten with its retirement queued, and an
  -- active ID above `seq` stays.
  | retire (live : Live s.phase) (nonzero : s.peerId ≠ []) (active : ActivePeer s seq = true)
      (other : ∃ seq', seq < seq' ∧ ActivePeer s seq' = true)
      (room : RetireBacklog (retirePeer s seq) ≤ 2 * s.config.activeIdLimit) :
      Step s (.retire seq) [] (retirePeer s seq)
  -- RFC 9000 sections 8.1.3 and 19.7: a server MAY give tokens for later
  -- connections, one per validated address, and holds at most `pathLimit`
  -- queued or unacknowledged.
  | newToken (live : Live s.phase) (server : s.role = .server) (nonempty : token ≠ [])
      (room : s.tokenQueue.length + s.tokensInFlight.length < s.config.pathLimit) :
      Step s (.newToken token) [] { s with tokenQueue := s.tokenQueue ++ [token] }
  -- RFC 9000 section 9.6.1: probe one offered preferred address after
  -- confirmation, with an unused peer connection ID. The original address
  -- remains active until PATH_RESPONSE proves reachability.
  | preferred (client : s.role = .client) (confirmed : s.phase = .confirmed)
      (parameters : s.parameters = some p) (offered : address ∈ p.preferredAddresses)
      (once : s.preferredAttempted = false)
      (unused : ∃ seq cid, ActivePeer s seq = true ∧ PeerCid s seq = some cid ∧
        ∀ other, (cid, other) ∉ s.sentPaths)
      -- The address state has room for the preferred address (see
      -- `forgetAddress` for making room).
      (room : Known s address ∨ AtMost (Known s) (s.config.pathLimit - 1)) :
      Step s (.preferred address) [.pmtud address]
        { s with preferredTarget := some address,
                 preferredAttempted := true,
                 validating := setAt s.validating address true,
                 validationDeadline := setAt s.validationDeadline address
                   (some (s.now + 3 * max s.pto InitialPto)),
                 validated := setAt s.validated address true }
  -- RFC 9000 section 14.2.1: route MTU starts PMTUD. ICMP can only lower
  -- that bound, never below the QUIC minimum, and must quote a sent packet
  -- on the affected path. IP validates the quoted addresses and UDP ports,
  -- and the connection ID whenever available (BoundaryContract).
  | discoverMtu (live : Live s.phase) (known : address = s.peerAddress ∨ s.validating address = true) :
      Step s (.discoverMtu address) [.pmtud address] s
  | routeMtu (live : Live s.phase) (bound : 1200 ≤ payload ∧ payload ≤ 65527)
      (initial : s.routeMtuKnown address = false)
      (known : address = s.peerAddress ∨ s.validating address = true) :
      Step s (.routeMtu address payload) []
        { s with pathMtu := setAt s.pathMtu address payload,
                 routeMtuKnown := setAt s.routeMtuKnown address true,
                 maxDatagram := if address = s.peerAddress then
                   min payload ((s.parameters.map (·.maxUdpPayload)).getD 65527) else s.maxDatagram,
                 window := if address = s.peerAddress then max s.window
                   (2 * min payload ((s.parameters.map (·.maxUdpPayload)).getD 65527)) else s.window }
  | mtu (live : Live s.phase) (sent : s.sent space number = some record)
      (path : record.address = address) (minimum : 1200 ≤ payload)
      (decrease : payload < s.pathMtu address) (known : Known s address) :
      Step s (.mtu address payload number space) []
        { s with pathMtu := setAt s.pathMtu address payload,
                 maxDatagram := if address = s.peerAddress then
                   min payload ((s.parameters.map (·.maxUdpPayload)).getD 65527) else s.maxDatagram }
  -- RFC 9000 section 14.2.1: "The endpoint SHOULD ignore all ICMP messages that
  -- fail validation"; a report about an address the connection holds no state
  -- for is ignored too.
  | ignoreMtu (live : Live s.phase)
      (bad : payload < 1200 ∨ s.pathMtu address ≤ payload ∨
        (¬ ∃ record, s.sent space number = some record ∧ record.address = address) ∨
        ¬ Known s address) :
      Step s (.mtu address payload number space) [] s
  -- RFC 9000 sections 10.2 and 14.2.1: an ICMP report can arrive after the
  -- connection started closing. A closing or draining connection sends only
  -- its CONNECTION_CLOSE, so the report changes nothing.
  | retiredMtu (retiring : Retiring s.phase) :
      Step s (.mtu address payload number space) [] s
  -- RFC 9000 section 14.2: positive path failure from PMTUD, not an ICMP
  -- claim below 1200, which ignoreMtu always ignores.
  | minimumMtuFailed (live : Live s.phase) (known : Known s address) :
      Step s (.minimumMtuFailed address) []
        { s with pathTooSmall := setAt s.pathTooSmall address true }
  -- RFC 9000 sections 7.3 and 8.1.2: restore the original and Retry IDs
  -- from the endpoint's protected token before sending transport parameters.
  | serverRetry (server : s.role = .server) (phase : s.phase = .handshaking)
      (before : s.authenticated = false ∧ s.next .initial = 0)
      (unconfigured : s.localParameters = none) (once : s.retryId = none)
      (retryIdMatches : retry = s.initialId) (bounds : original.length ≤ 20 ∧ retry.length ≤ 20) :
      Step s (.serverRetry original retry) [] { s with originalId := original, retryId := some retry }
  -- RFC 9000 sections 7.3, 7.4 and 18.2; RFC 9001 sections 4.1.3 and
  -- 8.2: supply the exact locally advertised values to TLS before its first
  -- handshake byte. This endpoint does not advertise a preferred address.
  | configure (phase : s.phase = .handshaking) (once : s.localParameters = none)
      (version : LocalVersionInformation s p)
      (selected : s.role = .server → s.versionKnown = true)
      (valid : ParameterValues s.role.peer p) (source : p.sourceId = some s.localId)
      (ids : s.role = .server → p.originalId = some s.originalId ∧ p.retryId = s.retryId)
      (values : p.maxIdleTimeout = s.config.maxIdleTimeout ∧ p.maxAckDelay = s.config.maxAckDelay ∧
        p.activeIdLimit = s.config.activeIdLimit ∧ p.ackDelayExponent = s.config.ackDelayExponent ∧
        p.maxUdpPayload = s.config.maxUdpPayload)
      (singleSocket : p.preferredAddress = none) :
      Step s (.configure p) [.tlsParameters p] { s with localParameters := some p }
  -- RFC 9000 sections 2 to 4 and 13.1: streams supplies authorized sends
  -- and finishes enqueueing received stream frames before ACK is enabled.
  | streamReady (live : Live s.phase) (kinds : ∀ f ∈ frames, StreamFrame f) :
      Step s (.streamReady frames) [] { s with streamQueue := s.streamQueue ++ frames }
  | streamProcessed (live : Live s.phase) (pending : (space, number) ∈ s.pendingStreamPackets) :
      Step s (.streamProcessed space number (.ok ())) []
        { s with pendingStreamPackets := s.pendingStreamPackets.erase (space, number) }
  | streamError (live : Live s.phase) (pending : (space, number) ∈ s.pendingStreamPackets)
      (transport : error.Transport) (lasting : 3 * s.pto ≤ period) :
      Step s (.streamProcessed space number (.error error)) [.closed error, .streamClosed]
        (closing s error [] period)
  -- RFC 9000 section 10.2.1: replay the exact cached closing datagram;
  -- this exception does not reserve or re-encrypt a packet number.
  | replayClose (closing : s.phase = .closing) (pending : s.closePending = true)
      (cache : s.closeDatagram = some (bytes, address))
      (rate : ∀ time, s.closeResponseAt = some time → time + s.config.closeResponseInterval ≤ s.now)
      (amplification : s.validated address = false →
        s.sentBytes address + bytes ≤ 3 * s.receivedBytes address) :
      Step s .replayClose [.replayClose bytes address]
        { s with closePending := false,
                 closeResponseAt := some s.now,
                 sentBytes := setAt s.sentBytes address (s.sentBytes address + bytes) }
  -- RFC 9000 section 10.2: early release is allowed only when UDP has
  -- actually closed the socket and cannot respond to late packets.
  | socketClosed (retiring : Retiring s.phase) : Step s .socketClosed [] (silence s)

/-- RFC 9000 section 12.3: selecting a space reads its own updated value. -/
@[simp] theorem setAt_same [DecidableEq ι] (f : ι → α) (key : ι) (value : α) :
    setAt f key value key = value := by simp [setAt]

/-- RFC 9000 section 12.3: updates do not cross number spaces. -/
theorem setAt_other [DecidableEq ι] (f : ι → α) (key other : ι) (value : α)
    (different : other ≠ key) : setAt f key value other = f other := by simp [setAt, different]

/-- RFC 9000 section 12.3: a reserved number is bounded, at least the counter,
and its successor strictly increases, including reservations that fail to seal. -/
theorem reserve_strict (h : Reserve before number after) :
    number + 1 < 2^62 ∧ before ≤ number ∧ before < after ∧ number < after := by
  cases h with | next above room => exact ⟨room, above, by omega, by omega⟩

/-- RFC 9000 section 19.6: a CRYPTO insertion below 2^62 always has a result. -/
theorem insert_exists (s : Crypto) (offset : Nat) (data : List UInt8)
    (bound : offset + data.length < 2^62) :
    ∃ t, Insert s offset data t := by
  refine ⟨⟨fun i => match s.bytes i with
    | some b => some b
    | none => if offset ≤ i then data[i - offset]? else none, s.delivered⟩,
    bound, rfl, ?_⟩
  intro i
  rfl

/-- RFC 9000 section 19.6: overlap cannot replace an already accepted byte. -/
theorem insert_preserves (h : Insert s offset data t) (present : s.bytes i = some b) :
    t.bytes i = some b := by
  rw [h.2.2 i, present]

/-- RFC 9000 section 7.5: a single out-of-order byte in an empty CRYPTO
buffer cannot exhaust the mandatory 4096-byte capacity, even at a very large
offset. Absent bytes in the gap do not consume the buffer. -/
theorem sparse_crypto_fits (bound : offset + 1 < 2^62) (byte : UInt8) :
    ¬ BeyondWindow ⟨fun _ => none, 0⟩ offset [byte] := by
  intro beyond
  obtain ⟨t, inserted⟩ := insert_exists ⟨fun _ => none, 0⟩ offset [byte] bound
  obtain ⟨buffered, distinct, over, held⟩ :=
    beyond t t.delivered inserted ⟨Nat.le_refl _, fun _ lower upper => by omega⟩
  have only : ∀ i ∈ buffered, i = offset := by
    intro i member
    have present := (held i member).2
    rw [inserted.2.2 i] at present
    by_cases low : offset ≤ i
    · simp only [low, ite_true] at present
      cases delta : i - offset with
      | zero => omega
      | succ n => simp [delta] at present
    · simp [low] at present
  cases buffered with
  | nil => simp at over
  | cons a rest =>
      cases rest with
      | nil => simp at over
      | cons b tail =>
          have sameA := only a (by simp)
          have sameB := only b (by simp)
          have different := (List.nodup_cons.mp distinct).1
          exact different (by simp [sameA, sameB])

/-- RFC 9001 section 4.1.3: TLS delivery advances the cursor. -/
theorem delivery_bounded (h : Deliver s data t) : s.delivered ≤ t.delivered := by
  obtain ⟨_, cursor, _⟩ := h
  omega

/-- RFC 9001 section 4.1.3: a nonempty delivery strictly advances the cursor. -/
theorem delivery_strict (h : Deliver s data t) (nonempty : data ≠ []) :
    s.delivered < t.delivered := by
  have positive : 0 < data.length := List.length_pos_iff.mpr nonempty
  have cursor := h.2.1
  omega

/-- RFC 9000 section 19.3: a valid ACK has at least one range. -/
theorem ack_nonempty (h : AckRanges ranges) : ranges ≠ [] := by
  intro empty
  subst ranges
  exact h

/-- RFC 9000 section 19.20: clients cannot send HANDSHAKE_DONE. -/
theorem handshake_done_server (h : FrameAllowed role space .handshakeDone) :
    role = .server ∧ space = .application := ⟨h.2, h.1⟩

/-- RFC 9000 section 12.4: the frames this specification defines are not
"of unknown type": a well-formed NEW_TOKEN, NEW_CONNECTION_ID,
RETIRE_CONNECTION_ID, PATH_CHALLENGE or PATH_RESPONSE frame in a 1-RTT packet
is neither an encoding nor a packet-type error at a client. -/
theorem defined_frames_allowed (f : Frame)
    (kind : (∃ t, f = .newToken t) ∨ (∃ a b c d, f = .newConnectionId a b c d) ∨
      (∃ a, f = .retireConnectionId a) ∨ (∃ d, f = .pathChallenge d) ∨ (∃ d, f = .pathResponse d)) :
    FrameAllowed .server .application f := by
  rcases kind with ⟨t, rfl⟩ | ⟨a, b, c, d, rfl⟩ | ⟨a, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    simp [FrameAllowed]

/-- RFC 9000 section 10.2: retained termination states cannot deliver data. -/
theorem retiring_not_live (h : Retiring phase) : ¬ Live phase := by
  cases phase <;> simp_all [Live, Retiring]

/-- RFC 9001 section 4.9: discarding a space preserves its nonce counter. -/
@[simp] theorem discard_next : (discard s space).next = s.next := rfl

/-- RFC 9001 section 4.9: discarding keys changes neither phase nor deadline. -/
@[simp] theorem discard_phase : (discard s space).phase = s.phase := rfl

@[simp] theorem discard_deadline : (discard s space).closeDeadline = s.closeDeadline := rfl

/-- RFC 9000 section 13.3: ACK processing does not change connection phase,
packet number counters or the termination deadline. -/
theorem acknowledge_stable (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).phase = s.phase ∧
    (acknowledge s space frames).next = s.next ∧
    (acknowledge s space frames).closeDeadline = s.closeDeadline := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

/-- RFC 9000 section 13.3: requeueing lost information changes neither phase
nor packet number counters. -/
theorem lose_stable (s : Machine) (record : Sent) :
    (lose s record).phase = s.phase ∧ (lose s record).next = s.next ∧
    (lose s record).closeDeadline = s.closeDeadline := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

/-- RFC 9000 section 13.3: queue bookkeeping for sent frames changes neither
phase, counters nor deadline. -/
theorem send_frames_stable (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).phase = s.phase ∧
    (frames.foldl (sendFrameState address) s).closeDeadline = s.closeDeadline := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

/-- RFC 9000 section 12.3: sending consumes exactly the selected nonce. -/
theorem record_send_next :
    (recordSend s space number bytes header frames).next = setAt s.next space (number + 1) := by
  simp only [recordSend]
  split <;> rfl

/-- RFC 9000 section 10.2: sending a closing response does not extend its timer. -/
theorem record_send_stable :
    (recordSend s space number bytes header frames).phase = s.phase ∧
    (recordSend s space number bytes header frames).closeDeadline = s.closeDeadline := by
  have base := send_frames_stable header.address s frames
  simp only [recordSend]
  split <;> exact base

/-- RFC 9000 section 12.3: peer connection ID bookkeeping spends no nonces. -/
@[simp] theorem add_peer_id_next : (addPeerId s seq retire cid token).next = s.next := rfl

@[simp] theorem add_peer_id_phase : (addPeerId s seq retire cid token).phase = s.phase := rfl

/-- RFC 9001 section 6: key phase bookkeeping spends no nonces. -/
theorem apply_generation_stable (s : Machine) (p : Packet) :
    (applyGeneration s p).next = s.next ∧ (applyGeneration s p).phase = s.phase ∧
    (applyGeneration s p).closeDeadline = s.closeDeadline := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- RFC 9000 section 12.3: processing peer frames never spends local nonces. -/
theorem frame_next (h : FrameStep s p frame out t) : t.next = s.next := by
  cases h <;> rfl

/-- RFC 9000 section 12.3: this also holds for every frame in a packet. -/
theorem frames_next (h : Frames s p frames (.ok out t)) : t.next = s.next := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; rfl
  | stop => cases result; rfl
  | cons _ frame _ ih =>
      cases result
      exact (ih rfl).trans (frame_next frame)
  | later => cases result
  | fail => cases result

/-- RFC 9000 section 12.3: recording a received packet spends no nonces. -/
@[simp] theorem record_receive_next : (recordReceive s p validates).next = s.next := rfl

/-- RFC 9000 section 12.3: every step, including Retry and failed sealing,
preserves or increases each local packet number counter. -/
theorem step_numbers (h : Step s event out t) (space : Space) : s.next space ≤ t.next space := by
  cases h <;> try exact Nat.le_refl _
  case receive frames _ _ =>
    have same := frames_next frames
    rw [(apply_generation_stable _ _).1] at same
    simp only [creditNew, observePath]
    split <;> simp [same]
  case send =>
    have bound := reserve_strict ‹Reserve _ _ _›
    rw [record_send_next]
    simp only [setAt]
    split <;> simp_all <;> omega
  case sealFailure =>
    have bound := reserve_strict ‹Reserve _ _ _›
    simp only [setAt]
    split <;> simp_all <;> omega
  case acked =>
    change s.next space ≤ (acknowledge _ _ _).next space
    rw [(acknowledge_stable _ _ _).2.1]
    exact Nat.le_refl _
  case lost =>
    change s.next space ≤ (lose _ _).next space
    rw [(lose_stable _ _).2.1]
    exact Nat.le_refl _

/-- RFC 9000 section 10.2: discarded connection state has no transitions. -/
theorem closed_no_step (h : Step s event out t) (closed : s.phase = .closed) : False := by
  cases h <;> simp_all [Live, Retiring, IdleDue, VersionIgnored]

/-- RFC 9000 section 10.2: all retained states can consume a buffer event;
therefore the only stuck state is the RFC's discarded state. -/
theorem stuck_exactly_closed (s : Machine) :
    (¬ ∃ event out t, Step s event out t) ↔ s.phase = .closed := by
  constructor
  · intro stuck
    by_cases closed : s.phase = .closed
    · exact closed
    · exact False.elim (stuck ⟨.buffer, [], s, .buffer closed⟩)
  · intro closed ⟨event, out, t, h⟩
    exact closed_no_step h closed

/-- RFC 9000 sections 10.1 and 10.2: even without buffers, every retained
state has an enabled clock transition, including expiration exactly at the
closing deadline and at the end of the idle period. -/
theorem clock_total (s : Machine) (now : Nat) (retained : s.phase ≠ .closed) :
    ∃ out t, Step s (.clock now) out t := by
  classical
  by_cases due : Retiring s.phase ∧ ∃ d, s.closeDeadline = some d ∧ d ≤ max s.now now
  · obtain ⟨phase, d, deadline, time⟩ := due
    exact ⟨_, _, .expire phase deadline time⟩
  · by_cases idle : IdleDue s (max s.now now)
    · exact ⟨_, _, .idle idle⟩
    · exact ⟨_, _, .clock retained due idle⟩

/-- RFC 9000 section 10.2: closing responses and a peer close preserve the
original deadline; every other enabled retirement transition either preserves
that deadline or discards the connection. -/
theorem retiring_step (h : Step s event out t) (retiring : Retiring s.phase)
    (deadline : s.closeDeadline = some d) :
    t.phase = .closed ∨ (Retiring t.phase ∧ t.closeDeadline = some d) := by
  have notLive := retiring_not_live retiring
  cases h <;> try contradiction
  case buffer => exact .inr ⟨retiring, deadline⟩
  case datagram => exact .inr ⟨retiring, deadline⟩
  case clock => exact .inr ⟨retiring, deadline⟩
  case expire => exact .inl rfl
  case idle due => exact False.elim (notLive due.1)
  case closingPacket => exact .inr ⟨retiring, deadline⟩
  case closingPeer => simp [draining, deadline, Retiring]
  case drainingPacket => exact .inr ⟨retiring, deadline⟩
  case reset => simp [draining, deadline, Retiring]
  case noReset => exact .inr ⟨retiring, deadline⟩
  case versionAbandon => exact .inl rfl
  case versionDiscard => exact .inr ⟨retiring, deadline⟩
  case completeClient => exact False.elim (notLive (by simp_all [Live]))
  case completeServer => exact False.elim (notLive (by simp_all [Live]))
  case missingParameters => exact False.elim (notLive (by simp_all [Live]))
  case noProtocol => exact False.elim (notLive (by simp_all [Live]))
  case retry => exact False.elim (notLive (by simp_all [Live]))
  case noRetry => exact .inr ⟨retiring, deadline⟩
  case send =>
    rw [(record_send_stable).1, (record_send_stable).2]
    exact .inr ⟨retiring, deadline⟩
  case flush => exact .inr ⟨retiring, deadline⟩
  case keysExhausted => exact .inl rfl
  case socketClosed => exact .inl rfl
  all_goals simp_all [Live]

/-- RFC 9000 section 10.2: a due clock event necessarily releases retained
termination state. The transition does not depend on network or TLS activity. -/
theorem expired_clock (h : Step s (.clock now) out t) (retiring : Retiring s.phase)
    (deadline : s.closeDeadline = some d) (due : d ≤ now) : t.phase = .closed := by
  cases h with
  | clock _ notDue =>
      exact False.elim (notDue ⟨retiring, d, deadline, Nat.le_trans due (Nat.le_max_right _ _)⟩)
  | expire => rfl
  | idle due => exact False.elim (retiring_not_live retiring due.1)

/-- RFC 9000 section 10.1: idle expiry discards the connection without
sending any packet. -/
theorem idle_silent (h : Step s (.clock now) out t) (due : IdleDue s (max s.now now)) :
    t.phase = .closed ∧ ∀ space number bytes header frames,
      Effect.transmit space number bytes header frames ∉ out := by
  cases h with
  | clock _ _ notIdle => exact False.elim (notIdle due)
  | expire retiring => exact False.elim (retiring_not_live retiring due.1)
  | idle => exact ⟨rfl, by simp⟩

/-- RFC 9000 sections 10 and 10.2: executions extend a discarded state by
silent stuttering so eventual properties also describe finite connections.
A run starts from an initial state whose connection IDs follow the RFC. -/
structure Run where
  state : Nat → Machine
  event : Nat → Event
  output : Nat → List Effect
  start : ∃ role aead config localId original peer token address validatedToken,
    (InitialChoice role localId original peer ∧ LocalValid config ∧
      (role = .client → config.originalVersion ∈ config.versions ∧
        config.compatibleVersions.Sublist config.versions)) ∧
    state 0 = initial role aead config localId original peer token address validatedToken
  valid : ∀ n, Step (state n) (event n) (output n) (state (n + 1)) ∨
    ((state n).phase = .closed ∧ state (n + 1) = state n ∧ output n = [])

/-- RFC 9368 sections 2.1, 2.4 and 6: an incompatible restart is a new
connection. Original, the actual preference policy, endpoint addresses and
application protocol configuration survive; all packet-number spaces, Retry,
CRYPTO, TLS secrets, Finished state, recovery, ACKs and peer parameters start
fresh. TLS MUST start a new handshake and ALPN negotiation using this fresh
configuration, without conditioning it on Original. The version-one and
version-two ALPN sets are identical (RFC 9369 section 7). No old token or
session ticket can cross the version boundary (RFC 9369 section 5).
Connection IDs are chosen afresh subject to InitialChoice; the RFC does not
require their byte values to differ from those of the prior attempt. -/
def Restart (before after : Machine) (version : Nat) (offered : List Nat) : Prop :=
  before.role = .client ∧ ¬ VersionIgnored before offered ∧
  SelectVersion before.config offered = some version ∧
  ∃ localId original,
    InitialChoice .client localId original original ∧
    after = initial .client before.aead
      { before.config with
        startVersion := version
        actedOnVn := some offered
        compatibleVersions := before.config.versions }
      localId original original [] before.handshakePeer false

/-- RFC 9368 section 2.3: a server must act on a parsed client offer rather
than waiting indefinitely with a pending selection. Selection failure invokes
incompatible negotiation; conversion failure aborts the handshake. -/
def NegotiationDuty (run : Run) : Prop :=
  ∀ n, (run.state n).role = .server → (run.state n).phase = .handshaking →
    (run.state n).parameters.isSome = true → (run.state n).versionKnown = false →
    ∃ m, n ≤ m ∧ ((∃ version, run.event m = .convert version) ∨
      run.event m = .incompatible ∨ ¬ Live (run.state m).phase)

/-- RFC 9368 sections 2.1 and 2.4: restarting resets packet numbers only
across connections, never during compatible conversion or Retry. -/
theorem restart_numbers (restart : Restart before after version offered) :
    (∀ space, after.next space = 0) ∧ after.parameters = none ∧
    after.retryId = none ∧ after.config.originalVersion = before.config.originalVersion ∧
    after.config.protocols = before.config.protocols := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := restart
  exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9368 section 2.3: conversion retains all three packet-number
spaces and the entire TLS byte history. -/
theorem conversion_preserves (step : Step s (.convert version) out t) :
    t.next = s.next ∧ t.crypto = s.crypto ∧ t.sendData = s.sendData ∧
    t.originalId = s.originalId ∧ t.retryId = s.retryId ∧
    (t.phase = .closing ∨ t.version = version ∧ t.versionKnown = true) := by
  cases step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

/-! RFC 9368 sections 2 to 4 and 8; RFC 9369 section 4.1: concrete
conversion, restart, version-learning and downgrade checks. -/

private def versionExampleConfig : Local :=
  { maxIdleTimeout := 10000, maxAckDelay := 25, activeIdLimit := 2,
    protocols := [[104, 51]], largeConfidentiality := false, smallPackets := false,
    versions := [0x6b3343cf, 1], parseVersions := [1, 0x6b3343cf],
    offeredVersions := [1, 0x6b3343cf], compatibleVersions := [0x6b3343cf, 1],
    fullyDeployed := [1, 0x6b3343cf] }

private def versionExampleAddress : Address := ⟨[127, 0, 0, 1], 443⟩

private def versionExampleStart (role : Role) : Machine :=
  initial role .aes128Gcm versionExampleConfig [] (List.replicate 8 0)
    (List.replicate 8 0) [] versionExampleAddress false

private def versionExamplePacket : Packet :=
  { source := versionExampleAddress, space := .initial, number := 0, bits := 8,
    truncated := 0, bytes := 1200, datagramBytes := 1200, version := 1,
    destinationId := List.replicate 8 0, leadId := List.replicate 8 0,
    sourceId := some [], token := [], generation := 0, fixedBit := true,
    reservedZero := true, authenticated := true, frames := [.crypto 0 [1, 0, 0, 0]] }

private def versionExampleParameters : Parameters :=
  { identifiers := [15, 17], sourceId := some [], originalId := none,
    retryId := none, resetToken := none, preferredAddress := none,
    preferredAddresses := [], disableActiveMigration := false, maxIdleTimeout := 0,
    maxUdpPayload := 65527, ackDelayExponent := 3, maxAckDelay := 25,
    activeIdLimit := 2, bidiStreams := 0, uniStreams := 0, initialMaxData := 0,
    initialMaxStreamDataBidiLocal := 0, initialMaxStreamDataBidiRemote := 0,
    initialMaxStreamDataUni := 0,
    versionInformation := some (.parsed 1 [1, 0x6b3343cf]) }

private def versionExampleServer : Machine :=
  { versionExampleStart .server with
    parameters := some versionExampleParameters
    firstFlight := [versionExamplePacket] }

example : LocalValid versionExampleConfig := by
  simp [LocalValid, KnownVersion, versionExampleConfig]

example : Step versionExampleServer (.convert 0x6b3343cf) []
    { versionExampleServer with version := 0x6b3343cf, versionKnown := true } := by
  apply Step.convert rfl rfl rfl rfl
  · simp [CompatibleSelection, KnownVersion, versionExampleServer, versionExampleStart,
      initial, versionExampleConfig, versionExampleParameters]
  · simp [CompatibleFirstFlight, ConvertFirstFlight, KnownVersion, versionExampleServer,
      versionExampleStart, initial, versionExampleConfig, versionExamplePacket,
      FrameAllowed, WellFormedFrame]

example : ¬ CompatibleSelection
    { versionExampleServer with
      parameters := some { versionExampleParameters with versionInformation := some (.parsed 1 [1]) } }
    0x6b3343cf := by
  simp [CompatibleSelection, KnownVersion, versionExampleServer, versionExampleStart,
    initial, versionExampleConfig]

example : ¬ ∃ version, CompatibleSelection
    { versionExampleServer with
      config := { versionExampleConfig with versions := [0x6b3343cf] }
      parameters := some { versionExampleParameters with versionInformation := some (.parsed 1 [1]) } }
    version := by
  simp [CompatibleSelection, KnownVersion, versionExampleConfig]

example : ¬ CompatibleFirstFlight
    { versionExampleServer with firstFlight :=
      [{ versionExamplePacket with frames := [.stream 0 0 [1] false] }] } 0x6b3343cf := by
  simp [CompatibleFirstFlight, ConvertFirstFlight, KnownVersion, versionExampleServer,
    versionExampleStart, initial, versionExampleConfig, versionExamplePacket, FrameAllowed]

example :
    let packet := { versionExamplePacket with
      version := 0x6b3343cf
      frames := [.ack 0 0 0 [] none] }
    let learned := recordReceive (versionExampleStart .client) packet false
    learned.version = 0x6b3343cf ∧ learned.versionKnown = true ∧
    ¬ PacketVersionAllowed learned { packet with space := .handshake, version := 1 } := by
  simp [recordReceive, PacketVersionAllowed, versionExampleStart, initial, versionExamplePacket,
    versionExampleConfig]

example :
    let learned := recordReceive (versionExampleStart .client) versionExamplePacket false
    learned.version = 1 ∧ learned.versionKnown = true ∧
    ¬ PacketVersionAllowed learned { versionExamplePacket with
      space := .handshake, version := 0x6b3343cf } := by
  simp [recordReceive, PacketVersionAllowed, versionExampleStart, initial, versionExamplePacket,
    versionExampleConfig]

example : Step (versionExampleStart .client) (.versionNegotiation [0x6b3343cf])
    [.silent .version, .streamClosed, .restartVersion 0x6b3343cf [0x6b3343cf]]
    (silence (versionExampleStart .client)) := by
  exact .versionAbandon (by simp [VersionIgnored, versionExampleStart, initial, versionExampleConfig])

example :
    let next := initial .client .aes128Gcm
      { versionExampleConfig with
        startVersion := 0x6b3343cf
        actedOnVn := some [0x6b3343cf]
        compatibleVersions := versionExampleConfig.versions }
      [] (List.replicate 8 0) (List.replicate 8 0) [] versionExampleAddress false
    Restart (versionExampleStart .client) next 0x6b3343cf [0x6b3343cf] ∧
    VersionIgnored next [1] := by
  constructor
  · refine ⟨rfl, ?_, ?_, [], List.replicate 8 0, ?_, rfl⟩
    · simp [VersionIgnored, versionExampleStart, initial, versionExampleConfig]
    · simp [SelectVersion, versionExampleStart, initial, versionExampleConfig]
    · simp [InitialChoice]
  · simp [VersionIgnored, initial]

example :
    let client := { versionExampleStart .client with
      version := 0x6b3343cf
      config := { versionExampleConfig with
        startVersion := 0x6b3343cf
        actedOnVn := some [0x6b3343cf] } }
    PeerVersionError client
      { versionExampleParameters with versionInformation := some (.parsed 0x6b3343cf [1]) }
      .versionNegotiation := by
  exact .downgrade rfl rfl rfl (.inr (by simp [SelectVersion, versionExampleConfig]))

example :
    let client := { versionExampleStart .client with config :=
      { versionExampleConfig with originalVersion := 0x6b3343cf, actedOnVn := some [1] } }
    PeerVersionInformation client
      { versionExampleParameters with versionInformation := none } = some (1, [1]) ∧
    PeerVersionInformation client
      { versionExampleParameters with versionInformation := some .malformed } = none := by
  simp [PeerVersionInformation, versionExampleStart, initial, versionExampleConfig]

example : PeerVersionError (versionExampleStart .server)
    { versionExampleParameters with versionInformation := some (.parsed 0 [1]) }
    .transportParameter := by
  exact .invalid rfl (.inl rfl)

example : PeerVersionInformation (versionExampleStart .server)
    { versionExampleParameters with versionInformation := some (.parsed 0 [1]) } = none := by
  simp [PeerVersionInformation]

/-- RFC 9000 section 10.2: time fairness means that on a suffix which never
discards the connection, clock events with arbitrarily large times are supplied.
This is a scheduler and clock assumption; it assumes no closing result. -/
def TimeFair (run : Run) : Prop :=
  ∀ start, (∀ n, start ≤ n → (run.state n).phase ≠ .closed) →
    ∀ deadline, ∃ n now, start ≤ n ∧ run.event n = .clock now ∧ deadline ≤ now

/-- RFC 9000 section 12.2: individual coalesced packets are processed
independently. A failed AEAD check for one does not skip the remainder.
Draining and discarded connections can stop because they discard all input. -/
inductive Packets : Machine → List Packet → List Effect → Machine → Prop where
  | nil : Packets s [] [] s
  | cons (packet : Step s (.packet p) head middle)
      (rest : Packets middle ps tail t) : Packets s (p :: ps) (head ++ tail) t
  | stop (terminal : s.phase = .draining ∨ s.phase = .closed) : Packets s ps [] s

/-- RFC 9000 section 10.3.1: the first packet of a datagram "cannot be
associated with a connection or cannot be decrypted". -/
def Undecryptable (s : Machine) (p : Packet) : Prop :=
  ¬ Routable s p ∨ p.authenticated = false

/-- RFC 9000 sections 8.1, 10.3.1, 12.2 and 17: an attributed datagram is
counted once, all its decoded packets share its UDP size and source address and
know the first packet's Destination Connection ID, and a short-header packet
must be last. `tail` is the datagram's last 16 bytes: the stateless reset
"comparison MUST be performed when the first packet in an incoming datagram
either cannot be associated with a connection or cannot be decrypted", so the
reset check runs before the packets; a match leaves the connection draining,
which discards the rest. -/
def Datagram (s : Machine) (bytes : Nat) (source : Address) (tail : List UInt8)
    (packets : List Packet) (out : List Effect) (t : Machine) : Prop :=
  ∃ credited, Step s (.datagram bytes source) [] credited ∧
  ((bytes < 21 ∧ out = [] ∧ t = credited) ∨
   (21 ≤ bytes ∧ tail.length = 16 ∧
    ((packets = [] ∧ Step credited (.reset tail source) out t) ∨
  ∃ lead rest, packets = lead :: rest ∧ tail.length = 16 ∧
  (∀ p ∈ packets, p.datagramBytes = bytes ∧ p.leadId = lead.destinationId ∧
    p.source = source ∧ p.ecn = lead.ecn) ∧
  (∀ before p after, packets = before ++ p :: after → p.space = .application → after = []) ∧
  (packets.map (·.bytes)).sum ≤ bytes ∧
    ((Undecryptable credited lead ∧ ∃ checked first second, Step credited (.reset tail source) first checked ∧
        Packets checked packets second t ∧ out = first ++ second) ∨
     (¬ Undecryptable credited lead ∧ Packets credited packets out t)))))

/-- RFC 9000 section 12.2: a header failure on the first coalesced packet
preserves processing of the remaining packets and their output. -/
theorem coalesced_continue (live : Live s.phase) (bad : ¬ Routable s packet)
    (rest : Packets s packets out t) : Packets s (packet :: packets) out t :=
  .cons (.drop live bad) rest

/-- RFC 9000 section 12.3: local packet numbers are monotone along a run. -/
theorem run_numbers (run : Run) (before after : Nat) (order : before ≤ after) (space : Space) :
    (run.state before).next space ≤ (run.state after).next space := by
  obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction distance with
  | zero => exact Nat.le_refl _
  | succ distance ih =>
      have step := run.valid (before + distance)
      have bound : (run.state (before + distance)).next space ≤
          (run.state (before + distance + 1)).next space := by
        rcases step with h | ⟨_, same, _⟩
        · exact step_numbers h space
        · rw [same]
          exact Nat.le_refl _
      exact Nat.le_trans ih bound

/-- RFC 9000 section 10.2: with fair time, closing or draining eventually
discards the connection. Packet loss and an unresponsive peer do not prevent it. -/
theorem retirement_progress (run : Run) (fair : TimeFair run)
    (retiring : Retiring (run.state start).phase)
    (deadline : (run.state start).closeDeadline = some d) :
    ∃ n, start ≤ n ∧ (run.state n).phase = .closed := by
  classical
  apply Classical.byContradiction
  intro absent
  have retained : ∀ n, start ≤ n → (run.state n).phase ≠ .closed := by
    intro n order closed
    exact absent ⟨n, order, closed⟩
  have keep : ∀ distance, Retiring (run.state (start + distance)).phase ∧
      (run.state (start + distance)).closeDeadline = some d := by
    intro distance
    induction distance with
    | zero => exact ⟨retiring, deadline⟩
    | succ distance ih =>
        rcases run.valid (start + distance) with step | ⟨closed, _, _⟩
        · rcases retiring_step step ih.1 ih.2 with closed | stays
          · exact False.elim (retained _ (by omega) closed)
          · exact stays
        · exact False.elim (retained _ (by omega) closed)
  obtain ⟨n, now, order, event, due⟩ := fair start retained d
  obtain ⟨distance, atIndex⟩ := Nat.exists_eq_add_of_le order
  have invariant := keep distance
  rw [← atIndex] at invariant
  rcases run.valid n with step | ⟨closed, _, _⟩
  · rw [event] at step
    exact retained (n + 1) (by omega) (expired_clock step invariant.1 invariant.2 due)
  · exact retained n order closed

/-- RFC 9000 section 12.3: an emitted packet uses an unused number at or above
the counter, and the post-step counter is strictly greater in that space. -/
theorem sent_strict (h : Step s (.send space number bytes header frames) out t)
    (emitted : Effect.transmit space' number' bytes' header' frames' ∈ out) :
    space' = space ∧ number' = number ∧ s.next space ≤ number ∧ number < t.next space := by
  cases h
  case send =>
    have bound := reserve_strict ‹Reserve _ _ _›
    have same : space' = space ∧ number' = number := by
      rcases List.mem_append.mp emitted with head | tail
      · simp at head
        exact ⟨head.1, head.2.1⟩
      · split at tail <;> simp at tail
    refine ⟨same.1, same.2, bound.2.1, ?_⟩
    rw [record_send_next, setAt_same]
    exact Nat.lt_succ_self _
  case exhaust => simp at emitted
  case keysExhausted => simp at emitted

/-- RFC 9000 section 12.3: "A QUIC endpoint MUST NOT reuse a packet number
within the same packet number space in one connection." Distinct transmissions
in one space along a run have strictly increasing numbers. -/
theorem no_number_reuse (run : Run) (order : first < second)
    (firstEvent : run.event first = .send space firstNumber bytes header frames)
    (firstSent : Effect.transmit space firstNumber bytes header frames ∈ run.output first)
    (secondEvent : run.event second = .send space secondNumber otherBytes otherHeader otherFrames)
    (secondSent : Effect.transmit space secondNumber otherBytes otherHeader otherFrames ∈ run.output second) :
    firstNumber < secondNumber := by
  have firstStep : Step (run.state first) (.send space firstNumber bytes header frames)
      (run.output first) (run.state (first + 1)) := by
    rcases run.valid first with step | ⟨_, _, silent⟩
    · simpa [firstEvent] using step
    · simp [silent] at firstSent
  have secondStep : Step (run.state second) (.send space secondNumber otherBytes otherHeader otherFrames)
      (run.output second) (run.state (second + 1)) := by
    rcases run.valid second with step | ⟨_, _, silent⟩
    · simpa [secondEvent] using step
    · simp [silent] at secondSent
  have firstBound := (sent_strict firstStep firstSent).2.2.2
  have secondBound := (sent_strict secondStep secondSent).2.2.1
  have monotone := run_numbers run (first + 1) second (by omega) space
  omega

/-- RFC 9000 section 8.1; RFC 9002 sections 6.2.4 and 7: every actual send
satisfies amplification and congestion admission and its frame safety rules. -/
theorem send_limits (h : Step s (.send space number bytes header frames) out t)
    (emitted : Effect.transmit space number bytes header frames ∈ out) :
    SendPermit s header.address bytes frames ∧ (∀ f ∈ frames, SendFrame s space header.address f) := by
  cases h
  case send => exact ⟨by assumption, by assumption⟩
  case exhaust => simp at emitted
  case keysExhausted => simp at emitted

/-- RFC 9002 section 6.2.4: "All probe packets sent on a PTO MUST be
ack-eliciting." A packet beyond the congestion window is an ack-eliciting
probe or the one packet allowed on entering recovery. -/
theorem window_exemption (h : Step s (.send space number bytes header frames) out t)
    (emitted : Effect.transmit space number bytes header frames ∈ out)
    (flight : InFlight frames) (over : s.window < s.inFlight + bytes) :
    (frames.any Eliciting = true ∧ 0 < s.probeBudget) ∨ s.recoveryCredit = true := by
  rcases (send_limits h emitted).1.2 flight with fits | exempt
  · omega
  · exact exempt

/-- RFC 9000 sections 10.2.1 and 10.2.2: a terminating connection emits only
CONNECTION_CLOSE and PADDING, and only while a close response is pending. -/
theorem retiring_send_only_close (h : Step s (.send space number bytes header frames) out t)
    (retiring : Retiring s.phase)
    (emitted : Effect.transmit space number bytes header frames ∈ out) :
    s.closePending = true ∧
      ∀ f ∈ frames, f = .padding ∨ CloseFrame space s.closeError s.closeReason f := by
  have notLive := retiring_not_live retiring
  have permitted := (send_limits h emitted).2
  cases h
  case send =>
    have pending : s.closePending = true :=
      (Or.resolve_left ‹Live s.phase ∨ Retiring s.phase ∧ s.closePending = true› notLive).2
    exact ⟨pending, fun f member => (permitted f member).2.1 retiring⟩
  case exhaust => simp at emitted
  case keysExhausted => simp at emitted

/-- RFC 9000 section 14.1: every datagram a client emits that carries an
Initial packet has at least 1200 bytes. -/
theorem client_initial_datagram (h : Step s (.flush bytes) out t) (client : s.role = .client)
    (initialPacket : ∃ q ∈ s.datagram, q.space = .initial) : 1200 ≤ bytes := by
  cases h with
  | flush _ _ _ _ _ clientInitial => exact clientInitial client initialPacket

/-- RFC 9000 section 13.3: the byte at an offset is information carried by
a CRYPTO frame, independent of which packet number transmits it. -/
def CarriesByte (frames : List Frame) (offset : Nat) : Prop :=
  ∃ start data, Frame.crypto start data ∈ frames ∧ start ≤ offset ∧ offset < start + data.length

/-- RFC 9000 section 13.3: processing further frame acknowledgments never
undoes acknowledgment of a CRYPTO byte. -/
theorem acknowledge_preserves (s : Machine) (space : Space) (frames : List Frame)
    (known : s.sendAcked space offset = true) :
    (acknowledge s space frames).sendAcked space offset = true := by
  induction frames generalizing s with
  | nil => exact known
  | cons frame frames ih =>
      apply ih (acknowledgeFrame s space frame)
      cases frame <;> simp_all [acknowledgeFrame, setAt]

/-- RFC 9000 section 13.3: acknowledging any packet carrying a byte resolves
that byte even if other copies of the information are still in flight. -/
theorem acknowledge_carries (s : Machine) (space : Space)
    (carries : CarriesByte frames offset) :
    (acknowledge s space frames).sendAcked space offset = true := by
  induction frames generalizing s with
  | nil => simp [CarriesByte] at carries
  | cons frame frames ih =>
      obtain ⟨start, data, member, lower, upper⟩ := carries
      rcases List.mem_cons.mp member with head | tail
      · subst frame
        apply acknowledge_preserves (acknowledgeFrame s space (.crypto start data)) space frames
        simp [acknowledgeFrame, setAt, lower, upper]
      · exact ih (acknowledgeFrame s space frame) ⟨start, data, tail, lower, upper⟩

/-- RFC 9000 section 13.3: an ACKed recovery notification makes all CRYPTO
information in the retained packet acknowledged in the connection. -/
theorem acked_byte (step : Step s (.acked space number) out t)
    (sent : s.sent space number = some record) (carries : CarriesByte record.frames offset) :
    t.sendAcked space offset = true := by
  cases step with
  | acked _ recordAt _ =>
      have same := Option.some.inj (recordAt.symm.trans sent)
      subst record
      exact acknowledge_carries _ space carries

/-- RFC 9000 section 13.3; RFC 9001 section 4.9: CRYPTO information ceases
to be outstanding after explicit ACK, implicit handshake-level completion
(key discard), or connection termination. -/
def Resolved (s : Machine) (space : Space) (offset : Nat) : Prop :=
  s.sendAcked space offset = true ∨ s.discarded space = true ∨ ¬ Live s.phase

/-- RFC 9000 sections 8.1, 9.3, 9.3.1 and 9.5; RFC 9002 sections 6.2.4 and 7:
the endpoint can put a full-sized ack-eliciting packet in a space to an address
now: it is live, holds usable write keys, has room under amplification for that
address, the window or a PTO probe admits it, and it holds an active peer
connection ID it may use toward that address. Without one, "it will not be able
to send anything on the new path until the peer provides one" (section 9.3).
It also has room to track one more outstanding packet (`Step.send`'s `room`). -/
def SendableTo (s : Machine) (space : Space) (address : Address) : Prop :=
  Live s.phase ∧ s.writeKeys space = true ∧ ¬ KeysSpent s space ∧ ¬ Unusable s ∧
  (s.validated address = false → s.sentBytes address + 1200 ≤ 3 * s.receivedBytes address) ∧
  (s.inFlight + 1200 ≤ s.window ∨ 0 < s.probeBudget) ∧
  (∃ cid, UsableDestination s cid ∧ IdOnPath s cid address) ∧
  AtMost (SentHeld s) (s.config.sentLimit - 1)

/-- The same, to the current peer address. -/
def Sendable (s : Machine) (space : Space) : Prop := SendableTo s space s.peerAddress

/-- RFC 9000 section 13.3: "Data sent in CRYPTO frames is retransmitted
according to the rules in [QUIC-RECOVERY], until all data has been
acknowledged." This is an obligation on the engine's choice of sends: an
outstanding byte is sent again whenever sending stays possible. -/
def CryptoDuty (run : Run) : Prop :=
  ∀ start space offset, offset < (run.state start).sendOffset space →
    (∀ n, start ≤ n → ¬ Resolved (run.state n) space offset) →
    (∀ cutoff, ∃ n, max start cutoff ≤ n ∧ Sendable (run.state n) space) →
    ∀ cutoff, ∃ n number bytes header frames, max start cutoff ≤ n ∧
      Effect.transmit space number bytes header frames ∈ run.output n ∧ CarriesByte frames offset

/-- RFC 9001 section 4.1.2; RFC 9000 section 13.3: "The server MUST send a
HANDSHAKE_DONE frame as soon as the handshake is complete" and retransmit it
until acknowledged: while pending and sendable, it is eventually sent. -/
def DoneDuty (run : Run) : Prop :=
  ∀ start, (∀ n, start ≤ n → (run.state n).donePending = true) →
    (∀ cutoff, ∃ n, max start cutoff ≤ n ∧ Sendable (run.state n) .application) →
    ∃ n number bytes header frames, start ≤ n ∧
      Effect.transmit .application number bytes header frames ∈ run.output n ∧
      Frame.handshakeDone ∈ frames

/-- RFC 9000 section 13.2.1: ack-eliciting packets "MUST be acknowledged at
least once within" the advertised max_ack_delay, Initial and Handshake ones
immediately: for each owed packet number, an ACK frame whose ranges cover that
number is sent before time passes its deadline, unless the keys are gone, the
connection ends, or the amplification allowance for the peer address is smaller
than the smallest packet that could carry the ACK. An ACK that covers only
other packets does not meet the duty. An ACK-only packet needs no congestion
window and no sent row (RFC 9002 section 7). -/
def AckDuty (run : Run) : Prop :=
  ∀ n space owed deadline, Live (run.state n).phase →
    (run.state n).ackOwed space owed = some deadline →
    ∃ m, n ≤ m ∧ (run.state m).now ≤ deadline ∧
      ((∃ number bytes header frames frame,
          Effect.transmit space number bytes header frames ∈ run.output m ∧
          frame ∈ frames ∧ frame.ackCovers owed = true) ∨
        (run.state m).writeKeys space = false ∨ ¬ Live (run.state m).phase ∨
        ((run.state m).validated (run.state m).peerAddress = false ∧
          ∀ cid, UsableDestination (run.state m) cid →
            3 * (run.state m).receivedBytes (run.state m).peerAddress <
              (run.state m).sentBytes (run.state m).peerAddress +
                MinPacketBytes space cid (run.state m).localId (run.state m).token))

/-- RFC 9000 section 8.2.2: "An endpoint MUST NOT delay transmission of a
packet containing a PATH_RESPONSE frame unless constrained by congestion
control": every 1-RTT packet sent to the challenger's address within the
congestion window while a response is queued carries it, and the response is
sent while 1-RTT sending to that address stays possible. -/
def PathResponseDuty (run : Run) : Prop :=
  (∀ n m address data number bytes header frames, n ≤ m →
    (∀ k, n ≤ k → k ≤ m → (address, data) ∈ (run.state k).pathResponses) →
    run.event m = .send .application number bytes header frames →
    Effect.transmit .application number bytes header frames ∈ run.output m →
    header.address = address →
    (run.state m).inFlight + bytes ≤ (run.state m).window →
    Frame.pathResponse data ∈ frames) ∧
  ∀ start address data, (∀ n, start ≤ n → (address, data) ∈ (run.state n).pathResponses) →
    (∀ cutoff, ∃ n, max start cutoff ≤ n ∧ SendableTo (run.state n) .application address) → False

/-- RFC 9000 sections 8.2.1 and 9.3: an endpoint that "MUST initiate path
validation" sends a PATH_CHALLENGE to the address while validation is underway
and sending to it stays possible, while it remembers fewer than
`responseLimit` challenges (`Step.send`'s `challengeRoom`). -/
def ChallengeDuty (run : Run) : Prop :=
  ∀ start address, (run.state start).validating address = true →
    SendableTo (run.state start) .application address →
    (run.state start).challenges.length < (run.state start).config.responseLimit →
    (∀ time, (run.state start).challengeAt address = some time →
      time + (run.state start).pto * 2^((run.state start).challengeCount address - 1) ≤
        (run.state start).now) →
    ∃ n number bytes header frames data, start ≤ n ∧
      (run.state n).now = (run.state start).now ∧
      Effect.transmit .application number bytes header frames ∈ run.output n ∧
      header.address = address ∧ Frame.pathChallenge data ∈ frames

/-- RFC 9000 sections 5.1.2 and 13.3: retired peer connection IDs "MUST" be
retired "with RETIRE_CONNECTION_ID frames", and NEW_CONNECTION_ID and NEW_TOKEN
information is "retransmitted if the packet containing them is lost": queued
information is eventually sent while 1-RTT sending stays possible. -/
def QueueDuty (run : Run) : Prop :=
  ∀ start, (∀ cutoff, ∃ n, max start cutoff ≤ n ∧ Sendable (run.state n) .application) →
    (∀ seq, (∀ n, start ≤ n → (run.state n).retireQueue seq = true) → False) ∧
    (∀ seq, (∀ n, start ≤ n → (run.state n).localQueue seq = true) → False) ∧
    (∀ token, (∀ n, start ≤ n → token ∈ (run.state n).tokenQueue) → False)

/-- RFC 9002 section 6.2.4; RFC 9000 section 8.1: "When a PTO timer expires,
a sender MUST send at least one ack-eliciting packet in the packet number
space as a probe." The owed probe is sent while it remains possible. -/
def ProbeDuty (run : Run) : Prop :=
  ∀ start space, (run.state start).probeOwed = some space →
    (∀ n, start ≤ n → (run.state n).probeOwed = some space) →
    (∀ cutoff, ∃ n, max start cutoff ≤ n ∧ Sendable (run.state n) space) → False

/-- RFC 9001 section 4.1.2; RFC 9000 sections 8.1, 8.2.2 and 10.2:
immediate send obligations cannot be postponed until an idle or validation
timeout makes a perpetual-pending antecedent false. Scheduling can process
other inputs at the same clock value, but cannot advance time past an enabled
immediate duty. Congestion and amplification still restrict every packet. -/
def PromptDuty (run : Run) : Prop :=
  (∀ n, (run.state n).donePending = true → Sendable (run.state n) .application →
    ∃ m number bytes header frames, n ≤ m ∧ (run.state m).now = (run.state n).now ∧
      Effect.transmit .application number bytes header frames ∈ run.output m ∧
      Frame.handshakeDone ∈ frames) ∧
  (∀ n space, (run.state n).probeOwed = some space → Sendable (run.state n) space →
    ∃ m number bytes header frames, n ≤ m ∧ (run.state m).now = (run.state n).now ∧
      Effect.transmit space number bytes header frames ∈ run.output m ∧ frames.any Eliciting = true) ∧
  (∀ n address data, (address, data) ∈ (run.state n).pathResponses →
    SendableTo (run.state n) .application address →
    ∃ m number bytes header frames, n ≤ m ∧ (run.state m).now = (run.state n).now ∧
      Effect.transmit .application number bytes header frames ∈ run.output m ∧
      header.address = address ∧ Frame.pathResponse data ∈ frames)

/-- RFC 9000 sections 5.1.1, 8.1.3, 9.3 and 9.6.1: source requests are
fulfilled while the connection remains usable, with the configured issuance
limit preserving the RFC's permission to cap total connection IDs. A token
request is fulfilled unless `pathLimit` tokens are already queued or
unacknowledged (`Step.newToken`'s `room`; NEW_TOKEN is a MAY, RFC 9000 section
8.1.3). A client does not silently decline an offered preferred address. -/
def EndpointDuty (run : Run) : Prop :=
  (∀ n, Effect.requestConnectionId ∈ run.output n →
    ∃ m, n < m ∧ ((∃ cid token, run.event m = .issue cid token) ∨
      (run.state m).config.maxIssuedIds ≤ (run.state m).localIssued ∨ ¬ Live (run.state m).phase)) ∧
  (∀ n address, Effect.requestToken address ∈ run.output n →
    ∃ m, n < m ∧ ((∃ token, run.event m = .newToken token) ∨ ¬ Live (run.state m).phase ∨
      (run.state m).config.pathLimit ≤
        (run.state m).tokenQueue.length + (run.state m).tokensInFlight.length)) ∧
  (∀ n p, (run.state n).role = .client → (run.state n).phase = .confirmed →
    (run.state n).parameters = some p → p.preferredAddresses ≠ [] →
    (run.state n).preferredAttempted = false →
    (∃ seq cid, ActivePeer (run.state n) seq = true ∧ PeerCid (run.state n) seq = some cid ∧
      ∀ other, (cid, other) ∉ (run.state n).sentPaths) →
    (∃ address ∈ p.preferredAddresses, Known (run.state n) address ∨
      AtMost (Known (run.state n)) ((run.state n).config.pathLimit - 1)) →
    ∃ m address, n ≤ m ∧ (run.state m).now = (run.state n).now ∧
      run.event m = .preferred address)

/-- RFC 9000 sections 10.2 and 11.1: a queued close is actually sent when
keys and amplification permit it; the closing timeout cannot replace the
first close. Before confirmation, include every still-available protection
level, as recommended by section 10.2.3. -/
def CloseDuty (run : Run) : Prop :=
  ∀ n space, (run.state n).phase = .closing → (run.state n).closePending = true →
    (run.state n).writeKeys space = true →
    ((run.state n).discarded .handshake = true → space = .application) →
    (∀ time, (run.state n).closeResponseAt = some time →
      time + (run.state n).config.closeResponseInterval ≤ (run.state n).now) →
    (¬ KeysSpent (run.state n) space ∧ ¬ Unusable (run.state n)) →
    (∃ cid, UsableDestination (run.state n) cid ∧
      IdOnPath (run.state n) cid (run.state n).peerAddress) →
    ((run.state n).validated (run.state n).peerAddress = false →
      (run.state n).sentBytes (run.state n).peerAddress + 1200 ≤
        3 * (run.state n).receivedBytes (run.state n).peerAddress) →
    (space = .initial → (run.state n).inFlight + 1200 ≤ (run.state n).window ∨
      0 < (run.state n).probeBudget ∨ (run.state n).recoveryCredit = true) →
    ∃ m number bytes header frames, n ≤ m ∧ (run.state m).now = (run.state n).now ∧
      Effect.transmit space number bytes header frames ∈ run.output m ∧
      ∃ f ∈ frames, CloseFrame space (run.state n).closeError (run.state n).closeReason f

/-- RFC 9000 sections 8.1, 8.2.2, 13.2.1 and 13.3; RFC 9001 section 4.1.2;
RFC 9002 section 6.2.4: the send obligations an engine must meet in every run,
beyond the safety of each step. -/
structure EngineDuties (run : Run) : Prop where
  negotiation : NegotiationDuty run
  crypto : CryptoDuty run
  done : DoneDuty run
  acks : AckDuty run
  pathResponses : PathResponseDuty run
  challenges : ChallengeDuty run
  probes : ProbeDuty run
  queues : QueueDuty run
  prompt : PromptDuty run
  endpoint : EndpointDuty run
  close : CloseDuty run

/-- RFC 9000 sections 7.4, 12.2, 13.1 and 14.2.1; RFC 9001 sections 4.1
and 5: layer and scheduler contracts. Inputs from UDP, TLS, the codec, stream
state and IP PMTUD are reports of their actual results, not application send
commands. In particular, `bytes` is the length of the protected serialization
produced by the protocol spec, `authenticated` is the AEAD result, and route
MTU reports are interface/route facts, never ICMP increases. ICMP updates
quote the stored outgoing packet's addresses and ports and its connection ID
where available; invalid quotes never reach mtu. Cryptographic source and
TLS requirements are stated in INTERFACE and remain requirements on those
neighboring engines. The following scheduling conditions are also mandatory. -/
structure BoundaryContract (run : Run) : Prop where
  /- Finish one datagram atomically. Prepared packets cannot be silently
  -- dropped or credited to recovery without emitting that datagram. -/
  flush : ∀ n, (run.state n).datagram ≠ [] →
    (∃ space number bytes header frames, run.event n = .send space number bytes header frames) ∨
    ∃ bytes, run.event n = .flush bytes
  flushed : ∀ n, (run.state n).datagram ≠ [] →
    ∃ m bytes, n ≤ m ∧ run.event m = .flush bytes
  /- TLS receives this connection's local transport parameters before it
  -- generates CRYPTO bytes or secrets. A server first parses the client's
  -- parameters and selects the version, then supplies its chosen version
  -- to TLS before generating its response (RFC 9369 section 4.1). -/
  configured : ∀ n space data, run.event n = .write space data →
    (run.state n).localParameters.isSome = true
  configuredSecrets : ∀ n space,
    (run.event n = .readSecret space ∨ run.event n = .writeSecret space) →
    (run.state n).localParameters.isSome = true
  configuredDelivery : ∀ n space data, run.event n = .deliver space data →
    ((run.state n).role = .client → (run.state n).localParameters.isSome = true)
  /- Enqueueing stream data and validating stream state is synchronous with
  -- packet processing from the ACK scheduler's perspective. -/
  streams : ∀ n space number, (space, number) ∈ (run.state n).pendingStreamPackets →
    ∃ m result, n ≤ m ∧ (run.state m).now = (run.state n).now ∧
      run.event m = .streamProcessed space number result
  /- Use IP PMTUD for the current path. A socket or route that cannot carry
  -- 1200-byte datagrams supplies minimumMtuFailed, not a fabricated ICMP. -/
  pmtud : ∀ n, Live (run.state n).phase →
    (run.state n).routeMtuKnown (run.state n).peerAddress = false →
    ∃ m, n ≤ m ∧ Effect.pmtud (run.state n).peerAddress ∈ run.output m
  route : ∀ n address, Effect.pmtud address ∈ run.output n →
    ∃ m, n < m ∧ ((run.state m).routeMtuKnown address = true ∨
      (∃ payload, run.event m = .routeMtu address payload) ∨
      run.event m = .minimumMtuFailed address ∨ ¬ Live (run.state m).phase)
  /- RFC 9000 sections 5.1 and 10.3.2: the endpoint's source gives this
  -- connection no connection ID or reset token twice. `Step.issue` can only
  -- compare against the IDs it still stores; lifetime freshness is the
  -- endpoint's to discharge: `QuicEndpointSpec.issue_fresh_discharge` (quic-endpoint QuicEndpointIssue.lean). -/
  issueFresh : ∀ i j cid token cid' token', i < j →
    run.event i = .issue cid token → run.event j = .issue cid' token' →
    cid ≠ cid' ∧ token ≠ token'

/-- RFC 9000 sections 5.1 and 10.3.2 (review S4): under the boundary contract,
two issue steps of a run, with any steps between them (a retirement that
forgets the first ID included), issue different IDs and different tokens. -/
theorem issued_once {run : Run} (boundary : BoundaryContract run) {i j : Nat} (ne : i ≠ j)
    (hi : run.event i = .issue cid token) (hj : run.event j = .issue cid' token') :
    cid ≠ cid' ∧ token ≠ token' := by
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact boundary.issueFresh i j _ _ _ _ lt hi hj
  · have := boundary.issueFresh j i _ _ _ _ gt hj hi
    exact ⟨this.1.symm, this.2.symm⟩

/-! ### TLS over QUIC

RFC 9001 sections 4.2, 4.4, 4.6.1, 6, 8.3 and 8.4, and RFC 9369 section 5. TLS
gives the connection the bytes to send at each encryption level
(`Event.write`), and the connection gives TLS the CRYPTO bytes it received, in
stream order (`Effect.crypto`). Each of these byte streams is a sequence of
TLS handshake messages (RFC 8446 sections 4 and 5.1). The TLS protocol spec
(protocols/tls/verification/spec/TlsProtoSpec.lean) splits a stream into messages
(`Tls.StreamSplits`) and gives each message its meaning through its grammars.
The rules below are stated on the run's own streams, at the steps that carry
them. -/

/-- RFC 9001 section 4.1.3: the bytes TLS gave the connection to send at
`space` in the steps before `n`, in order. -/
def TlsSent (run : Run) (space : Space) : Nat → List UInt8
  | 0 => []
  | n + 1 => TlsSent run space n ++
      match run.event n with
      | .write level data => if level = space then data else []
      | _ => []

/-- The CRYPTO bytes one step's output gives TLS at `space`. -/
def DeliveredData (space : Space) : List Effect → List UInt8
  | [] => []
  | .crypto level _ data :: rest => (if level = space then data else []) ++ DeliveredData space rest
  | _ :: rest => DeliveredData space rest

/-- RFC 9001 section 4.1.3: the CRYPTO bytes the connection gave TLS at `space`
in the steps before `n`. `Step.deliver` delivers them in stream order. -/
def TlsReceived (run : Run) (space : Space) : Nat → List UInt8
  | 0 => []
  | n + 1 => TlsReceived run space n ++ DeliveredData space (run.output n)

/-- RFC 8446 sections 4 and 5.1: `m` is the `k`th complete handshake message of
the TLS byte stream `stream`. -/
def TlsMessageAt (stream : List UInt8) (k : Nat) (m : Tls.Handshake) : Prop :=
  ∃ msgs pending, Tls.StreamSplits stream msgs pending ∧ msgs[k]? = some m

/-- The `k`th message TLS sent at `space` is completed by the bytes of step `n`. -/
def TlsWritten (run : Run) (space : Space) (n k : Nat) (m : Tls.Handshake) : Prop :=
  TlsMessageAt (TlsSent run space (n + 1)) k m ∧ ∀ m', ¬ TlsMessageAt (TlsSent run space n) k m'

/-- The `k`th message TLS received at `space` is completed by the delivery of
step `n`. -/
def TlsDelivered (run : Run) (space : Space) (n k : Nat) (m : Tls.Handshake) : Prop :=
  TlsMessageAt (TlsReceived run space (n + 1)) k m ∧
    ∀ m', ¬ TlsMessageAt (TlsReceived run space n) k m'

/-- RFC 9001 section 4.2: the versions older than TLS 1.3, which a client
must not offer. They are TLS 1.0 (0x0301) to TLS 1.2 (0x0303), RFC 8446
Appendix D, and SSL 3.0 (0x0300), which RFC 7568 section 3 forbids offering:
"SSLv3 MUST NOT be used". -/
def OlderTls (v : UInt16) : Prop := Tls.Version.ssl30 ≤ v ∧ v < Tls.Version.tls13

/-- What TLS may send over QUIC at encryption level `space`. Handshake
messages after the handshake travel at the 1-RTT level (RFC 9001 sections
4.1.3 and 4.1.4), so a CertificateRequest there is a post-handshake one.
RFC 9001 4.2: "Clients MUST NOT offer TLS versions older than 1.3". A
ClientHello offers TLS 1.3 or later only through supported_versions (RFC 8446
section 4.2.1); without that extension it offers its legacy_version, TLS 1.2
or older. Within supported_versions, only the older versions are forbidden
(`OlderTls`). Values that name no TLS version, such as the RFC 8701 GREASE
value 0x0a0a, stay allowed, since RFC 8446 section 4.2.1 has servers ignore
unknown versions.
4.4: "servers MUST NOT send post-handshake TLS CertificateRequest messages".
4.6.1: "Servers MUST NOT send the early_data extension with a
max_early_data_size field set to any value other than 0xffffffff".
6: "Endpoints MUST NOT send a TLS KeyUpdate message".
8.3: "Clients MUST NOT send the EndOfEarlyData message".
8.4: "A client MUST NOT request the use of the TLS 1.3 compatibility mode",
which a client requests with a nonempty legacy_session_id (RFC 8446 Appendix
D.4). -/
def TlsSendOk (role : Role) (space : Space) (m : Tls.Handshake) : Prop :=
  (role = .client → m.msgType = Tls.HsType.clientHello →
    ∀ ch, Tls.clientHelloG.Parses m.body ch →
      (∃ versions, Tls.ExtIs ch.exts Tls.ExtType.supportedVersions Tls.supportedVersionsCH versions ∧
        ∀ v ∈ versions, ¬ OlderTls v) ∧
      ch.legacySessionId = []) ∧
  (role = .server → space = .application → m.msgType ≠ Tls.HsType.certificateRequest) ∧
  (role = .server → m.msgType = Tls.HsType.newSessionTicket →
    ∀ ticket, Tls.newSessionTicketG.Parses m.body ticket →
      ∀ limit, Tls.ExtIs ticket.extensions Tls.ExtType.earlyData Tls.earlyDataNST limit →
        limit = 0xffffffff) ∧
  m.msgType ≠ Tls.HsType.keyUpdate ∧
  (role = .client → m.msgType ≠ Tls.HsType.endOfEarlyData)

/-- RFC 9001 sections 4.4, 4.6.1 and 8.4: received messages that are a connection
error of type PROTOCOL_VIOLATION. At a client: "clients MUST treat receipt of
such messages [post-handshake CertificateRequest] as a connection error of
type PROTOCOL_VIOLATION"; "A client MUST treat receipt of a NewSessionTicket
that contains an early_data extension with any other value as a connection
error of type PROTOCOL_VIOLATION". A received KeyUpdate is the protocol
layer's `QuicSpec.FrameViolation.tlsKeyUpdate`, and a CRYPTO frame in a 0-RTT
packet (section 8.3) is its `QuicSpec.FrameViolation.notPermitted`.
Section 8.4, at a server (SHOULD, required here): "A server SHOULD treat the
receipt of a TLS ClientHello with a non-empty legacy_session_id field as a
connection error of type PROTOCOL_VIOLATION". -/
def TlsReceiveViolation (role : Role) (space : Space) (m : Tls.Handshake) : Prop :=
  (role = .client ∧
    ((space = .application ∧ m.msgType = Tls.HsType.certificateRequest) ∨
     (m.msgType = Tls.HsType.newSessionTicket ∧ ∃ ticket limit,
        Tls.newSessionTicketG.Parses m.body ticket ∧
        Tls.ExtIs ticket.extensions Tls.ExtType.earlyData Tls.earlyDataNST limit ∧
        limit ≠ 0xffffffff))) ∨
  (role = .server ∧ m.msgType = Tls.HsType.clientHello ∧
    ∃ ch, Tls.clientHelloG.Parses m.body ch ∧ ch.legacySessionId ≠ [])

/-- RFC 8446 sections 4.1.3 and 4.2.1: the TLS version a ServerHello that is
not a HelloRetryRequest negotiates. That is its supported_versions selection,
or, without that extension, its legacy_version (TLS 1.2 or older). -/
def TlsNegotiates (sh : Tls.ServerHello) (v : UInt16) : Prop :=
  ¬ sh.IsRetry ∧
    (Tls.ExtIs sh.exts Tls.ExtType.supportedVersions Tls.supportedVersionsSH v ∨
      ¬ Tls.HasExt sh.exts Tls.ExtType.supportedVersions ∧ v = sh.legacyVersion)

/-- The ServerHello of this connection's handshake, at the Initial level, at
step `n`: written by a server's TLS, or delivered to a client's TLS. -/
def ServerHelloAt (run : Run) (n : Nat) (sh : Tls.ServerHello) : Prop :=
  ∃ k m, (match (run.state 0).role with
      | .client => TlsDelivered run .initial n k m
      | .server => TlsWritten run .initial n k m) ∧
    m.msgType = Tls.HsType.serverHello ∧ Tls.serverHelloG.Parses m.body sh ∧ ¬ sh.IsRetry

/-- Events by which the connection or its TLS stack carries the handshake on,
or ends the connection by its own choice. -/
def TlsProgress : Event → Prop
  | .write _ _ | .deliver _ _ | .readSecret _ | .writeSecret _ | .parameters _
  | .complete _ _ _ | .close _ _ | .alert _ => True
  | _ => False

/-- RFC 9001 sections 4.2, 4.4 and 4.6.1: the connection ends at the clock
value of step `n`, by `ends`. From step `n` until then it takes no step that
carries the handshake on or ends the connection another way by its own choice.
It may instead stop being live for a reason not its own, such as a received
CONNECTION_CLOSE, a stateless reset or the idle timeout. -/
def EndsNow (run : Run) (n : Nat) (ends : Event → Prop) : Prop :=
  ∃ k, n ≤ k ∧ (run.state k).now = (run.state n).now ∧
    (ends (run.event k) ∨ ¬ Live (run.state k).phase) ∧
    ∀ j, n ≤ j → j < k → ¬ TlsProgress (run.event j)

/-- RFC 9001 sections 4.2, 4.4, 4.6.1, 6, 8.3 and 8.4: the obligations of the
TLS stack and of the connection, on the run's TLS byte streams. -/
structure TlsContract (run : Run) : Prop where
  /- 4.2, 4.4, 4.6.1, 6, 8.3 and 8.4: every message TLS sends (`TlsSendOk`). -/
  sends : ∀ space n k m, TlsMessageAt (TlsSent run space n) k m →
    TlsSendOk (run.state 0).role space m
  /- 4.2: "An endpoint MUST terminate the connection if a version of TLS older
  than 1.3 is negotiated". The ServerHello that negotiates it ends the
  connection at once, by an alert or a close. -/
  oldVersion : ∀ n sh v, ServerHelloAt run n sh → TlsNegotiates sh v → v < Tls.Version.tls13 →
    EndsNow run (n + 1) (fun e => (∃ alert, e = .alert alert) ∨ ∃ error reason, e = .close error reason)
  /- 4.2: the handshake completes only after a ServerHello that negotiates
  TLS 1.3 or later. -/
  completeVersion : ∀ n, Effect.established ∈ run.output n →
    ∃ j sh v, j < n ∧ ServerHelloAt run j sh ∧ TlsNegotiates sh v ∧ Tls.Version.tls13 ≤ v
  /- 4.4: "A client MUST authenticate the identity of the server". A client
  completes only after its TLS has received, at the Handshake level, the
  server's Certificate with a certificate and its CertificateVerify, or after a
  ServerHello that accepts a pre-shared key (RFC 8446 section 2.2). TLS
  validates them: engine tls `certificateChecks` and `cvChecks`
  (engines/tls/verification/TlsEngineSpec.lean). -/
  serverAuthenticated : (run.state 0).role = .client → ∀ n, Effect.established ∈ run.output n →
    (∃ j k m cert, j < n ∧ TlsDelivered run .handshake j k m ∧
        m.msgType = Tls.HsType.certificate ∧ Tls.certificateG.Parses m.body cert ∧
        cert.certificateList ≠ [] ∧
      ∃ j' k' m', j' < n ∧ TlsDelivered run .handshake j' k' m' ∧
        m'.msgType = Tls.HsType.certificateVerify) ∨
    ∃ j sh, j < n ∧ ServerHelloAt run j sh ∧ Tls.HasExt sh.exts Tls.ExtType.preSharedKey
  /- 4.4, 4.6.1 and 8.4: a received violation is a PROTOCOL_VIOLATION connection
  error at once (`TlsReceiveViolation`). -/
  violation : ∀ space n k m, TlsDelivered run space n k m →
    TlsReceiveViolation (run.state 0).role space m →
    EndsNow run (n + 1) (fun e => ∃ reason, e = .close .protocolViolation reason)

/-- RFC 8446 section 4.2.11: the last ClientHello of a TLS byte stream (the
second one after a HelloRetryRequest). -/
def LastClientHello (stream : List UInt8) (ch : Tls.ClientHello) : Prop :=
  ∃ k m, TlsMessageAt stream k m ∧ m.msgType = Tls.HsType.clientHello ∧
    Tls.clientHelloG.Parses m.body ch ∧
    ∀ i m', k < i → TlsMessageAt stream i m' → m'.msgType ≠ Tls.HsType.clientHello

/-- RFC 8446 sections 4.2.11 and 4.6.1: the ClientHello TLS writes at step `n`
offers `ticket` as the identity of a pre-shared key. -/
def TicketOffered (run : Run) (n : Nat) (ticket : List UInt8) : Prop :=
  ∃ k m ch psks, TlsWritten run .initial n k m ∧ m.msgType = Tls.HsType.clientHello ∧
    Tls.clientHelloG.Parses m.body ch ∧
    Tls.ExtIs ch.exts Tls.ExtType.preSharedKey Tls.offeredPsksG psks ∧
    ∃ identity ∈ psks.identities, identity.identity = ticket

/-- RFC 8446 section 4.2.11: the ServerHello TLS writes at step `n` accepts
`ticket`. Its pre_shared_key selects that identity of the last ClientHello
TLS received. -/
def TicketAccepted (run : Run) (n : Nat) (ticket : List UInt8) : Prop :=
  ∃ k m sh selected ch psks identity, TlsWritten run .initial n k m ∧
    m.msgType = Tls.HsType.serverHello ∧ Tls.serverHelloG.Parses m.body sh ∧
    Tls.ExtIs sh.exts Tls.ExtType.preSharedKey Tls.preSharedKeySH selected ∧
    LastClientHello (TlsReceived run .initial n) ch ∧
    Tls.ExtIs ch.exts Tls.ExtType.preSharedKey Tls.offeredPsksG psks ∧
    psks.identities[selected.toNat]? = some identity ∧ identity.identity = ticket

/-- RFC 8446 section 4.6.1: a NewSessionTicket TLS writes at step `n` issues
`ticket`. -/
def TicketIssued (run : Run) (n : Nat) (ticket : List UInt8) : Prop :=
  ∃ k m t, TlsWritten run .application n k m ∧ m.msgType = Tls.HsType.newSessionTicket ∧
    Tls.newSessionTicketG.Parses m.body t ∧ t.ticket = ticket

/-- RFC 8446 section 4.6.1: a NewSessionTicket delivered to TLS at step `n`
carries `ticket`. -/
def TicketReceived (run : Run) (n : Nat) (ticket : List UInt8) : Prop :=
  ∃ k m t, TlsDelivered run .application n k m ∧ m.msgType = Tls.HsType.newSessionTicket ∧
    Tls.newSessionTicketG.Parses m.body t ∧ t.ticket = ticket

/-- RFC 9369 section 5 across `connections`: every connection attempt of one
endpoint, together with those of the endpoints that share its session tickets
(the connections whose tickets a client stores, or the servers that share its
ticket keys). A ticket originates from the QUIC version of the connection at
the step its NewSessionTicket is sent or received. After compatible
negotiation that is the negotiated version, which does not change again.
"Clients MUST NOT use a session ticket or token from a QUIC version 1
connection to initiate a QUIC version 2 connection, and vice versa": a client
offers a ticket only in a connection that starts in the version the ticket
came from. That is the version of the client's first Initial packets, before
compatible negotiation can move it. A ClientHello written after a
HelloRetryRequest keeps the ticket of the first one (RFC 8446 section 4.1.2),
so the starting version, not the version at the write, is the one compared.
"Servers MUST validate the originating version of any session ticket or token
and not accept one issued from a different version": a server accepts a
ticket only in a ServerHello written at the version that issued it. A
server's TLS writes only once the version is known (`Step.write`), so that is
the negotiated version. -/
structure TicketExecution (connections : List Run) : Prop where
  client : ∀ run ∈ connections, ∀ origin ∈ connections, ∀ n m ticket,
    (run.state 0).role = .client → TicketOffered run n ticket →
    (origin.state 0).role = .client → TicketReceived origin m ticket →
    (origin.state m).version = (run.state 0).version
  server : ∀ run ∈ connections, ∀ origin ∈ connections, ∀ n m ticket,
    (run.state 0).role = .server → TicketAccepted run n ticket →
    (origin.state 0).role = .server → TicketIssued origin m ticket →
    (origin.state m).version = (run.state n).version

/-- RFC 9002 section 6.2.4: a PTO probe admits a full-sized ack-eliciting
packet whatever the congestion window: "Probe packets MUST NOT be blocked by
the congestion controller" (section 7.5), and the step owes the probe. -/
theorem probe_admits (h : Step s (.probe space) out t) :
    0 < t.probeBudget ∧ t.probeOwed = some space := by
  cases h
  exact ⟨Nat.zero_lt_two, rfl⟩

/-- RFC 9002 sections 6.2 and 7 and RFC 9000 sections 8.1 and 9.3: send
opportunities recur while a CRYPTO byte is outstanding. This is an assumption
about the path and the peer. RFC 9002 does not make it follow from the recovery
rules alone: on an expired PTO the sender "MAY mark any packets still in flight
as lost" instead of probing (section 6.2.4); "If no additional data can be
sent, the server's PTO timer MUST NOT be armed until datagrams have been
received from the client", since "it is the client's responsibility to send
packets to unblock the server" (section 6.2.2.1); and the congestion window
opens only as acknowledgments arrive or losses are declared (section 7), both
of which depend on the peer. What the recovery neighbor must contribute is in
`RecoveryContract`: a timer is set while an ack-eliciting packet is in flight
(`ptoArmed`, and `armed` for the client anti-deadlock case), an expired timer
is acted on by a probe or a loss declaration with no escape by rearming
(`fires`), and each probe admits packets the window cannot block
(`probe_admits`). The rest is the environment: recovery notifications are
delivered, the peer's acknowledgments arrive, the peer's datagrams lift the
server's amplification limit, and the peer keeps a usable connection ID
available. -/
def SendFair (run : Run) : Prop :=
  ∀ start space offset, (∀ n, start ≤ n → ¬ Resolved (run.state n) space offset) →
    ∀ cutoff, ∃ n, max start cutoff ≤ n ∧ Sendable (run.state n) space

/-- RFC 9000 section 13.3; RFC 9002 section 6: responsive-path fairness
assumes that infinitely repeated transmissions of a byte eventually produce
a delivered ACKed recovery notification for a retained packet carrying it.
It covers peer processing, reverse-path delivery and recovery output;
neither an unreliable network nor QUIC alone promises it. -/
def AcknowledgmentFair (run : Run) : Prop :=
  ∀ start space offset,
    (∀ cutoff, ∃ n number bytes header frames, max start cutoff ≤ n ∧
      Effect.transmit space number bytes header frames ∈ run.output n ∧ CarriesByte frames offset) →
    ∃ n number record, start ≤ n ∧ run.event n = .acked space number ∧
      (run.state n).sent space number = some record ∧ CarriesByte record.frames offset

/-- RFC 9000 section 13.3; RFC 9001 section 4.9: a queued CRYPTO byte is
eventually acknowledged, made unnecessary by key discard, or the connection
ends. The engine's retransmission duty is a hypothesis an implementation must
prove; the environment supplies send opportunities and a responsive path. -/
theorem crypto_progress (run : Run) (duties : EngineDuties run) (opportunities : SendFair run)
    (path : AcknowledgmentFair run) (queued : offset < (run.state start).sendOffset space) :
    ∃ n, start ≤ n ∧ Resolved (run.state n) space offset := by
  classical
  apply Classical.byContradiction
  intro absent
  have outstanding : ∀ n, start ≤ n → ¬ Resolved (run.state n) space offset := by
    intro n order resolved
    exact absent ⟨n, order, resolved⟩
  have sends := duties.crypto start space offset queued outstanding
    (opportunities start space offset outstanding)
  obtain ⟨n, number, record, order, event, sent, carries⟩ := path start space offset sends
  rcases run.valid n with step | ⟨closed, _, _⟩
  · rw [event] at step
    exact outstanding (n + 1) (by omega) (Or.inl (acked_byte step sent carries))
  · apply outstanding n order
    exact Or.inr (Or.inr (by simp [closed, Live]))

/-- RFC 9000 section 10.1: on the suffix from `start` the idle timer keeps
being restarted. A received packet restarts it; a send restarts it at most once
per received packet, so this says the peer keeps being heard. -/
def KeepsRestarting (run : Run) (start : Nat) : Prop :=
  ∀ cutoff, ∃ n, max start cutoff ≤ n ∧ (run.state (n + 1)).idleStart ≠ (run.state n).idleStart

/-- RFC 9001 sections 4.1 and 4.8: TLS fairness is an assumption about the peer
and the TLS stack only: while the peer keeps being heard on a suffix that
remains handshaking, TLS eventually yields Finished completion or an alert. A
silent peer is not covered by this assumption; the idle timeout (RFC 9000
section 10.1) ends that case, see `idle_ends`. -/
def TlsFair (run : Run) : Prop :=
  ∀ start, (∀ n, start ≤ n → (run.state n).phase = .handshaking) → KeepsRestarting run start →
    ∃ n, start ≤ n ∧
      ((∃ protocol, run.event n = .complete true true protocol) ∨ ∃ alert, run.event n = .alert alert)

/-- RFC 9001 sections 4.1.1, 8.1 and 8.2: Finished completion leaves the
handshake phase, by completing, by the missing_extension close or by the
no_application_protocol close. -/
theorem completion_leaves_handshake (step : Step s (.complete true true protocol) out t) :
    t.phase ≠ .handshaking := by
  cases step <;> simp [discard, closing]

/-- RFC 9001 section 4.8: a TLS alert terminates the handshake. -/
theorem alert_leaves_handshake (step : Step s (.alert alert) out t) :
    t.phase ≠ .handshaking := by
  cases step
  simp [closing]

/-- RFC 9000 section 10.1: with this endpoint's max_idle_timeout set, the
effective idle timeout exists and is at most this endpoint's value. -/
theorem effective_idle_le (s : Machine) (set : s.config.maxIdleTimeout ≠ 0) :
    ∃ timeout, EffectiveIdle s = some timeout ∧ timeout ≤ s.config.maxIdleTimeout := by
  unfold EffectiveIdle
  by_cases peer : (s.parameters.map (·.maxIdleTimeout)).getD 0 = 0
  · exact ⟨s.config.maxIdleTimeout, by simp [set, peer], Nat.le_refl _⟩
  · exact ⟨min s.config.maxIdleTimeout ((s.parameters.map (·.maxIdleTimeout)).getD 0),
      by simp [set, peer], Nat.min_le_left _ _⟩

/-- RFC 9001 section 6: key phase bookkeeping leaves the local configuration alone. -/
theorem apply_generation_config (s : Machine) (p : Packet) :
    (applyGeneration s p).config = s.config := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

/-- RFC 9000 section 12.4: processing a frame leaves the local configuration alone. -/
theorem frame_config (h : FrameStep s p frame out t) : t.config = s.config := by
  cases h <;> rfl

theorem frames_config (h : Frames s p frames (.ok out t)) : t.config = s.config := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; rfl
  | stop => cases result; rfl
  | cons _ frame _ ih =>
      cases result
      exact (ih rfl).trans (frame_config frame)
  | later => cases result
  | fail => cases result

theorem acknowledge_config (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).config = s.config := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_config (s : Machine) (record : Sent) : (lose s record).config = s.config := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_config (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).config = s.config := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_config :
    (recordSend s space number bytes header frames).config = s.config := by
  have base := send_frames_config header.address s frames
  simp only [recordSend]
  split <;> exact base

/-- RFC 9000 section 18.2: no transition changes the parameters this endpoint
advertised. -/
theorem step_config (h : Step s event out t) : t.config = s.config := by
  cases h <;> try rfl
  case receive frames _ _ =>
    have same := frames_config frames
    rw [apply_generation_config] at same
    simp only [creditNew, observePath]
    split <;> simp [discard, recordReceive, same]
  case send => exact record_send_config
  case acked => exact acknowledge_config _ _ _
  case lost => exact lose_config _ _

/-- RFC 9000 section 18.2: the configuration is the same in every state of a run. -/
theorem run_config (run : Run) (n : Nat) : (run.state n).config = (run.state 0).config := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases run.valid n with step | ⟨_, same, _⟩
      · exact (step_config step).trans ih
      · rw [same]; exact ih

/-- RFC 9000 section 10.1: a connection whose idle timer stops being restarted
is "silently closed" once it "remains idle for longer than" its timeout raised
to three PTOs, given fair time, this endpoint's max_idle_timeout and a bound on
the current PTO. `recovery_pto_bounded` derives that bound from the recovery
contract, which reports the unbacked-off PTO, and bounded RTT estimates. -/
theorem idle_ends (run : Run) (fair : TimeFair run)
    (limit : (run.state 0).config.maxIdleTimeout ≠ 0)
    (bounded : ∃ bound, ∀ n, (run.state n).pto ≤ bound)
    (stable : ∀ n, start ≤ n → (run.state (n + 1)).idleStart = (run.state n).idleStart) :
    ∃ n, start ≤ n ∧ ¬ Live (run.state n).phase := by
  classical
  apply Classical.byContradiction
  intro absent
  have live : ∀ n, start ≤ n → Live (run.state n).phase := by
    intro n order
    apply Classical.byContradiction
    intro dead
    exact absent ⟨n, order, dead⟩
  have retained : ∀ n, start ≤ n → (run.state n).phase ≠ .closed := by
    intro n order closed
    have := live n order
    simp [Live, closed] at this
  have constant : ∀ distance, (run.state (start + distance)).idleStart = (run.state start).idleStart := by
    intro distance
    induction distance with
    | zero => rfl
    | succ distance ih =>
        rw [← Nat.add_assoc, stable (start + distance) (by omega), ih]
  obtain ⟨bound, ptoBound⟩ := bounded
  obtain ⟨n, now, order, event, late⟩ := fair start retained
    ((run.state start).idleStart +
      max ((run.state 0).config.maxIdleTimeout ) (3 * bound) + 1)
  obtain ⟨distance, atIndex⟩ := Nat.exists_eq_add_of_le order
  have startAt : (run.state n).idleStart = (run.state start).idleStart := by
    rw [atIndex]; exact constant distance
  have sameConfig := run_config run n
  obtain ⟨timeout, effective, small⟩ := effective_idle_le (run.state n) (by rw [sameConfig]; exact limit)
  rw [sameConfig] at small
  have due : IdleDue (run.state n) (max (run.state n).now now) := by
    refine ⟨live n order, timeout, effective, ?_⟩
    have ptoSmall := ptoBound n
    have lower : now ≤ max (run.state n).now now := Nat.le_max_right _ _
    have scaled : timeout ≤ (run.state 0).config.maxIdleTimeout :=
      small
    rw [startAt]
    omega
  rcases run.valid n with step | ⟨closed, _, _⟩
  · rw [event] at step
    exact retained (n + 1) (by omega) (idle_silent step due).1
  · exact retained n order closed

/-- RFC 9000 section 10.1: a suffix on which the idle timer does not keep
restarting has a point after which it never restarts. -/
theorem settles (restart : ¬ KeepsRestarting run start) :
    ∃ cutoff, ∀ n, max start cutoff ≤ n → (run.state (n + 1)).idleStart = (run.state n).idleStart := by
  classical
  apply Classical.byContradiction
  intro never
  apply restart
  intro cutoff
  apply Classical.byContradiction
  intro none
  exact never ⟨cutoff, fun n order => Classical.byContradiction fun moved => none ⟨n, order, moved⟩⟩

/-- RFC 9001 sections 4.1 and 4.8; RFC 9000 section 10.1: a connection
eventually leaves handshaking, by completion, a connection error or the idle
timeout. A peer that keeps being heard is covered by TLS fairness; a peer that
falls silent is covered by the idle timeout, derived from fair time, this
endpoint's max_idle_timeout and a bound on the current PTO once the peer is
silent (`recovery_pto_bounded`, used in `handshake_ends`). With
max_idle_timeout 0 and a silent peer the RFCs do not end the handshake, and
this theorem does not claim they do. -/
theorem handshake_progress (run : Run) (fair : TlsFair run) (time : TimeFair run)
    (limit : (run.state 0).config.maxIdleTimeout ≠ 0) (start : Nat)
    (bounded : ¬ KeepsRestarting run start → ∃ bound, ∀ n, (run.state n).pto ≤ bound) :
    ∃ n, start ≤ n ∧ (run.state n).phase ≠ .handshaking := by
  classical
  apply Classical.byContradiction
  intro absent
  have pending : ∀ n, start ≤ n → (run.state n).phase = .handshaking := by
    intro n order
    by_cases phase : (run.state n).phase = .handshaking
    · exact phase
    · exact False.elim (absent ⟨n, order, phase⟩)
  by_cases restart : KeepsRestarting run start
  · obtain ⟨n, order, event⟩ := fair start pending restart
    have next := pending (n + 1) (by omega)
    rcases run.valid n with step | ⟨closed, _, _⟩
    · rcases event with ⟨protocol, complete⟩ | ⟨alert, error⟩
      · rw [complete] at step
        exact completion_leaves_handshake step next
      · rw [error] at step
        exact alert_leaves_handshake step next
    · have := pending n order
      simp_all
  · obtain ⟨cutoff, stable⟩ := settles restart
    obtain ⟨n, order, dead⟩ :=
      idle_ends run time limit (bounded restart) (start := max start cutoff) stable
    exact dead (by rw [pending n (by omega)]; simp [Live])

/-- RFC 9001 sections 4.1.3 and 4.1.4 (Figure 5): a server that installed 1-RTT
write keys while its receiving level is still Handshake accepts the client's
Finished at the Handshake level. Only reads move the receiving level. -/
theorem server_reads_finished (level : s.tlsReadLevel = .handshake)
    (space : p.space = .handshake) (keep : s.cryptoDiscarding = false)
    (insert : Insert (s.crypto .handshake) offset data target)
    (room : CryptoRoom s.config.cryptoBuffer target) :
    ∃ t, FrameStep s p (.crypto offset data) [] t := by
  refine ⟨_, .crypto keep (by rw [space]; exact insert) room ?_⟩
  intro old
  rw [space, level] at old
  exact absurd old (Nat.lt_irrefl _)

/-- RFC 9000 section 8.2.2: a PATH_CHALLENGE queues exactly its data for one
PATH_RESPONSE. -/
theorem challenge_queues (h : FrameStep s p (.pathChallenge data) out t) :
    t.pathResponses = s.pathResponses ++ [(p.source, data)] ∧ out = [] := by
  cases h <;> simp_all [StreamFrame]

/-- RFC 9001 section 6.6: a failed decryption that exceeds the integrity limit
always ends processing with AEAD_LIMIT_REACHED. -/
theorem integrity_closes (h : Step s (.packet p) out t) (live : Live s.phase)
    (routable : Routable s p) (failed : p.authenticated = false)
    (exceeded : AuthenticationLimit s p) :
    t.phase = .closing ∧ t.closeError = .aeadLimit := by
  cases h <;> simp_all [closing, Live]

/-- RFC 9001 section 4.1.2; RFC 9000 section 19.20: a client processing
HANDSHAKE_DONE reaches confirmed and discards its Handshake keys. -/
theorem frames_done_confirm (frames : Frames s p [.handshakeDone] (.ok out t))
    (active : s.phase = .active) : t.phase = .confirmed := by
  generalize list : [Frame.handshakeDone] = fs at frames
  generalize result : Outcome.ok out t = outcome at frames
  cases frames with
  | nil => cases list
  | cons _ frame rest =>
      cases list
      cases result
      cases frame <;> try simp_all [StreamFrame]
      cases rest with
      | nil => rfl
      | stop retiring => simp [Retiring, discard] at retiring
  | later => cases result
  | fail => cases result
  | stop retiring => simp [Retiring, active] at retiring

/-- RFC 9000 section 19.20: HANDSHAKE_DONE by itself is a valid packet for an
active client: no packet error, and no frame error at any state. -/
theorem done_no_error (client : s.role = .client) (frames : p.frames = [.handshakeDone])
    (level : p.space = .application) (reserved : p.reservedZero = true)
    (generation : p.generation = s.generation) :
    ¬ PacketError s p error ∧ ∀ s', ¬ FrameFail s' p .handshakeDone error := by
  constructor
  · intro bad
    cases bad <;> simp_all [WellFormedFrame, FrameAllowed, Role.peer, ClientToken, SmallInitial,
      OldKeysAfterNew, ConsecutiveUpdate]
  · intro s' bad
    cases bad

/-- RFC 9000 section 10.2.2: frames after a peer close cannot leave draining. -/
theorem frames_retiring (frames : Frames s p fs (.ok out t)) (retiring : Retiring s.phase) :
    Retiring t.phase := by
  generalize result : Outcome.ok out t = outcome at frames
  cases frames with
  | nil => cases result; exact retiring
  | stop => cases result; exact retiring
  | cons live _ _ => exact False.elim (retiring_not_live retiring live)
  | later live => exact False.elim (retiring_not_live retiring live)
  | fail live => exact False.elim (retiring_not_live retiring live)

/-- RFC 9001 section 4.1.2; RFC 9000 section 10.2: a completed connection
does not return to handshaking while processing frames. -/
theorem frame_completed (frame : FrameStep s p f out t)
    (completed : s.phase = .active ∨ s.phase = .confirmed) :
    (t.phase = .active ∨ t.phase = .confirmed) ∨ Retiring t.phase := by
  cases frame <;> try exact .inl completed
  case transportClose => exact .inr (by simp [Retiring, draining])
  case applicationClose => exact .inr (by simp [Retiring, draining])
  case handshakeDone => exact .inl (.inr rfl)
  case ackConfirms => exact .inl (.inr rfl)

/-- RFC 9001 section 4.1.2: once confirmed, subsequent frames either keep
confirmation or terminate; an accompanying ACK or STREAM cannot undo it. -/
theorem frames_confirmed (frames : Frames s p fs (.ok out t)) (confirmed : s.phase = .confirmed) :
    t.phase = .confirmed ∨ Retiring t.phase := by
  generalize result : Outcome.ok out t = outcome at frames
  induction frames generalizing out t with
  | nil => cases result; exact .inl confirmed
  | stop retiring => cases result; exact .inr retiring
  | later => cases result
  | fail => cases result
  | cons _ frame rest ih =>
      cases result
      cases frame <;> try exact ih confirmed rfl
      case transportClose => exact .inr (frames_retiring rest (by simp [Retiring, draining]))
      case applicationClose => exact .inr (frames_retiring rest (by simp [Retiring, draining]))
      case handshakeDone => exact ih rfl rfl
      case ackConfirms => exact ih rfl rfl

/-- RFC 9001 section 4.1.2: HANDSHAKE_DONE may accompany other frames.
It confirms unless an earlier or later CONNECTION_CLOSE terminates processing. -/
theorem frames_done_resolves (frames : Frames s p fs (.ok out t))
    (member : Frame.handshakeDone ∈ fs)
    (completed : s.phase = .active ∨ s.phase = .confirmed) :
    t.phase = .confirmed ∨ Retiring t.phase := by
  generalize result : Outcome.ok out t = outcome at frames
  induction frames generalizing out t with
  | nil => simp at member
  | stop retiring => cases result; exact .inr retiring
  | later => cases result
  | fail => cases result
  | cons _ frame rest ih =>
      cases result
      rcases List.mem_cons.mp member with head | tail
      · cases head
        cases frame <;> try simp_all [StreamFrame]
        exact frames_confirmed rest rfl
      · rcases frame_completed frame completed with stillCompleted | retiring
        · exact ih tail stillCompleted rfl
        · exact .inr (frames_retiring rest retiring)

/-- RFC 9001 section 4.1.2; RFC 9000 sections 10 and 11: a fresh authenticated
packet containing HANDSHAKE_DONE confirms an active client, or the connection
ends (another frame's error, a close, or a permitted discard leaves it active). -/
theorem done_packet_resolves (step : Step s (.packet p) out t)
    (client : s.role = .client) (active : s.phase = .active)
    (member : Frame.handshakeDone ∈ p.frames)
    (routable : Routable s p) (authentic : p.authenticated = true) (fresh : Fresh s p)
    (notDiscarded : ¬ MayDiscard s p) :
    t.phase = .confirmed ∨ ¬ Live t.phase := by
  cases step <;> try contradiction
  case receive framesStep _ _ =>
    have generation := apply_generation_stable s p
    have completed : (applyGeneration s p).phase = .active ∨ (applyGeneration s p).phase = .confirmed :=
      .inl (generation.2.1.trans active)
    have result := frames_done_resolves framesStep member completed
    have serverCase : ¬ (s.role = .server ∧ p.space = .handshake) := by simp [client]
    simp only [serverCase, ite_false]
    rcases result with confirmed | retiring
    · exact .inl confirmed
    · exact .inr (retiring_not_live retiring)
  case forged failed => simp_all
  case integrityLimit failed => simp_all
  case badPacket => exact .inr (by simp [closing, Live])
  case closingPacket phase => simp_all
  case closingPeer phase => simp_all
  case drainingPacket phase => simp_all

/-- RFC 9001 section 4.1.2: confirmation fairness is an assumption about the
peer and the path only: if a client never confirms or terminates while the
server keeps being heard, the server (which "MUST send a HANDSHAKE_DONE frame"
and retransmit it until acknowledged) eventually gets a fresh authenticated
packet containing it delivered, and the endpoint does not exercise a permitted
discard of that packet. A silent server is not covered; the idle timeout ends
that case, see `idle_ends`. -/
def ConfirmationFair (run : Run) : Prop :=
  ∀ start, (run.state start).role = .client → (run.state start).phase = .active →
    (∀ n, start ≤ n → (run.state n).phase ≠ .confirmed ∧ Live (run.state n).phase) →
    KeepsRestarting run start →
    ∃ n p, start ≤ n ∧ run.event n = .packet p ∧
      (run.state n).role = .client ∧ (run.state n).phase = .active ∧
      p.space = .application ∧ Frame.handshakeDone ∈ p.frames ∧
      Routable (run.state n) p ∧ p.authenticated = true ∧ Fresh (run.state n) p ∧
      ¬ MayDiscard (run.state n) p

/-- RFC 9001 section 4.1.2; RFC 9000 section 10.1: a completed client
eventually confirms or terminates: a server that keeps being heard delivers
HANDSHAKE_DONE under peer and path fairness, and a silent one leads to the
idle timeout under fair time, this endpoint's max_idle_timeout and a bound on
the current PTO once the server is silent (see `confirmation_ends`). -/
theorem confirmation_progress (run : Run) (fair : ConfirmationFair run) (time : TimeFair run)
    (limit : (run.state 0).config.maxIdleTimeout ≠ 0)
    (bounded : ¬ KeepsRestarting run start → ∃ bound, ∀ n, (run.state n).pto ≤ bound)
    (client : (run.state start).role = .client) (active : (run.state start).phase = .active) :
    ∃ n, start ≤ n ∧ ((run.state n).phase = .confirmed ∨ ¬ Live (run.state n).phase) := by
  classical
  apply Classical.byContradiction
  intro absent
  have pending : ∀ n, start ≤ n → (run.state n).phase ≠ .confirmed ∧ Live (run.state n).phase := by
    intro n order
    constructor
    · intro confirmed
      exact absent ⟨n, order, .inl confirmed⟩
    · by_cases live : Live (run.state n).phase
      · exact live
      · exact False.elim (absent ⟨n, order, .inr live⟩)
  by_cases restart : KeepsRestarting run start
  · obtain ⟨n, p, order, event, role, phase, level, member, routable, authentic, fresh, kept⟩ :=
      fair start client active pending restart
    rcases run.valid n with step | ⟨closed, _, _⟩
    · rw [event] at step
      exact absent ⟨n + 1, by omega,
        done_packet_resolves step role phase member routable authentic fresh kept⟩
    · have live := (pending n order).2
      simp [Live, closed] at live
  · obtain ⟨cutoff, stable⟩ := settles restart
    obtain ⟨n, order, dead⟩ :=
      idle_ends run time limit (bounded restart) (start := max start cutoff) stable
    exact absent ⟨n, by omega, .inr dead⟩

/-- RFC 9002 sections 5.1 to 5.3: an RTT sample updates the estimator. The
first sample initializes it. Later samples update the unadjusted minimum; the
ACK delay MAY be ignored for Initial packets (`ignoreInitial`), is used
unclamped before confirmation (the SHOULD to ignore max_ack_delay), is clamped
to max_ack_delay after confirmation, and is never subtracted below min_rtt.
rttvar is computed from the old smoothed_rtt, as in the verified RFC Editor
correction to section 5.3 and Appendix A.7 (the printed section 5.3 uses the
new one); this is the shared `RttSpec.Quic.update`. Before confirmation a sample MAY be ignored when the
adjustment would undercut min_rtt (`skip`): the skip leaves smoothed_rtt and
rttvar unchanged, but min_rtt still takes the sample.
DISAGREEMENT between two RFC 9002 sentences, not resolved by the RFC: section
5.3 says an endpoint "MAY ignore RTT samples if adjusting the RTT sample for
acknowledgment delay causes the sample to be less than the min_rtt", which
reads as ignoring the whole sample, min_rtt included; section 5.2 says
"min_rtt MUST be set to the lesser of min_rtt and latest_rtt (Section 5.1) on
all other samples", with no exception for ignored ones. `skip` takes the
reading that meets the MUST, which removes the alternative of leaving min_rtt
unchanged on an ignored sample. Until the owner decides, that alternative is
an open question, not a settled rule. -/
inductive RttUpdate : Rtt → Space → Nat → Nat → Nat → Bool → Rtt → Prop where
  | first (fresh : rtt.sampled = false) :
      RttUpdate rtt space sample delay maxAckDelay confirmed ⟨true, sample, sample, sample, sample / 2⟩
  | later (sampled : rtt.sampled = true)
      (ignore : ignoreInitial = true → space = .initial)
      (choice : used = if ignoreInitial then 0 else if confirmed then min delay maxAckDelay else delay) :
      RttUpdate rtt space sample delay maxAckDelay confirmed
        (let minimum := min rtt.minimum sample
         let adjusted := if minimum + used ≤ sample then sample - used else sample
         let smoothed := (7 * rtt.smoothed + adjusted) / 8
         { sampled := true, latest := sample, minimum, smoothed,
           variance := (3 * rtt.variance + (rtt.smoothed - adjusted) + (adjusted - rtt.smoothed)) / 4 })
  | skip (sampled : rtt.sampled = true) (unconfirmed : confirmed = false)
      (undercut : sample < min rtt.minimum sample + delay) :
      RttUpdate rtt space sample delay maxAckDelay confirmed
        { rtt with latest := sample, minimum := min rtt.minimum sample }

/-- RFC 9002 section 5.1: an ACK frame whose ranges this connection passed to
recovery yields an RTT sample when "the largest acknowledged packet number is
newly acknowledged, and at least one of the newly acknowledged packets was
ack-eliciting"; "An RTT sample MUST NOT be generated on receiving an ACK frame
that does not newly acknowledge at least one ack-eliciting packet". The sample
is "latest_rtt = ack_time - send_time_of_largest_acked". The largest
acknowledged number is the top of the first range (section 19.3 of RFC 9000).
"Packets sent on other paths do not contribute RTT samples to the current path"
(section 5.3; RFC 9000 section 9.4), so the largest acknowledged packet is of
the current congestion epoch. Newly acknowledged means not acknowledged by an
earlier ACK frame (`peerAcked`). -/
def RttSample (s : Machine) (space : Space) (ranges : List (Nat × Nat)) (sample : Nat) : Prop :=
  ∃ low largest rest record, ranges = (low, largest) :: rest ∧
    s.sent space largest = some record ∧ s.peerAcked space largest = false ∧
    record.epoch = s.pathEpoch ∧ sample = s.now - record.time ∧
    ∃ number eliciting, Covers ranges number ∧ s.sent space number = some eliciting ∧
      s.peerAcked space number = false ∧ eliciting.frames.any Eliciting = true
      ∧ eliciting.epoch = s.pathEpoch

/-- RFC 9002 sections 6.1.1 and 6.1.2: recommended packet threshold three,
time threshold nine eighths of the larger RTT, and at least 1 ms granularity. -/
def LossDelay (rtt : Rtt) : Nat := max (9 * max rtt.latest rtt.smoothed / 8) 1

/-- RFC 9002 section 6.1: loss requires an unacknowledged packet in flight
and an acknowledged later packet in the same space, plus either threshold.
peerAcked is set when the ACK reaches recovery, before its notifications are
pulled, so the notification order does not manufacture a later acknowledgment. -/
def LossAllowed (s : Machine) (rtt : Rtt) (space : Space) (number : Nat) (record : Sent) : Prop :=
  record.acknowledged = false ∧ record.lost = false ∧ InFlight record.frames ∧
  ∃ later, number < later ∧ s.peerAcked space later = true ∧
    (number + 3 ≤ later ∨ record.time + LossDelay rtt ≤ s.now)

/-- RFC 9002 sections 7.3.1 and 7.3.2: reference only. The example NewReno
controller does not grow while application-limited or for packets sent before
recovery began; otherwise growth follows slow start or congestion avoidance.
The RFC allows other controllers, so the recovery neighbor is not held to it. -/
def RenoAckWindow (window threshold maxDatagram ackedBytes : Nat)
    (limited recovering : Bool) : Nat :=
  if limited || recovering then window
  else if window < threshold then window + ackedBytes
  else window + maxDatagram * ackedBytes / window

/-- RFC 9002 sections 7.3.2 and 7.3.3: reference only. NewReno halves once per
recovery epoch, never below two datagrams. -/
def RenoLossWindow (window maxDatagram : Nat) (alreadyRecovering : Bool) : Nat :=
  if alreadyRecovering then window else max (window / 2) (2 * maxDatagram)

/-- RFC 9002 sections 7.6.1 and 7.6.2: persistent congestion spans more than
three unbacked-off PTO durations, uses max_ack_delay regardless of space,
contains two lost ack-eliciting packets after the first RTT sample, and contains
no acknowledged packet between their send times. The window reduction it
requires is a duty of the recovery neighbor (`RecoveryContract.persistent`). -/
def PersistentCongestion (s : Machine) (rtt : Rtt) (firstSample maxAckDelay start finish : Nat) : Prop :=
  firstSample < start ∧ start < finish ∧
  3 * (rtt.smoothed + max (4 * rtt.variance) 1 + maxAckDelay) < finish - start ∧
  (∃ space number record, s.sent space number = some record ∧ record.time = start ∧
    record.lost = true ∧ record.frames.any Eliciting = true) ∧
  (∃ space number record, s.sent space number = some record ∧ record.time = finish ∧
    record.lost = true ∧ record.frames.any Eliciting = true) ∧
  ∀ space number record, s.sent space number = some record →
    start ≤ record.time → record.time ≤ finish →
      record.acknowledged = false ∧ s.peerAcked space number = false

/-- RFC 9002 section 7.6.2: "When persistent congestion is declared, the
sender's congestion window MUST be reduced to the minimum congestion window". -/
def PersistentWindow (maxDatagram window : Nat) : Prop := window = 2 * maxDatagram

/-- RFC 9002 sections 7.6.1 and 7.6.2: at step `n` the sent history shows
persistent congestion. The first RTT sample is taken at a step whose estimates
are sampled, and its time is that step's clock; the duration uses the peer's
max_ack_delay (25 ms by default, RFC 9000 section 18.2) "regardless of" space. -/
def CongestionShown (run : Run) (estimates : Nat → Rtt) (n : Nat) : Prop :=
  ∃ sample start finish, (estimates sample).sampled = true ∧
    PersistentCongestion (run.state n) (estimates n) (run.state sample).now
      (((run.state n).parameters.map (·.maxAckDelay)).getD 25 ) start finish

/-- RFC 9002 section 6.2.1: an ack-eliciting packet in flight in a space whose
PTO timer may be set: "When an ack-eliciting packet is transmitted, the sender
schedules a timer", never for Application data before confirmation, and not
for a space whose keys are discarded (section 6.4). -/
def ElicitingInFlight (s : Machine) : Prop :=
  ∃ space number record, s.sent space number = some record ∧ s.discarded space = false ∧
    record.acknowledged = false ∧ record.lost = false ∧ record.frames.any Eliciting = true ∧
    (space = .application → s.phase = .confirmed)

/-- RFC 9000 sections 10.1 and 10.2; RFC 9002 section 6.2.1: the bound on the
unbacked-off PTO period the recovery neighbor can report. It depends only on
the RTT estimates and the peer's max_ack_delay (below 2^14 ms, RFC 9000
section 18.2). smoothed_rtt and rttvar are averages of measured RTT samples
(RFC 9002 section 5.3), and a sample is taken only when an acknowledgment
arrives (section 5.1, required by `RecoveryContract.estimator`), so a peer that
falls silent adds no sample and the estimates stop changing. The size of the
samples is a property of the path, not of the PTO backoff. -/
def RttBounded (run : Run) (estimates : Nat → Rtt) : Prop :=
  ∃ bound, ∀ n, PtoPeriod (estimates n) .application true
    (((run.state n).parameters.map (·.maxAckDelay)).getD 25 ) 0 ≤ bound

/-- RFC 9002 sections 6.1.2, 6.2.1, 6.2.2 and 6.2.2.1: a loss detection or PTO
deadline computed afresh, as section 6.2.2 requires after a key discard, from
the spaces whose keys remain. It is one of:
* the time threshold loss time of an unacknowledged packet in flight that has
  an acknowledged later packet in its space (section 6.1.2);
* the PTO of the last ack-eliciting packet in flight in a space (section
  6.2.1: "When an ack-eliciting packet is transmitted, the sender schedules a
  timer for the PTO period"), never for Application data before confirmation;
* at a client with no ack-eliciting packet in flight, which must still arm the
  timer (section 6.2.2.1), one PTO from now.
The PTO backoff is `count`. Section 6.2.2 requires only that the timers be
reset; it does not say the backoff is cleared (only Appendix A.9's
non-normative `pto_count = 0` does), so after a key discard any backoff is
allowed. `fresh` holds after a Retry, where section 6.3 says clients "reset
congestion control and loss recovery state, including resetting any pending
timers"; the backoff is part of that state, so it must be zero. -/
def ResetDeadline (fresh : Prop) (s : Machine) (rtt : Rtt) (deadline : Nat) : Prop :=
  (∃ space number record, s.discarded space = false ∧ s.sent space number = some record ∧
    record.acknowledged = false ∧ record.lost = false ∧ InFlight record.frames ∧
    (∃ later, number < later ∧ s.peerAcked space later = true) ∧
    deadline = record.time + LossDelay rtt) ∨
  ∃ count, (fresh → count = 0) ∧
  ((∃ space number record, s.discarded space = false ∧ s.sent space number = some record ∧
    record.acknowledged = false ∧ record.lost = false ∧ record.frames.any Eliciting = true ∧
    (space = .application → s.phase = .confirmed) ∧
    (∀ other later, s.sent space other = some later → later.acknowledged = false →
      later.lost = false → later.frames.any Eliciting = true → later.time ≤ record.time) ∧
    deadline = record.time + PtoPeriod rtt space (decide (s.phase = .confirmed))
      ((s.parameters.map (·.maxAckDelay)).getD 25) count) ∨
  (s.role = .client ∧ ¬ ElicitingInFlight s ∧
    deadline = s.now + PtoPeriod rtt .handshake false 0 count))

/-- RFC 9002 section 7.7: the bytes of packets counted in flight that one
step's output transmits. -/
def FlightSent : List Effect → Nat
  | [] => 0
  | .transmit _ _ bytes _ frames :: rest =>
      (if CountsInFlight frames then bytes else 0) + FlightSent rest
  | _ :: rest => FlightSent rest

/-- The bytes counted in flight that steps `n` to `n + count - 1` transmit. -/
def FlightSentFrom (run : Run) (n : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => FlightSentFrom run n count + FlightSent (run.output (n + count))

/-- RFC 9002 sections 5, 6 and 7; RFC 9000 section 8.1: obligations on the
recovery neighbor's notification history. `estimates` is its path RTT history
(`estimates n` is the estimate before step `n`): it starts at the initial RTT
and changes only by an RTT sample of an ACK frame processed at that step or by
a congestion reset. Loss follows the thresholds, or marks in-flight packets
lost on an expired PTO; a probe follows an expired timer and is never for
Application data before confirmation; the reported PTO is the unbacked-off
PTO period of the current estimates; a timer is set while an ack-eliciting
packet is in flight, unless a server can send nothing more before address
validation; on a client without acknowledged Handshake packets before
confirmation the PTO timer stays armed and the anti-deadlock probe goes to
Initial without Handshake keys, otherwise to Handshake; an expired timer is
acted on by a probe or a loss declaration; persistent congestion reduces the
window to the minimum; a congestion reset restarts the RTT estimator. PTO alone
does not close the connection. -/
structure RecoveryContract (run : Run) (estimates : Nat → Rtt) : Prop where
  /- RFC 9002 sections 6.1 and 6.2.4: a packet is declared lost by the packet
  or time threshold, or, on an expired PTO, "instead of sending an ack-eliciting
  packet, the sender MAY mark any packets still in flight as lost". -/
  loss : ∀ n space number, run.event n = .lost space number →
    ∃ record, (run.state n).sent space number = some record ∧
      (LossAllowed (run.state n) (estimates n) space number record ∨
        record.acknowledged = false ∧ record.lost = false ∧ InFlight record.frames ∧
        ∃ deadline, (run.state n).recoveryDeadline = some deadline ∧ deadline ≤ (run.state n).now)
  /- RFC 9002 sections 5.3 and 6.2.2: "Before any RTT samples are available
  for a new path or when the estimator is reset, the estimator is initialized
  using the initial RTT", adopted here as the 333 ms the RFC says the initial
  RTT SHOULD be. -/
  initialEstimate : estimates 0 = initialRtt
  /- RFC 9002 sections 5.1 to 5.3: without a congestion reset the estimator
  changes only at a step that hands recovery an ACK frame yielding an RTT
  sample (`RttSample`), and there it takes that sample by `RttUpdate`: "An RTT
  sample MUST NOT be generated on receiving an ACK frame that does not newly
  acknowledge at least one ack-eliciting packet", "min_rtt MUST be set to the
  latest_rtt on the first RTT sample", and so on. The ACK delay is the decoded
  delay of the ACK frame, and max_ack_delay is the peer's (25 ms by default,
  RFC 9000 section 18.2). "After the handshake is confirmed" reads the state
  before the packet. -/
  estimator : ∀ n, Effect.recoveryReset ∉ run.output n →
    (estimates (n + 1) = estimates n ∧
      ¬ ∃ space ranges delay ecn sample, Effect.recoveryAck space ranges delay ecn ∈ run.output n ∧
        RttSample (run.state n) space ranges sample) ∨
    ∃ space ranges delay ecn sample, Effect.recoveryAck space ranges delay ecn ∈ run.output n ∧
      RttSample (run.state n) space ranges sample ∧
      RttUpdate (estimates n) space sample delay
        (((run.state n).parameters.map (·.maxAckDelay)).getD 25 )
        (decide ((run.state n).phase = .confirmed)) (estimates (n + 1))
  probe : ∀ n space, run.event n = .probe space →
    ∃ deadline, (run.state n).recoveryDeadline = some deadline ∧ deadline ≤ (run.state n).now
  /- RFC 9002 section 6.2.4: a probe is owed only when its packet can be
  tracked. With the table full the expired timer is discharged by the loss
  alternative ("the sender MAY mark any packets still in flight as lost"). -/
  probeRoom : ∀ n space, run.event n = .probe space →
    AtMost (SentHeld (run.state n)) ((run.state n).config.sentLimit - 1)
  ptoAmplification : ∀ n space, run.event n = .probe space →
    (run.state n).validated (run.state n).peerAddress = false →
      (run.state n).sentBytes (run.state n).peerAddress <
        3 * (run.state n).receivedBytes (run.state n).peerAddress
  /- RFC 9000 sections 10.1 and 10.2 use "the current PTO" to size the idle
  timeout and the closing and draining periods. Adopted reading: that is the
  PTO period of RFC 9002 section 6.2.1 without the backoff. The backoff doubles
  the period on every expiry and resets only on an acknowledgment, while RFC
  9002 section 6.2.1 says "The total length of time over which consecutive
  PTOs expire is limited by the idle timeout" and RFC 9000 section 10.1 sizes
  that timeout so "multiple PTOs" expire "prior to idle timeout"; both hold
  only if the idle period does not grow with the backoff. The backoff belongs
  to the recovery neighbor's own timer (`deadline`). -/
  pto : ∀ n deadline window flight pto entering,
    run.event n = .recovery deadline window flight pto entering →
    ∃ space, pto = PtoPeriod (estimates n) space
      (decide ((run.state n).phase = .confirmed))
      (((run.state n).parameters.map (·.maxAckDelay)).getD 25 ) 0
  /- RFC 9002 section 6.2.1: "When an ack-eliciting packet is transmitted, the
  sender schedules a timer for the PTO period". With an ack-eliciting packet in
  flight a timer is set: the PTO timer or, in its place, the time-threshold
  loss timer (section 6.1.2), which expires earlier. The exception is section
  6.2.2.1: "If no additional data can be sent, the server's PTO timer MUST NOT
  be armed until datagrams have been received from the client". -/
  ptoArmed : ∀ n deadline window flight pto entering,
    run.event n = .recovery deadline window flight pto entering →
    Live (run.state n).phase → ElicitingInFlight (run.state n) →
    ¬ ((run.state n).role = .server ∧ (run.state n).validated (run.state n).peerAddress = false ∧
      3 * (run.state n).receivedBytes (run.state n).peerAddress ≤
        (run.state n).sentBytes (run.state n).peerAddress) →
    deadline.isSome = true
  /- RFC 9002 section 7.6.2: "When persistent congestion is declared, the
  sender's congestion window MUST be reduced to the minimum congestion window
  (kMinimumWindow)". Persistent congestion is declared on the loss
  notification that first makes it show, and the first window reported after
  it is the minimum, two maximum datagrams (section 7.2). -/
  persistent : ∀ n m deadline window flight pto entering, n < m →
    (∃ space number, run.event n = .lost space number) →
    ¬ CongestionShown run estimates n → CongestionShown run estimates (n + 1) →
    (∀ k, n < k → k < m → ∀ d w f p e, run.event k ≠ .recovery d w f p e) →
    run.event m = .recovery deadline window flight pto entering →
    PersistentWindow (run.state m).maxDatagram window
  antiDeadlock : ∀ n space, run.event n = .probe space → (run.state n).role = .client →
    Live (run.state n).phase → (run.state n).phase ≠ .confirmed →
    (∀ number, (run.state n).peerAcked .handshake number = false) →
    (space = .initial ∨ space = .handshake) ∧
    (space = .initial ↔ (run.state n).writeKeys .handshake = false)
  /- RFC 9002 section 6.2.2.1: "the client MUST set the PTO timer if the client
  has not received an acknowledgment for any of its Handshake packets and the
  handshake is not confirmed ... even if there are no packets in flight". -/
  armed : ∀ n deadline window flight pto entering,
    run.event n = .recovery deadline window flight pto entering → (run.state n).role = .client →
    Live (run.state n).phase → (run.state n).phase ≠ .confirmed →
    (∀ number, (run.state n).peerAcked .handshake number = false) → deadline.isSome = true
  /- RFC 9002 sections 6.2.4 and A.9: an expired timer is acted on. "When a
  PTO timer expires, a sender MUST send at least one ack-eliciting packet in the
  packet number space as a probe", or it "MAY mark any packets still in flight
  as lost"; a time-threshold timer declares loss ("assert(!lost_packets.empty())",
  A.9); "Timers set in the past fire immediately" (A.8). Moving the deadline
  to a later time does not discharge an expired timer. The timer is dropped
  without action only when a later report sets none, which `ptoArmed` and
  `armed` allow only when nothing needs one. -/
  fires : ∀ n deadline, (run.state n).recoveryDeadline = some deadline →
    deadline ≤ (run.state n).now →
    ∃ m, n ≤ m ∧ ((∃ space, run.event m = .probe space) ∨
      (∃ space number, run.event m = .lost space number) ∨
      (run.state m).recoveryDeadline = none ∨ ¬ Live (run.state m).phase)
  /- RFC 9000 section 9.4: on a congestion reset the RTT estimator returns to
  its initial values (RFC 9002 Appendix A.3). -/
  reset : ∀ n, Effect.recoveryReset ∈ run.output n → estimates (n + 1) = initialRtt
  /- RFC 9002 section 6.2.2: "When Initial or Handshake keys are discarded,
  the PTO and loss detection timers MUST be reset, because discarding keys
  indicates forward progress and the loss detection timer might have been set
  for a now-discarded packet number space". `discard` clears the timer, so a
  deadline armed for the discarded space never fires (`fires`, `probe` and
  `loss` need a set deadline). Before the clock advances, recovery's next
  report sets the timer afresh (`ResetDeadline`), only for spaces whose keys
  remain. `Step.retry` also discards the Initial space; there RFC 9002
  section 6.3 resets all loss recovery state, so the backoff restarts at zero. -/
  discardReset : ∀ n space, Effect.recoveryDiscard space ∈ run.output n →
    Live (run.state (n + 1)).phase →
    ∃ m, n < m ∧ (run.state m).now = (run.state (n + 1)).now ∧
      (∀ k, n < k → k < m → ∀ d w f p e, run.event k ≠ .recovery d w f p e) ∧
      ((∃ deadline window flight pto entering,
          run.event m = .recovery deadline window flight pto entering ∧
          ∀ d, deadline = some d →
            ResetDeadline (∃ peer token, run.event n = .retry peer token)
              (run.state m) (estimates m) d) ∨
        ¬ Live (run.state m).phase)
  /- RFC 9002 section 7.7: "Senders MUST either use pacing or limit such
  bursts. Senders SHOULD limit bursts to the initial congestion window",
  adopted. Times are whole milliseconds, so packets sent at one clock value
  have no delay between them. At one clock value the sender transmits at most
  the initial window, plus what pacing at the section's rate sends in one
  millisecond: "rate = N * congestion_window / smoothed_rtt", with N = 5/4
  ("small, but at least 1 (for example, 1.25)"). The window and RTT are those
  of a step in the burst. This engine does not use the section's MAY of a
  higher limit on a path known to absorb larger bursts. -/
  paced : ∀ n count, (∀ i, i < count → (run.state (n + i)).now = (run.state n).now) →
    ∃ i, i ≤ count ∧ FlightSentFrom run n count ≤
      InitialWindow (run.state (n + i)).maxDatagram +
        5 * (run.state (n + i)).window / (4 * max 1 (estimates (n + i)).smoothed)
  /- RFC 9002 section 7.4: "Endpoints MUST NOT ignore the loss of packets
  that were sent after the earliest acknowledged packet in a given packet
  number space." A packet above an acknowledged one in its space that meets a
  loss threshold is declared lost, unless it is acknowledged first, its space
  is discarded, or the connection ends. -/
  unignored : ∀ n space number record, (run.state n).sent space number = some record →
    (∃ earlier, earlier < number ∧ (run.state n).peerAcked space earlier = true) →
    LossAllowed (run.state n) (estimates n) space number record →
    ∃ m, n ≤ m ∧ (run.event m = .lost space number ∨
      ((run.state m).sent space number).any (·.acknowledged) = true ∨
      (run.state m).sent space number = none ∨ ¬ Live (run.state m).phase)

/-- RFC 9368 sections 2 to 4, 6 and 8; RFC 9369 section 4: complete
connection-attempt execution. Every attempt obeys the existing connection,
send, scheduler, boundary, recovery and TLS rules. A restart request cannot be
dropped, and no extra attempt can appear without one. The next attempt sends
a new first flight; it cannot merely construct fresh state and do nothing.
TLS events in each attempt are produced by a fresh TLS handshake on Restart;
compatible conversion continues the existing TLS transcript. This is the
version-negotiating engine's conformance entry point, in addition to the
protocol spec's complete wire and authenticated parameter relations. -/
structure VersionNegotiatedExecution where
  attempts : List Run
  nonempty : attempts ≠ []
  original : ∀ run, attempts[0]? = some run → (run.state 0).config.actedOnVn = none
  duties : ∀ run ∈ attempts, EngineDuties run
  boundary : ∀ run ∈ attempts, BoundaryContract run
  recovery : ∀ run ∈ attempts, ∃ estimates, RecoveryContract run estimates
  tls : ∀ run ∈ attempts, TlsContract run
  linked : ∀ i previous next, attempts[i]? = some previous → attempts[i + 1]? = some next →
    ∃ n version offered, Effect.restartVersion version offered ∈ previous.output n ∧
      Restart (previous.state n) (next.state 0) version offered
  restarted : ∀ i previous n version offered, attempts[i]? = some previous →
    Effect.restartVersion version offered ∈ previous.output n →
    ∃ next, attempts[i + 1]? = some next ∧
      Restart (previous.state n) (next.state 0) version offered ∧
      ∃ m bytes header frames,
        next.event m = .send .initial 0 bytes header frames ∧
        Effect.transmit .initial 0 bytes header frames ∈ next.output m

/-- RFC 9369 section 5: the conformance entry point for every connection of an
endpoint, with the endpoints that share its session tickets. Each connection
is a `VersionNegotiatedExecution`, and all their attempts together are a
`TicketExecution`. -/
structure EndpointExecution where
  connections : List VersionNegotiatedExecution
  tickets : TicketExecution (connections.flatMap (·.attempts))

/-- RFC 9002 section 6.1.2: the loss time threshold cannot undercut the
timer's granularity, independently of the measured RTT. -/
theorem loss_delay_granularity (rtt : Rtt) : 1 ≤ LossDelay rtt :=
  Nat.le_max_right _ _

/-- RFC 9002 section 5.3: after confirmation the ACK delay used is at most
max_ack_delay ("MUST use the lesser of the acknowledgment delay and the peer's
max_ack_delay after the handshake is confirmed"). -/
theorem rtt_confirmed_clamp (h : RttUpdate rtt space sample delay maxAckDelay true next)
    (sampled : rtt.sampled = true) :
    ∃ used, used ≤ maxAckDelay ∧ next.smoothed = (7 * rtt.smoothed +
      (if min rtt.minimum sample + used ≤ sample then sample - used else sample)) / 8 := by
  cases h with
  | first fresh => simp_all
  | later _ ignore choice =>
      subst choice
      refine ⟨_, ?_, rfl⟩
      split
      · exact Nat.zero_le _
      · simpa using Nat.min_le_right delay maxAckDelay
  | skip _ unconfirmed => cases unconfirmed

/-- RFC 9002 section 5.3: only Initial packets may have their ACK delay ignored. -/
theorem rtt_ignore_initial_only (h : RttUpdate rtt space sample delay maxAckDelay confirmed next)
    (sampled : rtt.sampled = true) (notInitial : space ≠ .initial)
    (adjusts : min rtt.minimum sample + delay ≤ sample) (unconfirmed : confirmed = false) :
    next.smoothed = (7 * rtt.smoothed + (sample - delay)) / 8 ∨
      next = { rtt with latest := sample, minimum := min rtt.minimum sample } := by
  cases h with
  | first fresh => simp_all
  | later _ ignore choice =>
      left
      have notIgnored : ¬ ‹Bool› = true := fun yes => notInitial (ignore yes)
      simp_all
  | skip => right; rfl

/-- RFC 9002 section 6.2.1: Initial and Handshake PTOs exclude max_ack_delay. -/
theorem handshake_pto_ignores_delay (notApplication : space ≠ .application) :
    PtoPeriod rtt space confirmed maxAckDelay count = PtoPeriod rtt space confirmed 0 count := by
  simp [PtoPeriod, RttSpec.Quic.pto, Space.shared_eq_application, notApplication]

/-- RFC 9002 section 6.2.1: each additional unacknowledged PTO doubles
the backoff; packet number spaces do not reset the shared count. -/
theorem pto_backoff : PtoPeriod rtt space confirmed maxAckDelay (count + 1) =
    2 * PtoPeriod rtt space confirmed maxAckDelay count :=
  RttSpec.Quic.pto_doubles rttConfig (rtt.shared count) space.shared confirmed maxAckDelay

/-- RFC 9002 section 7.2: the initial window is never below two datagrams. -/
theorem initial_window_floor (maxDatagram : Nat) : 2 * maxDatagram ≤ InitialWindow maxDatagram := by
  apply Nat.le_min.mpr
  constructor
  · omega
  · exact Nat.le_max_left _ _

/-- RFC 9002 section 7.3.3: a fresh NewReno congestion event respects
the two-datagram floor. -/
theorem loss_window_floor : 2 * maxDatagram ≤ RenoLossWindow window maxDatagram false := by
  exact Nat.le_max_right _ _

/-- RFC 9002 section 6.2.1: frame processing never changes the current PTO. -/
theorem frame_pto (h : FrameStep s p frame out t) : t.pto = s.pto := by
  cases h <;> rfl

theorem frames_pto (h : Frames s p frames (.ok out t)) : t.pto = s.pto := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; rfl
  | stop => cases result; rfl
  | cons _ frame _ ih =>
      cases result
      exact (ih rfl).trans (frame_pto frame)
  | later => cases result
  | fail => cases result

theorem apply_generation_pto (s : Machine) (p : Packet) :
    (applyGeneration s p).pto = s.pto := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

theorem acknowledge_pto (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).pto = s.pto := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_pto (s : Machine) (record : Sent) : (lose s record).pto = s.pto := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_pto (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).pto = s.pto := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_pto :
    (recordSend s space number bytes header frames).pto = s.pto := by
  have base := send_frames_pto header.address s frames
  simp only [recordSend]
  split <;> exact base

/-- RFC 9002 section 6.2.1; RFC 9000 sections 10.1 and 10.2: only a recovery
report changes the current PTO, and then to the reported value. -/
theorem step_pto (h : Step s event out t) :
    t.pto = s.pto ∨ ∃ deadline window flight entering,
      event = .recovery deadline window flight t.pto entering := by
  cases h <;> try (left; rfl)
  case receive frames _ _ =>
    left
    have same := frames_pto frames
    rw [apply_generation_pto] at same
    simp only [creditNew, observePath]
    split <;> simp [discard, recordReceive, same]
  case send => left; exact record_send_pto
  case acked => left; exact acknowledge_pto _ _ _
  case lost => left; exact lose_pto _ _
  case recovery => right; exact ⟨_, _, _, _, rfl⟩

/-- RFC 9002 section 6.2.1: without the backoff, the PTO period of any space
is at most the Application one after confirmation, which adds max_ack_delay. -/
theorem pto_period_le (rtt : Rtt) (space : Space) (confirmed : Bool) (maxAckDelay : Nat) :
    PtoPeriod rtt space confirmed maxAckDelay 0 ≤ PtoPeriod rtt .application true maxAckDelay 0 := by
  simp only [PtoPeriod, RttSpec.Quic.pto, Rtt.shared, Nat.pow_zero, Nat.mul_one]
  split <;> simp [Space.shared]

/-- RFC 9000 sections 10.1 and 10.2; RFC 9002 sections 6.2.1 and 6.2.2: the
current PTO stays bounded when the recovery neighbor meets its contract and
the RTT estimates stay bounded. It starts at the approximately one second initial PTO and
afterwards is the unbacked-off PTO period of the estimates. -/
theorem recovery_pto_bounded (run : Run) (contract : RecoveryContract run estimates)
    (rtt : RttBounded run estimates) : ∃ bound, ∀ n, (run.state n).pto ≤ bound := by
  obtain ⟨bound, below⟩ := rtt
  refine ⟨max InitialPto bound, fun n => ?_⟩
  induction n with
  | zero =>
      obtain ⟨role, aead, config, localId, original, peer, token, address, validatedToken, _, first⟩ :=
        run.start
      rw [first]
      exact Nat.le_max_left _ _
  | succ n ih =>
      rcases run.valid n with step | ⟨_, same, _⟩
      · rcases step_pto step with same | ⟨deadline, window, flight, entering, event⟩
        · rw [same]; exact ih
        · obtain ⟨space, value⟩ := contract.pto n deadline window flight _ entering event
          rw [value]
          exact Nat.le_trans (pto_period_le _ _ _ _) (Nat.le_trans (below n) (Nat.le_max_right _ _))
      · rw [same]; exact ih

/-- RFC 9001 sections 4.1 and 4.8; RFC 9000 section 10.1; RFC 9002 section
6.2.1: a connection eventually leaves handshaking under TLS fairness, fair
time, this endpoint's max_idle_timeout, a recovery neighbor that meets its
contract, and RTT estimates that stay bounded once the peer falls silent. -/
theorem handshake_ends (run : Run) (fair : TlsFair run) (time : TimeFair run)
    (limit : (run.state 0).config.maxIdleTimeout ≠ 0) (contract : RecoveryContract run estimates)
    (start : Nat) (rtt : ¬ KeepsRestarting run start → RttBounded run estimates) :
    ∃ n, start ≤ n ∧ (run.state n).phase ≠ .handshaking :=
  handshake_progress run fair time limit start
    (fun silent => recovery_pto_bounded run contract (rtt silent))

/-- RFC 9001 section 4.1.2; RFC 9000 section 10.1; RFC 9002 section 6.2.1: a
completed client eventually confirms or terminates under the same conditions
with confirmation fairness in place of TLS fairness. -/
theorem confirmation_ends (run : Run) (fair : ConfirmationFair run) (time : TimeFair run)
    (limit : (run.state 0).config.maxIdleTimeout ≠ 0) (contract : RecoveryContract run estimates)
    (rtt : ¬ KeepsRestarting run start → RttBounded run estimates)
    (client : (run.state start).role = .client) (active : (run.state start).phase = .active) :
    ∃ n, start ≤ n ∧ ((run.state n).phase = .confirmed ∨ ¬ Live (run.state n).phase) :=
  confirmation_progress run fair time limit
    (fun silent => recovery_pto_bounded run contract (rtt silent)) client active

/-! ## RFC examples and rejected runs -/

/-- RFC 9002 sections 5.2 and 5.3: before confirmation, a later sample of 50
with a reported delay of 10 against a minimum of 100 may skip the estimator
(50 < 50 + 10), and min_rtt still falls to 50. -/
private def lowerSampleBefore : Rtt := ⟨true, 100, 100, 100, 50⟩

private def lowerSampleAfter : Rtt := ⟨true, 50, 50, 100, 50⟩

private def lowerSampleStale : Rtt := ⟨true, 50, 100, 100, 50⟩

example : RttUpdate lowerSampleBefore .handshake 50 10 25 false lowerSampleAfter :=
  .skip rfl rfl (by decide)

example : lowerSampleAfter.minimum = min lowerSampleBefore.minimum 50 := by decide

/-- RFC 9002 section 5.2: no update, skipped or not, keeps the old minimum of
100 after the sample of 50. -/
example : ¬ RttUpdate lowerSampleBefore .handshake 50 10 25 false lowerSampleStale := by
  intro h
  have keeps : ∀ next, RttUpdate lowerSampleBefore .handshake 50 10 25 false next →
      next.minimum = 50 := by
    intro next update
    cases update with
    | first fresh => simp [lowerSampleBefore] at fresh
    | later => simp [lowerSampleBefore]
    | skip => simp [lowerSampleBefore]
  have := keeps _ h
  simp [lowerSampleStale] at this

/-- RFC 8446 section 4: a stream holding one encoded handshake message holds
that message, first. -/
theorem tls_message_first (m : Tls.Handshake) (valid : Tls.handshakeG.syn m) :
    TlsMessageAt (Tls.handshakeG.enc m) 0 m := by
  refine ⟨[m], [], ⟨?_, by simp, ?_⟩, rfl⟩
  · intro other mem
    simp at mem
    exact mem ▸ valid
  · rintro ⟨other, rest, _, empty⟩
    simp [Tls.handshakeG, Tls.u8] at empty

/-- RFC 9001 section 6: a stream TLS sends that holds a KeyUpdate breaks
`TlsContract.sends`, at every level and for both roles. -/
private def keyUpdateMessage : Tls.Handshake := ⟨Tls.HsType.keyUpdate, [0]⟩

example : TlsMessageAt (Tls.handshakeG.enc keyUpdateMessage) 0 keyUpdateMessage ∧
    ¬ TlsSendOk .client .application keyUpdateMessage ∧
    ¬ TlsSendOk .server .handshake keyUpdateMessage :=
  ⟨tls_message_first _ (by show keyUpdateMessage.body.length < 2 ^ 24; decide),
    fun ok => ok.2.2.2.1 rfl, fun ok => ok.2.2.2.1 rfl⟩

/-- RFC 9001 sections 4.4 and 8.3: a server's CertificateRequest at the 1-RTT
level is post-handshake and forbidden, one at the Handshake level is allowed;
a client's EndOfEarlyData is forbidden. A client receiving the 1-RTT
CertificateRequest has a PROTOCOL_VIOLATION. -/
private def requestMessage : Tls.Handshake := ⟨Tls.HsType.certificateRequest, []⟩

example : ¬ TlsSendOk .server .application requestMessage ∧
    TlsSendOk .server .handshake requestMessage ∧
    TlsReceiveViolation .client .application requestMessage ∧
    ¬ TlsReceiveViolation .client .handshake requestMessage ∧
    ¬ TlsSendOk .client .handshake ⟨Tls.HsType.endOfEarlyData, []⟩ := by
  refine ⟨fun ok => ok.2.1 rfl rfl rfl, ?_, ?_, ?_, fun ok => ok.2.2.2.2 rfl rfl⟩
  · unfold TlsSendOk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      cases h
    · intro _ h
      cases h
    · intro _ h
      simp [requestMessage, Tls.HsType.certificateRequest, Tls.HsType.newSessionTicket] at h
    · simp [requestMessage, Tls.HsType.certificateRequest, Tls.HsType.keyUpdate]
    · intro h
      cases h
  · exact .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · rintro (⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩)
    · cases h
    · simp [requestMessage, Tls.HsType.certificateRequest, Tls.HsType.newSessionTicket] at h
    · cases h

/-- RFC 9001 section 4.6.1: a NewSessionTicket whose early_data extension
allows 16384 bytes is a forbidden send for a server and a PROTOCOL_VIOLATION
for a client receiving it. -/
private def limitedTicket : Tls.NewSessionTicket :=
  { ticketLifetime := 7200, ticketAgeAdd := 0, ticketNonce := [], ticket := [1],
    extensions := [⟨Tls.ExtType.earlyData, Tls.earlyDataNST.enc 16384⟩] }

private def limitedTicketMessage : Tls.Handshake :=
  ⟨Tls.HsType.newSessionTicket, Tls.newSessionTicketG.enc limitedTicket⟩

private theorem limited_parses :
    Tls.newSessionTicketG.Parses limitedTicketMessage.body limitedTicket :=
  ⟨by simp only [Tls.newSessionTicketG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds]; decide, rfl⟩

private theorem limited_extension :
    Tls.ExtIs limitedTicket.extensions Tls.ExtType.earlyData Tls.earlyDataNST 16384 :=
  ⟨_, rfl, trivial, rfl⟩

example : ¬ TlsSendOk .server .application limitedTicketMessage ∧
    TlsReceiveViolation .client .application limitedTicketMessage := by
  refine ⟨fun ok => ?_, .inl ⟨rfl, .inr ⟨rfl, limitedTicket, 16384, limited_parses,
    limited_extension, by decide⟩⟩⟩
  have := ok.2.2.1 rfl rfl limitedTicket limited_parses 16384 limited_extension
  exact absurd this (by decide)

/-- RFC 9001 section 8.4: a ClientHello with a 32-byte legacy_session_id asks
for compatibility mode. RFC 9001 section 4.2: a ClientHello without
supported_versions offers only its legacy_version, TLS 1.2. Both are
forbidden client sends. -/
private def helloWith (session : List UInt8) (extensions : List Tls.Extension) : Tls.ClientHello :=
  { legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := session,
    cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some extensions }

private def helloMessage (ch : Tls.ClientHello) : Tls.Handshake :=
  ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc ch⟩

private def onlyTls13 : List Tls.Extension :=
  [⟨Tls.ExtType.supportedVersions, Tls.supportedVersionsCH.enc [Tls.Version.tls13]⟩]

example : ¬ TlsSendOk .client .initial (helloMessage (helloWith (List.replicate 32 0) onlyTls13)) := by
  intro ok
  have := (ok.1 rfl rfl _ ⟨by simp only [Tls.clientHelloG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, helloWith]; decide, rfl⟩).2
  simp [helloWith] at this

/-- RFC 9001 section 8.4: a server receiving a ClientHello requesting
compatibility mode must close with PROTOCOL_VIOLATION, by `TlsContract.violation`.
The rule covers every nonempty legacy_session_id, including a single octet. -/
example : TlsReceiveViolation .server .initial
    (helloMessage (helloWith (List.replicate 32 0) onlyTls13)) ∧
    TlsReceiveViolation .server .initial (helloMessage (helloWith [1] onlyTls13)) := by
  constructor
  all_goals
    refine .inr ⟨rfl, rfl, _, ⟨?_, rfl⟩, ?_⟩
    · simp only [Tls.clientHelloG, Tls.extsG, Tls.listVec, Tls.extensionG,
        Tls.Bound.Holds, helloWith]
      decide
    · simp [helloWith]

example : ¬ TlsSendOk .client .initial (helloMessage (helloWith [] [])) := by
  intro ok
  obtain ⟨⟨_, found, _⟩, _⟩ := ok.1 rfl rfl _ ⟨by simp only [Tls.clientHelloG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, helloWith]; decide, rfl⟩
  simp [helloWith, Tls.ClientHello.exts, Tls.ExtIs, Tls.findExt] at found

/-- RFC 9001 section 4.2 with RFC 8701 section 2: a supported_versions list
of GREASE 0x0a0a and TLS 1.3 offers no older version, while TLS 1.0 to 1.2
and SSL 3.0 are older ones. -/
example : (∀ v ∈ [(0x0a0a : UInt16), Tls.Version.tls13], ¬ OlderTls v) ∧
    OlderTls Tls.Version.ssl30 ∧ OlderTls Tls.Version.tls10 ∧
    OlderTls Tls.Version.tls12 := by
  simp [OlderTls, Tls.Version.ssl30, Tls.Version.tls10, Tls.Version.tls12, Tls.Version.tls13]

/-- RFC 8446 sections 4.1.3 and 4.2.1: a ServerHello without
supported_versions negotiates its legacy_version, here TLS 1.2, which RFC 9001
section 4.2 makes `TlsContract.oldVersion` end the connection for. -/
private def oldServerHello : Tls.ServerHello :=
  { legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [],
    cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [] }

example : TlsNegotiates oldServerHello 0x0303 ∧ (0x0303 : UInt16) < Tls.Version.tls13 :=
  ⟨⟨by simp only [Tls.ServerHello.IsRetry, oldServerHello]; decide,
    .inr ⟨by simp [Tls.HasExt, oldServerHello, Tls.ServerHello.exts], rfl⟩⟩, by decide⟩

/-- RFC 9002 section 6.2.2: discarding keys clears the recovery timer. -/
example (s : Machine) : (discard s .initial).recoveryDeadline = none := rfl

/-- RFC 9002 section 7.7: with a window of ten 1200-byte datagrams and the
initial 333 ms smoothed RTT, thirteen full datagrams at one clock value
exceed the burst `RecoveryContract.paced` allows; ten do not. -/
example : ¬ 13 * 1200 ≤ InitialWindow 1200 + 5 * (10 * 1200) / (4 * max 1 initialRtt.smoothed) ∧
    10 * 1200 ≤ InitialWindow 1200 + 5 * (10 * 1200) / (4 * max 1 initialRtt.smoothed) := by
  decide

/-- RFC 9000 Appendix A.3: the connection reconstructs the published number. -/
example : DecodeNumber 0x9b32 16 (0xa82f30ea + 1) = 0xa82f9b32 := by decide

/-- RFC 9000 Appendix A.2: the smaller gap fits sixteen bits and the
larger gap needs twenty-four bits, just as the protocol spec checks. -/
example : 2 * (0xac5c02 - 0xabe8b3) < 2 ^ 16 ∧
    ¬ 2 * (0xace8fe - 0xabe8b3) < 2 ^ 16 ∧
    2 * (0xace8fe - 0xabe8b3) < 2 ^ 24 := by decide

/-- RFC 9002 section 7.6.3: the example PTO base is two time units and
the congestion threshold is three periods. The lost span from one to eight
is strictly greater than six; a span ending at seven is not. -/
example : PtoPeriod ⟨true, 1, 1, 1, 0⟩ .application true 0 0 = 2 ∧
    3 * PtoPeriod ⟨true, 1, 1, 1, 0⟩ .application true 0 0 < 8 - 1 ∧
    ¬ 3 * PtoPeriod ⟨true, 1, 1, 1, 0⟩ .application true 0 0 < 7 - 1 := by
  decide

/-- RFC 9000 sections 7 and 10: a named run retains an idle handshaking
connection without inventing packets. This checks the relational Run, not Rust. -/
private def bufferedRun : Run where
  state := fun _ => versionExampleStart .client
  event := fun _ => .buffer
  output := fun _ => []
  start := ⟨.client, .aes128Gcm, versionExampleConfig, [], List.replicate 8 0,
    List.replicate 8 0, [], versionExampleAddress, false, by
      simp [InitialChoice, LocalValid, KnownVersion, versionExampleConfig], rfl⟩
  valid := fun _ => .inl (.buffer (by decide))

example : bufferedRun.output 0 = [] ∧ bufferedRun.state 1 = bufferedRun.state 0 :=
  ⟨rfl, rfl⟩

/-- RFC 9000 section 10: the same input cannot fabricate a close notification. -/
private def fabricatedCloseRun : Nat → List Effect := fun _ => [.streamClosed]

example : ¬ (∀ n, Step (bufferedRun.state n) (bufferedRun.event n)
    (fabricatedCloseRun n) (bufferedRun.state (n + 1))) := by
  intro valid
  have bad := valid 0
  change Step (versionExampleStart .client) .buffer [.streamClosed]
    (versionExampleStart .client) at bad
  cases bad

end QuicConnSpec
