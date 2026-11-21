import TcpProtoSpec
import SerialArithmetic
import StackBoundary
import EntropySpec
import Std
import RttSpec
import ByteStream.Service
import ByteStream.Held

/-!
TCP endpoint behavior from RFC 9293 section 3.

## Mandatory requirements

Wire-format requirements are inventoried by the imported `TcpProtoSpec`.
This table names the existing endpoint rules and explicit service boundaries.
The IP discovery services still require separate implementations.

| RFC section | MUST or MUST NOT requirement | Definition |
| --- | --- | --- |
| 9293 §3.4 | Process reset and urgent controls at zero window, for a segment that begins at RCV.NXT | `receiveSynchronized`, `receiveUrgent` |
| 9293 §3.4.1 | Use a clock-driven ISN generator (MUST-8) | `IssSource.at`, `IssSource.forPair`, `Event.freshIss` |
| 9293 §3.4.1; 6528 §3 | F() is not computable from outside (MUST-9) | `IssSource.Keyed`, required by `Conforms` and `HostConforms`: for every seed, F() is `EntropySpec.isnHash` of `SocketPair.isnInput` over `isnGenerator` (ChaCha20), keyed by `IsnKeyDrawn`. `IssSource.at` fixes the public timer. `EntropySpec.Separate` constrains draws only in the supplied model `E`. OPEN: no predicate binds `E` to an implementation's entropy stream, so separation from its actual other draws is not enforced. Secrecy also assumes ChaCha20 is a PRF and the world keeps the seed secret |
| 9293 §3.5 | Support simultaneous open (MUST-10) | `receiveSegment` starts the crossed handshake; `receiveSynchronized` challenges the crossed SYN-ACK (§3.10.7.4 fourth step) and `receiveAccepted` completes the handshake on the peer's challenge ACK |
| 9293 §3.5 | Remember whether opening was active or passive | `Tcb.passive`, `startSyn`, `receiveReset` |
| 9293 §3.6 | Report normal versus aborted termination | `takeFin`, `ackFin`, `abort`, `receiveReset`, `poll` |
| 9293 §3.6 | Keep active closes in TIME-WAIT for twice MSL | `enterTimeWait`, `poll`, `TimerAdvance` |
| 9293 §3.7.1 | Send and receive MSS offers | `render`, `Segment.mss`, `negotiate` |
| 9293 §3.7.1 | Use default MSS separately for each IP family | `effectiveMss` |
| 9293 §3.7.1 | Obey effective send MSS | `effectiveMss`, `payloadLimit`, `dispatch`, `retransmitHead` |
| 9293 §3.7.1 | Advertise only the actual receive capability | `ValidConfig`, `render`, `Host.configured` |
| 9293 §3.7.4 | Allow applications to disable Nagle per connection | `Tcb.nagle`, `stepCore`, `mayDispatch` |
| 9293 §3.8.1 | Compute retransmission timeouts and use Karn sampling | `sampleRtt`, `takeSample`, `takeTimestampSample` |
| 9293 §§3.8.1, 3.10.7.4 | Keep sent segments in a bounded retransmission queue; acknowledgments are always taken | `Tcb.sentCapacity`, `mayDispatch`, `finReady`, `retransmitHead`, `run_wf`, `full_queue_takes_ack` |
| 9293 §3.8.2 | Implement congestion control | `Congestion`, `newAck`, `duplicateAck`, `congestionTimeout`, `dispatch` |
| 9293 §3.8.3 | Advise IP after repeated losses and close at the later threshold | `poll`, `failureReady`, `finalize` |
| 9293 §3.8.3 | Allow the application to set the failure threshold | `stepCore`, `Tcb.r2` |
| 9293 §3.8.3 | Apply the retransmission-failure mechanism to SYNs | `r2For`, `poll` |
| 9293 §3.8.3 | Permit at least three minutes for SYN retries | `ValidConfig`, `Tcb.r2Syn` |
| 9293 §3.8.4 | Allow per-connection keep-alive enablement | `stepCore`, `Tcb.keepAlive` |
| 9293 §3.8.4 | Default keep-alives to disabled | `Tcb.keepAlive` |
| 9293 §3.8.4 | Probe only idle connections without outstanding data | `keepAliveEligible`, `sendKeepAlive`, `finalize` |
| 9293 §3.8.4 | Make the idle interval configurable | `stepCore`, `Tcb.keepIdle` |
| 9293 §3.8.4 | Default idle interval to at least two hours | `Tcb.keepIdle` |
| 9293 §3.8.4 | Do not declare failure from one unanswered probe | `ValidConfig`, `sendKeepAlive` |
| 9293 §3.8.5 | Support urgent data of arbitrary total length | `stepCore`, `urgentField`, `receiveUrgent`, `Tcb.sndUp` |
| 9293 §3.8.5 | Urgent pointer denotes the position after urgent text | `urgentField`, `receiveUrgent` |
| 9293 §3.8.5 | Report new urgency and its end to the application | `receiveUrgent`, `consume`, `Effect.urgent`, `Effect.status` |
| 9293 §3.8.6 | Tolerate a retracted window and negative usable capacity | `ackWindow`, `mayDispatch`, `beyondCwnd` |
| 9293 §§3.8.6–3.8.6.1 | Probe a zero send window, including reopening after shrinkage | `persisting`, `zeroWindowProbe`, `poll`, `finalize` |
| 9293 §3.8.6.1 | Keep a responsive zero-window peer connected | `completeAck`, `finalize`, `failureReady` |
| 9293 §3.8.6.2.1 | Implement sender silly-window avoidance | `mayDispatch`, `dispatch`, `deadlines`, `poll` |
| 9293 §3.9.1.3; §3.10.3 | The application reads the ready text in place and says how much it took; EOF follows all of it | `Tcb.ready`, `Event.consumed`, `consume`, `deliver` |
| 9293 §3.8.6.2.2 | Implement receiver silly-window avoidance | `receiveWindow`, `consume` |
| 9293 §3.8.6.3 | Limit acknowledgment delay to less than half a second | `Allowed`, `acknowledge`, `acknowledge_deadline`, `finalize`, `TimerAdvance`, `TimersOnTime`, `TimersOnTime.ackDue`, required by `Conforms` and `HostConforms` |
| 9293 §3.9.1.1 | Passive OPEN cannot modify an existing record | `Host.open`, `Host.nameUsed` |
| 9293 §3.9.1.1 | Allow LISTEN on a port while a record with the same local port is in SYN-SENT or SYN-RECEIVED (MUST-42) | `Host` (separate `listeners` and `connections`), `Host.open` (passive OPEN checks only `Host.nameUsed`, never the ports of `connections`) |
| 9293 §3.9.1.1 | Permit SEND during either synchronization state | `writable`, `stepCore` |
| 9293 §3.9.1.1 | Support explicit local addresses | `Binding.address`, `Host.open` |
| 9293 §3.9.1.1 | Obtain the local address from IP before active synchronization | `IpServices.source`, `Host.open` |
| 9293 §3.9.1.1 | Preserve the address on an existing connection | `SocketPair`, `enqueue`, `Host.receive` |
| 9293 §3.9.1.1 | Reject OPEN to group or broadcast destinations | `Host.open`, `Address.group`, `IpServices.directedBroadcast` |
| 9293 §3.9.1.2 | Without application PUSH, never buffer indefinitely | `DispatchFair`, `HostDispatchFair`, `Conforms`, `HostConforms` |
| 9293 §3.9.1.2 | Set PSH when sending the last queued text | `dispatch` |
| 9293 §3.9.1.8 | Report soft errors with connection and error details | `receiveIcmp`, `Effect.icmpReport`, `Host.collect` |
| 9293 §3.9.1.9 | Allow application Diffserv selection | `stepCore`, `Tcb.diffserv`, `Outgoing.diffserv` |
| 9293 §3.9.2.1 | Allow TTL configuration | `stepCore`, `Tcb.ttl`, `Outgoing.ttl` |
| 9293 §3.9.2.1 | Ignore unfamiliar IP options | `Arrival` carries no IP option field other than the interpreted `returnRoute`, so no other option can change behavior |
| 9293 §3.9.2.1 | Allow an application source route and preserve its priority | `stepCore`, `Tcb.routeFromUser`, `Host.configured` |
| 9293 §3.9.2.1 | Save and use the received return route | `Arrival.returnRoute`, `stepCore`, `enqueue` |
| 9293 §3.9.2.2 | Demultiplex and act on ICMP errors | `Host.icmp`, `receiveIcmp` |
| 9293 §3.9.2.2 | Silently ignore source quench | `receiveIcmp` |
| 9293 §3.9.2.2 | Soft ICMP errors cannot terminate the connection | `receiveIcmp` |
| 9293 §3.9.2.2 | Ignore SYNs with invalid sources or group destinations | `validEnvelope`, `Host.receive` |
| 9293 §3.10.7.4 | Aggregate reception and finish queued arrivals before ACKs | `holdAcks`, `finishEffects`, `EngineStep`, `HostStep` |
| 9293 §3.10.7.4; 5961 §3.2 | Exact reset terminates; in-window nonexact reset challenges then stops | `receiveSynchronized`, `receiveReset`, `challenge` |
| 9293 §3.10.7.4; 5961 §3.2 | Silently discard resets outside the current receive window | `receiveSynchronized`, `TcpProtoSpec.rstInCurrentWindow` |
| 9293 §3.10.7.4 | A SYN reaching the fourth check in passive SYN-RECEIVED returns the connection to LISTEN | `receiveSynchronized`, `returnToListen` |
| 5961 §3.2 | In SYN-SENT, discard resets that do not acknowledge the SYN | `receiveSegment` |
| 9293 §3.10.7.4; 5961 §4.2 | Outside passive SYN-RECEIVED, challenge every synchronized SYN and stop processing it | `receiveSynchronized`, `challenge` |
| 5961 §4.2 | Terminate on a valid reset after a SYN challenge | `receiveSynchronized`, `receiveReset` |
| 9293 §3.10.7.4; 5961 §5.2 | If mitigation enabled, reject invalid ACK range and reply | `Tcb.ackMitigation`, `receiveSynchronized` |
| 9293 §3.10.7.4 | Compare ACKs with each send-window endpoint in sequence space, including near half a cycle | `receiveAccepted`, `TcpProtoSpec.ackAction` |
| 6298 §1 | Never retransmit more aggressively than the specified timer | `timerFloor`, `finalize`, `TimerAdvance` |
| 6298 §2.2 | Initialize the mean, variation and RTO from the first sample | `sampleRtt` |
| 6298 §2.3 | Update variation using the old mean, then update mean and RTO | `sampleRtt` |
| 6298 §3 | Do not sample ambiguous retransmissions without timestamps | `takeSample`, `takeTimestampSample`, `retransmitHead` |
| 6298 §3 | Obtain a sample each RTT unless Karn prevents it | `dispatch`, `ackAdvance`, `takeSample` |
| 6298 §4 | Use clock granularity when variation is zero | `sampleRtt` |
| 6298 §5 | Never timeout-retransmit less than one RTO after a send | `timerFloor`, `finalize`, `poll`, `TimerAdvance` |
| 6298 §5.5 | Double RTO on expiry, subject to the permitted cap | `poll`, `boundRto` |
| 6298 §5.7 | Restore at least three seconds after SYN timeout | `finishHandshake` |
| 5681 §2 | Bound flight by congestion and receive windows | `mayDispatch`, `dispatch` |
| 5681 §3 | Never exceed the prescribed congestion algorithms | `pick`, `newAck`, `duplicateAck`, `congestionTimeout` |
| 5681 §3.1 | Use slow start and congestion avoidance | `Congestion`, `newAck` |
| 5681 §3.1 | Bound initial flight to two, three or four MSS by size | `initialWindow`, `negotiate`, `pick` |
| 5681 §3.1 | Handshake ACKs do not grow congestion allowance | `finishHandshake`, `ackStart` |
| 5681 §3.1 | Use one segment after a lost SYN | `finishHandshake`, `Tcb.synRetransmitted` |
| 5681 §3.1 | Reduce the slow-start threshold on congestion | `chosenThreshold`, `congestionTimeout`, `duplicateAck`, `reactEcn` |
| 5681 §3.1 | Congestion avoidance grows at most one MSS per RTT | `newAck`, `Congestion.bytesAcked` |
| 5681 §3.1 | Timeout threshold is bounded by half flight, with a two-MSS floor | `lossThreshold`, `chosenThreshold`, `congestionTimeout` |
| 5681 §3.1 | Timeout window is at most one MSS | `congestionTimeout` |
| 5681 §3.2 | Limited transmit leaves congestion window unchanged | `limitedTransmit`, `dispatch`, `duplicateAck` |
| 5681 §3.2 | With SACK, limited transmit requires new information | `receiveAck`, `ackAdvance`, `newSackInfo`, `Tcb.peerSacks` |
| 5681 §3.2 | Third duplicate ACK reduces threshold excluding limited transmissions | `duplicateAck`, `Congestion.limitedSent` |
| 5681 §3.2 | Retransmit the missing head and inflate by three MSS | `duplicateAck`, `receiveAck`, `retransmitHead` |
| 5681 §3.2 | Further duplicate ACKs inflate by one MSS | `duplicateAck` |
| 5681 §3.2 | New cumulative ACK deflates to the slow-start threshold | `newAck` |
| 5681 §4.2 | Send delayed ACKs within five hundred milliseconds | `Allowed`, `acknowledge`, `poll`, `TimerAdvance` |
| 5681 §4.2 | At most one ACK per arrival except window updates | `acknowledge`, `holdAcks`, `finishEffects`, `consume` |
| 7323 §§2.2–2.3 | Bilateral scaling offers, SYN exception, shift selection and clamping | `negotiate`, `offeredWindow`, `advertised`, `render`, `ValidConfig` |
| 7323 §2.4 | Honor old receive windows and handle send-window shrinkage | `Tcb.maxRcvRight`, `honoredWindow`, `acceptable`, `receiveSynchronized` (passive SYN check), `retainText`, `receiveFin`; `ackWindow`, `mayDispatch` handle sender shrinkage |
| 7323 §2.4 | Initial transmissions fit the current peer window | `mayDispatch`, `dispatch` |
| 7323 §3.2 | Echo recent timestamps with ACK and ignore echoes without ACK | `decorate`, `takeTimestampSample` |
| 7323 §3.2 | Keep negotiated timestamps on non-reset segments | `decorate`, `finishEffects` |
| 7323 §3.2 | Missing timestamps cannot abort; unnegotiated timestamps are ignored | `missingTimestamp`, `pawsReject`, `updateRecent` |
| 7323 §§4.1, 5.4 | Use a proportional clock with safe tick and wrap rates | `timestamp`, `finishEffects`, `Tcb.tsClockStart` |
| 7323 §4.3 | Echo the timestamp that filled a hole | `updateRecent`, `decorate` |
| 7323 §5.2 | Recent timestamps never decrease; resets cannot update them | `updateRecent`, `olderTimestamp` |
| 7323 §§5.2–5.3 | Resets bypass PAWS; other arrivals use PAWS before sequence checks | `pawsReject`, `receiveSynchronized` |
| 7323 §5.3 | Check timestamps only when data first arrives | `receiveSynchronized`, `retainText`, `drain` |
| 7323 §5.7 | Provide path discovery whenever PAWS is supported | `PathMtuIntegrated`, `HostPathMtuIntegrated`, `PathMtuService` |
| 2018 §2 | SACK permission is confined to SYN | `render`, `decorate` |
| 2018 §4 | SACK reporting requires peer permission | `acknowledgment`, `reportBlocks`, `Tcb.sackPeer` |
| 5681 §3.2 | A peer that reports SACK blocks uses SACK, with or without SACK-permitted | `ackAdvance`, `Tcb.sackReported` |
| 2018 §4 | First block contains the triggering segment unless ACK advanced | `receiveText`, `reportBlocks`, `Tcb.sackTrigger` |
| 2018 §§5–5.1 | Timeout resends the leftmost data independently of earlier SACKs | `poll`, `retransmitHead` |
| 2018 §5.1 | Preserve congestion control when using SACK | `receiveAck`, `duplicateAck`, `congestionTimeout` |
| 2018 §8 | Newest block includes the arrival; other blocks describe retained data | `retainText`, `heldBlocks`, `reportBlocks` |
| 2018 §8 | Do not retire data on SACK alone | `ackAdvance`, `Sent.after`, `Tcb.outstanding` |
| 3168 §6.1.1 | ECN reply requires peer offer; data marking requires mutual setup | `negotiate`, `render`, `decorate`, `enqueue` |
| 3168 §6.1.1 | Maintain CWR and honor CE after ECN setup | `reactEcn`, `decorate`, `receiveSynchronized` |
| 3168 §6.1.1 | Accept all non-ECN SYN forms and never mark SYN ECT | `negotiate`, `receiveSegment`, `enqueue` |
| 3168 §6.1.2 | At a one-segment window, every ECE ACK restarts the retransmission timer | `reactEcn`, `finalize`, `Tcb.ecnBlockedUntil` |
| 3168 §6.1.4 | Pure ACKs cannot carry ECT | `enqueue` |
| 3168 §6.1.5 | Retransmissions cannot carry ECT | `newData`, `enqueue` |
| 3168 §6.1.6 | Window probes cannot carry ECT or CWR | `zeroWindowProbe`, `decorate`, `enqueue` |

RFC 5681 §4.3 discusses alternative recovery algorithms; this endpoint
selects Reno (§3.2), rather than claiming an additional recovery algorithm.
RFC 6191 §2 has no uppercase mandatory requirements; its reuse choices are
already stated by `canReopen` and `enqueue`.

The temporal obligations have the following homes. These are endpoint
requirements, including when the protocol codec takes their results as inputs.

| RFC section | Obligation | Definitions |
| --- | --- | --- |
| RFC 6298 sections 2 and 4 | SRTT, RTTVAR, granularity, RTO bounds | sampleRtt, boundRto |
| RFC 6298 section 3 | Karn sampling and timestamp disambiguation | takeSample, takeTimestampSample, retransmitHead, dispatch |
| RFC 6298 section 5 | Timer start, ACK restart, earliest retransmission, backoff, lost SYN | finalize, timerFloor, poll, finishHandshake, TimerAdvance |
| RFC 9293 section 3.8.3 | R1 advice, R2 and application timeout | failureReady, poll, finalize, ValidConfig |
| RFC 9293 section 3.8.4 | Configurable idle keep-alives, defaults and repeated failure | Tcb, keepAliveEligible, sendKeepAlive, stepCore, finalize |
| RFC 9293 section 3.8.6.1 | Persist probes, exponential spacing and responsive peer retention | persisting, zeroWindowProbe, completeAck, finalize, poll |
| RFC 9293 section 3.8.6.2.1 | Sender SWS and override deadline | mayDispatch, dispatch, poll, finalize, deadlines |
| RFC 9293 section 3.8.6.2.2 | Receiver SWS and advertised right edge | receiveText, receiveWindow, consume |
| RFC 6191 section 2; RFC 9293 section 3.6 | TIME-WAIT reuse and old duplicate fallback | canReopen, receiveSegment, enqueue |
| RFC 9293 section 3.7.2; RFC 7323 section 5.7 | Discovery requests, feedback, resegmentation and no fragmentation | startSyn, receiveIcmp, receiveAck, updatePath, retransmitHead, enqueue |

INTERFACE
Inputs are application OPEN, SEND, CLOSE, ABORT, STATUS and settings;
decoded arrivals and ICMP errors from IP; path-size notifications; and tick
inputs advancing time in milliseconds. RECEIVE reads the ready text where
it lies (`Tcb.ready`) and reports how much it took (`consumed`); it is not a
queued credit request. Dispatch, delivery of the end of the stream, and
finishing reception batches are internal engine services. Dispatch and
delivery are subject to the duties in Conforms. EngineStep appends
IP requests and application results to FIFO queues; drains remove their heads.
The queues are bounded by the engine's capacities: an event whose result
does not fit is not taken, and stays with the neighbor that offered it.
TimerAdvance polls at most once at the tick's supplied time. It does not
replay missed transmissions at earlier deadlines. Remaining due work wakes
the engine again; a timer whose output has no place stays due.

Segment, Header, Flags, TcpOption and SackBlock have the fields and numeric
types of protocols/tcp/verification/spec/TcpProtoSpec.lean. The codec owns checksums,
header lengths, option framing, padding, reserved bits and byte encoding.
An illegal-options notification is issued only after a valid header and
checksum; unknown decoded options are ignored. The engine does not reparse
or revalidate wire encodings.

IP supplies reassembled unicast arrivals, the destination and source verdicts
requiring interface knowledge, completed return routes, ECN marks, demultiplexed
ICMP quotes, MMS_R and the current path MTU. It sends each queued request with
the specified socket pair, Diffserv field, TTL, route, DF and ECN codepoint.
The path discovery service maintains PMTU using validated ICMP and delivery
feedback, including black-hole detection and packetization-layer probes;
path-size changes are returned through pathMtu. A variable-MTU interface
supplies its smallest effective receive MTU for MSS advertisement (section
3.7.3). The engine resegments outstanding data after path changes.

The endpoint supplies the fixed ISS service: a four-microsecond clock plus
a secret keyed pseudorandom function of the socket pair (section 3.4.1).
`IssSource.Keyed` names that function: for every seed the world may create
the engine from, the shared entropy spec's `EntropySpec.isnHash` (`prf`
over ChaCha20 under a 32-byte key) of the socket pair, under the key
`IsnKeyDrawn` names: the bytes of that seed's keystream at the
supplied entropy model `E`'s `Secret.isnKey` window, a window no other draw
in `E` uses (the key clauses of `EntropySpec.IsnObligations`). `Conforms` and `HostConforms`
require it. Secrecy itself rests on ChaCha20 being a pseudorandom function
and on the world keeping the seed secret. OPEN: `E` is not bound to the
implementation's entropy stream; separation from its actual other draws
is not enforced by these predicates. RFC 6528 section 4: "If random numbers
are used as the sole source of the secret, they MUST be chosen in accordance
with the recommendations given in [RFC4086]." The creation seed is the sole
source of the key, so the world that creates the engine must choose it that
way. OPEN: a run shows one seed, not how it was chosen, so no predicate here
states it.

Coverage includes connection establishment and simultaneous open, SYN data,
ordered full-duplex text and urgent data, both directions of closing,
resets, quiet time, retransmission, R1/R2, congestion control, SWS avoidance,
Nagle, window retraction, zero-window persistence, delayed and aggregated
ACKs, ICMP and the application/IP interfaces. RFC 6298 sections 2 to 5
supply the RTT estimator and timer; RFC 5681 sections 2 to 4.2 supply Reno,
limited transmit and idle restart. RFC 7323 sections 2 to 5 supply negotiated
scaling, timestamps, RTTM and PAWS. RFC 2018 sections 2 to 5 and 8 supply SACK
negotiation, reporting and retention. RFC 3168 section 6.1 supplies classic
ECN. RFC 5961 sections 3, 4 and 7 supply exact RST acceptance, SYN challenges
and throttling; its optional ACK-range mitigation is configurable.
RFC 6191 section 2 governs TIME-WAIT reuse (SHLD-4).

SHOULD rules are required here. MAY behavior remains a choice: feature
configuration, permitted congestion bounds, immediate or delayed ACKs,
illegal-option discard or reset, conservative retransmission schedules,
optional estimator clearing, and CLOSE responses.
Each command has a fixed result once configuration and allowed choices are
fixed. Time and timers use integer milliseconds. The shared fixed-precision
RTT estimator encloses the exact RFC recurrence and rounds timeouts upwards.

Keep-alives are configurable and default off, with a two-hour default idle
interval and multiple failed probes required before failure. Application PUSH
flags and alternative congestion algorithms are optional capabilities not
offered by this endpoint.
Consequently SENDs are pushed and cannot be buffered indefinitely; PSH marks
the segment that empties the send queue. Peer keep-alives still receive ACKs.
IPv6 jumbograms are outside the supplied IP service, which has no attachment
to links above 65575 octets (section 3.7.5 explicitly permits this).
Security compartments are absent on this ordinary unlabelled endpoint
(section 3.1 and appendix A.1 discuss the conditional labelled-IP service).
IP forwarding, ICMP generation, routing and cryptographic primitive
implementation are lower-layer responsibilities, not TCP exclusions.
-/
namespace TcpSpec

/-- RFC 9293 section 3.3.2, with application admission before passive OPEN. -/
inductive State
  | closed | pending | listen | synSent | synReceived | established
  | finWaitOne | finWaitTwo | closeWait | closing | lastAck | timeWait
  deriving DecidableEq, Repr

/-- RFC 9293 section 3.4: all wire sequence arithmetic is modulo this size,
    the shared serial modulus at the TCP width. -/
def modulus : Nat := SerialArithmetic.modulus SerialArithmetic.tcpBits

/-- RFC 9293 section 3.4 and appendix A.2: serial comparisons use half a cycle,
    the shared serial half cycle at the TCP width. -/
def halfSpace : Nat := SerialArithmetic.half SerialArithmetic.tcpBits

/-- RFC 9293 section 3.1: sequence fields have exactly thirty two bits. -/
abbrev Seq := UInt32

/-- RFC 9293 section 3.4: projection of a lifted position to the wire. -/
def wireSeq (n : Int) : Seq := UInt32.ofNat (n % (modulus : Int)).toNat

/-- RFC 9293 section 3.4: lift the residue nearest a known position, by the
    shared unambiguous displacement from the base's own residue.
    Values exactly half a cycle away are ambiguous (RFC 1982 section 3.2) and
    the shared displacement is undefined there. The engine lifts every field
    it receives, so this total wrapper keeps the engine's existing choice at
    that point, the residue half a cycle below the base: an ordering RFC 1982
    section 3.2 permits for antipodal values (`TcpSpec.SerialEquivalence.liftSeq_allowed`).
    It is below the base, so never inside a window that starts at the base. -/
def liftSeq (base : Int) (s : Seq) : Int :=
  base + (SerialArithmetic.signedDistance SerialArithmetic.tcpBits
    (wireSeq base).toNat s.toNat).getD (-(halfSpace : Int))

/-- RFC 9293 section 3.1. Corresponds to the protocol spec's Flags. -/
structure Flags where
  cwr : Bool := false
  ece : Bool := false
  urg : Bool := false
  ack : Bool := false
  psh : Bool := false
  rst : Bool := false
  syn : Bool := false
  fin : Bool := false
  deriving DecidableEq

/-- RFC 9293 section 3.1. Corresponds to the protocol spec's Header.
    Encoding, checksums, padding and header validity belong to the codec. -/
structure Header where
  srcPort : UInt16 := 0
  dstPort : UInt16 := 0
  seq : UInt32 := 0
  ack : UInt32 := 0
  dataOffset : Nat := 5
  reserved : Nat := 0
  flags : Flags := {}
  window : UInt16 := 0
  checksum : UInt16 := 0
  urgent : UInt16 := 0
  deriving DecidableEq

/-- RFC 2018 section 3. Corresponds to the protocol spec's SackBlock. -/
structure SackBlock where
  left : UInt32
  right : UInt32
  deriving DecidableEq

/-- RFC 9293 section 3.2, RFC 7323 sections 2 and 3, RFC 2018 sections 2
    and 3. Corresponds to the protocol spec's TcpOption, without wire parsing. -/
inductive TcpOption where
  | mss (value : UInt16)
  | windowScale (shiftCnt : UInt8)
  | sackPermitted
  | sack (blocks : List SackBlock)
  | timestamps (tsVal tsEcr : UInt32)
  | unknown (kind : UInt8) (data : List UInt8)
  deriving DecidableEq

/-- RFC 9293 section 3.1. Same fields as the protocol spec's Segment. -/
structure Segment where
  header : Header := {}
  options : List TcpOption := []
  data : List UInt8 := []
  deriving DecidableEq

/-- RFC 9293 section 3.1: decoded sequence field. -/
def Segment.seq (p : Segment) : Seq := p.header.seq
/-- RFC 9293 section 3.1: ACK controls acknowledgment-field validity. -/
def Segment.ack (p : Segment) : Option Seq :=
  if p.header.flags.ack then some p.header.ack else none
/-- RFC 9293 section 3.1: SYN control flag. -/
def Segment.syn (p : Segment) : Bool := p.header.flags.syn
/-- RFC 9293 section 3.1: FIN control flag. -/
def Segment.fin (p : Segment) : Bool := p.header.flags.fin
/-- RFC 9293 section 3.1: RST control flag. -/
def Segment.rst (p : Segment) : Bool := p.header.flags.rst
/-- RFC 9293 section 3.1: PSH control flag. -/
def Segment.psh (p : Segment) : Bool := p.header.flags.psh
/-- RFC 9293 section 3.1: URG controls urgent-field validity. -/
def Segment.urgent (p : Segment) : Option Nat :=
  if p.header.flags.urg then some p.header.urgent.toNat else none
/-- RFC 9293 section 3.1: unsigned receive-window field. -/
def Segment.window (p : Segment) : Nat := p.header.window.toNat

/-- RFC 9293 section 3.1: build a semantic message; the codec fills wire
    fields from the socket pair and computes the checksum. -/
def message (seq : Seq := 0) (ack : Option Seq := none) (syn fin rst psh : Bool := false)
    (urgent : Option Nat := none) (data : List UInt8 := []) (window : Nat := 0)
    (options : List TcpOption := []) : Segment :=
  { header := {
      seq, ack := ack.getD 0, window := UInt16.ofNat window,
      urgent := UInt16.ofNat (urgent.getD 0),
      flags := { syn, fin, rst, psh, ack := ack.isSome, urg := urgent.isSome } },
    options, data }

/-- RFC 9293 section 3.4: SYN precedes text and FIN follows text. -/
def segmentLength (p : Segment) : Nat :=
  p.data.length + (if p.syn then 1 else 0) + (if p.fin then 1 else 0)

/-- RFC 9293 section 3.2: MSS has meaning only on SYN. -/
def Segment.mss (p : Segment) : Option Nat :=
  if p.syn then p.options.findSome? (fun
    | .mss n => some n.toNat
    | _ => none) else none

/-- RFC 7323 section 2.2: ignore Window Scale outside SYN. -/
def Segment.windowScale (p : Segment) : Option Nat :=
  if p.syn then p.options.findSome? (fun
    | .windowScale n => some n.toNat
    | _ => none) else none

/-- RFC 7323 section 3.2: the timestamp pair, if present. -/
def Segment.timestamps (p : Segment) : Option (UInt32 × UInt32) :=
  p.options.findSome? (fun
    | .timestamps v e => some (v, e)
    | _ => none)

/-- RFC 9293 sections 3.1, 3.9.2 and 3.10.7.4: IP and codec metadata.
    Invalid checksums and headers never become messages. Illegal option
    framing can be reported separately, after the checksum passes.
    Return routes are the completed route as interpreted by IP. -/
abbrev Arrival := StackBoundary.Arrival Segment

namespace Arrival
export StackBoundary.Arrival (mk)
abbrev segment (a : Arrival) := StackBoundary.Arrival.segment a
abbrev broadcastDestination (a : Arrival) := StackBoundary.Arrival.broadcastDestination a
abbrev sourceValid (a : Arrival) := StackBoundary.Arrival.sourceValid a
abbrev more (a : Arrival) := StackBoundary.Arrival.more a
abbrev ce (a : Arrival) := StackBoundary.Arrival.ce a
abbrev returnRoute (a : Arrival) := StackBoundary.Arrival.returnRoute a
end Arrival

/-- RFC 9293 section 3.9.2.2: decoded ICMP information, including the
    original type and code for asynchronous reports. IP demultiplexes the
    quoted socket pair; TCP classifies and acts on the error. -/
structure IcmpError where
  ipv6 : Bool
  type : Nat
  code : Nat
  mtu : Option Nat := none
  deriving DecidableEq

/-- Whole milliseconds on the monotone world clock. Fractions used for
SWS configuration are dimensionless; no time or estimator field is Rat. -/
abbrev Tick := Nat

def seconds (n : Nat) : Tick := 1000 * n

/-- RFC 6298 sections 1, 2 and 4: the shared fixed-precision intervals
enclose the exact recurrence. Updates round outwards and the timeout
rounds upwards to a whole millisecond. Independent rounding of the mean
and deviation would not supply this guarantee. -/
structure Rtt where
  estimate : Option RttSpec.Precision.Estimate := none
  rto : Tick := 1000
  granularity : Tick := 1
  ceiling : Option Tick := some 60000

def Rtt.measured (r : Rtt) : Bool := r.estimate.isSome

/-- Mathematical observations for the examples, not stored rationals. -/
def Rtt.srtt (r : Rtt) : Rat :=
  (r.estimate.map (fun e => (e.smoothed.upper : Rat) / RttSpec.Precision.scale)).getD 0

def Rtt.variation (r : Rtt) : Rat :=
  (r.estimate.map (fun e => (e.variation.upper : Rat) / RttSpec.Precision.scale)).getD 0

def Rtt.settings (r : Rtt) : RttSpec.Tcp.Config.Checked :=
  ⟨{ granularity := max 1 r.granularity, initialRto := 1000, minimum := 1000,
     maximum := r.ceiling.map (max 60000) }, by
    dsimp only [RttSpec.Tcp.Config.Valid]
    refine ⟨by omega, by decide, by decide, ?_⟩
    intro cap hc
    cases he : r.ceiling <;> simp [he] at hc
    cases hc
    exact ⟨by omega, by omega⟩⟩

/-- RFC 6298 sections 2.4 and 2.5: one second floor and a cap no lower
than sixty seconds. The same bounds are used by the shared estimator. -/
def boundRto (r : Rtt) (x : Tick) : Tick :=
  match r.ceiling with
  | none => max 1000 x
  | some cap => min (max 60000 cap) (max 1000 x)

def sampleRtt (r : Rtt) (sample : Tick) : Rtt :=
  let estimate := RttSpec.Precision.update r.estimate sample
  { r with estimate := some estimate, rto := RttSpec.Precision.timeout r.settings estimate }

/-- `omega` over `Tick` terms: unfold the abbreviation first. -/
local macro "tomega" : tactic => `(tactic| ((try simp only [Tick] at *) <;> omega))

/-- The earlier definition of `retryDuration`: one call per retry, each
adding the RTO and doubling it within `boundRto`. `retryDuration_eq_old`
proves `retryDuration` equal to it for every input. -/
private def retryDurationRecursive (r : Rtt) : Nat → Tick
  | 0 => 0
  | n + 1 => r.rto + retryDurationRecursive { r with rto := boundRto r (2 * r.rto) } n

/-- RFC 9293 section 3.8.3 and RFC 6298 section 5.5: elapsed milliseconds
for a retry count under the successive timeout backoffs. The value is the
sum of one RTO per retry, each double the last within `boundRto`, as in
`retryDurationRecursive` (equal by `retryDuration_eq_old`). The recursion
stops once the backoff no longer changes the RTO (the ceiling is reached),
or, with no ceiling, once every later RTO is exactly double the last, where
the sum is geometric. Then the work does not grow with the retry count
(`retryDurationWork_le`). This is a change to the engine spec for the work
bound, not to the protocol: the R1 and R2 thresholds of RFC 1122 section
4.2.3.5 (RFC 9293 section 3.8.3) mean what they meant before. -/
def retryDuration (r : Rtt) : Nat → Tick
  | 0 => 0
  | n + 1 =>
    if boundRto r (2 * r.rto) = r.rto then (n + 1) * r.rto
    else if r.ceiling = none ∧ 500 ≤ r.rto then r.rto * (2 ^ (n + 1) - 1)
    else r.rto + retryDuration { r with rto := boundRto r (2 * r.rto) } n

/-- The calls `retryDuration` makes, one unit each. Arithmetic on `Nat`
counts as one unit, as everywhere in the work model. -/
def retryDurationWork (r : Rtt) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    if boundRto r (2 * r.rto) = r.rto then 1
    else if r.ceiling = none ∧ 500 ≤ r.rto then 1
    else 1 + retryDurationWork { r with rto := boundRto r (2 * r.rto) } n

theorem boundRto_rto (r : Rtt) (y x : Tick) : boundRto { r with rto := y } x = boundRto r x := rfl

theorem boundRto_none {r : Rtt} (h : r.ceiling = none) (x : Tick) : boundRto r x = max 1000 x := by
  simp [boundRto, h]

theorem boundRto_some {r : Rtt} {cap : Tick} (h : r.ceiling = some cap) (x : Tick) :
    boundRto r x = min (max 60000 cap) (max 1000 x) := by
  simp [boundRto, h]

theorem retryDurationRecursive_fixed (r : Rtt) (fixed : boundRto r (2 * r.rto) = r.rto) (n : Nat) :
    retryDurationRecursive r n = n * r.rto := by
  induction n with
  | zero => simp [retryDurationRecursive]
  | succ n ih =>
    have e : ({ r with rto := boundRto r (2 * r.rto) } : Rtt) = r := by rw [fixed]
    show r.rto + retryDurationRecursive { r with rto := boundRto r (2 * r.rto) } n = (n + 1) * r.rto
    rw [e, ih, Nat.succ_mul, Nat.add_comm]

theorem retryDurationRecursive_doubling (n : Nat) : ∀ (r : Rtt), r.ceiling = none → 500 ≤ r.rto →
    retryDurationRecursive r n = r.rto * (2 ^ n - 1) := by
  induction n with
  | zero => intro r _ _; simp [retryDurationRecursive]
  | succ n ih =>
    intro r none half
    have b : boundRto r (2 * r.rto) = 2 * r.rto := by
      rw [boundRto_none none]; tomega
    show r.rto + retryDurationRecursive { r with rto := boundRto r (2 * r.rto) } n = r.rto * (2 ^ (n + 1) - 1)
    rw [b, ih { r with rto := 2 * r.rto } none (by show 500 ≤ 2 * r.rto; tomega)]
    show r.rto + 2 * r.rto * (2 ^ n - 1) = r.rto * (2 ^ (n + 1) - 1)
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ n = q + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); tomega⟩
    have h2 : 2 ^ (n + 1) - 1 = 2 * q + 1 := by rw [Nat.pow_succ, hq]; tomega
    rw [h2, hq, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm]
    tomega

theorem retryDuration_eq_old (n : Nat) : ∀ (r : Rtt), retryDuration r n = retryDurationRecursive r n := by
  induction n with
  | zero => intro r; rfl
  | succ n ih =>
    intro r
    unfold retryDuration
    split
    · rename_i fixed; rw [retryDurationRecursive_fixed r fixed]
    · split
      · rename_i h; rw [retryDurationRecursive_doubling _ r h.1 h.2]
      · rw [ih]; rfl

/-- With a ceiling: from an RTO of at least 1000 and a ceiling within
    `2 ^ j` times it, at most `j + 2` calls. -/
theorem retryDurationWork_capped (cap : Tick) (n : Nat) : ∀ (r : Rtt) (j : Nat), r.ceiling = some cap →
    1000 ≤ r.rto → max 60000 cap ≤ 2 ^ j * r.rto → retryDurationWork r n ≤ j + 2 := by
  induction n with
  | zero => intro r j _ _ _; simp [retryDurationWork]
  | succ n ih =>
    intro r j hc low within
    unfold retryDurationWork
    split
    · tomega
    · rename_i moving
      split
      · tomega
      · rw [boundRto_some hc] at moving ⊢
        by_cases over : max 60000 cap ≤ 2 * r.rto
        · -- the next RTO is the ceiling, which is fixed
          have e : min (max 60000 cap) (max 1000 (2 * r.rto)) = max 60000 cap := by tomega
          rw [e]
          cases n with
          | zero => simp [retryDurationWork]
          | succ m =>
            have fix : boundRto { r with rto := max 60000 cap } (2 * max 60000 cap) =
                max 60000 cap := by
              rw [boundRto_rto, boundRto_some hc]; tomega
            unfold retryDurationWork
            simp only [fix, ↓reduceIte]
            tomega
        · have e : min (max 60000 cap) (max 1000 (2 * r.rto)) = 2 * r.rto := by tomega
          rw [e]
          cases j with
          | zero => rw [Nat.pow_zero, Nat.one_mul] at within; tomega
          | succ j =>
            have := ih { r with rto := 2 * r.rto } j hc (by show 1000 ≤ 2 * r.rto; tomega)
              (by show max 60000 cap ≤ 2 ^ j * (2 * r.rto)
                  rw [Nat.pow_succ, Nat.mul_assoc] at within
                  exact within)
            tomega

/-- The work bound. With a ceiling `cap`, at most
    `log2 (max 60000 cap / 1000) + 4` calls: 1000 is the least RTO and
    `max 60000 cap` the largest (`boundRto`), so the RTO reaches the ceiling
    after at most `log2 (max 60000 cap / 1000) + 1` doublings, plus a first
    call that may raise it to 1000, one that may lower it to the ceiling, and
    the call that stops. Without a ceiling, at most 2. -/
theorem retryDurationWork_le (r : Rtt) (n : Nat) :
    retryDurationWork r n ≤ (match r.ceiling with
      | none => 2
      | some cap => Nat.log2 (max 60000 cap / 1000) + 4) := by
  cases n with
  | zero => cases r.ceiling <;> simp [retryDurationWork]
  | succ n =>
    unfold retryDurationWork
    split
    · split <;> tomega
    · split
      · split <;> tomega
      · rename_i _ notDoubling
        cases hc : r.ceiling with
        | none =>
          have b : boundRto r (2 * r.rto) = 1000 := by
            rw [boundRto_none hc]; rw [hc] at notDoubling; simp at notDoubling; tomega
          rw [b]
          cases n with
          | zero => simp [retryDurationWork]
          | succ m =>
            simp [retryDurationWork, boundRto]
        | some cap =>
          simp only
          have low : 1000 ≤ boundRto r (2 * r.rto) := by rw [boundRto_some hc]; tomega
          have lt := Nat.lt_pow_succ_log_self (b := 2) (by decide) (max 60000 cap / 1000)
          rw [← Nat.log2_eq_log_two] at lt
          have within : max 60000 cap ≤ 2 ^ (Nat.log2 (max 60000 cap / 1000) + 1) *
              boundRto r (2 * r.rto) := by
            have m2 := Nat.mul_le_mul_left (2 ^ (Nat.log2 (max 60000 cap / 1000) + 1)) low
            rw [Nat.pow_succ] at lt m2 ⊢
            tomega
          have := retryDurationWork_capped cap n { r with rto := boundRto r (2 * r.rto) } _ hc low within
          rw [hc] at this
          tomega

/-- RFC 7323 section 2.3: the largest window a peer can advertise, 65535 shifted by 14. -/
def largestWindow : Nat := 65535 * 2 ^ 14

/-- Choices the RFCs leave to the implementation, made afresh at every step.
    `ackDelay = some d` delays the ACK of in-order data by d (RFC 9293 section
    3.8.6.3); `none` sends it at once. `illegalOptionReset` resets a
    synchronized connection on an illegal option length instead of discarding
    the segment (section 3.1, MUST-7). The congestion fields pick values RFC
    5681 bounds only from above; `none` takes the bound itself (see `pick`):
    `initialWindow` is IW (section 3.1), `lossThreshold` is ssthresh on a
    timeout or the third duplicate ACK (sections 3.1 and 3.2, "no more than"
    equation (4)), `oneSegment` is cwnd after a timeout ("no more than the loss
    window") or after a lost SYN ("one segment consisting of at most SMSS
    bytes"), `restartWindow` is cwnd after an idle period (section 4.1, "no
    more than RW"), `growth` is the increase on one ACK in slow start ("at
    most SMSS bytes") or on reaching cwnd under byte counting ("up to SMSS
    bytes"), and `slowStartAtThreshold` picks slow start when cwnd equals
    ssthresh ("the sender may use either"). RFC 6298 section 5 requires only
    that a segment is "never retransmitted too early, i.e., less than one RTO
    after the previous transmission of that segment"; rules 5.1 to 5.3 are
    "the RECOMMENDED algorithm". `retransmitDeadline = some d` sets the
    running retransmission timer to d instead of the rule 5.1 to 5.3 value
    when d is at least one RTO after the last transmission of the earliest
    entry (the only one the timer resends) and no earlier than the timer rules
    5.1 to 5.3 would set now (see `finalize`). `clearRtt` takes the MAY of
    RFC 6298 section 5: after the timer has backed off more than once, SRTT
    and RTTVAR are cleared and the next sample initializes them per (2.2). -/
structure Choice where
  ackDelay : Option Tick := none
  illegalOptionReset : Bool := false
  retransmitDeadline : Option Tick := none
  clearRtt : Bool := false
  initialWindow : Option Nat := none
  lossThreshold : Option Nat := none
  oneSegment : Option Nat := none
  restartWindow : Option Nat := none
  growth : Option Nat := none
  slowStartAtThreshold : Bool := false
  closeOk : Bool := false
  keepAliveByte : Option UInt8 := none
  deriving DecidableEq

/-- A value chosen within `[low, high]`; `none` is the bound `high` itself.
    RFC 5681 sets each of these values with "no more than" (or "at most", "up
    to") its bound. The floor `low` is one octet for windows and thresholds:
    a congestion window of zero with nothing in flight would hold queued data
    forever, which RFC 9293 section 3.9.1.2 forbids (MUST-60). -/
def pick (choice : Option Nat) (low high : Nat) : Nat :=
  match choice with
  | none => high
  | some x => min high (max low x)

/-- RFC 5681 sections 2 and 3: congestion state in octets. The initial
    ssthresh is the largest possible advertised window (section 3.1).
    `initial` is the IW this connection chose (section 4.1 uses it in RW),
    `limitedSent` the octets sent by limited transmit in this episode (section
    3.2 steps 1 and 2) and `bytesAcked` the byte counter for congestion
    avoidance (section 3.1). -/
structure Congestion where
  cwnd : Nat := 2 * 536
  ssthresh : Nat := largestWindow
  mss : Nat := 536
  initial : Nat := 2 * 536
  duplicateAcks : Nat := 0
  fastRecovery : Bool := false
  timeoutRecovery : Bool := false
  limitedSent : Nat := 0
  limitedAllowance : Nat := 0
  bytesAcked : Nat := 0

/-- RFC 5681 section 3.1: upper bound for the initial congestion window. -/
def initialWindow (mss : Nat) : Nat :=
  (if mss > 2190 then 2 else if mss > 1095 then 3 else 4) * mss

/-- RFC 5681 section 3.1, equation (4): the bound on ssthresh after a loss. -/
def lossThreshold (flight mss : Nat) : Nat := max (flight / 2) (2 * mss)

/-- RFC 5681 section 3.1: the threshold chosen on a loss, no more than equation (4). -/
def chosenThreshold (choice : Choice) (flight mss : Nat) : Nat :=
  pick choice.lossThreshold 1 (lossThreshold flight mss)

/-- RFC 5681 sections 3.1 and 3.2: an ACK of new data. In fast recovery cwnd
    deflates to ssthresh (section 3.2 step 6). Slow start (cwnd < ssthresh, or
    by choice cwnd = ssthresh) adds at most SMSS, equation (2) by default.
    Congestion avoidance adds equation (3), rounded up to one octet and never
    more than SMSS ("MUST NOT increment cwnd by more than SMSS bytes"), or,
    with byte counting, up to SMSS each time the octets acknowledged reach cwnd. -/
def newAck (c : Congestion) (choice : Choice) (byteCounting : Bool) (bytes : Nat) : Congestion :=
  if bytes = 0 then c else
  let reset := { c with
    duplicateAcks := 0, timeoutRecovery := false, fastRecovery := false, limitedSent := 0, limitedAllowance := 0 }
  if c.fastRecovery then { reset with cwnd := c.ssthresh, bytesAcked := 0 }
  else if c.cwnd < c.ssthresh ∨ (c.cwnd = c.ssthresh ∧ choice.slowStartAtThreshold) then
    { reset with cwnd := c.cwnd + pick choice.growth 0 (min bytes c.mss), bytesAcked := 0 }
  else if byteCounting then
    if c.cwnd ≤ c.bytesAcked + bytes then
      { reset with
        cwnd := c.cwnd + pick choice.growth 0 c.mss,
        bytesAcked := c.bytesAcked + bytes - c.cwnd }
    else { reset with bytesAcked := c.bytesAcked + bytes }
  else { reset with cwnd := c.cwnd + min c.mss (max 1 (c.mss * c.mss / c.cwnd)) }

/-- RFC 5681 section 3.2: duplicate ACKs. The third enters fast recovery with
    ssthresh no more than equation (4), computed over the flight without the
    octets sent by limited transmit (step 2), and cwnd = ssthresh + 3*SMSS
    (step 3). Each further one inflates cwnd by SMSS (step 4). -/
def duplicateAck (c : Congestion) (choice : Choice) (flight : Nat)
    (allowLimited : Bool := true) : Congestion :=
  let count := c.duplicateAcks + 1
  if c.fastRecovery then { c with duplicateAcks := count, cwnd := c.cwnd + c.mss }
  else if count = 3 then
    let threshold := chosenThreshold choice (flight - c.limitedSent) c.mss
    { c with
      duplicateAcks := count, fastRecovery := true, bytesAcked := 0,
      ssthresh := threshold, cwnd := threshold + 3 * c.mss }
  else { c with
    duplicateAcks := count,
    limitedAllowance := c.limitedAllowance + if allowLimited && count ≤ 2 then c.mss else 0 }

/-- RFC 5681 section 3.2 step 1: on the first and second duplicate ACKs, unsent
    data may go out while the flight stays within cwnd plus 2*SMSS; cwnd itself
    does not change. -/
def limitedTransmit (c : Congestion) : Nat :=
  if c.fastRecovery then 0 else c.limitedAllowance

/-- RFC 5681 section 3.1: a timeout sets cwnd to no more than one segment and
    ssthresh to no more than equation (4); repeated timeouts of the same loss
    hold ssthresh constant. -/
def congestionTimeout (c : Congestion) (choice : Choice) (flight : Nat) : Congestion :=
  { c with
    cwnd := pick choice.oneSegment 1 c.mss, fastRecovery := false, duplicateAcks := 0,
    timeoutRecovery := true, limitedSent := 0, limitedAllowance := 0, bytesAcked := 0,
    ssthresh := if c.timeoutRecovery then c.ssthresh else chosenThreshold choice flight c.mss }

/-- RFC 9293 sections 3.3.1 and 3.10.8: one entry of the retransmission queue.
    It keeps what was sent, when it was first sent and when it was last sent
    (RFC 6298 section 5), and counts transmissions for Karn's rule (RFC 6298
    section 3) and for R1 and R2 (section 3.8.3). Retransmissions are rebuilt
    from it with current ACK and window fields. -/
structure Sent where
  start : Int
  syn : Bool := false
  fin : Bool := false
  psh : Bool := false
  data : List UInt8 := []
  firstSentAt : Tick := 0
  sentAt : Tick := 0
  transmissions : Nat := 1
  timeoutSent : Bool := false
  probe : Bool := false
  probeMtu : Option Nat := none
  deriving DecidableEq

/-- RFC 9293 section 3.4: sequence positions a queue entry occupies. -/
def Sent.length (s : Sent) : Nat :=
  s.data.length + (if s.syn then 1 else 0) + (if s.fin then 1 else 0)

/-- RFC 6298 section 3: the segment being timed for an RTT sample. -/
structure Timed where
  start : Int
  stop : Int
  sentAt : Tick
  deriving DecidableEq

/-- RFC 9293 sections 3.3.1, 3.6 and 3.9: connection variables and queues.
    Time is in integer milliseconds; deadline absence means that timer is off.
    The retransmission queue covers the interval from sndUna to sndNext.
    Unsent text and FIN are separately queued so CLOSE never passes SEND.
    The buffer, algorithm and feature fields are settings (see `ValidConfig`): `mmsR` is
    MMS_R from the IP layer (section 3.7.1), `sendFraction` is Fs (section
    3.8.6.2.1), `receiveFraction` is Fr (section 3.8.6.2.2), `byteCounting`
    picks the RECOMMENDED byte counting over equation (3) (RFC 5681 section
    3.1), `timerSlack` is how late after its deadline the engine services
    a timer (`TimersOnTime`), and `sentCapacity` is how many entries the
    retransmission queue holds (section 3.8.1 retransmits from it, and
    section 3.10.7.4 keeps each segment there until it is acknowledged). A
    send that needs a new entry waits while the queue is full (`mayDispatch`,
    `finReady`); a zero-window probe always has a place, since the persist
    timer runs only with nothing outstanding (`persisting_empty`); and a
    retransmission that cannot split its entry resends part of it and keeps
    the entry whole (`retransmitHead`). So the queue never holds more than
    `sentCapacity` entries (`run_wf`), and a full queue still takes an
    acknowledgment (`full_queue_takes_ack`). -/
structure Tcb where
  state : State := .closed
  passive : Bool := false
  iss : Int := 0
  synRetransmitted : Bool := false
  sndUna : Int := 0
  sndNext : Int := 0
  sndWindow : Nat := 0
  scaling : Bool := false
  scaleEnabled : Bool := true
  sendScale : Nat := 0
  receiveScale : Nat := 0
  sndWl1 : Int := 0
  sndWl2 : Int := 0
  maxWindow : Nat := 0
  maxRcvRight : Int := 0
  peerMss : Option Nat := none
  sndUp : Option Int := none
  rcvNext : Int := 0
  rcvWindow : Nat := 65535
  rcvUp : Option Int := none
  unsent : List UInt8 := []
  outstanding : List Sent := []
  held : List (Int × UInt8) := []
  heldFin : Option Int := none
  ready : List UInt8 := []
  delivered : Nat := 0
  finSeq : Option Int := none
  peerFin : Bool := false
  endSent : Bool := false
  closeQueued : Bool := false
  retainedSyn : Option Segment := none
  now : Tick := 0
  lastSentAt : Tick := 0
  userDeadline : Option Tick := none
  applicationDeadline : Option Tick := none
  retransmitAt : Option Tick := none
  timeWaitUntil : Option Tick := none
  pendingUntil : Option Tick := none
  probeAt : Option Tick := none
  probeInterval : Tick := 1000
  overrideAt : Option Tick := none
  ackDue : Option Tick := none
  unackedBytes : Nat := 0
  unackedSegments : Nat := 0
  timing : Option Timed := none
  challengeStart : Tick := 0
  challengeCount : Nat := 0
  rtt : Rtt := {}
  congestion : Congestion := {}
  nagle : Bool := true
  overrideTimeout : Tick := 200
  r1 : Nat := 3
  r2 : Option Tick := some 300000
  r2Syn : Tick := 300000
  reportDelivery : Bool := true
  challengeLimit : Nat := 10
  challengeInterval : Tick := 5000
  offeredScale : Nat := 7
  sendCapacity : Nat := 65535
  sentCapacity : Nat := 1024
  receiveCapacity : Nat := 65535
  localMss : Nat := 1460
  mmsR : Nat := 1480
  byteCounting : Bool := false
  sendFraction : Rat := 1 / 2
  receiveFraction : Rat := 1 / 2
  timerSlack : Tick := 100
  initialRto : Tick := 1000
  holdWindow : Bool := false
  ipv6 : Bool := false
  pathMtu : Nat := 1500
  ipOptionOctets : Option (List Nat) → Nat := fun _ => 0
  timestampsEnabled : Bool := true
  timestampsActive : Bool := false
  tsRecent : Option (UInt32 × Tick) := none
  lastPeerTimestamp : Option UInt32 := none
  lastAckSent : Int := 0
  tsOffset : UInt32 := 0
  tsHistory : List (UInt32 × Tick × Int) := []
  tsLastSent : UInt32 := 0
  tsClockStart : Int := 0
  ecnEnabled : Bool := true
  ackMitigation : Bool := false
  ecnActive : Bool := false
  echoCe : Bool := false
  cwrPending : Bool := false
  congestionEnd : Int := 0
  ecnBlockedUntil : Option Tick := none
  sackEnabled : Bool := true
  sackPeer : Bool := false
  sackReported : Bool := false
  sackHistory : List (Int × Int) := []
  sackTrigger : Option Int := none
  peerSacks : List (Int × Int) := []
  diffserv : UInt8 := 0
  ttl : UInt8 := 64
  sourceRoute : Option (List Nat) := none
  routeFromUser : Bool := false
  reportErrors : Bool := true
  quietUntil : Option Tick := none
  batchPending : Bool := false
  deferredSegments : List Segment := []
  keepAlive : Bool := false
  keepIdle : Tick := 7200000
  keepInterval : Tick := 75000
  keepLimit : Nat := 9
  keepProbes : Nat := 0
  lastReceived : Tick := 0
  keepAt : Option Tick := none

/-- RFC 9293 sections 3.7.1 and 3.9.2.1: IP reports the actual option or
    extension-header cost for the selected route. TCP option cost is derived
    from the options it emits, not supplied as a free configuration value. -/
def Tcb.ipOptionBytes (t : Tcb) : Nat := t.ipOptionOctets t.sourceRoute

/-- RFC 9293 sections 3.9.1 and 3.10: responses to application calls.
    `unspecified` is "error: remote socket unspecified" (section 3.10.2);
    `badRemote` rejects an OPEN to a broadcast or multicast remote address
    (section 3.9.1.1, MUST-46). -/
inductive Error
  | nonexistent | exists | closing | resources | refused | reset | timeout | invalid
  | unspecified | badRemote
  deriving DecidableEq

/-- RFC 9293 sections 3.9 and 3.10: wire output and engine application events.
    A reset or error applies to every outstanding call; flush clears all queues.
    `urgent n` reports urgent data with n octets of it still unread (MUST-32,
    MUST-33). `deliveryProblem` is the R1 report to the application (SHLD-9);
    `negativeAdvice` is the R1 advice to the IP layer (section 3.8.3 (b)). -/
inductive Effect
  | segment (p : Segment)
  | request
  | established
  | urgent (remaining : Nat)
  | endOfStream
  | reset
  | closed
  | error (reason : Error)
  | ok
  | deliveryProblem
  | negativeAdvice
  | icmpReport (error : IcmpError)
  | pathDiscovery
  | status (state : State) (sendQueued receiveQueued : Nat)
  | scaleClamped (received : Nat)
  | pathAck (ack : Seq)
  deriving DecidableEq

/-- RFC 9293 sections 3.9 and 3.10: application, wire and clock events.
    Writes transfer the shared owned range, with TCP urgent metadata separate.
    Dispatch selects how many queued octets to send. `consumed n`: the
    application read the first `n` octets of the ready text where they lie
    and took them (RFC 9293 section 3.9.1.3); delivery tells the end of the
    stream once all of it is taken. Request carries
    the retained SYN and how long application admission may take. ActiveOpen from LISTEN is the OPEN of section 3.10.1
    with a remote socket; `broadcastRemote` is the IP layer's report that the
    remote address is broadcast or multicast (MUST-46). SetNagle is the
    per-connection switch of MUST-17. SetThresholds sets R1 and R2 (MUST-21);
    `none` is an infinite R2. Poll services due timers; the time of every
    event is given beside it (`step`). -/
inductive Event
  | activeOpen (iss : Int) (broadcastRemote : Bool)
  | passiveOpen
  | request (syn : Arrival) (wait : Tick)
  | accept (iss : Int)
  | reject
  | write (span : ByteStream.Service.Range) (urgent : Bool)
  | consumed (count : Nat)
  | deliver
  | close
  | reset
  | segment (p : Arrival) (iss : Int)
  /-- End the current reception batch when the source has no more
      arrivals TCP can take, releasing the output it already holds. -/
  | finishBatch
  | dispatch (count : Nat)
  | poll
  | setNagle (on : Bool)
  | setThresholds (r1 : Nat) (r2 : Option Tick)
  | setSynTimeout (seconds : Tick)
  | setUserTimeout (seconds : Tick)
  | holdWindow (on : Bool)
  | setKeepAlive (on : Bool) (idle interval : Tick) (limit : Nat)
  | setReports (on : Bool)
  | setDiffserv (value : UInt8)
  | setTtl (value : UInt8)
  | setSourceRoute (route : List Nat)
  | status
  | urgentStatus
  | icmp (error : IcmpError)
  | pathMtu (mtu : Nat)
  | probePath (mtu : Nat)
  | illegalOptions
  | recover
  deriving DecidableEq

/-- RFC 9293 section 3.8.6.3 (MUST-40): a delayed ACK waits less than half a
    second, including the engine's configured timer slack. The congestion
    choices are within their bounds by construction (`pick`). -/
def Allowed (t : Tcb) (c : Choice) : Prop :=
  ∀ d, c.ackDelay = some d → 0 < d ∧ d + t.timerSlack < 500

/-- Settings within the ranges the RFCs give them. RFC 9293 section 3.8.3:
    R1 is at least 3 retransmissions (SHLD-10), R2 at least 100 seconds
    (SHLD-11) and, for a SYN, at least 3 minutes (MUST-23); R2 exceeds R1,
    converted using the current RTO and subsequent backoffs. Section
    3.8.6.2.1: the override timeout is 0.1 to 1.0 seconds. RFC 5961 section 7:
    the challenge ACK limit and interval are positive. RFC 7323 section 2.3:
    the scale is at most 14. Section 3.7.1: the MSS fits the option field.
    RFC 6298 sections 2.4 and 2.5: the RTO is at least one second and a cap,
    if used, at least 60 seconds. The path MTU leaves room for the headers, so
    the MMS_S term of Eff.snd.MSS exceeds the option bytes (section 3.7.1);
    `negotiate` also accounts for actual option space. The MSS sent is at
    most MMS_R - 20 (section 3.7.1, MUST-67). Fs and Fr are fractions (sections
    3.8.6.2.1 and 3.8.6.2.2). The timer slack leaves part of the half second
    of MUST-40 for the delayed ACK itself. The path MTU fits 32 bits, as the
    engine's `valid` requires. The DSCP is six bits (RFC 2474 section 3). -/
def ValidConfig (t : Tcb) : Prop :=
  3 ≤ t.r1 ∧ (∀ r2, t.r2 = some r2 → 100000 ≤ r2 ∧ retryDuration t.rtt t.r1 < r2) ∧
  180000 ≤ t.r2Syn ∧ retryDuration t.rtt t.r1 < t.r2Syn ∧
  100 ≤ t.overrideTimeout ∧ t.overrideTimeout ≤ 1000 ∧
  0 < t.challengeLimit ∧ 0 < t.challengeInterval ∧
  t.offeredScale ≤ 14 ∧ 0 < t.localMss ∧ t.localMss ≤ 65535 ∧ t.localMss + 20 ≤ t.mmsR ∧
  0 < t.sendFraction ∧ t.sendFraction ≤ 1 ∧ 0 < t.receiveFraction ∧ t.receiveFraction ≤ 1 ∧
  0 ≤ t.timerSlack ∧ t.timerSlack < 500 ∧
  t.ipOptionBytes + 60 < t.pathMtu ∧
  t.rtt.granularity > 0 ∧ t.initialRto ≥ 1000 ∧ t.rtt.rto ≥ 1000 ∧
  t.rtt.ceiling.all (fun cap => decide (60000 ≤ cap))
  ∧ 0 < t.keepIdle ∧ 0 < t.keepInterval ∧ 2 ≤ t.keepLimit
  ∧ 0 < t.sentCapacity ∧ t.pathMtu < 2 ^ 32 ∧ t.diffserv.toNat < 64

/-- RFC 9293 sections 3.3.2 and 3.10.7.4: states with sequence validation. -/
def synchronized : State → Bool
  | .synReceived | .established | .finWaitOne | .finWaitTwo | .closeWait
  | .closing | .lastAck | .timeWait => true
  | _ => false

/-- RFC 9293 section 3.10.2: states accepting new application text. -/
def writable : State → Bool
  | .synSent | .synReceived | .established | .closeWait => true
  | _ => false

/-- RFC 9293 section 3.10.7.4: only these states accept new peer text. -/
def readable : State → Bool
  | .established | .finWaitOne | .finWaitTwo => true
  | _ => false

/-- RFC 9293 section 3.10.7.4: the half-open interval of acceptable positions. -/
abbrev inWindow (next : Int) (window : Nat) (position : Int) : Prop :=
  next ≤ position ∧ position < next + (window : Int)

/-- RFC 7323 section 2.4, rule 1: "The receiver MUST honor, as in window, any
    segment that would have been in window for any <ACK> sent by the receiver."
    The window honored on arrival reaches the largest right edge any ACK sent
    (`maxRcvRight`), even after RCV.WND shrank. `acceptable`, the passive
    SYN-RECEIVED SYN check of `receiveSynchronized`, `retainText`,
    `receiveText` and the FIN tests read it. RFC 9293 section 3.10.7.4's
    fourth check has no window condition: a SYN that survives the first
    check's trimming returns a passive SYN-RECEIVED connection to LISTEN.
    The RST check of `receiveSynchronized` keeps
    RCV.WND: RFC 5961 section 3.2 and RFC 9293 section 3.10.7.4, second
    check, separately validate resets against the current receive window.
    Both specs use `TcpProtoSpec.rstInCurrentWindow` for that check;
    segment acceptability alone does not authorize a reset or challenge. -/
def honoredWindow (t : Tcb) : Nat := max t.rcvWindow (t.maxRcvRight - t.rcvNext).toNat

/-- RFC 9293 section 3.10.7.4, table six: all four segment acceptability cases,
    over the honored window (RFC 7323 section 2.4). -/
abbrev acceptable (t : Tcb) (p : Segment) : Prop :=
  let pos := liftSeq t.rcvNext p.seq
  let window := honoredWindow t
  if segmentLength p = 0 then
    if window = 0 then pos = t.rcvNext else inWindow t.rcvNext window pos
  else window > 0 ∧
    (inWindow t.rcvNext window pos ∨
     inWindow t.rcvNext window (pos + segmentLength p - 1))

/-- RFC 9293 section 3.9.2.3: endpoint and address validation after decoding. -/
def validEnvelope (a : Arrival) : Bool :=
  !(a.segment.syn && a.broadcastDestination) &&
    !(a.segment.syn && !a.sourceValid)

/-- RFC 9293 sections 3.5.2 and 3.10.7.1: never answer RST with RST. -/
def resetReply (p : Segment) : List Effect :=
  if p.rst then [] else
  match p.ack with
  | some ack => [.segment (message (seq := ack) (rst := true)
      (options := p.timestamps.toList.map (fun ts => .timestamps 0 ts.1)))]
  | none => [.segment (message (seq := wireSeq 0)
      (ack := some (wireSeq (p.seq.toNat + segmentLength p))) (rst := true)
      (options := p.timestamps.toList.map (fun ts => .timestamps 0 ts.1)))]

/-- RFC 7323 section 2.3: the receive window as sent, right-shifted, within sixteen bits. -/
def advertised (t : Tcb) : Nat := min 65535 (t.rcvWindow / 2 ^ t.receiveScale)

/-- RFC 7323 section 2.3: the largest receive window this connection can advertise.
    With a shift of at most 14 it is below 2^30, as the old/new test needs. -/
def windowCap (t : Tcb) : Nat := 65535 * 2 ^ t.receiveScale

/-- RFC 7323 sections 4.1 and 5.4: a millisecond timestamp clock with a
    connection offset; modulo projection preserves wrapping. -/
def timestamp (t : Tcb) : UInt32 := wireSeq ((t.now : Int) + t.tsOffset.toNat)

/-- RFC 7323 sections 5.2 and 5.5: timestamps use serial order, and
    TS.Recent is invalid after twenty four days without an update. -/
def recentValid (t : Tcb) : Bool :=
  t.tsRecent.any (fun r => decide (t.now - r.2 ≤ seconds (24 * 24 * 60 * 60)))

/-- RFC 7323 section 5.2: timestamp serial comparison, the protocol spec's
    modular order (the shared serial classification). -/
def olderTimestamp (a b : UInt32) : Bool := TcpProtoSpec.lt32 a b

/-- RFC 7323 sections 3.2 and 5.3: RST bypasses PAWS; missing expected
    timestamps are discarded without aborting. PAWS precedes sequence tests. -/
def missingTimestamp (t : Tcb) (p : Segment) : Bool :=
  t.timestampsActive && !p.rst && p.timestamps.isNone

/-- RFC 7323 section 5.3: reject a stale non-RST timestamp. -/
def pawsReject (t : Tcb) (p : Segment) : Bool :=
  t.timestampsActive && !p.rst && recentValid t &&
    p.timestamps.any (fun ts => t.tsRecent.any (fun r => olderTimestamp ts.1 r.1))

/-- RFC 7323 sections 4.3 and 5.3: update only on arrival, never again when
    buffered text is drained; RST timestamps never update connection state. -/
def updateRecent (t : Tcb) (p : Segment) : Tcb :=
  match p.timestamps with
  | some ts =>
    if t.timestampsActive && !p.rst && decide (liftSeq t.rcvNext p.seq ≤ t.lastAckSent) &&
        (!recentValid t || t.tsRecent.any (fun r => ts.1 == r.1 || olderTimestamp r.1 ts.1)) then
      { t with tsRecent := some (ts.1, t.now), lastPeerTimestamp := some ts.1 }
    else if t.timestampsActive && !p.rst then { t with lastPeerTimestamp := some ts.1 } else t
  | none => t

/-- RFC 2018 sections 3 to 5: normalize contiguous and overlapping ranges
    before deciding whether a SACK conveys any new information. -/
def mergeBlocks (blocks : List (Int × Int)) : List (Int × Int) :=
  let sorted := blocks.mergeSort (fun a b => a.1 ≤ b.1)
  (sorted.foldl (fun acc e => match acc with
    | [] => [e]
    | (lo, hi) :: rest =>
      if e.1 ≤ hi then (lo, max hi e.2) :: rest else e :: acc)
    ([] : List (Int × Int))).reverse

/-- RFC 2018 section 4: maximal ranges of retained text. -/
def heldBlocks (t : Tcb) : List (Int × Int) := mergeBlocks (t.held.map (fun e => (e.1, e.1 + 1)))

/-- RFC 2018 section 4: the triggering block first unless the cumulative
    ACK advanced; then repeat recent blocks, fill remaining space, and never
    report discarded data. This receiver retains all reported text. -/
def reportBlocks (t : Tcb) (withData : Bool := false) : List (Int × Int) :=
  if !t.sackPeer then [] else
  let blocks := heldBlocks t
  let first := t.sackTrigger.toList.flatMap (fun pos =>
    (blocks.find? (fun b => b.1 ≤ pos && pos < b.2)).toList)
  let recent := t.sackHistory.filterMap (fun old =>
    blocks.find? (fun b => b.1 ≤ old.1 && old.2 ≤ b.2))
  let headerBudget := t.pathMtu - (if t.ipv6 then 60 else 40) - t.ipOptionBytes -
    (if t.timestampsActive then 12 else 0)
  let budget := if withData then min headerBudget (t.congestion.mss - 1) else headerBudget
  let count := min ((budget - 4) / 8) (if t.timestampsActive then 3 else 4)
  (first ++ recent ++ blocks).eraseDups.take count

/-- RFC 9293 section 3.7.1: actual option overhead bounds each text segment.
    SACK is present on all ACKs with a gap, including piggybacked ACKs. -/
def payloadLimit (t : Tcb) : Nat :=
  let sacks := reportBlocks t true
  t.congestion.mss - (if sacks.isEmpty then 0 else 4 + 8 * sacks.length)

/-- RFC 9293 section 3.10.7.4: every ordinary ACK names SND.NXT and RCV.NXT. -/
def acknowledgment (t : Tcb) : Effect :=
  .segment (message (seq := wireSeq t.sndNext)
    (ack := some (wireSeq t.rcvNext)) (window := advertised t))

/-- RFC 9293 section 3.8.5 (MUST-62): URG marks the segments that start before
    the urgent pointer, which points at the octet after the urgent data. The
    field is the pointer's offset from the segment's sequence number; a pointer
    further than sixteen bits can reach is sent as far as the field reaches,
    and later segments carry the rest (MUST-31). -/
def urgentField (t : Tcb) (start : Int) : Option Nat :=
  t.sndUp.bind (fun up => if start < up then some (min 65535 (up - start).toNat) else none)

/-- RFC 9293 sections 3.8 and 3.10.7.4: a queue entry as sent now. Once
    synchronized, every segment carries the current ACK and window ("all
    segments must carry current acknowledgment information"), so the right
    edge a retransmission advertises never moves left (SHLD-14). A SYN's window
    is never scaled (RFC 7323 section 2.2). A SYN carries the MSS option
    (MUST-14), and Window Scale in an initial SYN or in reply to a SYN that
    offered it (RFC 7323 sections 2.2 and 2.3). -/
def render (t : Tcb) (s : Sent) : Segment :=
  message (seq := wireSeq s.start) (syn := s.syn) (fin := s.fin) (psh := s.psh)
    (data := s.data)
    (ack := if t.state = .synSent then none else some (wireSeq t.rcvNext))
    (window := if s.syn then min 65535 t.rcvWindow else advertised t)
    (urgent := if s.syn then none else urgentField t s.start)
    (options := if s.syn then [.mss (UInt16.ofNat t.localMss)] ++
      (if t.scaleEnabled ∧ (t.state = .synSent ∨ t.scaling) then [.windowScale (UInt8.ofNat t.offeredScale)]
       else []) else [])

/-- RFC 9293 section 3.2.1 and RFC 7323 section 2.3: SYN windows are never scaled. -/
def offeredWindow (t : Tcb) (p : Segment) : Nat :=
  p.window * 2 ^ (if p.syn then 0 else min 14 t.sendScale)

/-- RFC 9293 sections 3.5.3, 3.10.5 and 3.10.8: termination flushes all pending work. -/
def flush (t : Tcb) (state : State := .closed) : Tcb :=
  { t with
    state, unsent := [], outstanding := [], held := [], heldFin := none, ready := [],
    retainedSyn := none, closeQueued := false, finSeq := none,
    peerFin := false, endSent := false, sndUp := none, rcvUp := none,
    userDeadline := none, applicationDeadline := none, retransmitAt := none, timeWaitUntil := none,
    pendingUntil := none, probeAt := none, overrideAt := none, ackDue := none,
    unackedBytes := 0, unackedSegments := 0, timing := none,
    deferredSegments := [], batchPending := false, keepAt := none, keepProbes := 0,
    scaling := false, sendScale := 0, receiveScale := 0, timestampsActive := false,
    tsRecent := none, tsHistory := [], peerSacks := [], sackHistory := [], sackPeer := false,
    sackReported := false,
    echoCe := false, cwrPending := false, ecnActive := false, ecnBlockedUntil := none }

/-- RFC 9293 section 3.10.7.4, second and fourth steps, SYN-RECEIVED: a
    passive connection returns to LISTEN, "The user need not be informed",
    and "the retransmission queue should be flushed". Only the incarnation
    goes: its retransmission queue, the peer's retained SYN, and the timers
    and delayed ACK tied to it. The user's calls stay as they are: SEND data
    not yet sent and a CLOSE queued behind it stay queued (section 3.10.2
    lets LISTEN queue SEND data, and it goes out once a later connection is
    ESTABLISHED), and queued RECEIVEs stay queued. In SYN-RECEIVED no peer
    text has been accepted and our FIN has not been sent (it would have
    entered FIN-WAIT-1), so no other queue holds anything of this
    incarnation. The send urgent pointer of queued urgent data stays, and
    the next SYN moves it with the queued data into the new sequence space
    (`startSyn`). -/
def returnToListen (t : Tcb) : Tcb :=
  { t with
    state := .listen, outstanding := [], held := [], heldFin := none, retainedSyn := none,
    deferredSegments := [], keepAt := none, keepProbes := 0,
    finSeq := none, rcvUp := none,
    userDeadline := none, retransmitAt := none, timeWaitUntil := none,
    pendingUntil := none, probeAt := none, overrideAt := none, ackDue := none,
    unackedBytes := 0, unackedSegments := 0, timing := none,
    scaling := false, sendScale := 0, receiveScale := 0, timestampsActive := false,
    tsRecent := none, tsHistory := [], peerSacks := [], sackHistory := [], sackPeer := false,
    sackReported := false,
    echoCe := false, cwrPending := false, ecnActive := false, ecnBlockedUntil := none }

/-- RFC 9293 sections 3.6 (MUST-13), 3.3.1 and 3.10.8: TIME-WAIT holds the
    incarnation for twice MSL, two minutes each, and turns the other timers off. -/
def enterTimeWait (t : Tcb) : Tcb :=
  { t with
    state := .timeWait, timeWaitUntil := some (t.now + seconds 240),
    retransmitAt := none, userDeadline := none, probeAt := none, overrideAt := none,
    ackDue := none }

/-- RFC 9293 sections 3.10.1 and 3.10.7.2: the initial SYN or SYN-ACK consumes
    one position and is timed for an RTT sample (RFC 6298 section 3). An active
    open offers the whole receive buffer that its scale can advertise.
    The SYN starts a new incarnation, so nothing an earlier one in this TCB
    learned carries over: RTO is the configured initial value with SRTT and RTTVAR unset (RFC
    6298 section 2.1), ssthresh is the largest possible window and no loss
    or recovery is in progress (RFC 5681 section 3.1), and no SYN of this
    connection has been retransmitted (RFC 6298 rule 5.7). The send MSS, cwnd
    and IW are those `negotiate` sets from the peer's SYN (passive open); an
    active open sets them again on the SYN,ACK, and sends no text before.
    SEND data queued before the SYN (in LISTEN, section 3.10.2) follows the
    SYN, so a send urgent pointer into it keeps its offset from SND.NXT. -/
def startSyn (t : Tcb) (iss : Int) (passive : Bool) : Tcb × List Effect :=
  let s : Sent := { start := iss, syn := true, firstSentAt := t.now, sentAt := t.now }
  let u := { t with
    state := if passive then .synReceived else .synSent, passive,
    rcvWindow := if t.holdWindow then 0 else if passive then t.rcvWindow
      else min t.receiveCapacity (65535 * 2 ^ (if t.scaleEnabled then min 14 t.offeredScale else 0)),
    receiveScale := if passive then t.receiveScale else 0,
    sendScale := if passive then t.sendScale else 0,
    scaling := passive && t.scaling,
    timestampsActive := passive && t.timestampsActive,
    tsRecent := if passive then t.tsRecent else none,
    tsHistory := [], ecnActive := passive && t.ecnActive,
    echoCe := false, cwrPending := false, congestionEnd := iss,
    lastAckSent := if passive then t.rcvNext else 0,
    maxRcvRight := if passive then t.rcvNext else 0,
    sndWl2 := if passive then t.sndWl2 else 0,
    sndWl1 := if passive then t.sndWl1 else 0,
    peerMss := if passive then t.peerMss else none,
    sndWindow := if passive then t.sndWindow else 0,
    maxWindow := if passive then t.maxWindow else 0,
    rcvNext := if passive then t.rcvNext else 0,
    sackPeer := passive && t.sackPeer, sackReported := false, peerSacks := [], sackHistory := [],
    sackTrigger := none,
    iss, sndUna := iss, sndNext := iss + 1, outstanding := [s], lastSentAt := t.now,
    timing := some ⟨iss, iss + 1, t.now⟩, synRetransmitted := false,
    sndUp := t.sndUp.map (fun up => up - t.sndNext + (iss + 1)),
    rtt := { t.rtt with estimate := none, rto := t.initialRto },
    congestion := { t.congestion with
      ssthresh := largestWindow, duplicateAcks := 0, fastRecovery := false,
      timeoutRecovery := false, limitedSent := 0, limitedAllowance := 0, bytesAcked := 0 } }
  (u, [.pathDiscovery, .segment (render u s)])

/-- RFC 9293 section 3.7.1: default peer MSS is family dependent and excludes headers. -/
def effectiveMss (peer : Option Nat) (ipv6 : Bool) (pathMtu ipOptions tcpOptions : Nat) : Nat :=
  min (peer.getD (if ipv6 then 1220 else 536))
    (pathMtu - (if ipv6 then 60 else 40)) - ipOptions - tcpOptions

/-- RFC 9293 sections 3.2 and 3.7.1 and RFC 7323 section 2.3: negotiate a send
    MSS and the window shifts once, from SYN options. Both shifts are zero
    unless the peer's SYN offered Window Scale; a shift above 14 is used as 14.
    SendMSS is the MSS option received, whatever its value, and the default
    only when the SYN carried no MSS option (MUST-15). A SendMSS (the
    peer's, zero included, or the default) no larger than the option bytes
    leaves Eff.snd.MSS at zero: MUST-16 then admits no text
    segment, so text stays queued and the FIN waits behind it (section 3.10.4)
    until ABORT or a reset; IW and cwnd are zero, and MUST-60
    has no send to require (`zero_mss_sends_no_text`). The RFC gives the
    effective send MSS no floor. The receive window is capped
    at what the shift can advertise. RFC 5681 section 3.1: IW is chosen no
    larger than the bound for this SMSS. -/
def negotiate (t : Tcb) (c : Choice) (p : Segment) : Tcb :=
  let timestampsActive := t.timestampsEnabled && p.timestamps.isSome
  let mss := effectiveMss p.mss t.ipv6 t.pathMtu t.ipOptionBytes
    (if timestampsActive then 12 else 0)
  let scaling := t.scaleEnabled && p.windowScale.isSome
  let receiveScale := if scaling then min 14 t.offeredScale else 0
  let iw := pick c.initialWindow 1 (initialWindow mss)
  { t with
    scaling, receiveScale, peerMss := p.mss, timestampsActive,
    tsRecent := p.timestamps.map (fun ts => (ts.1, t.now)),
    lastPeerTimestamp := p.timestamps.map (·.1),
    ecnActive := t.ecnEnabled && p.header.flags.ece &&
      (if p.ack.isSome then !p.header.flags.cwr else p.header.flags.cwr),
    sackPeer := t.sackEnabled && p.options.contains .sackPermitted,
    sendScale := if scaling then min 14 (p.windowScale.getD 0) else 0,
    rcvWindow := if t.holdWindow then 0 else min t.receiveCapacity (65535 * 2 ^ receiveScale),
    congestion := { t.congestion with mss, cwnd := iw, initial := iw } }

/-- RFC 9293 section 3.10.7.4: discard duplicate overlap and retain old bytes on conflict.
    Admission (inside the window, within reassembly capacity) is TCP's own;
    keeping the first copy at a sequence position is the shared
    `ByteStream.Held.retain`. -/
def retainByte (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) : List (Int × UInt8) :=
  if inWindow next window position ∧ held.length < capacity then
    ByteStream.Held.retain Prod.fst held (position, byte)
  else held

/-- RFC 9293 sections 3.8 and 3.10.7.4 (SHLD-31): bounded reassembly holds
    in-window text, including text above a gap, for later processing. -/
def retainText (t : Tcb) (p : Segment) : List (Int × UInt8) :=
  p.data.zipIdx.foldl (fun held entry =>
    if t.heldFin.any (fun f => decide (f ≤ liftSeq t.rcvNext p.seq +
      (if p.syn then 1 else 0) + entry.2)) then held else
    retainByte t.rcvNext (honoredWindow t) (t.receiveCapacity - t.ready.length) held
      (liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + entry.2) entry.1) t.held

/-- RFC 9293 section 3.10.7.4: drain only contiguous text, removing each position once. -/
def drain : Nat → Int → List (Int × UInt8) → List UInt8 × Int × List (Int × UInt8)
  | 0, next, held => ([], next, held)
  | fuel + 1, next, held =>
    match held.find? (fun e => e.1 == next) with
    | none => ([], next, held)
    | some entry =>
      let (bytes, after, rest) := drain fuel (next + 1) (held.filter (fun e => e.1 != next))
      (entry.2 :: bytes, after, rest)

/-- RFC 9293 section 3.8.6.3 and RFC 5681 section 4.2: how soon a received
    segment must be acknowledged. -/
inductive AckNeed
  | none | delayable | immediate
  deriving DecidableEq

/-- RFC 9293 section 3.8.6.3: the more urgent of two ACK needs. -/
def AckNeed.join : AckNeed → AckNeed → AckNeed
  | .immediate, _ => .immediate
  | _, .immediate => .immediate
  | .delayable, _ => .delayable
  | _, .delayable => .delayable
  | .none, .none => .none

/-- RFC 9293 section 3.10.7.4, seventh step: ACK text only after taking
    responsibility for it; RCV.NXT plus RCV.WND does not move left. RFC 5681
    section 4.2 and RFC 9293 section 3.8.6.3: a segment that is out of order,
    above a gap or fills a gap is acknowledged at once, and so is every second
    full-sized segment (2*RMSS octets, SHLD-19); other in-order text may wait.
    The full-sized segment count stops at 2: section 3.8.6.3 asks only
    whether two have arrived since the last ACK, and the count is otherwise
    unbounded while a batch holds its ACKs. -/
def receiveText (t : Tcb) (p : Segment) : Tcb × AckNeed :=
  if !readable t.state || p.data.isEmpty then (t, .none) else
  if honoredWindow t = 0 then (t, .immediate) else
  let start := liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0)
  let held := retainText t p
  let drained := drain (min held.length ((t.heldFin.getD
    (t.rcvNext + held.length) - t.rcvNext).toNat)) t.rcvNext held
  let bytes := drained.1
  let rest := drained.2.2
  let u := { t with
    held := rest, ready := t.ready ++ bytes, rcvNext := drained.2.1,
    rcvWindow := t.rcvWindow - bytes.length, unackedBytes := t.unackedBytes + bytes.length,
    unackedSegments := t.unackedSegments +
      if t.localMss ≤ p.data.length ∧ t.unackedSegments < 2 then 1 else 0,
    sackTrigger := if bytes.isEmpty then some start else none }
  let need := if start ≠ t.rcvNext ∨ ¬t.held.isEmpty ∨ ¬rest.isEmpty then AckNeed.immediate
    else if 2 * t.localMss ≤ u.unackedBytes ∨ 2 ≤ u.unackedSegments then .immediate else .delayable
  (u, need)

/-- RFC 9293 section 3.10.7.4, eighth step: taking the peer's FIN advances
    RCV.NXT over it; ESTABLISHED goes to CLOSE-WAIT, FIN-WAIT-1 to CLOSING and
    FIN-WAIT-2 to TIME-WAIT, which starts its 2*MSL timer. -/
def settleFin (u : Tcb) : Tcb := if u.state = .timeWait then enterTimeWait u else u

/-- RFC 9293 section 3.10.7.4, eighth step: the peer's FIN taken in sequence. -/
def takeFin (t : Tcb) : Tcb :=
  settleFin { t with
    peerFin := true, heldFin := none, rcvNext := t.rcvNext + 1,
    rcvWindow := t.rcvWindow - 1,
    state := match t.state with
      | .established => .closeWait
      | .finWaitOne => .closing
      | .finWaitTwo => .timeWait
      | state => state }

/-- RFC 9293 section 3.10.7.4, eighth step: the FIN is processed in sequence,
    after ACK and text. A FIN above a gap is held for later processing with
    its segment (SHLD-31) and taken once the gap fills. Taking the FIN signals
    "connection closing" (end of stream) at once when no text waits for the
    user, and after that text otherwise; the FIN is acknowledged at once. -/
def receiveFin (t : Tcb) (p : Segment) : Tcb × List Effect × AckNeed :=
  let position := liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + p.data.length
  let fresh := p.fin && readable t.state && !t.peerFin &&
    decide (inWindow t.rcvNext (honoredWindow t) position)
  let finAt := if fresh then some (min position (t.heldFin.getD position)) else t.heldFin
  if readable t.state && !t.peerFin && finAt == some t.rcvNext && decide (honoredWindow t > 0) then
    let v := takeFin t
    if t.ready.isEmpty && !t.endSent then
      ({ v with endSent := true }, [.endOfStream], .immediate)
    else (v, [], .immediate)
  else if fresh then ({ t with heldFin := finAt }, [], .immediate)
  else if p.fin && t.state == .timeWait then (enterTimeWait t, [], .immediate)
  else if p.fin && synchronized t.state then (t, [], .immediate)
  else (t, [], .none)

/-- RFC 9293 sections 3.8.5 and 3.10.7.4, sixth step: RCV.UP takes the larger
    pointer. The user is told whenever the pointer advances past the data it
    has consumed (MUST-32), with the amount of urgent data left (MUST-33).
    After the peer's FIN the URG bit is ignored. -/
def receiveUrgent (t : Tcb) (p : Segment) : Tcb × List Effect :=
  match p.urgent with
  | none => (t, [])
  | some up =>
    if !readable t.state then (t, []) else
    let pointer := liftSeq t.rcvNext p.seq + up
    let consumed := t.rcvNext - t.ready.length
    if t.rcvUp.all (fun old => decide (old < pointer)) && decide (consumed < pointer) then
      ({ t with rcvUp := some pointer },
        if t.reportErrors then [.urgent (pointer - consumed).toNat] else [])
    else ({ t with rcvUp := some (max pointer (t.rcvUp.getD pointer)) }, [])

/-- RFC 9293 section 3.10.7.4: urgent pointer, then text, then FIN. -/
def receiveData (t : Tcb) (p : Segment) : Tcb × List Effect × AckNeed :=
  let u := receiveUrgent t p
  let finAt := liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + p.data.length
  let primed := if p.fin && readable t.state &&
      decide (inWindow t.rcvNext (honoredWindow t) finAt) then
      { u.1 with
        heldFin := some (min finAt (t.heldFin.getD finAt)),
        held := u.1.held.filter (fun e => decide (e.1 < finAt)) }
    else u.1
  let v := receiveText primed p
  let w := receiveFin v.1 p
  (w.1, u.2 ++ w.2.1, v.2.join w.2.2)

/-- RFC 9293 section 3.8.6.3: an immediate need sends the ACK; a delayable one
    sends it or, by choice, sets a deadline less than half a second away
    (MUST-40). An earlier pending deadline is kept. -/
def acknowledge (t : Tcb) (c : Choice) : AckNeed → Tcb × List Effect
  | .none => (t, [])
  | .immediate => (t, [acknowledgment t])
  | .delayable =>
    match c.ackDelay with
    | some d => ({ t with ackDue := t.ackDue.or (some (t.now + d)) }, [])
    | none => (t, [acknowledgment t])

/-- RFC 5961 section 7, cited by RFC 9293 section 3.10.7.4: at most
    `challengeLimit` challenge ACKs in each `challengeInterval`, kept per
    connection with a timestamp and a counter. -/
def challenge (t : Tcb) : Tcb × List Effect :=
  let fresh := decide (t.challengeStart + t.challengeInterval ≤ t.now)
  let start := if fresh then t.now else t.challengeStart
  let count := if fresh then 0 else t.challengeCount
  if count < t.challengeLimit then
    ({ t with challengeStart := start, challengeCount := count + 1 }, [acknowledgment t])
  else ({ t with challengeStart := start, challengeCount := count }, [])

/-- RFC 9293 section 3.10.7.4: window updates must not use stale sequence/ACK pairs. -/
abbrev freshWindow (t : Tcb) (seq ack : Int) : Prop :=
  t.sndWl1 < seq ∨ (t.sndWl1 = seq ∧ t.sndWl2 ≤ ack)

/-- RFC 5681 section 2: duplicate ACK excludes data, SYN, FIN and window changes. -/
def isDuplicateAck (t : Tcb) (p : Segment) (ack : Int) : Bool :=
  t.outstanding.any (fun segment => !segment.data.isEmpty) &&
    decide (t.sndUna < t.sndNext) && p.data.isEmpty && !p.syn && !p.fin &&
    decide (ack = t.sndUna) && decide (offeredWindow t p = t.sndWindow)

/-- RFC 6298 section 3 (MUST-18): an ACK covering the timed segment gives one
    RTT sample. Timing a segment whenever none is timed gives at least one
    sample per RTT; a retransmission of the timed segment cancels it (Karn). -/
def takeSample (t : Tcb) (ack : Int) : Tcb :=
  let eligible := t.outstanding.find? (fun s => decide
    (s.transmissions = 1 ∧ s.start + s.length ≤ ack))
  let timing := t.timing.or (eligible.map (fun s => ⟨s.start, s.start + s.length, s.sentAt⟩))
  match timing with
  | some m =>
    if m.stop ≤ ack then { t with rtt := sampleRtt t.rtt (t.now - m.sentAt), timing := none }
    else t
  | none => t

/-- RFC 7323 section 4 and RFC 6298 section 3: use an echoed timestamp
    only on a new cumulative ACK, matched to an actual transmission. The
    send history also permits unambiguous samples from retransmissions.
    The sample is the current millisecond timestamp minus TSecr, including
    modular wrap and clock quantization (RFC 7323 section 4.1). If no echo
    can be used, an unambiguously acknowledged original transmission still
    supplies the mandatory measurement of RFC 6298 section 3. -/
def takeTimestampSample (t : Tcb) (p : Segment) (ack : Int) : Tcb :=
  if ack ≤ t.sndUna then t else
  if !t.timestampsActive then takeSample t ack else
  match p.timestamps with
  | none => takeSample t ack
  | some ts =>
    match t.tsHistory.find? (fun h => h.1 == ts.2 && decide (h.2.1 < t.now)) with
    | none => takeSample t ack
    | some _ => { t with
        rtt := sampleRtt t.rtt (timestamp t - ts.2).toNat, timing := none }

/-- RFC 9293 section 3.10.7.4: remove only the acknowledged prefix of an
    entry. Partial ACKs do not forget the remaining data or its loss history. -/
def Sent.after (s : Sent) (ack : Int) : Sent :=
  let used := (ack - s.start).toNat
  { s with
    start := max s.start ack,
    syn := s.syn && decide (used = 0),
    data := s.data.drop (used - if s.syn then 1 else 0),
    fin := s.fin && decide (ack < s.start + s.length) }

/-- RFC 9293 section 3.8.6 and RFC 7323 section 2.4: respect retraction on
    later retransmissions, except for sub-scale rounding. Rule 4: "On first
    retransmission, or if the sequence number is out of window by less than
    2^Rcv.Wind.Shift, then do normal retransmission(s) without regard to the
    receiver window"; rule 5: "Subsequent retransmissions MAY only be sent
    if they are within the window announced by the most recent <ACK>". The
    shift is the data receiver's Rcv.Wind.Shift, held here as `sendScale`
    (Snd.Wind.Shift); it is zero without window scaling, and then every
    later retransmission stays inside the window. A zero window
    always permits a one-octet probe. New path limits also bound retransmits.
    A part shorter than its entry splits the entry in two when the queue has
    room for one more (`sentCapacity`); otherwise the entry stays whole and
    counts as retransmitted, so RFC 6298 section 3 takes no sample from it. -/
def retransmitHead (t : Tcb) : Tcb × List Effect :=
  match t.outstanding with
  | [] => (t, [])
  | s :: rest =>
    let room := (t.sndUna + (t.sndWindow : Int) - s.start).toNat
    let ordinary := s.transmissions = 1 ||
      s.start + s.length - (t.sndUna + (t.sndWindow : Int)) < (2 ^ t.sendScale : Nat)
    let budget := if s.syn then s.length else if t.sndWindow = 0 then 1
      else if ordinary then payloadLimit t else min room (payloadLimit t)
    let text := s.data.take budget
    let part := { s with
      data := text,
      probeMtu := none,
      fin := s.fin && decide (s.length ≤ budget),
      psh := s.psh && decide (s.data.length ≤ budget) }
    if part.length = 0 then (t, []) else
    let short := decide (part.length < s.length)
    let spare := decide (t.outstanding.length < t.sentCapacity)
    let kept := if short && !spare then { s with probeMtu := none } else part
    let tail := if short && spare then [s.after (s.start + part.length)] else []
    let u := { t with
      outstanding := { kept with transmissions := s.transmissions + 1, sentAt := t.now } :: tail ++ rest,
      timing := t.timing.filter (fun m => decide
        (part.start + part.length ≤ m.start ∨ m.stop ≤ part.start)),
      lastSentAt := t.now }
    (u, [.segment (render u part)])

/-- RFC 9293 section 3.10.7.4, fifth step: text octets (not SYN or FIN) newly acknowledged. -/
def ackedText (t : Tcb) (ack : Int) : Nat :=
  (min ack (t.finSeq.getD ack) - max t.sndUna (t.iss + 1)).toNat

/-- RFC 2018 section 5 and RFC 6675 section 3 (the scoreboard): record one
    reported block `[left, right)` in the ranges of octets the peer has
    selectively acknowledged. The ranges are maximal, in increasing order,
    with at least one octet not selectively acknowledged between
    neighbours. A block that touches or overlaps ranges joins them; any
    other is inserted in order. One pass over the ranges. -/
def addBlock (b : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [b]
  | r :: rest =>
    if b.2 < r.1 then b :: r :: rest
    else if r.2 < b.1 then r :: addBlock b rest
    else addBlock (min b.1 r.1, max b.2 r.2) rest

/-- RFC 2018 sections 3 and 4: the blocks of an arrival's SACK options, in
    lifted sequence space, that report data in flight. A block outside
    SND.UNA to SND.NXT, or an empty one, says nothing about data in flight. -/
def peerSackBlocks (t : Tcb) (p : Segment) : List (Int × Int) :=
  if t.sackEnabled then p.options.flatMap (fun
    | .sack bs => (bs.map (fun b => (liftSeq t.sndUna b.left, liftSeq t.sndUna b.right))).filter
        (fun b => decide (t.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ t.sndNext))
    | _ => []) else []

/-- RFC 6675 section 3: the scoreboard ranges about data still in flight. -/
def currentBoard (t : Tcb) : List (Int × Int) :=
  t.peerSacks.filter (fun b => decide (t.sndUna < b.2 ∧ b.2 ≤ t.sndNext))

/-- RFC 5681 section 3.2 (RFC 3042 section 2): an arrival reports new SACK
    information when no scoreboard range covers one of its blocks. The
    ranges are maximal, so this is: some octet of a block was not yet
    selectively acknowledged. -/
def newSackInfo (board sacks : List (Int × Int)) : Bool :=
  sacks.any (fun b => !board.any (fun old => decide (old.1 ≤ b.1 ∧ b.2 ≤ old.2)))

/-- RFC 2018 section 3: the segment carries a SACK option. -/
def sackOption (p : Segment) : Bool :=
  p.options.any (fun | .sack _ => true | _ => false)

/-- RFC 6675 section 3: record each reported block in the scoreboard. -/
def recordSacks (board sacks : List (Int × Int)) : List (Int × Int) :=
  sacks.foldl (fun acc b => addBlock b acc) board

/-- RFC 9293 section 3.10.7.4, fifth step, and RFC 5681 section 3: if SND.UNA <
    SEG.ACK =< SND.NXT, set SND.UNA to SEG.ACK and remove entries entirely
    acknowledged; new ACKs grow cwnd and duplicate ACKs are counted. The
    reported SACK blocks are recorded in the scoreboard (RFC 6675 section 3),
    which then holds at most one range per octet in flight; ranges at or
    below the new SND.UNA are acknowledged and leave it. -/
def ackAdvance (t : Tcb) (choice : Choice) (p : Segment) (ack : Int) : Tcb :=
  let advanced := t.sndUna < ack ∧ ack ≤ t.sndNext
  let sacks := peerSackBlocks t p
  let board := currentBoard t
  let freshSack := newSackInfo board sacks
  -- RFC 5681 section 3.2 step 1: "a sender using SACK [RFC2018] MUST NOT send new data
  -- unless the incoming duplicate acknowledgment contains new SACK information". With
  -- SACK off we do not use it. A peer that sent SACK-permitted (`sackPeer`) uses it.
  -- A peer that did not may still report blocks: our SYN offers SACK-permitted whenever
  -- `sackEnabled`, and RFC 2018 section 4 lets any receiver of that option send SACK.
  -- Such a peer uses SACK once it has sent a SACK option (`sackReported`, this ACK's
  -- included); until then its duplicate ACKs count as from a peer without SACK.
  let reported := t.sackReported || sackOption p
  let allowLimited := !t.sackEnabled || freshSack || (!t.sackPeer && !reported)
  let recorded := recordSacks board sacks
  let c := if advanced then newAck t.congestion choice t.byteCounting (ackedText t ack)
    else if isDuplicateAck t p ack then
      duplicateAck t.congestion choice (t.sndNext - t.sndUna).toNat allowLimited
    else t.congestion
  if advanced then
    let sampled := takeTimestampSample t p ack
    { sampled with
      sndUna := ack, congestion := c, sackReported := reported,
      peerSacks := recorded.filter (fun b => decide (ack < b.2)),
      outstanding := (t.outstanding.filter (fun s => decide (ack < s.start + s.length))).map
        (fun s => s.after ack),
      sndUp := t.sndUp.filter (fun up => decide (ack < up)),
      tsHistory := t.tsHistory.filter (fun h => decide (ack < h.2.2)) }
  else { t with congestion := c, peerSacks := recorded, sackReported := reported }

/-- RFC 9293 section 3.10.7.4, fifth step: if SND.UNA =< SEG.ACK =< SND.NXT and
    the segment is not stale, update the send window. The persist timer of
    section 3.8.6.1 follows the window in `finalize`. -/
def ackWindow (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) : Tcb :=
  if t.sndUna ≤ ack ∧ ack ≤ t.sndNext ∧ freshWindow t (liftSeq t.rcvNext p.seq) ack then
    { u with
      sndWindow := offeredWindow t p, maxWindow := max t.maxWindow (offeredWindow t p),
      sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack } else u

/-- RFC 9293 section 3.10.7.4, fifth step: once our FIN is acknowledged,
    FIN-WAIT-1 goes to FIN-WAIT-2, CLOSING to TIME-WAIT, LAST-ACK to CLOSED. -/
def ackFin (t : Tcb) (ack : Int) (u : Tcb) : Tcb :=
  if t.finSeq.any (fun f => decide (f < ack)) then
    match t.state with
    | .finWaitOne => { u with state := .finWaitTwo }
    | .closing => enterTimeWait u
    | .lastAck => flush u
    | _ => u
  else u

/-- RFC 3168 section 6.1.2: one reduction per outstanding window, no growth
    on ECE ACKs, and a one-segment sender waits for an RTO before new data.
    "The sending TCP MUST reset the retransmit timer on receiving the
    ECN-Echo packet when the congestion window is one": every ECE ACK that
    arrives at a one-segment window restarts the timer, a later one in the
    window already reduced included. -/
def reactEcn (before after : Tcb) (p : Segment) : Tcb :=
  if !before.ecnActive || !p.header.flags.ece then after else
  let c := { after.congestion with cwnd := min before.congestion.cwnd after.congestion.cwnd }
  if before.sndUna < before.congestionEnd then
    { after with
      congestion := c,
      ecnBlockedUntil := if c.cwnd ≤ c.mss then some (before.now + before.rtt.rto)
        else after.ecnBlockedUntil,
      retransmitAt := if c.cwnd ≤ c.mss then some (before.now + before.rtt.rto)
        else after.retransmitAt } else
  let threshold := max (2 * c.mss) ((before.sndNext - before.sndUna).toNat / 2)
  { after with
    congestion := { c with cwnd := max c.mss (c.cwnd / 2), ssthresh := threshold },
    congestionEnd := before.sndNext, cwrPending := true,
    ecnBlockedUntil := if c.cwnd ≤ c.mss then some (before.now + before.rtt.rto)
      else before.ecnBlockedUntil,
    retransmitAt := if c.cwnd ≤ c.mss then some (before.now + before.rtt.rto)
      else after.retransmitAt }

/-- RFC 9293 section 3.10.8 and RFC 6298 section 5: due timer predicate. -/
def due (now : Tick) (deadline : Option Tick) : Bool := deadline.any (fun time => decide (time ≤ now))

/-- RFC 9293 sections 3.7.4 and 3.8.6.2.1: when queued data may be sent.
    Every SEND is pushed (no PUSH flags, MAY-15), so MUST-60 lets all queued
    data go once it fits. U is the usable window, from the send window and
    cwnd, plus limited transmit (RFC 5681 section 3.2). The SWS rules are
    (1) a full segment, (2) all queued data, (3) at least a fraction Fs of the
    largest window seen, or (4) the override timeout. The Nagle algorithm, when
    on, adds SND.NXT = SND.UNA to rules (2) and (3); MUST-17 lets the
    application turn it off. The segment also needs a place in the
    retransmission queue (sections 3.8.1 and 3.10.7.4, `sentCapacity`). -/
abbrev mayDispatch (t : Tcb) (count : Nat) : Prop :=
  count > 0 ∧ count ≤ t.unsent.length ∧ count ≤ payloadLimit t ∧
  t.ecnBlockedUntil.all (fun d => decide (d ≤ t.now)) = true ∧
  (t.timestampsActive = false ∨ timestamp t ≠ t.tsLastSent ∨
    t.sndNext + count - t.tsClockStart ≤ (max 1 (windowCap t) : Nat)) ∧
  t.sndNext + count ≤
    t.sndUna + (min t.sndWindow (t.congestion.cwnd + limitedTransmit t.congestion) : Nat) ∧
  ((payloadLimit t ≤ t.unsent.length ∧
      t.sndNext + payloadLimit t ≤ t.sndUna +
        (min t.sndWindow (t.congestion.cwnd + limitedTransmit t.congestion) : Nat)) →
    count = payloadLimit t) ∧
  (count = payloadLimit t ∨
    ((t.nagle = false ∨ t.sndNext = t.sndUna) ∧
      (count = t.unsent.length ∨ (count : Rat) ≥ t.sendFraction * t.maxWindow)) ∨
    due t.now t.overrideAt = true) ∧
  t.outstanding.length < t.sentCapacity

/-- RFC 9293 sections 3.10.2 and 3.10.4: states that send queued text before the FIN. -/
def sending (t : Tcb) : Bool :=
  t.state == .established || t.state == .closeWait ||
    ((t.state == .finWaitOne || t.state == .lastAck || t.state == .closing) && t.finSeq.isNone)

/-- RFC 9293 section 3.10.4: a CLOSE is queued, every preceding SEND has been
    segmentized, and the FIN has not been sent. In SYN-RECEIVED this is "no
    SENDs have been issued and there is no pending data to send". The FIN
    also needs a place in the retransmission queue (`sentCapacity`). -/
def finReady (t : Tcb) : Bool :=
  t.closeQueued && t.unsent.isEmpty && t.finSeq.isNone &&
    decide (t.sndNext < t.sndUna + (t.sndWindow : Int)) &&
    (t.state == .established || t.state == .closeWait || t.state == .synReceived ||
      t.state == .finWaitOne || t.state == .lastAck || t.state == .closing) &&
    decide (t.outstanding.length < t.sentCapacity)

/-- RFC 9293 sections 3.6 and 3.10.4: FIN follows all queued text and is emitted once. -/
def sendFin (t : Tcb) : Tcb × List Effect :=
  if finReady t then
    let s : Sent := { start := t.sndNext, fin := true, firstSentAt := t.now, sentAt := t.now }
    let u := { t with
      finSeq := some t.sndNext, sndNext := t.sndNext + 1, lastSentAt := t.now,
      state := if t.state = .closeWait ∨ t.state = .lastAck then .lastAck
        else if t.state = .closing then .closing else .finWaitOne,
      outstanding := t.outstanding ++ [s] }
    (u, [.segment (render u s)])
  else (t, [])

/-- RFC 5681 section 4.1: after an idle RTO, cwnd is set to no more than
    RW = min(IW, cwnd) before sending a new burst. -/
def idleRestart (c : Congestion) (choice : Choice) (idleFor rto : Tick) : Congestion :=
  if idleFor > rto then { c with cwnd := pick choice.restartWindow 1 (min c.initial c.cwnd) }
  else c

/-- RFC 5681 section 3.2 steps 1 and 2: the octets of a send of `count` that
    lie beyond cwnd, which only limited transmit allows. -/
def beyondCwnd (t : Tcb) (count : Nat) : Nat :=
  count - (t.sndUna + (t.congestion.cwnd : Int) - t.sndNext).toNat

/-- RFC 9293 sections 3.8.6.2.1 and 3.9.1.2 and RFC 5681 sections 3.1, 3.2 and
    4.1: dispatch respects both windows, reduces the burst allowance after an
    idle period, counts what limited transmit sent, and sets PSH on the
    segment that empties the queue (MUST-61). New data is timed for an RTT
    sample when no segment is being timed. -/
def dispatch (t : Tcb) (c : Choice) (count : Nat) : Tcb × List Effect :=
  let t' := { t with congestion := idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto }
  if sending t' ∧ mayDispatch t' count then
    let s : Sent := {
      start := t'.sndNext, data := t'.unsent.take count,
      psh := decide (count = t'.unsent.length), firstSentAt := t'.now, sentAt := t'.now }
    let u := { t' with
      sndNext := t'.sndNext + count, unsent := t'.unsent.drop count, lastSentAt := t'.now,
      outstanding := t'.outstanding ++ [s],
      congestion := { t'.congestion with
        limitedSent := t'.congestion.limitedSent + beyondCwnd t' count },
      timing := t'.timing.or (some ⟨t'.sndNext, t'.sndNext + count, t'.now⟩) }
    let v := sendFin u
    (v.1, .segment (render u s) :: v.2)
  else sendFin t

/-- RFC 9293 section 3.10.7.4, fifth step: SND.UNA, window and FIN states in
    that order. Application SEND uses the immediate local acceptance option
    of section 3.9.1.2. ACKs release send-buffer room without a writable
    grant; LAST-ACK reports normal close once its FIN is acknowledged.
    RFC 5681 section 3.2: the third duplicate ACK retransmits. -/
def receiveAck (t : Tcb) (c : Choice) (p : Segment) (ack : Int) : Tcb × List Effect :=
  let advanced := reactEcn t (ackAdvance t c p ack) p
  let u := ackFin t ack (ackWindow t p ack advanced)
  let effects :=
    [Effect.pathAck (wireSeq ack)] ++
    (if u.state = .closed then [Effect.closed] else [])
  let result := if isDuplicateAck t p ack ∧ advanced.congestion.duplicateAcks = 3 ∧
      ¬t.congestion.fastRecovery then
    ((retransmitHead u).1, effects ++ (retransmitHead u).2)
  else (u, effects)
  if (isDuplicateAck t p ack &&
      (3 ≤ advanced.congestion.duplicateAcks ||
        t.congestion.limitedAllowance < advanced.congestion.limitedAllowance)) ||
      t.congestion.fastRecovery then
    let current := result.1
    let room := (current.sndUna +
      (min current.sndWindow (current.congestion.cwnd + limitedTransmit current.congestion) : Nat) -
      current.sndNext).toNat
    let count := min room (min current.unsent.length (payloadLimit current))
    let sent := dispatch current c count
    (sent.1, result.2 ++ sent.2)
  else result

/-- RFC 6298 rule 5.7 and RFC 5681 section 3.1: after a lost SYN or SYN-ACK,
    an RTO below three seconds becomes three seconds when data transmission
    begins, and the initial congestion window is "one segment consisting of
    at most SMSS bytes". Both apply once, when data transmission begins, so
    the lost-SYN fact is cleared here. -/
def finishHandshake (t : Tcb) (c : Choice) : Tcb :=
  if t.synRetransmitted then
    { t with
      rtt := { t.rtt with rto := max 3000 t.rtt.rto },
      congestion := { t.congestion with cwnd := pick c.oneSegment 1 t.congestion.mss },
      synRetransmitted := false }
  else t

/-- RFC 9293 sections 3.5.3 and 3.10.7.4: passive SYN-RECEIVED resets return to
    LISTEN without informing the user (`returnToListen`); an active one is "connection refused"; ESTABLISHED through
    FIN-WAIT-2 and CLOSE-WAIT are reset. In CLOSING and LAST-ACK our FIN is
    not yet acknowledged, so the RST aborts the close and the user is told so
    with the reset signal; in TIME-WAIT both FINs were exchanged and
    acknowledged, so the close was normal (section 3.6, MUST-12). -/
def receiveReset (t : Tcb) : Tcb × List Effect :=
  if t.state = .synReceived ∧ t.passive then (returnToListen t, [])
  else if t.state = .synReceived then (flush t, [.error .refused, .reset])
  else if t.state = .closing ∨ t.state = .lastAck then (flush t, [.reset])
  else if t.state = .timeWait then (flush t, [.closed])
  else (flush t, [.error .reset, .reset])

/-- RFC 9293 section 3.8.3: an outcome without an R2 restart. -/
def quiet (r : Tcb × List Effect) : Tcb × List Effect × Bool := (r.1, r.2, false)

/-- RFC 9293 sections 3.10.4 and 3.10.7.4: our SYN is not yet acknowledged.
    Besides SYN-RECEIVED this holds in FIN-WAIT-1, and in CLOSING after the
    peer's FIN, when CLOSE came in SYN-RECEIVED. -/
abbrev synAwaited (t : Tcb) : Prop :=
  t.state = .synReceived ∨ ((t.state = .finWaitOne ∨ t.state = .closing) ∧ t.sndUna = t.iss)

/-- RFC 9293 section 3.10.7.4, fifth step: this acceptable ACK acknowledges our
    SYN, which completes the handshake. -/
abbrev completes (t : Tcb) (ack : Int) : Prop := synAwaited t ∧ t.sndUna < ack

/-- RFC 9293 section 3.10.7.4, first step: a SYN before the window is trimmed off. -/
def trimSyn (t : Tcb) (p : Segment) : Segment :=
  if p.syn then { p with header := { p.header with
    flags := { p.header.flags with syn := false },
    urgent := UInt16.ofNat (p.header.urgent.toNat - 1),
    seq := wireSeq (liftSeq t.rcvNext p.seq + 1) } } else p

/-- RFC 9293 section 3.10.7.4, fifth step: SYN-RECEIVED becomes ESTABLISHED, and
    RFC 6298 rule 5.7 applies when the handshake completes. A CLOSE queued in
    SYN-RECEIVED behind pending data is processed on entering ESTABLISHED
    (section 3.10.4, SYN-RECEIVED), and CLOSE in ESTABLISHED enters FIN-WAIT-1
    "in any case": the connection goes straight to FIN-WAIT-1, and the FIN
    still waits until the queued text is segmentized (`finReady`). -/
def ackStart (t : Tcb) (c : Choice) (ack : Int) : Tcb :=
  let initial := if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established }
    else t
  if completes t ack then finishHandshake initial c else initial

/-- RFC 9293 sections 3.10.7.2 and 3.10.7.3: text and FIN that came with the
    peer's SYN are processed once the handshake completes. -/
def retainedData (t : Tcb) (ack : Int) (u : Tcb) : Tcb × List Effect × AckNeed :=
  if completes t ack then
    match t.retainedSyn with
    | none => (u, [], AckNeed.none)
    | some syn => receiveData { u with retainedSyn := none } syn
  else (u, [], AckNeed.none)

/-- RFC 9293 section 3.10.7.4, fifth to eighth steps for an acceptable ACK:
    ACK, retained SYN data, urgent pointer, text and FIN, then one cumulative
    acknowledgment. The Bool is true when the peer answered while outstanding
    data lies beyond its offered window (MUST-37, SHLD-17). -/
def completeAck (t : Tcb) (c : Choice) (p : Segment) (ack : Int) : Tcb × List Effect × Bool :=
  let started := ackStart t c ack
  let started := if t.state = .synReceived then
    { started with
      sndWindow := offeredWindow t p, maxWindow := max t.maxWindow (offeredWindow t p),
      sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack } else started
  let u := receiveAck started c p ack
  let retained := retainedData t ack u.1
  let v := receiveData retained.1 p
  let w := acknowledge v.1 c (retained.2.2.join v.2.2)
  (w.1, (if completes t ack then [.established] else []) ++ u.2 ++ retained.2.1 ++ v.2.1 ++ w.2,
    decide (t.sndUna ≤ ack ∧ ack ≤ t.sndNext ∧
      (u.1.sndUna + (u.1.sndWindow : Int) < u.1.sndNext ∨ u.1.sndWindow = 0)))

/-- RFC 9293 section 3.10.7.4, fifth step: without ACK the segment is dropped.
    In SYN-RECEIVED an ACK outside SND.UNA < SEG.ACK =< SND.NXT gets
    <SEQ=SEG.ACK><CTL=RST>. Every other state does the ESTABLISHED processing,
    FIN-WAIT-1 and CLOSING included even before our SYN is acknowledged: an
    ACK of something not yet sent gets an ACK and the segment is dropped, and
    a duplicate ACK (SEG.ACK =< SND.UNA) is ignored while the rest of the
    segment is processed. -/
def receiveAccepted (t : Tcb) (c : Choice) (p : Segment) : Tcb × List Effect × Bool :=
  match p.ack with
  | none => (t, [], false)
  | some a =>
    match TcpProtoSpec.ackAction t.ackMitigation (t.state == .synReceived)
        (wireSeq t.sndUna) (wireSeq t.sndNext) t.maxWindow a with
    | .replyAck => (t, [acknowledgment t], false)
    | .replyRst => (t, resetReply p, false)
    | _ => completeAck t c p (liftSeq t.sndUna a)

/-- RFC 9293 section 3.10.7.4: sequence check, RST, SYN, ACK, then urgent
    pointer, text and FIN, in that order. An unacceptable segment gets an ACK
    and is dropped. An in-window RST that is not exact, and any SYN in a
    synchronized state other than a passive SYN-RECEIVED, get a throttled
    challenge ACK (RFC 5961 sections 3 and 4). In a passive SYN-RECEIVED an
    acceptable segment whose SYN lies in the window returns the connection to
    LISTEN (fourth check); a SYN before the window is trimmed off by the first
    check and the rest is processed. The SYN check reads the same honored
    window (`honoredWindow`, RFC 7323 section 2.4 rule 1) as `acceptable`,
    so a SYN inside an earlier advertised window is never trimmed and
    processed as text. The RST check
    keeps RCV.WND (RFC 5961 section 3.2; see `honoredWindow`).
    With RCV.WND = 0, "special allowance should be made to accept valid
    ACKs, URGs, and RSTs" (MUST-66): a segment without SYN that begins at
    RCV.NXT and carries ACK or URG goes on to the later checks with its text
    dropped. Table 6 accepts SEG.SEQ = RCV.NXT alone at a zero window, so a
    segment at any other sequence number is not a valid one, whatever its
    flags; the protocol spec's `ActionOk` states the same allowance. -/
def receiveSynchronized (t : Tcb) (c : Choice) (p : Segment) (ce : Bool := false) : Tcb × List Effect × Bool :=
  if missingTimestamp t p then (t, [], false)
  else if pawsReject t p then (t, [acknowledgment t], false)
  else
  if p.rst then
    if liftSeq t.rcvNext p.seq = t.rcvNext then quiet (receiveReset t)
    else if TcpProtoSpec.rstInCurrentWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq) then
      quiet (challenge t)
    else (t, [], false)
  else if p.syn ∧ ¬(t.state = .synReceived ∧ t.passive) then quiet (challenge t)
  else if t.state = .timeWait ∧ p.fin ∧ liftSeq t.rcvNext p.seq + segmentLength p = t.rcvNext then
    let u := enterTimeWait (updateRecent t p)
    (u, [acknowledgment u], false)
  else if ¬acceptable t p ∧
      ¬(t.rcvWindow = 0 ∧ liftSeq t.rcvNext p.seq = t.rcvNext ∧ p.syn = false ∧
        (p.ack.isSome ∨ p.urgent.isSome)) then
    (t, [acknowledgment t], false)
  else if p.syn ∧ inWindow t.rcvNext (honoredWindow t) (liftSeq t.rcvNext p.seq) then
    (returnToListen t, [], false)
  else
    let recent := updateRecent t p
    let u := if t.ecnActive && !p.syn then
      { recent with echoCe := (ce && !p.data.isEmpty && decide (acceptable t p)) || (t.echoCe && !p.header.flags.cwr) } else recent
    receiveAccepted u c (trimSyn t p)

/-- RFC 9293 section 3.9.1.1: refusal of application admission returns RST. -/
def reject (t : Tcb) : Tcb × List Effect :=
  (flush t, (t.retainedSyn.toList.flatMap resetReply) ++ [.error .refused, .reset])

/-- RFC 9293 section 3.10.5: ABORT. Synchronized states send <SEQ=SND.NXT><CTL=RST>;
    CLOSING, LAST-ACK and TIME-WAIT answer "ok". -/
def abort (t : Tcb) : Tcb × List Effect :=
  match t.state with
  | .closed => (t, [.error .nonexistent])
  | .pending => reject t
  | .listen | .synSent => (flush t, [.error .reset, .reset])
  | .closing | .lastAck | .timeWait => (flush t, [.ok, .closed])
  | _ => (flush t, [.segment (message (seq := wireSeq t.sndNext) (rst := true)), .error .reset, .reset])

/-- RFC 9293 sections 3.10.7.1 through 3.10.7.4: complete segment dispatch.
    SYN text is queued until the handshake completes. Simultaneous OPEN sends
    SYN-ACK. An illegal option length (MUST-7) discards the segment or, by
    choice, resets a synchronized connection.

 RFC 9293 section 3.6 (MAY-2, SHLD-4) and RFC 6191 section 2: reuse of a
    TIME-WAIT pair. A newer timestamp suffices; equal timestamps need a
    sequence after the previous FIN. Without new timestamps, require the
    newer sequence. The new ISS must also be after the previous send space
    (MAY-2 condition (1)). RFC 6191 section 2: "Processing of SYN segments
    received for connections in the TIME-WAIT state SHOULD occur as
    follows": a connection request that passes is honored, "creating a
    connection in the SYN-RECEIVED state"; "Otherwise, silently drop the
    incoming SYN segment, thus leaving the previous incarnation of the
    connection in the TIME-WAIT state." SHOULD rules are required here, so
    `receiveSegment` does this for every SYN without ACK or RST that arrives
    in TIME-WAIT; it is not a choice. -/
def canReopen (t : Tcb) (p : Segment) (iss : Int) : Bool :=
  let newerSeq := decide (t.rcvNext - 1 < liftSeq t.rcvNext p.seq)
  let newTs := t.timestampsEnabled && p.timestamps.isSome
  let peerNew := if t.timestampsActive && newTs then
      match t.lastPeerTimestamp, p.timestamps with
      | some old, some ts => olderTimestamp old ts.1 || (old == ts.1 && newerSeq)
      | _, _ => false
    else if !t.timestampsActive && newTs then true else newerSeq
  t.state == .timeWait && p.syn && !p.rst && p.ack.isNone && peerNew &&
    decide (t.sndNext - 1 < liftSeq t.sndNext (wireSeq iss))

def receiveSegment (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool := false) : Tcb × List Effect × Bool :=
  if t.state = .timeWait ∧ p.syn ∧ p.rst = false ∧ p.ack.isNone then
    if canReopen t p iss then
      let u := { (negotiate (flush t .listen) c p) with
        rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window,
        maxWindow := p.window, sndWl1 := p.seq.toNat, retainedSyn := some p }
      quiet (startSyn u iss true)
    else (t, [], false)
  else
  match t.state with
  | .closed => quiet (t, resetReply p)
  | .pending => (t, [], false)
  | .listen =>
    if p.rst then (t, [], false)
    else if p.ack.isSome then quiet (t, resetReply p)
    else if p.syn then
      let u := { (negotiate t c p) with
        rcvNext := (p.seq.toNat : Int) + 1,
        sndWindow := p.window, maxWindow := p.window, sndWl1 := p.seq.toNat,
        retainedSyn := some p }
      quiet (startSyn u iss true)
    else (t, [], false)
  | .synSent =>
    let ack := p.ack.map (liftSeq t.sndUna)
    if ack.any (fun a => decide (a ≤ t.iss ∨ t.sndNext < a)) then quiet (t, resetReply p)
    else if p.rst then
      -- RFC 9293 sections 3.5.3 and 3.10.7.3, RFC 5961 section 3.2: in
      -- SYN-SENT a reset is acceptable when its ACK acknowledges the SYN;
      -- RCV.NXT is not yet known, so its sequence number is not checked.
      if ack.isSome then
        quiet (flush t, [.error .reset, .reset]) else (t, [], false)
    else if p.syn then
      let u := { (negotiate t c p) with
        rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window,
        maxWindow := p.window, sndWl1 := p.seq.toNat, retainedSyn := some p }
      match ack with
      | none => quiet (retransmitHead { u with state := .synReceived, passive := false })
      | some a =>
        if t.sndUna < a then
          let sampled := takeTimestampSample u p a
          let v := finishHandshake { sampled with
            state := if u.closeQueued then .finWaitOne else .established,
            sndUna := a, sndWl2 := a, retainedSyn := none,
            outstanding := u.outstanding.filter (fun s => decide (a < s.start + s.length)) } c
          let w := receiveData v p
          (w.1, [.established] ++ w.2.1 ++ [acknowledgment w.1], false)
        else (t, [], false)
    else (t, [], false)
  | _ => receiveSynchronized t c p ce

/-- RFC 9293 section 3.8.6.2.2: grow the advertised window only by a useful
    increment, after accounting for unread and out-of-order text. Releasing
    an application-held window uses the same rule as owned delivery. -/
def receiveWindow (t : Tcb) : Nat :=
  let free := min (t.receiveCapacity - t.ready.length - t.held.length) (windowCap t)
  if !t.holdWindow && (free : Rat) ≥ t.rcvWindow +
      max 1 (min (t.receiveFraction * t.receiveCapacity) (payloadLimit t))
    then free else t.rcvWindow

/-- RFC 9293 sections 3.8.6.2.2, 3.8.5 and 3.9.1.3: the application read
    the first `count` octets of the ready text where they lie and took them
    (a count past the ready text takes all of it). They leave the buffer, so
    RCV.USER shrinks by as many, and the receiver SWS rule advances the
    right edge only when the reduction reaches min(Fr * RCV.BUFF,
    Eff.snd.MSS), within what the shift can advertise. The application is
    told when urgent data lies beyond what it took. RFC 5681 section 4.2:
    "A TCP receiver MUST NOT generate more than one ACK for every incoming
    segment, other than to update the offered window as the receiving
    application consumes new data": the ACK goes out only when the window
    field it carries grows (`advertised`); growth the shift rounds away
    announces nothing, and an ACK for it would be a second ACK for a segment
    already acknowledged. -/
def consume (t : Tcb) (count : Nat) : Tcb × List Effect :=
  let taken := min count t.ready.length
  if taken = 0 then (t, []) else
    let rest := t.ready.drop taken
    let window := receiveWindow { t with ready := rest }
    let u := { t with
      ready := rest, delivered := t.delivered + taken, rcvWindow := window }
    let passed := t.rcvNext - (if t.peerFin then 1 else 0) - rest.length
    let urgent := match t.rcvUp with
      | some up =>
        if !t.reportErrors then [] else if passed < up then [Effect.urgent (up - passed).toNat]
        else if t.rcvNext - (if t.peerFin then 1 else 0) - t.ready.length < up then [.urgent 0]
        else []
      | none => []
    (u, urgent ++ if advertised u > advertised t then [acknowledgment u] else [])

/-- RFC 9293 section 3.10.3: once the peer's FIN is taken and the
    application has consumed all the text before it, the end of the stream
    is told, once. -/
def deliver (t : Tcb) : Tcb × List Effect :=
  if t.peerFin && t.ready.isEmpty && !t.endSent then
    ({ t with endSent := true }, [.endOfStream]) else (t, [])

/-- RFC 9293 section 3.8.6.1: a probe carries one new octet even when the
    window is zero (MUST-36). The persist timer runs only while nothing is
    outstanding (`persisting`), so the queue has a place for it (`sentCapacity`,
    `persisting_empty`). It is then outstanding, so RFC 6298 backoff
    retransmits it at doubling intervals (SHLD-30). -/
def zeroWindowProbe (t : Tcb) : Tcb × List Effect :=
  if t.unsent.isEmpty || payloadLimit t = 0 then
    ({ t with
        probeAt := some (t.now + 2 * t.probeInterval),
        probeInterval := 2 * t.probeInterval },
      [.segment (message (seq := wireSeq (t.sndNext - 1))
        (ack := some (wireSeq t.rcvNext)) (window := advertised t))])
  else
  let s : Sent := {
    start := t.sndNext, data := t.unsent.take 1, psh := decide (t.unsent.length ≤ 1),
    firstSentAt := t.now, sentAt := t.now, probe := true }
  let u := { t with
    sndNext := t.sndNext + s.data.length, unsent := t.unsent.drop 1,
    outstanding := t.outstanding ++ [s], lastSentAt := t.now, probeAt := none }
  (u, [.segment (render u s)])

/-- RFC 9293 section 3.8.6.1 (SHLD-29): the persist timer runs while queued
    data waits on a zero send window with nothing outstanding to clock it. -/
def persisting (t : Tcb) : Bool :=
  sending t && decide (t.sndWindow = 0) && decide (t.sndUna = t.sndNext) &&
    (!t.unsent.isEmpty || (t.closeQueued && t.finSeq.isNone))

/-- RFC 9293 section 3.8.4: keep-alives are off by default, and may be
    emitted only with no sequence space outstanding after an idle interval.
    Failure of one probe never establishes that a connection is dead. -/
def keepAliveEligible (t : Tcb) : Bool :=
  t.keepAlive && t.unsent.isEmpty && decide (t.sndUna = t.sndNext) &&
    (t.state == .established || t.state == .closeWait || t.state == .finWaitTwo)

/-- RFC 9293 section 3.8.4: issue another probe or terminate after repeated failures. -/
def sendKeepAlive (t : Tcb) (c : Choice) : Tcb × List Effect :=
  if t.keepLimit ≤ t.keepProbes then (flush t, [.error .timeout, .reset]) else
  ({ t with keepProbes := t.keepProbes + 1, keepAt := some (t.now + t.keepInterval) },
    [.segment (message (seq := wireSeq (t.sndNext - 1))
      (ack := some (wireSeq t.rcvNext)) (window := advertised t) (data := c.keepAliveByte.toList))])

/-- RFC 9293 section 3.8.3: a time-based R2 must also remain greater than
    count-based R1 when an RTT update changes their conversion. Until R1 has
    been passed, retransmission timers continue; an expired R2 is serviced
    immediately once both thresholds are ordered. Applications can ABORT
    sooner. This also prevents a quiet conservative timer schedule from
    being mistaken for excessive retransmission. -/
def failureReady (t : Tcb) : Bool :=
  t.outstanding.head?.any (fun s => decide (t.r1 < s.transmissions - 1))

/-- RFC 9293 sections 3.8.3 and 3.10.8 and RFC 6298 section 5: poll services,
    at the event's time, in order, the admission deadline, the user timeout
    (R2), TIME-WAIT, the retransmission timer, the delayed ACK and the persist
    timer. A retransmission doubles the RTO (rule 5.5), restarts the timer
    (rule 5.6), and collapses cwnd (RFC 5681 section 3.1). When this timeout
    backs the timer off again (an earlier timeout found no new ACK since),
    the engine may clear SRTT and RTTVAR (`clearRtt`, RFC 6298 section 5, MAY);
    the backed-off RTO stays until the next sample, which initializes them
    per (2.2). Once the earliest
    entry has been retransmitted R1 times, each retransmission passes negative
    advice to IP (section 3.8.3 (b)), and the R1-th tells the application
    (SHLD-9). -/
def poll (t : Tcb) (c : Choice) : Tcb × List Effect :=
  if t.state = .pending ∧ due t.now t.pendingUntil then (flush t, [.error .timeout, .reset])
  else if due t.now t.applicationDeadline then (flush t, [.error .timeout, .reset])
  else if failureReady t ∧ due t.now t.userDeadline then (flush t, [.error .timeout, .reset])
  else if t.state = .timeWait ∧ due t.now t.timeWaitUntil then (flush t, [.closed])
  else if due t.now t.retransmitAt ∧ t.sndUna < t.sndNext then
    let backedOff := { t.rtt with rto := boundRto t.rtt (2 * t.rtt.rto) }
    let repeated := t.outstanding.head?.any (fun s => s.timeoutSent)
    let r := if c.clearRtt ∧ repeated then
        { backedOff with estimate := none } else backedOff
    let v := { t with
      rtt := r, retransmitAt := some (t.now + r.rto),
      synRetransmitted := t.synRetransmitted || t.outstanding.head?.any (fun s : Sent => s.syn),
      congestion := congestionTimeout t.congestion c (t.sndNext - t.sndUna).toNat }
    let v := { v with
      peerSacks := [],
      congestion := { v.congestion with
        ssthresh := if repeated then t.congestion.ssthresh
          else chosenThreshold c (t.sndNext - t.sndUna).toNat t.congestion.mss } }
    let sent := retransmitHead v
    let w := ({ sent.1 with outstanding := match sent.1.outstanding with
      | [] => []
      | s :: rest => { s with timeoutSent := true } :: rest }, sent.2)
    (w.1, w.2)
  else if due t.now t.ackDue then (t, [acknowledgment t])
  else if persisting t ∧ due t.now t.probeAt then zeroWindowProbe t
  else if due t.now t.overrideAt then
    let u := { t with congestion := idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto }
    let room := (u.sndUna +
      ((min u.sndWindow (u.congestion.cwnd + limitedTransmit u.congestion) : Nat) : Int) - u.sndNext).toNat
    let sent := dispatch u c (min room (min u.unsent.length (payloadLimit u)))
    ({ sent.1 with overrideAt := none }, sent.2)
  else if keepAliveEligible t ∧ due t.now t.keepAt then sendKeepAlive t c
  else (t, [])

/-- RFC 9293 section 3.10.7.4: a bare ACK, carrying no text, SYN, FIN or RST. -/
def bareAck : Effect → Bool
  | .segment s => s.ack.isSome && !s.rst && !s.syn && !s.fin && s.data.isEmpty
  | _ => false

/-- RFC 9293 section 3.10.7.4: process queued arrivals before emitting
    ACK segments. Bare ACKs coalesce; data, SYN and FIN carrying ACK wait
    until the end of the batch and then carry current ACK/window fields.
    RST and application reports are not suppressed. Time cannot advance
    between arrivals while batchPending is set. `finishBatch` is the
    internal service when the source has no more arrivals TCP can take;
    an arrival that has no room stays with that source. -/
def holdAcks (more : Bool) (r : Tcb × List Effect × Bool) : Tcb × List Effect × Bool :=
  let deferred := r.2.1.filterMap (fun
    | .segment s => if s.ack.isSome && !s.rst && !bareAck (.segment s) then some s else none
    | _ => none)
  if more then
    ({ r.1 with
      batchPending := true, deferredSegments := r.1.deferredSegments ++ deferred,
      ackDue := if r.2.1.any bareAck then some r.1.now else r.1.ackDue },
      r.2.1.filter (fun e => match e with
        | .segment s => !s.ack.isSome || s.rst
        | _ => true), r.2.2)
  else
    let pending := r.1.deferredSegments.map (fun s => Effect.segment
      { s with header := { s.header with
        ack := wireSeq r.1.rcvNext,
        window := UInt16.ofNat (if s.syn then min 65535 r.1.rcvWindow else advertised r.1) } })
    ({ r.1 with batchPending := false, deferredSegments := [] }, pending ++ r.2.1, r.2.2)

/-- RFC 9293 section 3.9.2.2 and RFC 6633 section 2: Source Quench has no
    effect; a soft error reports without aborting. Packet Too Big and IPv4
    fragmentation-needed are sent to PMTU discovery, not treated as loss.
    The IP service validates ICMP quotes and performs RFC 1191 / RFC 8201
    path updates; its result returns as a pathMtu event. -/
def receiveIcmp (t : Tcb) (e : IcmpError) : Tcb × List Effect :=
  let soft := if e.ipv6 then
      (e.type = 1 && (e.code = 0 || e.code = 3)) ||
      (e.type = 3 && e.code ≤ 1) || (e.type = 4 && e.code ≤ 2)
    else (e.type = 3 && (e.code = 0 || e.code = 1 || e.code = 5)) ||
      (e.type = 11 && e.code ≤ 1) || e.type = 12
  let tooBig := if e.ipv6 then e.type = 2 else e.type = 3 && e.code = 4
  let hard := if e.ipv6 then e.type = 1 && (e.code = 1 || e.code = 4)
    else e.type = 3 && (e.code = 2 || e.code = 3)
  let report := if t.reportErrors then [Effect.icmpReport e] else []
  if t.state = .closed || (!e.ipv6 && e.type = 4) then (t, [])
  else if tooBig then (t, report ++ [.pathDiscovery])
  else if soft then (t, report)
  else if hard then (flush t, report ++ [.error .refused, .reset])
  else (t, [])

/-- RFC 9293 section 3.7.1 and RFC 5681 section 3.1: resegment when the
    path shrinks, and scale cwnd to avoid a burst of smaller segments. -/
def updatePath (t : Tcb) (mtu : Nat) : Tcb :=
  let mss := effectiveMss t.peerMss t.ipv6 mtu t.ipOptionBytes
    (if t.timestampsActive then 12 else 0)
  { t with
    pathMtu := mtu,
    congestion := { t.congestion with
      mss,
      cwnd := if mss < t.congestion.mss then
        max 1 (t.congestion.cwnd * mss / max 1 t.congestion.mss) else t.congestion.cwnd } }

/-- RFC 9293 sections 3.10.1 through 3.10.8: application and wire events
    before the timer bookkeeping of `finalize`. The Bool marks events that
    restart the R2 deadline other than new acknowledgments. SEND in Pending
    is SEND in LISTEN with an unspecified remote socket: the SYN is retained
    but the application has not taken the connection (section 3.10.2). -/
def stepCore (t : Tcb) (c : Choice) : Event → Tcb × List Effect × Bool
  | .activeOpen iss broadcastRemote =>
    if broadcastRemote then (t, [.error .badRemote], false)
    else if t.state = .closed ∨ t.state = .listen then quiet (startSyn t iss false)
    else (t, [.error .exists], false)
  | .passiveOpen =>
    if t.state = .closed then ({ t with state := .listen, passive := true }, [.ok], false)
    else (t, [.error .exists], false)
  | .request syn wait =>
    if t.state = .closed ∧ validEnvelope syn ∧ syn.segment.syn ∧ ¬syn.segment.rst ∧
        syn.segment.ack = none then
      ({ t with
          state := .pending, retainedSyn := some syn.segment, pendingUntil := some (t.now + max 0 wait) },
        [.request], false)
    else (t, [.error .invalid], false)
  | .accept iss =>
    if t.state = .pending then
      match t.retainedSyn with
      | some syn => receiveSegment { t with
          state := .listen, passive := true, pendingUntil := none } c syn iss
      | none => (flush t, [.error .invalid, .reset], false)
    else (t, [.error .invalid], false)
  | .reject =>
    if t.state = .pending then quiet (reject t) else (t, [.error .invalid], false)
  | .write span urgent =>
    let bytes := span.bytes
    if t.state = .listen ∨ t.state = .pending then (t, [.error .unspecified], false)
    else if writable t.state ∧ ¬t.closeQueued then
      if bytes = [] ∧ urgent then (t, [.error .invalid], false)
      else if bytes = [] then
        ({ t with sndUp := if urgent then some (t.sndNext + t.unsent.length) else t.sndUp }, [.ok], false)
      else if t.unsent.length + (t.sndNext - t.sndUna).toNat + bytes.length ≤ t.sendCapacity then
        ({ t with
          unsent := t.unsent ++ bytes,
          sndUp := if urgent then some (t.sndNext + t.unsent.length + bytes.length)
            else t.sndUp }, [], false)
      else (t, [.error .resources], false)
    else (t, [.error (if t.state = .closed then .nonexistent else .closing)], false)
  | .consumed count => quiet (consume t count)
  | .deliver => quiet (deliver t)
  | .close =>
    match t.state with
    | .closed => (t, [.error .nonexistent], false)
    | .pending => quiet (reject t)
    | .listen | .synSent => (flush t, [.error .closing, .closed], false)
    | .synReceived => quiet (sendFin { t with closeQueued := true })
    | .established => quiet (sendFin { t with closeQueued := true, state := .finWaitOne })
    | .closeWait =>
      if t.closeQueued then (t, [.error .closing], false)
      else quiet (sendFin { t with closeQueued := true })
    | .finWaitOne | .finWaitTwo => (t, [if c.closeOk then .ok else .error .closing], false)
    | _ => (t, [.error .closing], false)
  | .reset => quiet (abort t)
  | .segment a iss =>
    if validEnvelope a then
      let routed := if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
        { t with sourceRoute := a.returnRoute } else t
      let routed := updatePath routed routed.pathMtu
      let received := receiveSegment routed c a.segment iss a.ce
      let log := if a.segment.windowScale.any (fun n => 14 < n) then
        [Effect.scaleClamped (a.segment.windowScale.getD 0)] else []
      holdAcks a.more ({ received.1 with lastReceived := t.now, keepProbes := 0, keepAt := none },
        log ++ received.2.1, received.2.2)
    else holdAcks a.more (t, [], false)
  | .finishBatch => holdAcks false (t, [], false)
  | .dispatch count => quiet (dispatch t c count)
  | .poll => quiet (poll t c)
  | .setNagle on => ({ t with nagle := on }, [.ok], false)
  | .setThresholds r1 r2 =>
    if 3 ≤ r1 ∧ r2.all (fun x => decide (100000 ≤ x ∧ retryDuration t.rtt r1 < x)) then
      ({ t with r1, r2 }, [.ok], true)
    else (t, [.error .invalid], false)
  | .setSynTimeout duration =>
    if 180000 ≤ duration ∧ retryDuration t.rtt t.r1 < duration then
      ({ t with r2Syn := duration }, [.ok], true)
    else (t, [.error .invalid], false)
  | .setUserTimeout duration =>
    ({ t with applicationDeadline := some (t.now + duration) }, [.ok], false)
  | .holdWindow on =>
    let u := { t with holdWindow := on }
    let window := receiveWindow u
    let u := { u with rcvWindow := window }
    -- RFC 9293 sections 3.10.7.1 and 3.4.3: the window update is an ACK, so
    -- it goes out only on a synchronized connection (CLOSED sends only
    -- resets, and a recovered connection is CLOSED until it opens again).
    (u, [.ok] ++ if synchronized t.state && decide (advertised t < advertised u) then
      [acknowledgment u] else [], false)
  | .setKeepAlive on idle interval limit =>
    if 0 < idle ∧ 0 < interval ∧ 2 ≤ limit then
      ({ t with
        keepAlive := on, keepIdle := idle, keepInterval := interval,
        keepLimit := limit, keepAt := none, keepProbes := 0 }, [.ok], false)
    else (t, [.error .invalid], false)
  | .setReports on => ({ t with reportErrors := on, reportDelivery := on }, [.ok], false)
  | .setDiffserv value =>
    -- RFC 2474 section 3: the DS field's codepoint is six bits.
    if value.toNat < 64 then ({ t with diffserv := value }, [.ok], false)
    else (t, [.error .invalid], false)
  | .setTtl value => ({ t with ttl := value }, [.ok], false)
  | .setSourceRoute route =>
    if t.state = .closed || t.state = .listen then
      ({ t with sourceRoute := some route, routeFromUser := true }, [.ok], false)
    else (t, [.error .invalid], false)
  | .status =>
    if t.state = .closed then (t, [.error .nonexistent], false)
    else (t, [.status t.state t.unsent.length t.ready.length], false)
  | .urgentStatus =>
    -- RFC 9293 section 3.8.5 (MUST-33): the urgent octets left are those
    -- below RCV.UP the user has not consumed; with no RCV.UP there are none.
    let consumed := t.rcvNext - (if t.peerFin then 1 else 0) - t.ready.length
    (t, [.urgent ((t.rcvUp.map (fun up => (up - consumed).toNat)).getD 0)], false)
  | .icmp e => quiet (receiveIcmp t e)
  | .pathMtu mtu =>
    if (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535) then (updatePath t mtu, [], false)
    else (t, [.error .invalid], false)
  | .probePath mtu =>
    if (if t.ipv6 then 1280 else 68) ≤ mtu ∧ mtu ≤ (if t.ipv6 then 65575 else 65535) then
      let probed := updatePath t mtu
      let sent := dispatch probed c (payloadLimit probed)
      let marked := sent.1.outstanding.map (fun s =>
        if t.sndNext = s.start ∧ ¬s.data.isEmpty then { s with probeMtu := some mtu } else s)
      ({ sent.1 with
        pathMtu := t.pathMtu, outstanding := marked,
        congestion := { sent.1.congestion with
          mss := t.congestion.mss,
          cwnd := min t.congestion.cwnd sent.1.congestion.cwnd } }, sent.2, false)
    else (t, [.error .invalid], false)
  | .illegalOptions =>
    if c.illegalOptionReset && synchronized t.state then quiet (abort t) else (t, [], false)
  | .recover => ({ (flush t) with quietUntil := some (t.now + seconds 120) }, [.reset], false)

/-- RFC 9293 section 3.8.5: with no urgent pointer received the query
    reports no urgent data, whatever RCV.NXT, the FIN and the ready text. -/
theorem urgentStatus_no_pointer (t : Tcb) (c : Choice) (absent : t.rcvUp = none) :
    stepCore t c .urgentStatus = (t, [.urgent 0], false) := by
  simp [stepCore, absent]

/-- RFC 9293 section 3.3.2: states in which the connection holds sequence space. -/
def holdsSequence : State → Bool
  | .closed | .pending | .listen => false
  | _ => true

/-- RFC 6298 section 5: sequence space is outstanding. -/
def live (t : Tcb) : Bool := holdsSequence t.state && decide (t.sndUna < t.sndNext)

/-- RFC 9293 section 3.8.3 (MUST-23): the R2 that applies to the earliest entry. -/
def r2For (t : Tcb) : Option Tick :=
  if t.outstanding.head?.any (fun s : Sent => s.syn) then some t.r2Syn else t.r2

/-- RFC 9293 section 3.10.7.4: a non-RST segment that acknowledges RCV.NXT. -/
def carriesAck (rcvNext : Int) : Effect → Bool
  | .segment s => !s.rst && s.ack == some (wireSeq rcvNext)
  | _ => false

/-- RFC 6298 section 5 and rule 5.4: the step sent the earliest unacknowledged
    entry again (`retransmitHead` counts each transmission of it). -/
def resent (before after : Tcb) : Bool :=
  match before.outstanding.head?, after.outstanding.head? with
  | some s, some s' => decide (s.start = s'.start) && decide (s.transmissions < s'.transmissions)
  | _, _ => false

/-- RFC 6298 section 5: the earliest time the retransmission timer may
    resend the earliest entry, one RTO after its last transmission. -/
def timerFloor (t : Tcb) : Tick :=
  (t.outstanding.head?.map (fun s : Sent => s.sentAt)).getD t.now + t.rtt.rto

/-- RFC 3168 sections 6.1.2, 6.1.4, 6.1.5 and 6.1.6: ECT and CWR apply
    only to a first transmission of new data, never a probe or SYN. -/
def newData (before after : Tcb) (p : Segment) : Bool :=
  !p.syn && !p.rst && !p.data.isEmpty && decide (before.sndWindow > 0) &&
    decide (before.sndNext ≤ liftSeq before.sndNext p.seq) &&
    !after.outstanding.any (fun s => s.probe && wireSeq s.start == p.seq)

/-- RFC 7323 sections 3.2 and 4.3, RFC 2018 sections 2 to 4, RFC 3168
    section 6.1: append negotiated semantic options and feedback flags.
    The codec chooses alignment and padding; these types match its options. -/
def decorate (before t : Tcb) (p : Segment) : Segment :=
  let p := if p.ack.isSome && !p.rst then
    { p with header := { p.header with
      ack := wireSeq t.rcvNext,
      window := UInt16.ofNat (if p.syn then min 65535 t.rcvWindow else advertised t) } } else p
  let ts := t.timestampsActive || (p.syn && !p.ack.isSome && t.timestampsEnabled)
  let options := if p.rst && p.timestamps.isSome then p.options else if ts then
      (p.options.filter (fun o => match o with | .timestamps _ _ => false | _ => true)) ++ [.timestamps (timestamp t)
        (if p.ack.isSome then (t.tsRecent.map (·.1)).getD 0 else 0)]
    else p.options
  let blocks := reportBlocks t (!p.data.isEmpty)
  let options := if p.syn && t.sackEnabled then options ++ [.sackPermitted]
    else if !p.rst && !blocks.isEmpty && p.ack.isSome then
      options ++ [.sack (blocks.map (fun b => ⟨wireSeq b.1, wireSeq b.2⟩))] else options
  let ece := if p.syn then
      if p.ack.isSome then t.ecnActive else t.ecnEnabled
    else !p.rst && t.ecnActive && t.echoCe
  let cwr := if p.syn then !p.ack.isSome && t.ecnEnabled
    else t.ecnActive && t.cwrPending && newData before t p
  let up := if p.syn || p.rst then none else urgentField t (liftSeq t.sndNext p.seq)
  { p with options, header := { p.header with
    urgent := UInt16.ofNat (up.getD 0),
    flags := { p.header.flags with ece, cwr, urg := up.isSome } } }

/-- RFC 7323 section 4 and RFC 6298 section 3: the end of the
    retransmission-queue entry a segment ending at `e` was sent from. The
    timestamp of a transmission is kept under its entry and forgotten once
    the entry is acknowledged in full; a retransmission the queue had no
    place to split shares its entry's record (RFC 9293 section 3.10.7.4). -/
def entryEnd (t : Tcb) (e : Int) : Option Int :=
  (t.outstanding.find? (fun s => decide (s.start < e ∧ e ≤ s.start + s.length))).map
    (fun s => s.start + s.length)

/-- RFC 7323 sections 2.4, 4.3 and 5.4: outgoing ACKs record the maximum
    right edge actually announced and Last.ACK.sent. Timestamp send history
    belongs to the engine, not an unconstrained RTT-sample input. RFC 2018
    section 4 records blocks actually reported for repetition. -/
def finishEffects (before t : Tcb) (effects : List Effect) : Tcb × List Effect :=
  let piggyback := effects.any (fun
    | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
    | _ => false)
  let effects := if piggyback then effects.filter (fun e => !bareAck e) else effects
  effects.foldl (fun (acc : Tcb × List Effect) effect => match effect with
    | .segment raw =>
      let wireState := if raw.rst && !holdsSequence acc.1.state then
          { acc.1 with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
        else acc.1
      let p := decorate before wireState raw
      let ack := p.ack.map (liftSeq acc.1.rcvNext)
      let ts := p.timestamps
      let right := ack.map (fun a => a + ((p.window * 2 ^
        (if p.syn then 0 else acc.1.receiveScale) : Nat) : Int))
      let next := { acc.1 with
        lastAckSent := if p.rst then acc.1.lastAckSent else ack.getD acc.1.lastAckSent,
        maxRcvRight := if p.rst then acc.1.maxRcvRight else
          max acc.1.maxRcvRight (right.getD acc.1.maxRcvRight),
        tsHistory := if p.rst || segmentLength p = 0 then acc.1.tsHistory else
          match entryEnd acc.1 (liftSeq acc.1.sndNext p.seq + segmentLength p) with
          | none => acc.1.tsHistory
          | some key =>
            (ts.toList.map (fun v => (v.1, acc.1.now, key)) ++
              acc.1.tsHistory.filter (fun h => h.2.2 != key)).filter
              (fun h => decide (acc.1.sndUna < h.2.2)),
        tsLastSent := if ts.isSome then timestamp acc.1 else acc.1.tsLastSent,
        tsClockStart := if ts.isSome && timestamp acc.1 != acc.1.tsLastSent then
          liftSeq acc.1.sndNext p.seq else acc.1.tsClockStart,
        sackHistory := if !p.rst && !p.syn && p.ack.isSome then
          p.options.flatMap (fun
            | .sack blocks => blocks.map (fun b =>
              (liftSeq acc.1.rcvNext b.left, liftSeq acc.1.rcvNext b.right))
            | _ => []) else acc.1.sackHistory,
        cwrPending := acc.1.cwrPending && !p.header.flags.cwr }
      (next, acc.2 ++ [.segment p])
    | other => (acc.1, acc.2 ++ [other])) (t, [])

/-- RFC 6298 section 5: start and stop the retransmission timer with
    outstanding sequence space, and restart it on new ACKs and retransmission.
    Conservative choices can postpone the recommended deadline, never
    advance it. The floor governs timer expiry, not the separate fast
    retransmit and simultaneous-open triggers (RFC 5681 section 3.2,
    RFC 9293 section 3.10.7.3).

    RFC 9293 section 3.8.3: R2 ages from the first transmission of the
    earliest remaining entry, survives partial ACKs, and refreshes on a
    live peer's response beyond its advertised window or a timeout setting.
    A response while the peer window is closed or retracted keeps R2 beyond
    the next scheduled probe, with a full R2 interval to answer it. Otherwise
    exponential probe spacing could outgrow R2 and kill a responsive peer
    (section 3.8.6.1). Infinite R2 stays infinite. R1 notification applies
    to all retransmits. An explicit application timeout remains independent.

    Sections 3.8.4 and 3.8.6: maintain keep-alive, persist, SWS and delayed
    ACK timers. Any emitted segment with the current cumulative ACK settles
    the delayed ACK and its counters. All timer firing uses TimerAdvance. -/
def finalize (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb) (effects : List Effect) :
    Tcb × List Effect :=
  let count := (after.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0
  let oldCount := (before.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0
  let advice := resent before after && decide (after.r1 ≤ count)
  let effects := effects ++ (if advice then [.negativeAdvice] else []) ++
    (if advice && decide (oldCount < after.r1) && after.reportDelivery then [.deliveryProblem] else [])
  let reduced := after.ecnActive && decide (after.congestion.cwnd < before.congestion.cwnd)
  let decorated := finishEffects before
    { after with
      cwrPending := after.cwrPending || reduced,
      congestionEnd := if reduced then max after.sndNext after.congestionEnd else after.congestionEnd }
    effects
  let after := decorated.1
  let effects := decorated.2
  let running := live after
  let advanced := !holdsSequence before.state || decide (before.sndUna < after.sndUna)
  let acked := effects.any (carriesAck after.rcvNext)
  let recommended := if advanced || resent before after || after.retransmitAt.isNone then
      after.now + after.rtt.rto
    else after.retransmitAt.getD (after.now + after.rtt.rto)
  let recommended := max (timerFloor after) recommended
  let retransmitAt := if !running then none
    else match c.retransmitDeadline with
      | some d => some (max recommended d)
      | none => some recommended
  ({ after with
     retransmitAt,
     userDeadline := if !running then none
       else if refresh then
         (r2For after).map (fun duration =>
           max after.now (retransmitAt.getD after.now) + duration)
       else if advanced || before.userDeadline.isNone then
         (r2For after).map (fun duration =>
           (after.outstanding.head?.map (fun s => s.firstSentAt)).getD after.now + duration)
       else before.userDeadline,
     probeAt := if persisting after then after.probeAt.or (some (after.now + after.rtt.rto))
       else none,
     probeInterval := if before.probeAt.isNone then after.rtt.rto else after.probeInterval,
     keepAt := if keepAliveEligible after then
       after.keepAt.or (some (after.lastReceived + after.keepIdle)) else none,
     overrideAt := if after.unsent.isEmpty || !sending after || payloadLimit after = 0 ||
         decide (after.sndUna +
           (min after.sndWindow (after.congestion.cwnd + limitedTransmit after.congestion) : Nat) ≤
             after.sndNext) then none
       else if after.overrideAt.isNone || decide (before.sndNext < after.sndNext) then
         some (after.now + after.overrideTimeout)
       else after.overrideAt,
     ackDue := if acked then none else after.ackDue,
     unackedBytes := if acked then 0 else after.unackedBytes,
     unackedSegments := if acked then 0 else after.unackedSegments }, effects)

/-- RFC 9293 section 3.10.8: set the TCB clock for the event. The clock
    never runs backwards. -/
def advance (t : Tcb) (time : Tick) : Tcb := { t with now := max t.now time }

/-- RFC 9293 sections 3.4.2 and 3.4.3: after loss of sequence-space memory,
    do not emit segments for one MSL. Configuration and RECEIVE calls may
    still be processed during quiet time. -/
def quietBlocked (t : Tcb) : Event → Bool
  | .activeOpen _ _ | .accept _ | .request _ _ | .segment _ _ | .dispatch _ =>
    t.quietUntil.any (fun d => decide (t.now < d))
  | _ => false

/-- RFC 9293 sections 3.10.1 through 3.10.8: one event at one time under one
    choice. Every deadline it sets and every RTT sample it takes is measured
    from this time. -/
def step (t : Tcb) (c : Choice) (time : Tick) (e : Event) : Tcb × List Effect :=
  let t0 := advance t time
  let r := if quietBlocked t0 e then (t0, [], false) else stepCore t0 c e
  finalize t0 c r.2.2 r.1 r.2.1

/-- RFC 9293 sections 3.3 and 3.10.1: copy configuration into a fresh TCB;
    sequence positions, receive text, queued commands and timer histories
    cannot be supplied as initial state. Recovery without saved sequence
    knowledge uses quiet time; a first boot with no earlier traffic need not. -/
def initial (c : Tcb) (recovery : Bool := false) : Tcb :=
  { nagle := c.nagle, overrideTimeout := c.overrideTimeout, r1 := c.r1, r2 := c.r2,
    r2Syn := c.r2Syn, reportDelivery := c.reportDelivery, challengeLimit := c.challengeLimit,
    challengeInterval := c.challengeInterval, offeredScale := c.offeredScale,
    sendCapacity := c.sendCapacity, sentCapacity := c.sentCapacity,
    receiveCapacity := c.receiveCapacity,
    rcvWindow := if c.holdWindow then 0 else min 65535 c.receiveCapacity,
    localMss := c.localMss, mmsR := c.mmsR, byteCounting := c.byteCounting,
    sendFraction := c.sendFraction, receiveFraction := c.receiveFraction, timerSlack := c.timerSlack,
    ipv6 := c.ipv6, pathMtu := c.pathMtu, ipOptionOctets := c.ipOptionOctets,
    timestampsEnabled := c.timestampsEnabled,
    scaleEnabled := c.scaleEnabled, tsOffset := c.tsOffset, initialRto := c.initialRto,
    rtt := { granularity := c.rtt.granularity, ceiling := c.rtt.ceiling, rto := c.initialRto },
    ecnEnabled := c.ecnEnabled, ackMitigation := c.ackMitigation,
    sackEnabled := c.sackEnabled, diffserv := c.diffserv,
    ttl := c.ttl, sourceRoute := c.sourceRoute, routeFromUser := c.routeFromUser,
    reportErrors := c.reportErrors, holdWindow := c.holdWindow,
    keepAlive := c.keepAlive, keepIdle := c.keepIdle, keepInterval := c.keepInterval,
    keepLimit := c.keepLimit,
    quietUntil := if recovery then some (seconds 120) else none }

/-- RFC 9293 section 3.4.1: the ISS is a 32-bit clock ticking every four
    microseconds plus a keyed function of the socket pair (MUST-8, SHLD-1).
    `IssSource.Keyed` constrains F() to the supplied entropy model's key;
    binding that model to the implementation's private stream remains open. -/
structure IssSource where
  key : Nat
  pair : Nat
  keyed : Nat → Nat → Nat

/-- RFC 9293 section 3.4.1: the ISS the source gives at a time. -/
def IssSource.at (src : IssSource) (now : Tick) : Int :=
  (now * 250 : Nat) + (src.keyed src.key src.pair : Int)

/-- RFC 9293 section 3.10.8: deadlines serviced during ticks. -/
def deadlines (t : Tcb) : List Tick :=
  [t.pendingUntil, t.applicationDeadline, if failureReady t then t.userDeadline else none,
    t.timeWaitUntil, t.retransmitAt, t.ackDue, t.probeAt, t.overrideAt, t.keepAt].filterMap id

/-- RFC 9293 sections 3.10.3 and 3.10.7.4: a delivery would answer a RECEIVE
    with the end of the stream: the peer's FIN is taken, the application has
    consumed all the text before it, and EOF is not yet given. Text is read
    where it lies, with no delivery. -/
def Deliverable (t : Tcb) : Prop :=
  t.peerFin = true ∧ t.ready = [] ∧ t.endSent = false

/-! ## Endpoint interface and output queues -/

/-- RFC 9293 sections 3.1 and 3.9.1.1: endpoint addresses and sockets.
    IP owns address assignment, directed broadcasts, routing and reassembly. -/
inductive Address where
  | v4 (value : UInt32)
  | v6 (value : Fin (2 ^ 128))
  deriving DecidableEq

/-- RFC 9293 section 3.1: distinguish the IP pseudoheader families. -/
def Address.isV6 : Address → Bool
  | .v4 _ => false
  | .v6 _ => true

/-- RFC 9293 section 3.9.1.1: reject multicast and limited broadcast OPENs;
    IP additionally identifies directed broadcasts from interface masks. -/
def Address.group : Address → Bool
  | .v4 a => a.toNat / 2 ^ 28 == 14 || a.toNat == 2 ^ 32 - 1
  | .v6 a => a.val / 2 ^ 120 == 255

/-- RFC 9293 section 3.9.1.1: address and port identify one socket. -/
structure Socket where
  address : Address
  port : UInt16
  deriving DecidableEq

/-- RFC 9293 sections 3.3.1 and 3.9.1.1: a connection has two sockets. -/
structure SocketPair where
  localSocket : Socket
  remoteSocket : Socket
  deriving DecidableEq

/-- RFC 9293 section 3.4.1: an injective representation of the socket pair
    used as the keyed ISS function's connection identifier. -/
def Address.key : Address → Nat
  | .v4 a => 2 * a.toNat
  | .v6 a => 2 * a.val + 1

/-- RFC 9293 section 3.4.1: combine the socket identifiers without collisions. -/
def SocketPair.key (p : SocketPair) : Nat :=
  (p.localSocket.address.key * 65536 + p.localSocket.port.toNat) * (2 ^ 129 * 65536) +
    p.remoteSocket.address.key * 65536 + p.remoteSocket.port.toNat

/-- RFC 9293 section 3.4.1: bind the fixed keyed ISS source to the actual connection. -/
def IssSource.forPair (src : IssSource) (pair : SocketPair) : IssSource :=
  { src with pair := pair.key }

/-- RFC 9293 section 3.1: an address as the octets IP carries, most
    significant first (4 for IPv4, 16 for IPv6). -/
def Address.octets : Address → Wire.Bytes
  | .v4 a => Wire.beBytes 4 a.toNat
  | .v6 a => Wire.beBytes 16 a.val

/-- RFC 9293 section 3.4.1: (localip, localport, remoteip, remoteport), the
    input of F() in the shared entropy spec's form. -/
def SocketPair.isnInput (p : SocketPair) : EntropySpec.SocketPair :=
  { localAddress := p.localSocket.address.octets, localPort := p.localSocket.port.toNat,
    remoteAddress := p.remoteSocket.address.octets, remotePort := p.remoteSocket.port.toNat }

/-- RFC 6528 section 3: F() is a pseudorandom function. The shared entropy
    spec's `prf` is one when its generator is, so the engine fixes the
    generator to ChaCha20 (`EntropySpec.Generator.chacha20`, the entropy
    spec's default and core's stream). -/
abbrev isnGenerator : EntropySpec.Generator := EntropySpec.Generator.chacha20

/-- The ISN key drawn from the creation seed: `E` is a supplied entropy
    model. In every state `E` reaches from `seed`, `key` is the 32 bytes of
    `seed`'s ChaCha20 keystream at the `Secret.isnKey` window, and that
    window shares no byte with any other draw (`EntropySpec.Separate`). These
    are the key clauses of `EntropySpec.IsnObligations` (`separate`,
    `iss_spec`) for `isnGenerator`. -/
def IsnKeyDrawn (E : EntropySpec.Engine) (seed key : EntropySpec.Seed) : Prop :=
  EntropySpec.Separate isnGenerator E ∧
    ∀ e, E.Reachable seed e → ∃ q, E.window e (.secret .isnKey) = some q ∧
      key = EntropySpec.keyAt isnGenerator seed q

/-- The smallest engine that draws an ISN key: its state is the seed it was
    created with, it never moves, its stream stands after the 32 bytes it
    drew at creation, and its only window is `Secret.isnKey` at position 0. -/
private def exIsnEngine : EntropySpec.Engine where
  State := EntropySpec.Seed
  Key := Unit
  create := id
  Next _ _ := False
  stream s := ⟨s, 32⟩
  row _ _ := none
  window _ u := match u with
    | .secret .isnKey => some 0
    | _ => none

private theorem exIsnEngine_separate (G : EntropySpec.Generator) :
    EntropySpec.Separate G exIsnEngine where
  create_stream _ := rfl
  stream_bounded _ _ _ := by
    show 32 ≤ EntropySpec.keystreamLength
    unfold EntropySpec.keystreamLength
    omega
  row_bounded _ _ _ _ _ h := by simp [exIsnEngine] at h
  stream_forward _ _ _ _ hn := (hn : False).elim
  row_fork _ _ _ _ _ h := by simp [exIsnEngine] at h
  window_none_of_row_none _ _ _ _ _ := rfl
  behind _ _ u p _ h := by
    rcases u with _ | (_ | _ | _ | _ | _ | _) <;> simp [exIsnEngine] at h
    subst h
    show 0 + 32 ≤ 32
    omega
  apart _ _ u v p q _ huv hu hv := by
    exfalso
    apply huv
    rcases u with _ | (_ | _ | _ | _ | _ | _) <;> simp [exIsnEngine] at hu
    rcases v with _ | (_ | _ | _ | _ | _ | _) <;> simp [exIsnEngine] at hv
    rfl
  window_fresh _ _ _ _ _ _ hn _ := (hn : False).elim
  row_forward _ _ _ _ _ _ _ hn _ _ _ := (hn : False).elim

/-- The ISN key of the engine created from any
    seed is that seed's keystream at the engine's `Secret.isnKey` window. -/
private theorem exIsnKeyDrawn (seed : EntropySpec.Seed) :
    IsnKeyDrawn exIsnEngine seed (EntropySpec.keyAt isnGenerator seed 0) :=
  ⟨exIsnEngine_separate _, fun _ _ => ⟨0, rfl, rfl⟩⟩

/-- The only key `exIsnEngine` draws from a seed. -/
private theorem exIsnKey_eq {seed key : EntropySpec.Seed} (h : IsnKeyDrawn exIsnEngine seed key) :
    key = EntropySpec.keyAt isnGenerator seed 0 := by
  obtain ⟨q, hq, hkey⟩ := h.2 _ .create
  have hq0 : q = 0 := by simpa [exIsnEngine] using hq.symm
  subst hq0
  exact hkey

/-- A key fixed in advance is not the engine's draw.
    The public zero seed is not the key drawn from it: the drawn key starts
    with byte 0x76, the first byte of RFC 8439 A.1 test vector 1. -/
example : ¬IsnKeyDrawn exIsnEngine EntropySpec.Examples.zeroSeed EntropySpec.Examples.zeroSeed := by
  intro h
  have hkey := exIsnKey_eq h
  have first : ((EntropySpec.keyAt isnGenerator
      EntropySpec.Examples.zeroSeed 0).bytes.take 1).map (·.val) = [0x76] := by
    decide +kernel
  rw [← hkey] at first
  exact absurd first (by decide)

/-- An engine that never draws the ISN key meets
    `IsnKeyDrawn` for no key at all. -/
example (key : EntropySpec.Seed) :
    ¬IsnKeyDrawn { exIsnEngine with window := fun _ _ => none }
      EntropySpec.Examples.zeroSeed key := by
  intro ⟨_, h⟩
  obtain ⟨q, hq, _⟩ := h _ .create
  cases hq

/-- RFC 9293 section 3.4.1 (MUST-9: "F() MUST NOT be computable from the
    outside") and RFC 6528 section 3: `srcOf seed` is the ISS source of the
    engine the world created from the secret seed `seed`, and `E` is a
    supplied entropy model, not bound to its implementation. For every
    seed, F() is the entropy spec's keyed PRF of the socket pair over ChaCha20
    (`EntropySpec.isnHash` over `isnGenerator`), under the key
    `E` drew from that seed (`IsnKeyDrawn`): the seed's
    keystream at `E`'s `Secret.isnKey` window, which no other draw in `E`
    uses. This is the form of `EntropySpec.IsnObligations.iss_spec` for
    every seed. An F() fixed in advance fails it. The source may represent
    the key by its existing `key` field. That an observer cannot compute
    F() rests on ChaCha20 being a pseudorandom function and on the world
    keeping the seed from the observer; neither is proved here. OPEN:
    separation from the implementation's actual other draws is not enforced. -/
def IssSource.Keyed (E : EntropySpec.Engine) (srcOf : EntropySpec.Seed → IssSource) : Prop :=
  ∀ seed, ∃ key : EntropySpec.Seed, IsnKeyDrawn E seed key ∧ ∀ pair : SocketPair,
    (srcOf seed).keyed (srcOf seed).key pair.key =
      EntropySpec.isnHash isnGenerator key pair.isnInput

/-- RFC 9293 section 3.9.2, RFC 7323 section 5.7 and RFC 3168 section 6.1:
    the codec receives a semantic Segment and the ultimate socket pair for
    its pseudoheader. IP uses these per-connection settings on every send,
    including retransmissions, RSTs and ACKs. -/
structure Outgoing where
  pair : SocketPair
  segment : Segment
  diffserv : UInt8
  ttl : UInt8
  sourceRoute : Option (List Nat)
  dontFragment : Bool
  ecn : Nat
  pathMtuLimit : Nat
  deriving DecidableEq

/-- RFC 9293 section 3.7.2 and RFC 7323 section 5.7: the independent IP
    discovery service's complete actual results, indexed by public step.
    Limits include IP headers. A probe authorization names one sequence
    position and packet size; it is not confirmation of delivery. The service
    validates ICMP and probe results under RFC 1191, RFC 8201 and RFC 4821.
    Conformance below compares TCP state and requests against this source;
    omitting a reduction or inventing a probe authorization fails that
    contract. Proving this service's implementation belongs to IP. -/
structure PathMtuService where
  limit : Nat → SocketPair → Nat
  probe : Nat → SocketPair → Option (Seq × Nat)

/-- RFC 9293 section 3.9.2: queued lower-layer requests. -/
inductive IpOutput where
  | send (packet : Outgoing)
  | negativeAdvice (pair : SocketPair)
  | discoverPath (pair : SocketPair)
  | pathAck (pair : SocketPair) (ack : Seq)
  deriving DecidableEq

/-- RFC 9293 section 3.9: one bound connection, with persistent FIFO output
    queues. The host owns socket selection and connection names. The
    capacities are settings: how many IP requests and application results
    the engine holds before it stops taking input, and the room it keeps
    while a batch of arrivals is pending for what the arrival ending the
    batch sends (`Engine.Fits`). -/
structure Engine where
  pair : SocketPair
  tcb : Tcb
  ipQueue : List IpOutput := []
  userQueue : List Effect := []
  previousTimeWait : Option Tcb := none
  ipCapacity : Nat := 256
  userCapacity : Nat := 256
  batchReserve : Nat := 16

/-- The engine holds no more output than its capacities. Segments deferred
    to the end of a batch of arrivals (RFC 9293 section 3.10.7.4, MUST-59)
    are output it holds, and only the arrival ending the batch releases
    them, so while a batch is pending the engine keeps `batchReserve` places
    free for what that arrival sends. An input whose result does not fit is
    not taken (`EngineStep`): it stays with the neighbor that offered it,
    and to TCP an arrival left there is a segment not yet received. -/
abbrev Engine.Fits (e : Engine) : Prop :=
  e.ipQueue.length + e.tcb.deferredSegments.length +
      (if e.tcb.batchPending then e.batchReserve else 0) ≤ e.ipCapacity ∧
    e.userQueue.length ≤ e.userCapacity

/-- A bare ACK and nothing else: the ACK control alone, no text, no SACK
    block. -/
def aloneAck (p : Segment) : Bool :=
  let f := p.header.flags
  f.ack && !f.cwr && !f.ece && !f.urg && !f.psh && !f.rst && !f.syn && !f.fin &&
    p.data.isEmpty && !sackOption p

/-- RFC 9293 section 3.10.7.4 (MUST-58): "the processing of received
    segments MUST be implemented to aggregate ACK segments whenever
    possible". A bare ACK `p` replaces the newest IP request, not yet
    drained, when that is a bare ACK with the same sequence and
    acknowledgment numbers: `p` carries the newer window and timestamps and
    acknowledges everything the replaced one did. Only while no text is held
    above a gap (`t.held`, the TCB after the event) and neither carries a
    SACK block, so RFC 5681 section 4.2's immediate duplicate ACK for text
    above a gap is never one of the two. -/
def replacesQueuedAck (t : Tcb) (queue : List IpOutput) (p : Segment) : Bool :=
  let queued : Bool := match queue.getLast? with
    | some (.send q) =>
      aloneAck q.segment && q.segment.header.seq == p.header.seq &&
        q.segment.header.ack == p.header.ack
    | _ => false
  aloneAck p && t.held.isEmpty && queued

/-- The request `enqueue` makes of a segment `p` the TCB `t` sends: the
    connection's ports and IP settings, never fragmented, at the probe size of
    the outstanding entry it starts or else the path MTU (RFC 1191, RFC 8201),
    ECN-capable when it carries new data (RFC 3168 section 6.1.5). -/
def outgoingOf (before : Engine) (t : Tcb) (p : Segment) : Outgoing :=
  let p := { p with header := { p.header with
    srcPort := before.pair.localSocket.port, dstPort := before.pair.remoteSocket.port } }
  { pair := before.pair, segment := p,
    diffserv := t.diffserv, ttl := t.ttl, sourceRoute := t.sourceRoute,
    dontFragment := true,
    pathMtuLimit := ((t.outstanding.find? (fun s => wireSeq s.start == p.seq)).bind
      (fun s => s.probeMtu)).getD t.pathMtu,
    ecn := if t.ecnActive && newData before.tcb t p then 2 else 0 }

/-- `enqueue`'s step for one effect of a result whose TCB is `t`: a segment,
    advice or path request to the IP queue, a bare ACK in place of a queued
    one it replaces (`replacesQueuedAck`), anything else to the application. -/
def enqueueEffect (before : Engine) (t : Tcb) (out : Engine) (effect : Effect) : Engine :=
  match effect with
  | .segment p =>
    let packet := outgoingOf before t p
    { out with ipQueue :=
        if replacesQueuedAck t out.ipQueue packet.segment then out.ipQueue.dropLast ++ [.send packet]
        else out.ipQueue ++ [.send packet] }
  | .negativeAdvice => { out with ipQueue := out.ipQueue ++ [.negativeAdvice before.pair] }
  | .pathDiscovery => { out with ipQueue := out.ipQueue ++ [.discoverPath before.pair] }
  | .pathAck ack => { out with ipQueue := out.ipQueue ++ [.pathAck before.pair ack] }
  | other => { out with userQueue := out.userQueue ++ [other] }

/-- RFC 9293 sections 3.9 and 3.10: enqueue every result exactly once,
    a bare ACK in place of a queued one it replaces (`replacesQueuedAck`).
    Congestion control and timestamps were processed before queueing.
    Draining is observation of an already-issued transmission request.
    Section 3.6 requires returning to TIME-WAIT when a reused SYN proves an
    old duplicate. Retain the complete old TCB while the new SYN-RECEIVED
    handshake is pending; a reset or duplicate SYN that returns it to LISTEN
    restores that TCB and conservatively restarts its two-MSL linger. The
    segments the old TCB had deferred to the end of a batch (section
    3.10.7.4) were dropped with it when the SYN reused the connection
    (`flush`), so the restored TCB defers none. -/
def enqueue (before : Engine) (result : Tcb × List Effect) : Engine :=
  let saved := if before.tcb.state = .timeWait ∧ result.1.state = .synReceived then
    some before.tcb else before.previousTimeWait
  let result := if before.tcb.state = .synReceived ∧ result.1.state = .listen then
    match saved with
    | some old =>
      (enterTimeWait { old with now := result.1.now, deferredSegments := [] }, result.2)
    | none => result
    else result
  let saved := if result.1.state = .synReceived then saved else none
  result.2.foldl (enqueueEffect before result.1)
      { before with tcb := result.1, previousTimeWait := saved }

/-- The earliest armed deadline, before accounting for output capacity. -/
def nextDeadline (t : Tcb) : Option Tick :=
  (deadlines t).foldl (fun acc d => some (min (acc.getD d) d)) none

/-- One bounded timer service at the supplied clock time. RFC 6298 section
5 restarts retransmission spacing from the actual retry, not a missed past
deadline. Other due timers remain armed for another step at this time.
When no allowed result fits, the clock advances without consuming the
deadline; draining output can make that service possible again. -/
inductive TimerAdvance : Engine → Tick → Engine → Prop where
  | done (s : Engine) (target : Tick)
      (forward : s.tcb.now ≤ target)
      (clear : ∀ d ∈ deadlines s.tcb, target < d) :
      TimerAdvance s target { s with tcb := advance s.tcb target }
  | service (s next : Engine) (target deadline : Tick) (c : Choice)
      (earliest : nextDeadline s.tcb = some deadline)
      (elapsed : max s.tcb.now deadline ≤ target)
      (choice : Allowed s.tcb c)
      (result : next = enqueue s (step s.tcb c target .poll))
      (room : next.Fits) : TimerAdvance s target next
  | blocked (s : Engine) (target deadline : Tick)
      (earliest : nextDeadline s.tcb = some deadline)
      (elapsed : max s.tcb.now deadline ≤ target)
      (full : ∀ c, Allowed s.tcb c →
        ¬(enqueue s (step s.tcb c target .poll)).Fits) :
      TimerAdvance s target { s with tcb := advance s.tcb target }

/-- The next timer service the engine can perform. A due timer asks for
another step now; output blockage waits for a drain, without a busy wake.
Reception batches must finish before timers. This is the timer component
of the eventual machine wake, alongside dispatch and owned delivery. -/
noncomputable def timerWake (s : Engine) : Option Tick := by
  classical
  exact if s.tcb.batchPending then none else
    match nextDeadline s.tcb with
    | none => none
    | some deadline =>
      let moment := max s.tcb.now deadline
      if ∃ c, Allowed s.tcb c ∧ (enqueue s (step s.tcb c moment .poll)).Fits
      then some moment else none

/-- RFC 9293 sections 3.9 and 3.10: user and IP events use the existing
    clock. Dispatch and delivery are internal service events; the engine
    must service them under DispatchFair and DeliveryPrompt, rather than
    requiring an application to manufacture such calls. -/
inductive Input where
  | event (event : Event)
  | tick (milliseconds : Nat)
  | drainIp
  | drainUser

/-- RFC 9293 section 3.9: draining exposes a queued result, if present. -/
inductive Observation where
  | none
  | ip (output : Option IpOutput)
  | user (output : Option Effect)

/-- RFC 9293 section 3.4.1: sequence numbers are drawn by the engine, not
    supplied freely by a peer or application. The fixed source is the
    secret keyed PRF service described in the interface contract. -/
def Event.freshIss (src : IssSource) (now : Tick) : Event → Prop
  | .activeOpen iss _ | .accept iss | .segment _ iss => wireSeq iss = wireSeq (src.at now)
  | _ => True

/-- The ISS an event carries is the engine's representative, in the cycle
`[2^32, 2^33)`. Its wire value alone is fixed by `Event.freshIss`. -/
def Event.IssInCycle : Event → Prop
  | .activeOpen iss _ | .accept iss | .segment _ iss => 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33
  | _ => True

/-- RFC 9293 sections 3.9 and 3.10: the public sans-I/O transition relation.
    A tick polls at most once, at the supplied time. The wake observation
    schedules remaining due work, including after output has been drained.
    Queued input batches must be serviced before ticks or other events,
    as required by the batch premises. `finishBatch` ends a pending batch
    without needing another arrival, before ticking or retrying input
    whose result did not fit. An event is taken only when its
    result fits the output capacities (`Engine.Fits`); otherwise there is
    no transition and the event stays with whoever offered it. Output
    draining changes only its queue. -/
inductive EngineStep (src : IssSource) : Engine → Input → Observation → Engine → Prop where
  | event (s : Engine) (e : Event) (c : Choice)
      (choice : Allowed s.tcb c) (iss : e.freshIss (src.forPair s.pair) s.tcb.now)
      (batch : (s.tcb.batchPending = false ∨ ∃ a iss, e = .segment a iss) ∨ e = .finishBatch)
      (room : (enqueue s (step s.tcb c s.tcb.now e)).Fits) :
      EngineStep src s (.event e) .none (enqueue s (step s.tcb c s.tcb.now e))
  | tick (s last : Engine) (milliseconds : Nat)
      (batch : s.tcb.batchPending = false)
      (timers : TimerAdvance s (s.tcb.now + milliseconds) last) :
      EngineStep src s (.tick milliseconds) .none last
  | drainIp (s : Engine) :
      EngineStep src s .drainIp (.ip s.ipQueue.head?) { s with ipQueue := s.ipQueue.drop 1 }
  | drainUser (s : Engine) :
      EngineStep src s .drainUser (.user s.userQueue.head?) { s with userQueue := s.userQueue.drop 1 }

/-- RFC 9293 section 3.10: a public execution begins with fresh protocol
    state, empty output queues and no TIME-WAIT incarnation held for reuse
    (section 3.6 restores one only from an actual earlier connection). Every
    later state is produced by the public transition relation, including all
    intermediate timer work. -/
structure Run (src : IssSource) where
  pathService : PathMtuService
  state : Nat → Engine
  input : Nat → Input
  observation : Nat → Observation
  initial : (∃ config recovery, (state 0).tcb = TcpSpec.initial config recovery) ∧
    ValidConfig (state 0).tcb ∧ (state 0).ipQueue = [] ∧ (state 0).userQueue = [] ∧
    (state 0).previousTimeWait = none
  follows : ∀ n, EngineStep src (state n) (input n) (observation n) (state (n + 1))

/-- RFC 7323 section 5.7: TCP applies every actual discovery result before
    sending again. Only an independently authorized test may exceed that
    bound, and every request prohibits fragmentation. The codec must fit the
    encoded packet and IP options within pathMtuLimit, as PathMtuSendOk and
    SegmentSizeOk require in the protocol spec. Queued old sends retain the
    bound in force when they were issued. -/
def PathMtuIntegrated {src : IssSource} (r : Run src) : Prop :=
  (∀ n, (r.state n).tcb.pathMtu = r.pathService.limit n (r.state n).pair) ∧
  (∀ n p, IpOutput.send p ∈
      (r.state (n + 1)).ipQueue.drop (r.state n).ipQueue.length →
    p.dontFragment = true ∧
      (p.pathMtuLimit ≤ r.pathService.limit n p.pair ∨
       r.pathService.probe n p.pair = some (p.segment.seq, p.pathMtuLimit)))

/-- RFC 9293 sections 3.9.1.2 and 3.10.4: a send is currently possible
    under some allowed choice. This includes text and the queued FIN. -/
def DispatchEnabled (s : Engine) : Prop :=
  ∃ choice count, Allowed s.tcb choice ∧
    s.tcb.sndNext < (step s.tcb choice s.tcb.now (.dispatch count)).1.sndNext

/-- RFC 9293 section 3.9.1.2: if dispatch remains possible infinitely often,
    the engine must dispatch infinitely often. The required result is
    actual sequence-space progress, not a service event with an empty result. -/
def DispatchFair {src : IssSource} (r : Run src) : Prop :=
  (∀ start, ∃ n, start ≤ n ∧ DispatchEnabled (r.state n)) →
    ∀ start, ∃ n, start ≤ n ∧
      ((r.state n).tcb.sndNext < (r.state (n + 1)).tcb.sndNext ∨
        holdsSequence (r.state (n + 1)).tcb.state = false)

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: a pending end of the stream must
    be told by the engine or answered by termination. An unrelated
    command error or an old queued notification cannot discharge this duty. -/
def DeliveryPrompt {src : IssSource} (r : Run src) : Prop :=
  ∀ n, Deliverable (r.state n).tcb → ∃ m, n ≤ m ∧
    ((r.input m = .event .deliver ∧ Deliverable (r.state m).tcb) ∨
      (r.state m).tcb.state = .closed ∨ (r.state m).tcb.state = .listen)

/-- RFC 9293 sections 3.8.6.3 (MUST-40) and 3.10.8: timers are serviced on
    time. The engine acts on a timer only when a tick reaches it
    (`TimerAdvance`), so every bound on elapsed time is a duty of the whole
    run: its clock never passes an armed deadline by more than the engine's
    `timerSlack`. A run whose ticks come late, or whose output is left
    undrained so that a due timer cannot be serviced
    (`TimerAdvance.blocked`), does not meet it. -/
def TimersOnTime {src : IssSource} (r : Run src) : Prop :=
  ∀ n, ∀ d ∈ deadlines (r.state n).tcb, (r.state n).tcb.now ≤ d + (r.state n).tcb.timerSlack

/-- RFC 9293 section 3.8.6.3 (MUST-40): in a run that services its timers
    on time, a delayed ACK is never still waiting more than `timerSlack`
    after its deadline. -/
theorem TimersOnTime.ackDue {src : IssSource} {r : Run src} (onTime : TimersOnTime r)
    (n : Nat) (d : Tick) (armed : (r.state n).tcb.ackDue = some d) :
    (r.state n).tcb.now ≤ d + (r.state n).tcb.timerSlack :=
  onTime n d (List.mem_filterMap.mpr ⟨some d, by simp [armed], rfl⟩)

/-- RFC 9293 section 3.8.6.3 (MUST-40), "the delay MUST be less than 0.5
    seconds": the deadline `acknowledge` sets for a delayable ACK, with the
    slack added, is less than half a second after the arrival. An earlier
    pending deadline is kept, and that one was set the same way. With
    `TimersOnTime.ackDue`, the ACK of every arrival is sent less than half a
    second after it. -/
theorem acknowledge_deadline (t : Tcb) (c : Choice) (allowed : Allowed t c) (d : Tick)
    (set : (acknowledge t c .delayable).1.ackDue = some d) :
    t.ackDue = some d ∨ d + t.timerSlack < t.now + 500 := by
  unfold acknowledge at set
  cases delay : c.ackDelay with
  | none =>
    rw [delay] at set
    exact Or.inl set
  | some wait =>
    rw [delay] at set
    cases old : t.ackDue with
    | some earlier =>
      simp only [old, Option.or_some] at set
      exact Or.inl set
    | none =>
      have eq : t.now + wait = d := by simpa [old] using set
      have bound : wait + t.timerSlack < 500 := (allowed wait delay).2
      exact Or.inr (by tomega)

/-- RFC 9293 sections 3.4.1, 3.8.6.3, 3.9 and 3.10: conformance applies
    to the actual public trace. ISS drawing, timer servicing and batch
    ordering are enforced by EngineStep; dispatch and delivery are internal
    engine duties. Timers are serviced within the timer slack
    (`TimersOnTime`), which takes ticks on time and drained output. The run is of
    the engine created from `seed`, so its ISS source is `srcOf seed`; for
    every seed that source is the keyed pseudorandom function under the key
    the supplied entropy model `E` draws from it (MUST-9, `IssSource.Keyed`).
    This does not connect `E` to the implementation's entropy stream. -/
def Conforms (E : EntropySpec.Engine) (srcOf : EntropySpec.Seed → IssSource)
    (seed : EntropySpec.Seed) (r : Run (srcOf seed)) : Prop :=
  IssSource.Keyed E srcOf ∧ DispatchFair r ∧ DeliveryPrompt r ∧ PathMtuIntegrated r ∧
    TimersOnTime r

/-! ## Host records and local address selection -/

/-- RFC 1191 section 3.1 and RFC 8200 section 5: the largest datagram the
    connection's receiver permits, the IP and TCP headers of its family
    plus the MSS its SYN offered, or the family's default SendMSS when it
    offered none (RFC 9293 section 3.7.1; `effectiveMss`'s defaults). -/
def Tcb.receiverLimit (t : Tcb) : Nat :=
  (if t.ipv6 then 60 else 40) + t.peerMss.getD (if t.ipv6 then 1220 else 536)

/-- What IP is handed with an output that leaves the host: the output, the
    DSCP of the route it concerns (RFC 1122 sections 3.3.1.2 and 3.3.1.4,
    RFC 2474 section 3) and the receiver's permission
    (`Tcb.receiverLimit`). The connection engine's `IpOutput` carries
    neither; the host adds them where an output leaves its source. -/
structure Handed where
  output : IpOutput
  diffserv : UInt8
  receiverLimit : Nat

/-- One pending source of outputs to IP, in its order, with the DSCP and
    receiver's permission it had when it was made (`Handed`). -/
structure PendingIp where
  diffserv : UInt8
  receiverLimit : Nat
  queue : List IpOutput

/-- RFC 9293 sections 3.9.1.1 and 3.7: the IP service selects a local
    source before the first SYN. MMS values include transport headers and
    exclude IP headers; path MTU includes IP headers. Values for a variable
    interface use its minimum effective MTU. -/
structure IpServices where
  source : Address → Option Address
  pathMtu : SocketPair → Nat
  receiveMms : Address → Nat
  directedBroadcast : Address → Bool
  optionOctets : SocketPair → Option (List Nat) → Nat

/-- RFC 9293 section 3.9.1.1: optional local address and remote filter for
    passive OPEN. An absent local address is bound to the destination of
    the first accepted SYN, never to a newly chosen outgoing address. -/
structure Binding where
  address : Option Address
  port : UInt16
  remote : Option Socket
  deriving DecidableEq

/-- RFC 9293 section 3.9.1.1: passive OPEN retains its user-visible record. -/
structure Listener where
  «name» : Nat
  binding : Binding
  tcb : Tcb

/-- RFC 9293 section 3.9.1.1: keep each active record and its passive origin separate. -/
structure Connection where
  «name» : Nat
  engine : Engine
  listener : Option Binding := none

/-- RFC 9293 section 3.9.1.1: separate named records let LISTEN coexist
    with SYN-SENT and SYN-RECEIVED on the same local endpoint. Each live
    connection keeps its own output queues and its own clock
    (`Connection.engine`); RFC 9293 orders nothing across connections. The
    host keeps only the outputs that belong to no live connection, one queue
    per source in that source's order (`ipPending`, `userPending`): the
    remaining outputs of a connection whose record is gone, a reset for a
    segment that matches no connection, and answers to names with no
    connection. -/
structure Host where
  addresses : List Address
  ip : IpServices
  now : Tick := 0
  listeners : List Listener := []
  connections : List Connection := []
  ipPending : List PendingIp := []
  userPending : List (List (Nat × Effect)) := []
  quietUntil : Option Tick := none
  /-- The output capacities and batch reserve of every connection engine
  the host creates (`Engine.ipCapacity`, `userCapacity`, `batchReserve`):
  the host's configuration, set when a run starts; no step changes them.
  RFC 9293 sets no queue sizes. -/
  engineIpCapacity : Nat := 256
  engineUserCapacity : Nat := 256
  engineBatchReserve : Nat := 16

/-- RFC 9293 section 3.9.1.1: a source service must return a local unicast
    address of the destination's family. Its route selection is IP's job. -/
def SourceSound (h : Host) : Prop :=
  ∀ remote localAddress, h.ip.source remote = some localAddress →
    localAddress ∈ h.addresses ∧ localAddress.group = false ∧
    localAddress.isV6 = remote.isV6

/-- RFC 9293 section 3.9.1.1: an existing record cannot be overwritten by OPEN. -/
def Host.nameUsed (h : Host) («name» : Nat) : Bool :=
  h.listeners.any (fun l => l.name == «name») || h.connections.any (fun c => c.name == «name»)

/-- A source's remaining outputs to IP, as one new pending queue, with the
    DSCP and receiver's permission they leave with. -/
def Host.pendIp (h : Host) (diffserv : UInt8) (receiverLimit : Nat) (q : List IpOutput) : Host :=
  match q with
  | [] => h
  | _ => { h with ipPending := h.ipPending ++ [⟨diffserv, receiverLimit, q⟩] }

/-- A source's remaining results for applications, as one new pending queue. -/
def Host.pendUser (h : Host) (q : List (Nat × Effect)) : Host :=
  match q with
  | [] => h
  | _ => { h with userPending := h.userPending ++ [q] }

/-- RFC 9293 section 3.9.1: queue a result for its local connection name. -/
def Host.answer (h : Host) («name» : Nat) (effect : Effect) : Host :=
  h.pendUser [(«name», effect)]

/-- RFC 9293 sections 3.7.1 and 3.9.1.1: initialize an incarnation from
    configuration and the IP service, without importing old sequence state. -/
def Host.configured (h : Host) (pair : SocketPair) (config : Tcb) : Tcb :=
  let mms := h.ip.receiveMms pair.localSocket.address
  { (initial config) with
    now := h.now, ipv6 := pair.localSocket.address.isV6,
    mmsR := mms, localMss := min config.localMss (mms - 20), pathMtu := h.ip.pathMtu pair,
    quietUntil := h.quietUntil, ipOptionOctets := h.ip.optionOctets pair }

/-- RFC 9293 sections 3.9 and 3.10: a connection keeps its queues while it
    holds a TCB; when its record goes (CLOSED, or back to LISTEN), what it
    still has to give becomes one pending queue for each side, the IP one
    with the connection's DSCP and receiver's permission. A passive reset
    restores the original listener and its pending user calls. -/
def Host.collect (h : Host) (c : Connection) : Host :=
  let conns := h.connections.filter (fun old => old.name != c.name)
  let h := if c.engine.tcb.state = .closed || c.engine.tcb.state = .listen then
      (({ h with connections := conns } : Host).pendIp c.engine.tcb.diffserv
        c.engine.tcb.receiverLimit c.engine.ipQueue).pendUser
        (c.engine.userQueue.map (fun e => (c.name, e)))
    else { h with connections := conns ++ [c] }
  if c.engine.tcb.state = .listen then
    match c.listener with
    | some binding => { h with listeners := h.listeners ++ [⟨c.name, binding, c.engine.tcb⟩] }
    | none => h
  else h

/-- RFC 9293 sections 3.9.1.1 and 3.10.1: OPEN never alters an existing
    record. Active OPEN resolves the source through IP before sending SYN;
    explicit local addresses are supported and remain fixed thereafter.
    Application access control and port allocation are supplied by the
    embedding socket service before this call. -/
def Host.open (h : Host) («name» : Nat) (binding : Binding) (active : Bool)
    (config : Tcb) (iss : Int) (choice : Choice) : Host :=
  if h.nameUsed «name» then h.answer «name» (.error .exists)
  else if active && h.quietUntil.any (fun d => decide (h.now < d)) then
    h.answer «name» (.error .resources)
  else if binding.address.any (fun a => decide (a ∉ h.addresses) || a.group) then
    h.answer «name» (.error .invalid)
  else if !active then
    { h with
      listeners := h.listeners ++
        [⟨«name», binding, { (initial config) with state := .listen, passive := true, now := h.now }⟩],
      userPending := h.userPending ++ [[(«name», .ok)]] }
  else match binding.remote with
    | none => h.answer «name» (.error .unspecified)
    | some remote =>
      if remote.address.group || h.ip.directedBroadcast remote.address then
        h.answer «name» (.error .badRemote)
      else match binding.address.or (h.ip.source remote.address) with
        | none => h.answer «name» (.error .invalid)
        | some localAddress =>
          if localAddress ∉ h.addresses ∨ localAddress.group ∨
              localAddress.isV6 ≠ remote.address.isV6 then h.answer «name» (.error .invalid)
          else
            let pair := SocketPair.mk ⟨localAddress, binding.port⟩ remote
            if h.connections.any (fun c => c.engine.pair == pair) then h.answer «name» (.error .exists)
            else
              let t := h.configured pair config
              let e : Engine :=
                { pair := pair, tcb := t, ipCapacity := h.engineIpCapacity,
                  userCapacity := h.engineUserCapacity, batchReserve := h.engineBatchReserve }
              h.collect ⟨«name», enqueue e (step t choice h.now (.activeOpen iss false)), none⟩

/-- RFC 9293 sections 3.1 and 3.10.7: IP supplies addresses; the endpoint
    obtains ports from the decoded header, rather than trusting a free
    boolean claiming that the socket pair matches. -/
abbrev Incoming := StackBoundary.Incoming Address Arrival (List UInt8)

namespace Incoming
export StackBoundary.Incoming (mk)
abbrev source (i : Incoming) := StackBoundary.Incoming.source i
abbrev destination (i : Incoming) := StackBoundary.Incoming.destination i
abbrev arrival (i : Incoming) := StackBoundary.Incoming.arrival i
end Incoming

/-- RFC 9293 sections 3.1 and 3.9.1.1: derive a tuple from IP addresses and TCP ports. -/
def Incoming.pair (i : Incoming) : SocketPair :=
  ⟨⟨i.destination, i.arrival.segment.header.dstPort⟩,
   ⟨i.source, i.arrival.segment.header.srcPort⟩⟩

/-- The exact demultiplexing queries used by receive and the extension hook. -/
def Host.connectionFor (h : Host) (i : Incoming) : Option Connection :=
  h.connections.find? (fun c => c.engine.pair == i.pair)

def Host.listenerFor (h : Host) (i : Incoming) : Option Listener :=
  h.listeners.find? (fun l => l.binding.port == i.pair.localSocket.port &&
    l.binding.address.all (fun address => address == i.destination) &&
    l.binding.remote.all (fun remote => remote == i.pair.remoteSocket))

/-- RFC 9293 sections 3.9.1.1 and 3.10.7: established tuples take priority
    over listeners. A wildcard listener binds to the SYN's destination.
    A segment matching neither is processed in CLOSED, including reset
    suppression. The original listener survives ACK/RST/unrelated text. -/
def Host.receive (h : Host) (i : Incoming) (iss : Int) (choice : Choice) : Host :=
  let pair := i.pair
  let a := { i.arrival with broadcastDestination := i.arrival.broadcastDestination || i.destination.group }
  if i.destination ∉ h.addresses ∨ ¬validEnvelope a ∨
      h.quietUntil.any (fun d => decide (h.now < d)) then h else
  match h.connectionFor i with
  | some c => h.collect { c with
      engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now
        (.segment a iss)) }
  | none =>
    match h.listenerFor i with
    | some l =>
      let configured := h.configured pair l.tcb
      let t := { l.tcb with
        now := h.now, mmsR := configured.mmsR, localMss := configured.localMss,
        ipv6 := configured.ipv6, pathMtu := configured.pathMtu,
        ipOptionOctets := configured.ipOptionOctets }
      let e : Engine :=
        { pair := pair, tcb := t, ipCapacity := h.engineIpCapacity,
          userCapacity := h.engineUserCapacity, batchReserve := h.engineBatchReserve }
      let result := enqueue e (step t choice h.now (.segment a iss))
      let h := { h with listeners := h.listeners.filter (fun old => old.name != l.name) }
      h.collect ⟨l.name, result, some l.binding⟩
    | none =>
      let e : Engine :=
        { pair := pair, tcb := { now := h.now, sourceRoute := a.returnRoute },
          ipCapacity := h.engineIpCapacity, userCapacity := h.engineUserCapacity,
          batchReserve := h.engineBatchReserve }
      let result := enqueue e (step e.tcb choice h.now (.segment a iss))
      -- A closed port's reset leaves with DSCP 0 and the permission of a
      -- receiver in the segment's family that offered no MSS.
      h.pendIp 0 ({ ipv6 := i.destination.isV6 } : Tcb).receiverLimit result.ipQueue

/-- RFC 9293 section 3.10.2: SEND on a listener with a specified remote
    becomes active OPEN, preserving queued RECEIVE and SEND calls. -/
def Host.command (h : Host) («name» : Nat) (e : Event) (iss : Int) (choice : Choice) : Host :=
  match h.connections.find? (fun c => c.name == «name») with
  | some c => h.collect { c with
      engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now e) }
  | none => match h.listeners.find? (fun l => l.name == «name») with
    | none => h.answer «name» (.error .nonexistent)
    | some l =>
      match e, l.binding.remote with
      | .write span urgent, some _ =>
        let opened := Host.open { h with listeners := h.listeners.filter (fun old => old.name != «name») }
          «name» l.binding true l.tcb iss choice
        match opened.connections.find? (fun c => c.name == «name») with
        | none => { opened with listeners := opened.listeners ++ [l] }
        | some c =>
          let t := { c.engine.tcb with
            unsent := l.tcb.unsent,
            sndUp := l.tcb.sndUp.map (fun up => up - l.tcb.sndNext + c.engine.tcb.sndNext),
            closeQueued := l.tcb.closeQueued }
          let en := { c.engine with tcb := t }
          opened.collect { c with engine := enqueue en (step t choice h.now (.write span urgent)) }
      | _, _ =>
        let result := step l.tcb choice h.now e
        ({ h with
          listeners := (h.listeners.filter (fun old => old.name != «name»)) ++
            (if result.1.state = .closed then [] else [⟨«name», l.binding, result.1⟩]) } : Host).pendUser
          (result.2.map (fun effect => («name», effect)))

/-- RFC 9293 section 3.9.2.2: ICMP quotes select the connection that sent
    the offending packet. Unknown and already-deleted tuples are ignored. -/
def Host.icmp (h : Host) (pair : SocketPair) (error : IcmpError) (choice : Choice) : Host :=
  match h.connections.find? (fun c => c.engine.pair == pair) with
  | none => h
  | some c => h.collect { c with
      engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now (.icmp error)) }

/-- RFC 9293 sections 3.9 and 3.10: application commands and internal
    dispatch/delivery services, excluding IP events and record creation. -/
def commandEvent : Event → Bool
  | .activeOpen _ _ | .passiveOpen | .request _ _ | .segment _ _ | .icmp _ |
    .pathMtu _ | .probePath _ | .illegalOptions | .recover => false
  | _ => true

/-- Every chosen delay is admissible for every live record it could affect.
    RFC 9293 section 3.8.6.3. -/
def HostChoice (h : Host) (c : Choice) : Prop :=
  (∀ r ∈ h.connections, Allowed r.engine.tcb c) ∧
    (∀ l ∈ h.listeners, Allowed l.tcb c)

/-- Drop the head of the `i`-th queue; a queue that empties goes. -/
def dropHeadAt {α : Type} : List (List α) → Nat → List (List α)
  | [], _ => []
  | q :: qs, 0 => match q.drop 1 with
    | [] => qs
    | rest => rest :: qs
  | q :: qs, n + 1 => q :: dropHeadAt qs n

/-- `dropHeadAt` for pending IP sources: drop the head of the `i`-th
queue, which keeps its DSCP and receiver's permission; a queue that
empties goes. -/
def dropPendingIpAt : List PendingIp → Nat → List PendingIp
  | [], _ => []
  | p :: ps, 0 => match p.queue.drop 1 with
    | [] => ps
    | rest => { p with queue := rest } :: ps
  | p :: ps, n + 1 => p :: dropPendingIpAt ps n

/-- The connection named `«name»` with `f` applied to its engine. -/
def Host.mapConnection (h : Host) («name» : Nat) (f : Engine → Engine) : Host :=
  { h with connections := h.connections.map (fun c =>
      if c.name = «name» then { c with engine := f c.engine } else c) }

/-- Every output to IP the host holds: each connection's queue and each
    pending queue. -/
def Host.queuedIp (h : Host) : List IpOutput :=
  (h.connections.map (·.engine.ipQueue)).flatten ++ (h.ipPending.map (·.queue)).flatten

/-- Freshness for the socket pair resolved by active OPEN. -/
def Host.OpenFresh (h : Host) (src : IssSource) (binding : Binding) (active : Bool)
    (iss : Int) : Prop :=
  ∀ remote localAddress, active = true → binding.remote = some remote →
    binding.address.or (h.ip.source remote.address) = some localAddress →
    wireSeq iss = wireSeq ((src.forPair ⟨⟨localAddress, binding.port⟩, remote⟩).at h.now)

def Host.ReceiveFresh (h : Host) (src : IssSource) (i : Incoming) (iss : Int) : Prop :=
  wireSeq iss = wireSeq ((src.forPair i.pair).at
    (match h.connectionFor i with | some c => c.engine.tcb.now | none => h.now))

def Host.CommandFresh (h : Host) (src : IssSource) («name» : Nat) (e : Event)
    (iss : Int) : Prop :=
  ∀ l, h.connections.find? (fun c => c.name == «name») = none →
    h.listeners.find? (fun old => old.name == «name») = some l →
    (∃ span urgent, e = .write span urgent) → h.OpenFresh src l.binding true iss

/-- RFC 9293 sections 3.9 and 3.10: host transitions use only the defined
    functions, preserve unrelated records, and make time explicit. -/
inductive HostStep (src : IssSource) : Host → Host → Prop where
  | open (h : Host) («name» : Nat) (binding : Binding) (active : Bool) (config : Tcb)
      (iss : Int) (choice : Choice)
      (settings : ValidConfig config) (allowed : Allowed config choice)
      (fresh : h.OpenFresh src binding active iss)
      (cycle : active = true → (Event.activeOpen iss false).IssInCycle) :
      HostStep src h (h.open «name» binding active config iss choice)
  | receive (h : Host) (i : Incoming) (iss : Int) (choice : Choice)
      (allowed : HostChoice h choice) (fresh : h.ReceiveFresh src i iss)
      (cycle : (Event.segment i.arrival iss).IssInCycle) :
      HostStep src h (h.receive i iss choice)
  | command (h : Host) («name» : Nat) (e : Event) (iss : Int) (choice : Choice)
      (kind : commandEvent e = true) (allowed : HostChoice h choice)
      (eventFresh : ∀ c ∈ h.connections, c.name = «name» →
        e.freshIss (src.forPair c.engine.pair) c.engine.tcb.now)
      (batch : ∀ c ∈ h.connections, c.engine.tcb.batchPending = false ∨ e = .finishBatch)
      (fresh : h.CommandFresh src «name» e iss) (cycle : e.IssInCycle)
      (openCycle : ∀ l, h.connections.find? (fun c => c.name == «name») = none →
        h.listeners.find? (fun old => old.name == «name») = some l →
        (∃ span urgent, e = .write span urgent) →
        (Event.activeOpen iss false).IssInCycle) :
      HostStep src h (h.command «name» e iss choice)
  | icmp (h : Host) (pair : SocketPair) (error : IcmpError) (choice : Choice)
      (allowed : HostChoice h choice)
      (batch : ∀ c ∈ h.connections, c.engine.tcb.batchPending = false) :
      HostStep src h (h.icmp pair error choice)
  | pathMtu (h : Host) (pair : SocketPair) (mtu : Nat) (choice : Choice)
      (allowed : HostChoice h choice)
      (batch : ∀ c ∈ h.connections, c.engine.pair = pair → c.engine.tcb.batchPending = false) :
      HostStep src h (h.connections.foldl (fun updated c =>
        if c.engine.pair = pair then updated.collect { c with
          engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now (.pathMtu mtu)) }
        else updated)
        { h with ip := { h.ip with pathMtu := fun destination =>
          if destination = pair then mtu else h.ip.pathMtu destination } })
  /-- RFC 9293 section 3.10.8: the host's clock moves on; listeners move
  with it, and each connection's clock moves when that connection is
  ticked. -/
  | advance (h : Host) (milliseconds : Nat) :
      HostStep src h { h with
        now := h.now + milliseconds,
        listeners := h.listeners.map (fun l => { l with
          tcb := advance l.tcb (h.now + milliseconds) }) }
  /-- RFC 9293 section 3.10.8: one connection's timers, by its own clock, up
  to a time the host has reached. No connection postpones another's
  deadline: each is ticked on its own. -/
  | tick (h : Host) (c : Connection) (target : Tick) (last : Engine)
      (member : c ∈ h.connections) (batch : c.engine.tcb.batchPending = false)
      (forward : c.engine.tcb.now ≤ target) (reached : target ≤ h.now)
      (timers : TimerAdvance c.engine target last) :
      HostStep src h (h.collect { c with engine := last })
  | probePath (h : Host) (c : Connection) (mtu : Nat) (choice : Choice)
      (member : c ∈ h.connections) (allowed : Allowed c.engine.tcb choice)
      (batch : c.engine.tcb.batchPending = false) :
      HostStep src h (h.collect { c with
        engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now (.probePath mtu)) })
  | recover (h : Host) :
      HostStep src h { h with
        connections := [], listeners := [], ipPending := [],
        quietUntil := some (h.now + seconds 120) }
  | illegalOptions (h : Host) (c : Connection) (choice : Choice)
      (member : c ∈ h.connections) (allowed : Allowed c.engine.tcb choice)
      (batch : c.engine.tcb.batchPending = false) :
      HostStep src h (h.collect { c with
        engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now .illegalOptions) })
  /-- RFC 9293 section 3.9: IP takes the next output of any live
  connection; which connection goes next is the stepper's choice. IP is
  handed the head of `c.engine.ipQueue` with `c.engine.tcb.diffserv` and
  `c.engine.tcb.receiverLimit`, read at the drain (`Handed`). -/
  | drainIp (h : Host) (c : Connection) (member : c ∈ h.connections) :
      HostStep src h (h.mapConnection c.name (fun e => { e with ipQueue := e.ipQueue.drop 1 }))
  /-- IP takes the next output of the `i`-th pending queue, handed with that
  source's DSCP and receiver's permission (`Handed`). -/
  | drainIpPending (h : Host) (i : Nat) (lt : i < h.ipPending.length) :
      HostStep src h { h with ipPending := dropPendingIpAt h.ipPending i }
  /-- The application takes the next result of any live connection. -/
  | drainUser (h : Host) (c : Connection) (member : c ∈ h.connections) :
      HostStep src h (h.mapConnection c.name (fun e => { e with userQueue := e.userQueue.drop 1 }))
  /-- The application takes the next result of the `i`-th pending queue. -/
  | drainUserPending (h : Host) (i : Nat) (lt : i < h.userPending.length) :
      HostStep src h { h with userPending := dropHeadAt h.userPending i }

/-- RFC 9293 section 3.9.1.1: host runs begin without preloaded connection
    state; address assignment and routing services are supplied by IP. -/
structure HostRun (src : IssSource) where
  pathService : PathMtuService
  state : Nat → Host
  initial : (state 0).now = 0 ∧ (state 0).listeners = [] ∧ (state 0).connections = [] ∧
    (state 0).ipPending = [] ∧ (state 0).userPending = [] ∧ SourceSound (state 0) ∧
    ((state 0).quietUntil = none ∨ (state 0).quietUntil = some (seconds 120))
  follows : ∀ n, HostStep src (state n) (state (n + 1))

/-- RFC 9293 section 3.7.2 and RFC 7323 section 5.7: the host's route
    cache and every live connection agree with the complete independent
    discovery feed. New connections cannot reuse a stale route limit;
    larger probe requests require actual service authorization. -/
def HostPathMtuIntegrated {src : IssSource} (r : HostRun src) : Prop :=
  (∀ n pair, (r.state n).ip.pathMtu pair = r.pathService.limit n pair) ∧
  (∀ n c, c ∈ (r.state n).connections →
    c.engine.tcb.pathMtu = r.pathService.limit n c.engine.pair) ∧
  (∀ n p, (r.state n).queuedIp.count (IpOutput.send p) <
      (r.state (n + 1)).queuedIp.count (IpOutput.send p) →
    p.dontFragment = true ∧
      (p.pathMtuLimit ≤ r.pathService.limit n p.pair ∨
       r.pathService.probe n p.pair = some (p.segment.seq, p.pathMtuLimit)))

/-- RFC 9293 sections 3.9.1.2 and 3.10.4: dispatch duties apply independently
    to every connection name. A different connection's output cannot make
    a starved connection conformant. Termination also settles queued work. -/
def HostDispatchFair {src : IssSource} (r : HostRun src) : Prop :=
  ∀ «name»,
    ((∀ start, ∃ n c, start ≤ n ∧ c ∈ (r.state n).connections ∧ c.name = «name» ∧
      DispatchEnabled c.engine) →
     ∀ start, ∃ n c, start ≤ n ∧ c ∈ (r.state n).connections ∧ c.name = «name» ∧
       (∀ next ∈ (r.state (n + 1)).connections, next.name = «name» →
         c.engine.tcb.sndNext < next.engine.tcb.sndNext))

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: each named record with a pending
    end of the stream must tell it or terminate. Existing user-queue entries
    and another record's progress cannot discharge the obligation. -/
def HostDeliveryPrompt {src : IssSource} (r : HostRun src) : Prop :=
  ∀ n c, c ∈ (r.state n).connections → Deliverable c.engine.tcb →
    ∃ m, n ≤ m ∧
      ((∀ current ∈ (r.state m).connections, current.name ≠ c.name) ∨
       ∃ current ∈ (r.state m).connections, current.name = c.name ∧
         (∀ next ∈ (r.state (m + 1)).connections, next.name = c.name →
           current.engine.tcb.endSent = false ∧ next.engine.tcb.endSent = true))

/-- RFC 9293 sections 3.8.6.3 (MUST-40) and 3.10.8: the host services every
    connection's timers on time. The host's clock never passes an armed
    deadline of a live connection by more than that connection's
    `timerSlack` (`TimersOnTime`, for each connection against the host's
    clock: a connection ticked late, or not at all, does not meet it). -/
def HostTimersOnTime {src : IssSource} (r : HostRun src) : Prop :=
  ∀ n, ∀ c ∈ (r.state n).connections, ∀ d ∈ deadlines c.engine.tcb,
    (r.state n).now ≤ d + c.engine.tcb.timerSlack

/-- RFC 9293 sections 3.9 and 3.10: every named record meets its service
    duties, its timers included (`HostTimersOnTime`). The host was created from `seed`, so its ISS source is
    `srcOf seed`; for every seed that source is the keyed pseudorandom
    function under the key the supplied entropy model `E` draws from it
    (MUST-9, `IssSource.Keyed`). This does not connect `E` to the
    implementation's entropy stream. -/
def HostConforms (E : EntropySpec.Engine) (srcOf : EntropySpec.Seed → IssSource)
    (seed : EntropySpec.Seed) (r : HostRun (srcOf seed)) : Prop :=
  IssSource.Keyed E srcOf ∧ HostDispatchFair r ∧ HostDeliveryPrompt r ∧ HostPathMtuIntegrated r ∧
    HostTimersOnTime r

/-! ## Checked consequences and concrete transition examples

These obligations exercise the behavioral rules independently of any Rust
implementation. Wire validation is the protocol codec's responsibility.
-/

/-- RFC 9293 section 3.10.7.4: consuming text preserves the window right edge. -/
theorem window_prefix (next position : Int) (window consumed : Nat)
    (inside : inWindow next window position) (bounded : consumed ≤ window)
    (unconsumed : next + consumed ≤ position) :
    inWindow (next + consumed) (window - consumed) position := by
  unfold inWindow at *
  omega


/-- RFC 9293 section 3.10.7.4: retained text respects reassembly capacity. -/
theorem retain_bounded (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8) (bound : held.length ≤ capacity) :
    (retainByte next window capacity held position byte).length ≤ capacity := by
  unfold retainByte
  split
  · have := ByteStream.Held.length_retain_le Prod.fst held (position, byte)
    omega
  · exact bound


/-- RFC 9293 section 3.10.7.4: retain the first accepted byte at a sequence position. -/
theorem retain_existing (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8)
    (existsAlready : held.any (fun e => e.1 == position) = true) :
    retainByte next window capacity held position byte = held := by
  unfold retainByte
  split
  · exact ByteStream.Held.retain_of_has existsAlready
  · rfl


/-- RFC 9293 section 3.10.7.4: advance once per contiguous byte. -/
theorem drain_advances (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drain fuel next held).2.1 = next + (drain fuel next held).1.length ∧
    (drain fuel next held).1.length ≤ fuel := by
  induction fuel generalizing next held with
  | zero => simp [drain]
  | succ fuel ih =>
    simp only [drain]
    split
    · simp
    · rename_i entry found
      have h := ih (next + 1) (held.filter (fun e => e.1 != next))
      dsimp at *
      constructor
      · calc
          _ = next + 1 + (drain fuel (next + 1) (held.filter (fun e => e.1 != next))).1.length := h.1
          _ = _ := by omega
      · exact Nat.succ_le_succ h.2


/-- RFC 9293 section 3.10.7.4: drained text comes from its exact sequence positions. -/
theorem drain_positions (fuel : Nat) (next : Int) (held : List (Int × UInt8))
    (index : Nat) (byte : UInt8)
    (present : (drain fuel next held).1[index]? = some byte) :
    (next + index, byte) ∈ held := by
  induction fuel generalizing next held index with
  | zero => simp [drain] at present
  | succ fuel ih =>
    simp only [drain] at present
    split at present
    · simp at present
    · rename_i entry found
      have member := List.mem_of_find?_eq_some found
      have position : entry.1 = next := by simpa using List.find?_some found
      cases index with
      | zero =>
        have value : entry.2 = byte := by simpa using present
        have pair : entry = (next, byte) := Prod.ext position value
        simpa [pair] using member
      | succ index =>
        have fromRest := ih (next + 1) (held.filter (fun e => e.1 != next)) index
          (by simpa using present)
        have original := (List.mem_filter.mp fromRest).1
        have same : next + 1 + (index : Int) = next + (index + 1 : Nat) := by omega
        simpa only [same] using original


/-- RFC 9293 section 3.10.4: CLOSE cannot consume another FIN position. -/
theorem fin_once (t : Tcb) (sent : t.finSeq.isSome = true) : sendFin t = (t, []) := by
  simp [sendFin, finReady, Option.isSome_iff_ne_none.mp sent]


/-- RFC 5681 section 3.1: congestion choices obey the stated bounds. -/
theorem pick_bounds (choice : Option Nat) (low high : Nat) :
    pick choice low high ≤ high ∧ (low ≤ high → low ≤ pick choice low high) := by
  cases choice <;> simp [pick]


/-- RFC 5681 section 3.1: every value within the allowed interval is representable. -/
theorem pick_any (x low high : Nat) (above : low ≤ x) (below : x ≤ high) :
    pick (some x) low high = x := by
  simp [pick]; omega


/-- RFC 9293 section 3.5.2: a reset is never answered by a reset. -/
theorem no_reset_loop (p : Segment) (reset : p.rst = true) : resetReply p = [] := by
  simp [resetReply, reset]

/-- RFC 9293 section 3.10.7.4: a partial ACK removes exactly its text prefix. -/
example : (({ start := 10, data := [1, 2, 3] } : Sent).after 11).data = [2, 3] := by
  decide +kernel

/-- RFC 5681 section 3.2: an ACK changing the window is not a fast retransmit trigger. -/
example :
    (receiveAck {
      state := .established, sndUna := 10, sndNext := 11, sndWindow := 100,
      outstanding := [{ start := 10, data := [1] }],
      congestion := { duplicateAcks := 3 } } {}
      (message (seq := 0) (ack := some 10) (window := 200)) 10).2 = [.pathAck 10] := by
  decide +kernel

/-- RFC 7323 section 3.2: a missing negotiated timestamp is a discard, not an abort. -/
example : (receiveSynchronized { state := .established, timestampsActive := true } {}
    (message (ack := some 0))).2.1 = [] := by
  decide +kernel

/-- RFC 7323 section 5.3: a stale timestamp is rejected before sequence processing. -/
example : pawsReject { timestampsActive := true, tsRecent := some (100, 0), now := 1000 }
    (message (options := [.timestamps 99 0])) = true := by
  decide +kernel

/-- RFC 7323 section 5.5: twenty four days of idle time invalidates TS.Recent. -/
example : pawsReject {
      timestampsActive := true, tsRecent := some (100, 0),
      now := seconds (24 * 24 * 60 * 60) + 1 }
    (message (options := [.timestamps 99 0])) = false := by
  decide +kernel

/-- RFC 7323 section 5.2: RST bypasses PAWS even with an old timestamp. -/
example : pawsReject { timestampsActive := true, tsRecent := some (100, 0), now := 1000 }
    (message (rst := true) (options := [.timestamps 99 0])) = false := by
  decide +kernel

/-- RFC 9293 section 3.10.7.4: FIN above a gap cannot let buffered text pass the FIN. -/
example :
    (receiveData {
      state := .established, rcvNext := 10, rcvWindow := 10,
      held := [(12, 3), (13, 4)] }
      (message (seq := 10) (fin := true) (data := [1, 2]))).1.ready = [1, 2] := by
  decide +kernel

/-- RFC 9293 section 3.10.4: a queued CLOSE in CLOSE-WAIT waits for queued text. -/
example : (stepCore { state := .closeWait, unsent := [1] } {} .close).1.state = .closeWait := by
  decide +kernel

/-- RFC 7323 section 2.3: both shifts stay zero if the peer did not offer scaling. -/
example : (negotiate {} {} (message (syn := true))).sendScale = 0 := by
  decide +kernel

/-- RFC 9293 section 3.9.2.2: a soft ICMP error cannot abort an established connection. -/
example : (receiveIcmp { state := .established } ⟨false, 3, 1, none⟩).1.state = .established := by
  decide +kernel

/-- RFC 9293 section 3.8.4: the first unanswered keep-alive never closes a connection. -/
example : (sendKeepAlive { state := .established, keepAlive := true } {}).1.state = .established := by
  decide +kernel

/-- RFC 6298 section 2.5: a configuration may omit the RTO cap. -/
example : boundRto { ceiling := none } 120000 = 120000 := by
  decide +kernel

/-- RFC 9293 section 3.8.6.1: a FIN at a zero window elicits the current ACK. -/
example : (receiveSynchronized
    { state := .established, sndUna := 10, sndNext := 10, rcvNext := 20, rcvWindow := 0 } {}
    (message (seq := 20) (ack := some 10) (fin := true))).2.1.any bareAck = true := by
  decide +kernel

/-- RFC 5681 section 3.2: the first duplicate ACK actually sends eligible limited data
    (a sender not using SACK). -/
example : (receiveAck
    { state := .established, sndUna := 10, sndNext := 11, sndWindow := 100,
      outstanding := [{ start := 10, data := [1] }], unsent := [2], sackEnabled := false,
      congestion := { cwnd := 1, mss := 1, initial := 1 } } {}
    (message (ack := some 10) (window := 100)) 10).1.sndNext = 12 := by
  decide +kernel

/-- RFC 5681 section 3.2 step 1: "a sender using SACK [RFC2018] MUST NOT send new data
    unless the incoming duplicate acknowledgment contains new SACK information": the
    same duplicate ACK, with no SACK block, sends nothing to a peer that uses SACK. -/
example : (receiveAck
    { state := .established, sndUna := 10, sndNext := 11, sndWindow := 100,
      outstanding := [{ start := 10, data := [1] }], unsent := [2], sackEnabled := true,
      sackPeer := true, congestion := { cwnd := 1, mss := 1, initial := 1 } } {}
    (message (ack := some 10) (window := 100)) 10).1.sndNext = 11 := by
  decide +kernel

/-- RFC 5681 section 3.2 step 1: with SACK on here and a peer whose SYN carried no
    SACK-permitted, a duplicate ACK with no block sends one new segment. -/
example : (receiveAck
    { state := .established, sndUna := 10, sndNext := 11, sndWindow := 100,
      outstanding := [{ start := 10, data := [1] }], unsent := [2], sackEnabled := true,
      sackPeer := false, congestion := { cwnd := 1, mss := 1, initial := 1 } } {}
    (message (ack := some 10) (window := 100)) 10).1.sndNext = 12 := by
  decide +kernel

/-- RFC 2018 section 4 and RFC 5681 section 3.2 step 1: a peer without SACK-permitted
    that still reports a block already covered sends no new information, so no new
    data goes out. -/
example : (receiveAck
    { state := .established, sndUna := 10, sndNext := 12, sndWindow := 100,
      outstanding := [{ start := 10, data := [1, 2] }], unsent := [3], sackEnabled := true,
      sackPeer := false, peerSacks := [(11, 12)],
      congestion := { cwnd := 2, mss := 1, initial := 1 } } {}
    (message (ack := some 10) (window := 100) (options := [.sack [⟨11, 12⟩]])) 10).1.sndNext
      = 12 := by
  decide +kernel

/-- RFC 5681 section 3.2 step 1: the same peer, once it has reported a block, uses SACK,
    so its later duplicate ACK with no block sends no new data. -/
example : (receiveAck
    { state := .established, sndUna := 10, sndNext := 12, sndWindow := 100,
      outstanding := [{ start := 10, data := [1, 2] }], unsent := [3], sackEnabled := true,
      sackPeer := false, sackReported := true, peerSacks := [(11, 12)],
      congestion := { cwnd := 2, mss := 1, initial := 1 } } {}
    (message (ack := some 10) (window := 100)) 10).1.sndNext = 12 := by
  decide +kernel

/-- RFC 5681 section 3.2 step 1: a peer without SACK-permitted whose duplicate ACK carries
    a SACK option with only a block below SND.UNA uses SACK and reports nothing new: no new
    data goes out, and the option is remembered. -/
example :
    let u := (receiveAck
      { state := .established, sndUna := 10, sndNext := 11, sndWindow := 100,
        outstanding := [{ start := 10, data := [1] }], unsent := [2], sackEnabled := true,
        sackPeer := false, congestion := { cwnd := 1, mss := 1, initial := 1 } } {}
      (message (ack := some 10) (window := 100) (options := [.sack [⟨4, 9⟩]])) 10).1
    u.sndNext = 11 ∧ u.sackReported = true := by
  decide +kernel

/-- RFC 9293 section 3.10.7.4: SYN completion replaces stale window-update variables. -/
example : (completeAck
    { state := .synReceived, sndUna := 100, sndNext := 101, iss := 100,
      sndWl1 := 10, sndWl2 := 999999, rcvNext := 11 } {}
    (message (seq := 11) (ack := some 101) (window := 20)) 101).1.sndWindow = 20 := by
  decide +kernel

/-- RFC 7323 section 5.2: an elicited reset echoes the triggering TSval with TSval zero. -/
example : (decorate {} { timestampsActive := true, tsRecent := some (100, 0) }
    (message (rst := true) (options := [.timestamps 0 123]))).options = [.timestamps 0 123] := by
  decide +kernel

/-- RFC 9293 section 3.7.1 and RFC 2018 section 4: SACK cannot consume all data option space. -/
example : payloadLimit {
    timestampsActive := true, sackPeer := true,
    congestion := { mss := 28 }, held := [(100, 1), (200, 2), (300, 3)] } = 8 := by
  simp only [payloadLimit, reportBlocks, heldBlocks, mergeBlocks]
  rw [List.mergeSort_of_pairwise (by decide)]
  decide +kernel

/-- RFC 2018 section 5: coalescing repeated SACK coverage creates no new information. -/
example : mergeBlocks [(1, 3), (2, 4)] = [(1, 4)] := by
  unfold mergeBlocks
  rw [List.mergeSort_of_pairwise (by decide)]
  decide +kernel

/-- RFC 9293 section 3.10.7.4: piggybacked ACKs wait for the rest of a receive batch. -/
example : (holdAcks true ({}, [.segment (message (ack := some 0) (data := [1]))], false)).2.1 = [] := by
  decide +kernel

/-- RFC 5961 section 4: an out-of-window SYN still uses the challenge-ACK mechanism. -/
example : (receiveSynchronized { state := .established, rcvWindow := 1 } {}
    (message (seq := 100) (syn := true))).1.challengeCount = 1 := by
  decide +kernel

/-- RFC 7323 section 2.4 rule 1 and RFC 9293 section 3.10.7.4 fourth
    check: a passive SYN in an earlier advertised window returns to LISTEN
    without processing its text, even beyond the current receive window. -/
example :
    let t : Tcb := { state := .synReceived, passive := true, rcvNext := 100, rcvWindow := 10, maxRcvRight := 120 }
    let p := message (seq := 115) (syn := true) (ack := some 1) (data := [7])
    ¬inWindow t.rcvNext t.rcvWindow 115 ∧ acceptable t p ∧
      receiveSynchronized t {} p = (returnToListen t, [], false) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl

/-- RFC 9293 section 3.10.7.4, first and fourth checks: a repeated SYN before
    the window, whose text reaches into it, is acceptable, but its SYN is
    trimmed off and never reaches the fourth check. The passive SYN-RECEIVED
    connection stays; the rest has no ACK and is dropped (fifth check), as
    `TcpProtoSpec.synInWindow` and `TcpProtoSpec.SyncedActionOk` require. -/
example :
    let t : Tcb := { state := .synReceived, passive := true, rcvNext := 100, rcvWindow := 10, maxRcvRight := 110 }
    let p := message (seq := 99) (syn := true) (data := [7])
    acceptable t p ∧ (receiveSynchronized t {} p).1.state = .synReceived ∧
      (receiveSynchronized t {} p).2.1 = [] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- RFC 7323 section 2.4 retains the earlier advertisement for segment
    acceptability. RFC 5961 section 3.2 and RFC 9293 section 3.10.7.4 use
    the current window for reset mitigation. Both specifications require
    silent discard for a nonexact RST in the retained-window gap. -/
theorem resetGap_agreement (cfg : TcpProtoSpec.LocalConfig) :
    let seg : TcpProtoSpec.Segment :=
      { header := { (TcpProtoSpec.parseHeader []) with
          seq := 1295, flags := TcpProtoSpec.Flags.ofNat 4 },
        options := [], data := [] }
    let rx : TcpProtoSpec.Rx :=
      { t := 0, bytes := [], arrival := { segment := seg, ce := false },
        d := {
          rcvNxt := 1045, rcvWnd := 128, inWindow := true,
          tsVal := none, invalidate := false, verdict := .accept,
          action := .dropSilent, ceHonored := false } }
    let agreed : TcpProtoSpec.Agreed :=
      { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }
    let prior : List TcpProtoSpec.Event :=
      [.received { rx with
        arrival := { rx.arrival with segment := { seg with header := { seg.header with
          seq := 1039, flags := TcpProtoSpec.Flags.ofNat 2 } } },
        d := { rx.d with rcvNxt := 0, action := .process } },
       .sent {
         t := 0, bytes := [], ect := false,
         seg := { seg with header := { seg.header with
           seq := 1000, ack := 1040, flags := TcpProtoSpec.Flags.ofNat 18, window := 256 } },
         loc := {
           rcvWnd := 256, mmsS := 1500, ipOptionSize := 0,
           sndUp := none, held := fun _ => false } },
       .received { rx with
         arrival := { rx.arrival with segment := { seg with header := { seg.header with
           seq := 1040, ack := 1001, flags := TcpProtoSpec.Flags.ofNat 16 }, data := [1, 2, 3, 4, 5] } },
         d := { rx.d with rcvNxt := 1040, action := .process } }]
    let rw : TcpProtoSpec.RcvWindow :=
      { rcvNxt := 1045, rcvWnd := 128, sentAcks := TcpProtoSpec.sentAcks agreed prior }
    let t : Tcb :=
      { state := .established, rcvNext := 1045, rcvWindow := 128, maxRcvRight := 1296 }
    let p := message (seq := 1295) (rst := true)
    rw.sentAcks = [(1040, 256)] ∧
      (TcpProtoSpec.receiveState agreed prior).map (·.next) = some 1045 ∧
      TcpProtoSpec.InWindowOk rw seg true ∧ acceptable t p ∧
      (∀ act, TcpProtoSpec.ActionOk { cfg with rfc5961Rst := true } agreed prior
        { rx with d := { rx.d with action := act } } ↔ act = .dropSilent) ∧
      receiveSynchronized t {} p = (t, [], false) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_, rfl⟩
  · constructor
    · intro _
      right
      exact ⟨(1040, 256), by decide +kernel, (1045, 251),
        by decide +kernel, by decide +kernel⟩
    · intro _
      rfl
  · intro act
    set_option maxRecDepth 4096 in
      cbv
    simp

#print axioms resetGap_agreement

/-- Default settings satisfy all stated configuration bounds. -/
example : ValidConfig {} := by
  simp only [ValidConfig, Option.some.injEq, forall_eq']
  decide +kernel

/-- RFC 6298 sections 2.2 and 2.3: the variation uses the old SRTT. -/
example :
    let first := sampleRtt {} 1000
    let next := sampleRtt first 3000
    first.srtt = 1000 ∧ first.variation = 500 ∧ first.rto = 3000 ∧
      next.srtt = 1250 ∧ next.variation = 875 ∧ next.rto = 4750 := by
  decide +kernel

/-- RFC 6298 section 5: an RTO increase cannot leave an earlier expiry armed. -/
example :
    let before : Tcb :=
    { state := .established, sndUna := 10, sndNext := 11,
      outstanding := [{ start := 10, data := [1] }], retransmitAt := some 1000 }
    (finalize before {} false { before with now := 500, rtt := { rto := 4000 } } []).1.retransmitAt = some 4000 := by
  decide +kernel

/-- RFC 6298 section 3: an original segment remains measurable after the
    timed retransmission was cancelled; a retransmitted one does not. -/
example :
    let t : Tcb :=
    { now := 2000, sndUna := 10,
      outstanding := [{ start := 10, data := [1], sentAt := 1000 }] }
    (takeTimestampSample t (message (ack := some 11)) 11).rtt.srtt = 1000 ∧
      (takeTimestampSample { t with outstanding :=
        [{ start := 10, data := [1], sentAt := 1000, transmissions := 2 }] }
        (message (ack := some 11)) 11).rtt.measured = false := by
  decide +kernel

/-- RFC 7323 section 4.1: the world quantizes its microsecond reading to
the endpoint's millisecond clock before timestamp sampling. -/
example : (takeTimestampSample
    { now := 1000500 / 1000, timestampsActive := true, tsHistory := [(999, 999, 1)] }
    (message (ack := some 1) (options := [.timestamps 100 999])) 1).rtt.srtt = 1 := by
  decide +kernel

/-- RFC 6298 section 5: expiry resends the head, backs off and cancels ambiguous timing. -/
example :
    let t : Tcb :=
    { state := .established, now := 1000, sndUna := 10, sndNext := 11,
      sndWindow := 100, outstanding := [{ start := 10, data := [1] }],
      timing := some ⟨10, 11, 0⟩, retransmitAt := some 1000 }
    let result := step t {} 1000 .poll
    result.1.rtt.rto = 2000 ∧ result.1.retransmitAt = some 3000 ∧
      result.1.timing = none ∧ result.1.outstanding.head?.map (·.transmissions) = some 2 := by
  decide +kernel

/-- RFC 9293 section 3.8.6.1: a responsive zero-window peer gets time to
    answer the next probe even when exponential spacing exceeds R2. -/
example :
    let t : Tcb :=
    { state := .established, now := 1000, sndUna := 10, sndNext := 11,
      sndWindow := 0, rcvNext := 20, rtt := { rto := 120000, ceiling := none },
      outstanding := [{ start := 10, data := [1], transmissions := 5, probe := true }],
      retransmitAt := some 120000, userDeadline := some 100000, r2 := some 100000 }
    let result := step t {} 1000 (.segment ⟨message (seq := 20) (ack := some 10), false, true, false, false, none⟩ 0)
    result.1.state = .established ∧ result.1.retransmitAt = some 120000 ∧
      result.1.userDeadline = some 220000 := by
  decide +kernel

/-- RFC 9293 section 3.8.4: queued new text prevents keep-alive traffic. -/
example : keepAliveEligible { state := .established, keepAlive := true, unsent := [1] } = false := by
  decide +kernel

/-- RFC 9293 section 3.8.4: the default idle interval cannot fire early. -/
example : (step { state := .established, keepAlive := true, keepAt := some 7200000 }
    {} 7199000 .poll).2 = [] := by
  decide +kernel

private def swsSender : Tcb :=
  { state := .established, sndWindow := 10, maxWindow := 1000,
    congestion := { mss := 100, cwnd := 1000 }, unsent := List.replicate 100 1,
    overrideAt := some 200 }

/-- RFC 9293 section 3.8.6.2.1: a tiny usable window waits for the override. -/
example : ¬mayDispatch swsSender 10 := by decide +kernel

/-- RFC 9293 section 3.8.6.2.1: ticks service the override and force a send. -/
example : (200 : Tick) ∈ deadlines swsSender ∧
    (step swsSender {} 200 .poll).1.sndNext = 10 := by
  decide +kernel

/-- RFC 9293 section 3.8.6.2.2: small reads keep the right edge fixed. -/
example :
    let t : Tcb :=
    { state := .established, receiveCapacity := 1000,
      rcvWindow := 900, ready := List.replicate 100 1, congestion := { mss := 100 } }
    (consume t 10).1.rcvWindow = 900 ∧ (consume t 100).1.rcvWindow = 1000 := by
  decide +kernel

private def reuseOld : Tcb :=
  { state := .timeWait, sndUna := 101, sndNext := 101, rcvNext := 201,
    timestampsActive := true, lastPeerTimestamp := some 100, tsRecent := some (100, 0),
    timeWaitUntil := some 240000 }

/-- RFC 6191 section 2: newer TSval permits a lower sequence; equal TSval
    needs a sequence past FIN; an older TSval cannot be rescued by a newer ISN. -/
example :
    canReopen reuseOld (message (seq := 50) (syn := true) (options := [.timestamps 101 0])) 101 = true ∧
    canReopen reuseOld (message (seq := 201) (syn := true) (options := [.timestamps 100 0])) 101 = true ∧
    canReopen reuseOld (message (seq := 200) (syn := true) (options := [.timestamps 100 0])) 101 = false ∧
    canReopen reuseOld (message (seq := 1000) (syn := true) (options := [.timestamps 99 0])) 101 = false ∧
    canReopen reuseOld (message (seq := 201) (syn := true)) 101 = true ∧
    canReopen { reuseOld with timestampsActive := false }
      (message (seq := 50) (syn := true) (options := [.timestamps 99 0])) 101 = true := by
  decide +kernel

private def reusePair : SocketPair :=
  ⟨⟨.v4 1, 1000⟩, ⟨.v4 2, 2000⟩⟩

/-- RFC 9293 section 3.6: an old duplicate SYN's reset restores the old
    TIME-WAIT incarnation instead of leaving a listener or deleting it. -/
example :
    let old : Engine := { pair := reusePair, tcb := reuseOld }
    let opened := enqueue old (step old.tcb {} 1000
      (.segment { segment := message (seq := 500) (syn := true) (options := [.timestamps 101 0]) } 101))
    let reset := enqueue opened (step opened.tcb {} 2000
      (.segment { segment := message (seq := 501) (rst := true) } 0))
    opened.tcb.state = .synReceived ∧ reset.tcb.state = .timeWait ∧
      reset.tcb.rcvNext = 201 ∧ reset.tcb.timeWaitUntil = some 242000 ∧
      reset.previousTimeWait.isNone = true := by
  decide +kernel

/-- RFC 7323 section 5.3: exactly half a timestamp cycle is not greater
    than or equal to TS.Recent and cannot replace it. -/
example : (updateRecent { timestampsActive := true, tsRecent := some (0, 0) }
    (message (options := [.timestamps 2147483648 0]))).tsRecent = some (0, 0) := by
  decide +kernel

/-- RFC 9293 section 3.7.2: retransmission after a PMTU reduction fits the
    reduced path and cannot retain the old larger probe authorization. -/
example :
    let t : Tcb :=
    { state := .established, sndUna := 10, sndNext := 1210, sndWindow := 2000,
      peerMss := some 1460, congestion := { mss := 1460 },
      outstanding := [{ start := 10, data := List.replicate 1200 1, probeMtu := some 1500 }] }
    let retransmitted := retransmitHead (updatePath t 1000)
    retransmitted.1.congestion.mss = 960 ∧
      retransmitted.1.outstanding.head?.map (·.data.length) = some 960 ∧
      (retransmitted.1.outstanding.head?.bind (·.probeMtu)) = none := by
  decide +kernel

/-! ## RFC examples

The sequence numbers and control exchanges below come from RFC 9293
figures 6 through 13. Features absent from those diagrams are disabled in
the initial configuration. Each later state is computed by the existing
transition function, including the segments used by the other endpoint.
-/

private def rfcConfig : Tcb :=
  { timestampsEnabled := false, scaleEnabled := false, ecnEnabled := false,
    sackEnabled := false }

private def rfcSegments (effects : List Effect) : List Segment :=
  effects.filterMap (fun | .segment p => some p | _ => none)

private def rfcOpenA := step rfcConfig {} 0 (.activeOpen 100 false)
private def rfcOpenB := step { rfcConfig with state := .listen, passive := true } {} 0
  (.segment { segment := message (seq := 100) (syn := true) } 300)
private def rfcEstablishedA := step rfcOpenA.1 {} 0
  (.segment { segment := message (seq := 300) (ack := some 101) (syn := true) } 0)
private def rfcEstablishedB := step rfcOpenB.1 {} 0
  (.segment { segment := message (seq := 101) (ack := some 301) } 0)

/-- RFC 9293 figure 6: synchronization consumes one position; ACK consumes none. -/
example :
    rfcOpenA.1.state = .synSent ∧ rfcOpenB.1.state = .synReceived ∧
    rfcEstablishedA.1.state = .established ∧ rfcEstablishedB.1.state = .established ∧
    (rfcSegments rfcOpenA.2).map (fun p => (p.seq, p.syn, p.ack)) = [(100, true, none)] ∧
    (rfcSegments rfcOpenB.2).map (fun p => (p.seq, p.syn, p.ack)) = [(300, true, some 101)] ∧
    (rfcSegments rfcEstablishedA.2).map (fun p => (p.seq, p.syn, p.ack)) = [(101, false, some 301)] ∧
    rfcEstablishedA.1.sndNext = 101 ∧ rfcEstablishedB.1.rcvNext = 101 := by
  decide +kernel

private def rfcCrossA := step rfcOpenA.1 {} 0
  (.segment { segment := message (seq := 300) (syn := true) } 0)
private def rfcCrossB := step (step rfcConfig {} 0 (.activeOpen 300 false)).1 {} 0
  (.segment { segment := message (seq := 100) (syn := true) } 0)

private def rfcCrossSynAckA := step rfcCrossA.1 {} 0
  (.segment { segment := message (seq := 300) (ack := some 101) (syn := true) } 0)
private def rfcCrossSynAckB := step rfcCrossB.1 {} 0
  (.segment { segment := message (seq := 100) (ack := some 301) (syn := true) } 0)

/-- RFC 9293 figure 7: both active peers pass through SYN-RECEIVED. Each then
    receives the other's SYN-ACK, which section 3.10.7.4 (fourth step) and
    RFC 5961 section 4.2 answer with a challenge ACK. That ACK completes the
    other peer's handshake, so both reach ESTABLISHED. -/
example :
    rfcCrossA.1.state = .synReceived ∧ rfcCrossB.1.state = .synReceived ∧
    (rfcSegments rfcCrossA.2).map (fun p => (p.seq, p.ack)) = [(100, some 301)] ∧
    (rfcSegments rfcCrossB.2).map (fun p => (p.seq, p.ack)) = [(300, some 101)] ∧
    rfcCrossSynAckA.1.state = .synReceived ∧ rfcCrossSynAckB.1.state = .synReceived ∧
    (rfcSegments rfcCrossSynAckA.2).map (fun p => (p.seq, p.ack, p.syn)) = [(101, some 301, false)] ∧
    (rfcSegments rfcCrossSynAckB.2).map (fun p => (p.seq, p.ack, p.syn)) = [(301, some 101, false)] ∧
    (step rfcCrossSynAckA.1 {} 0 (.segment
      { segment := message (seq := 301) (ack := some 101) } 0)).1.state = .established ∧
    (step rfcCrossSynAckB.1 {} 0 (.segment
      { segment := message (seq := 101) (ack := some 301) } 0)).1.state = .established := by
  cbv
  decide

private def rfcOldSyn := step { rfcConfig with state := .listen, passive := true } {} 0
  (.segment { segment := message (seq := 90) (syn := true) } 300)
private def rfcOldReply := step rfcOpenA.1 {} 0
  (.segment { segment := message (seq := 300) (ack := some 91) (syn := true) } 0)

/-- RFC 9293 figure 8: an old SYN produces an invalid acknowledgment and a reset. -/
example :
    (rfcSegments rfcOldReply.2).map (fun p => (p.seq, p.rst)) = [(91, true)] ∧
    (step rfcOldSyn.1 {} 0 (.segment
      { segment := message (seq := 91) (rst := true) } 0)).1.state = .listen ∧
    rfcOldReply.1.state = .synSent := by
  decide +kernel

/-- RFC 9293 sections 3.5.3 and 3.10.7.3, RFC 5961 section 3.2: in SYN-SENT a
    reset whose ACK acknowledges the SYN closes the connection, whatever its
    sequence number; one with no ACK, or an ACK outside the SYN, is dropped. -/
example :
    (step rfcOpenA.1 {} 0 (.segment
      { segment := message (seq := 7777) (ack := some 101) (rst := true) } 0)).1.state = .closed ∧
    (step rfcOpenA.1 {} 0 (.segment
      { segment := message (seq := 7777) (rst := true) } 0)).1.state = .synSent ∧
    (step rfcOpenA.1 {} 0 (.segment
      { segment := message (seq := 7777) (ack := some 334) (rst := true) } 0)).1.state = .synSent := by
  decide +kernel

/-- RFC 9293 figure 9: a half-open peer challenges the new SYN with its current ACK. -/
example :
    let b : Tcb := { rfcConfig with
      state := .established, sndUna := 300,
      sndNext := 300, rcvNext := 100, maxRcvRight := 65635 }
    let challenge := step b {} 0 (.segment
      { segment := message (seq := 400) (syn := true) } 0)
    let reset := step (step rfcConfig {} 0 (.activeOpen 400 false)).1 {} 0
      (.segment { segment := message (seq := 300) (ack := some 100) } 0)
    challenge.1.state = .established ∧
    (rfcSegments challenge.2).map (fun p => (p.seq, p.ack)) = [(300, some 100)] ∧
    (rfcSegments reset.2).map (fun p => (p.seq, p.rst)) = [(100, true)] ∧
    (step b {} 0 (.segment { segment := message (seq := 100) (rst := true) } 0)).1.state = .closed := by
  decide +kernel

/-- RFC 9293 figure 10: a rebooted endpoint resets arriving data. -/
example :
    let reset := step rfcConfig {} 0 (.segment
      { segment := message (seq := 300) (ack := some 100) (data := List.replicate 10 0) } 0)
    (rfcSegments reset.2).map (fun p => (p.seq, p.rst, p.ack)) = [(100, true, none)] ∧
    (step { rfcConfig with state := .established, rcvNext := 100 } {} 0
      (.segment { segment := message (seq := 100) (rst := true) } 0)).1.state = .closed := by
  decide +kernel

/-- RFC 9293 figure 11: instantiate the diagram's arbitrary ISNs with ninety and three hundred. -/
example :
    let listening := { rfcConfig with state := .listen, passive := true }
    let reset := step listening {} 0 (.segment
      { segment := message (seq := 300) (ack := some 91) (syn := true) } 0)
    reset.1.state = .listen ∧
    (rfcSegments reset.2).map (fun p => (p.seq, p.rst)) = [(91, true)] ∧
    (step rfcOldSyn.1 {} 0 (.segment
      { segment := message (seq := 91) (rst := true) } 0)).1.state = .listen := by
  decide +kernel

private def rfcCloseA := step { rfcConfig with
  state := .established,
  sndUna := 100, sndNext := 100, rcvNext := 300, sndWindow := 65535 } {} 0 .close
private def rfcCloseB := step { rfcConfig with
  state := .established,
  sndUna := 300, sndNext := 300, rcvNext := 100, sndWindow := 65535 } {} 0
  (.segment { segment := message (seq := 100) (ack := some 300) (fin := true) (window := 65535) } 0)
private def rfcFinWait := step rfcCloseA.1 {} 0
  (.segment { segment := message (seq := 300) (ack := some 101) (window := 65535) } 0)
private def rfcLastAck := step rfcCloseB.1 {} 0 .close
private def rfcTimeWait := step rfcFinWait.1 {} 0
  (.segment { segment := message (seq := 300) (ack := some 101) (fin := true) (window := 65535) } 0)

/-- RFC 9293 figure 12: the active closer waits; the passive closer closes on ACK. -/
example :
    rfcCloseA.1.state = .finWaitOne ∧ rfcCloseB.1.state = .closeWait ∧
    rfcFinWait.1.state = .finWaitTwo ∧ rfcLastAck.1.state = .lastAck ∧
    rfcTimeWait.1.state = .timeWait ∧ rfcTimeWait.1.timeWaitUntil = some 240000 ∧
    (step rfcLastAck.1 {} 0 (.segment
      { segment := message (seq := 101) (ack := some 301) } 0)).1.state = .closed ∧
    (step rfcTimeWait.1 {} 240000 .poll).1.state = .closed ∧
    (rfcSegments rfcCloseA.2).map (fun p => (p.seq, p.ack, p.fin)) = [(100, some 300, true)] ∧
    (rfcSegments rfcLastAck.2).map (fun p => (p.seq, p.ack, p.fin)) = [(300, some 101, true)] := by
  decide +kernel

/-- RFC 9293 figure 13: simultaneous FINs lead through CLOSING to TIME-WAIT. -/
example :
    let a := step rfcCloseA.1 {} 0 (.segment
      { segment := message (seq := 300) (ack := some 100) (fin := true) } 0)
    let b := step (step { rfcConfig with
      state := .established,
      sndUna := 300, sndNext := 300, rcvNext := 100, sndWindow := 65535 } {} 0 .close).1 {} 0
      (.segment { segment := message (seq := 100) (ack := some 300) (fin := true) } 0)
    a.1.state = .closing ∧ b.1.state = .closing ∧
    (step a.1 {} 0 (.segment { segment := message (seq := 301) (ack := some 101) } 0)).1.state = .timeWait ∧
    (step b.1 {} 0 (.segment { segment := message (seq := 101) (ack := some 301) } 0)).1.state = .timeWait := by
  decide +kernel

/-- RFC 7323 section 4.3: delayed ACKs echo the first unacknowledged timestamp. -/
example :
    let a := updateRecent { timestampsActive := true, lastAckSent := 100, rcvNext := 100 }
      (message (seq := 100) (options := [.timestamps 1 0]))
    let b := updateRecent { a with rcvNext := 101 }
      (message (seq := 101) (options := [.timestamps 2 0]))
    let c := updateRecent { b with rcvNext := 102 }
      (message (seq := 102) (options := [.timestamps 3 0]))
    a.tsRecent = some (1, 0) ∧ b.tsRecent = some (1, 0) ∧ c.tsRecent = some (1, 0) ∧
    (decorate c c (message (ack := some 103))).timestamps = some (0, 1) := by
  decide +kernel

/-- RFC 7323 section 4.3: the reordered A, C, B, E, D arrivals echo one, one, two, two, four. -/
example :
    let a := updateRecent { timestampsActive := true, lastAckSent := 100, rcvNext := 100 }
      (message (seq := 100) (options := [.timestamps 1 0]))
    let c := updateRecent { a with lastAckSent := 101, rcvNext := 101 }
      (message (seq := 102) (options := [.timestamps 3 0]))
    let b := updateRecent c (message (seq := 101) (options := [.timestamps 2 0]))
    let e := updateRecent { b with lastAckSent := 103, rcvNext := 103 }
      (message (seq := 104) (options := [.timestamps 5 0]))
    let d := updateRecent e (message (seq := 103) (options := [.timestamps 4 0]))
    [a.tsRecent, c.tsRecent, b.tsRecent, e.tsRecent, d.tsRecent] =
      [some (1, 0), some (1, 0), some (2, 0), some (2, 0), some (4, 0)] := by
  decide +kernel

/-- RFC 7323 section 4.1: the pause before C cannot create a reverse-direction RTT sample. -/
example :
    let b : Tcb := {
      timestampsActive := true, now := 191,
      sndUna := 500, sndNext := 500, tsHistory := [(131, 131, 500)] }
    (takeTimestampSample b (message (ack := some 500)
      (options := [.timestamps 65 131])) 500).rtt = b.rtt := by
  rfl

/-- RFC 7323 appendix E: losing the first ACK inflates the later window-update sample. -/
example :
    let before : Tcb := {
      state := .established, timestampsActive := true, now := 1,
      sndUna := 100, sndNext := 101, rcvNext := 200, sndWindow := 10,
      outstanding := [{ start := 100, data := [0], sentAt := 1,
                        firstSentAt := 1 }] }
    let sent := finishEffects before before
      [.segment (message (seq := 100) (ack := some 200) (data := [0]))]
    let lost := message (seq := 200) (ack := some 101) (window := 0)
      (options := [.timestamps 2 1])
    let update := message (seq := 200) (ack := some 101) (window := 10)
      (options := [.timestamps 5 1])
    let early := takeTimestampSample { sent.1 with now := 2 } lost 101
    let later := (receiveAck { sent.1 with now := 5 } {} update 101).1
    (rfcSegments sent.2).map Segment.timestamps = [some (1, 0)] ∧
      sent.1.tsHistory = [(1, 1, 101)] ∧
      sent.1.sndUna = 100 ∧ sent.1.rtt.measured = false ∧
      early.rtt.srtt = 1 ∧
      later.sndUna = 101 ∧ later.sndWindow = 10 ∧ later.rtt.measured = true ∧
      later.rtt.srtt = 4 := by
  decide +kernel

/-- RFC 7323 appendix F's scaling arithmetic and section 2.4's promise after an actual retraction. -/
example :
    advertised { receiveScale := 7, rcvWindow := 300 } = 2 ∧
    advertised { receiveScale := 7, rcvWindow := 260 } = 2 ∧
    advertised { receiveScale := 7, rcvWindow := 255 } = 1 ∧
    acceptable { rcvNext := 1045, rcvWindow := 128, maxRcvRight := 1296 }
      (message (seq := 1295) (data := [0])) ∧
    ¬acceptable { rcvNext := 1045, rcvWindow := 128, maxRcvRight := 1296 }
      (message (seq := 1296) (data := [0])) := by
  decide +kernel

/-- RFC 7323 appendix F and section 2.4: ACK 1040 advertised 2 (right edge
    1296); after five more bytes the next ACK 1045 can only advertise 1 (right
    edge 1173), a retracted window. The receiver still honors byte 1295, also
    after the application holds the window, and its actual window ends at 1300. -/
example :
    let before : Tcb := {
      state := .established, scaling := true, receiveScale := 7,
      receiveCapacity := 300, ready := List.replicate 45 0,
      rcvNext := 1045, rcvWindow := 255, maxRcvRight := 1296 }
    let paused := (step before {} 0 (.holdWindow true)).1
    1045 + advertised before * 2 ^ 7 = 1173 ∧
      paused.rcvWindow = 255 ∧ paused.maxRcvRight = 1296 ∧
      acceptable paused (message (seq := 1295) (data := [7])) ∧
      (receiveData paused (message (seq := 1295) (data := [7]))).1.held = [(1295, 7)] ∧
      ¬acceptable paused (message (seq := 1300) (data := [7])) := by
  decide +kernel

section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option cbv.maxSteps 2000000

private def rfcSackHeld (starts : List Nat) : List (Int × UInt8) :=
  starts.flatMap fun start => (List.range 500).map fun offset => ((start + offset : Nat), 0)

private theorem rfcSackSorted (starts : List Nat)
    (ordered : starts.Pairwise (fun a b => a + 500 ≤ b)) :
    ((rfcSackHeld starts).map (fun e => (e.1, e.1 + 1))).Pairwise
      (fun a b => (decide (a.1 ≤ b.1)) = true) := by
  rw [List.pairwise_map]
  simp only [decide_eq_true_eq]
  unfold rfcSackHeld
  apply List.pairwise_flatMap.mpr
  constructor
  · intro start _
    apply List.pairwise_map.mpr
    apply (List.pairwise_le_range (n := 500)).imp
    intro a b hab
    dsimp
    omega
  · apply ordered.imp
    intro a b hab x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have ibound := List.mem_range.mp hi
    dsimp
    omega

private theorem rfcSackSort (starts : List Nat)
    (ordered : starts.Pairwise (fun a b => a + 500 ≤ b)) :
    ((rfcSackHeld starts).map (fun e => (e.1, e.1 + 1))).mergeSort
      (fun a b => a.1 ≤ b.1) = (rfcSackHeld starts).map (fun e => (e.1, e.1 + 1)) :=
  List.mergeSort_of_pairwise (rfcSackSorted starts ordered)

/-- In-order positions `next, next + 1, ...` holding zero bytes. -/
private def rfcRun (next : Int) (count : Nat) : List (Int × UInt8) :=
  (List.range count).map fun i : Nat => (next + (i : Int), (0 : UInt8))

private theorem rfcRun_succ (next : Int) (count : Nat) :
    rfcRun next (count + 1) = rfcRun next count ++ [(next + count, 0)] := by
  simp [rfcRun, List.range_succ]

private theorem rfcRun_cons (next : Int) (count : Nat) :
    rfcRun next (count + 1) = (next, 0) :: rfcRun (next + 1) count := by
  simp only [rfcRun, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 1
    omega

private theorem rfcRun_length (next : Int) (count : Nat) : (rfcRun next count).length = count := by
  simp [rfcRun]

/-- Retaining the next in-order byte extends the run. -/
private theorem rfcRetain_next (next : Int) (window capacity count : Nat)
    (hw : count < window) (hc : count < capacity) :
    retainByte next window capacity (rfcRun next count) (next + count) 0 =
      rfcRun next (count + 1) := by
  have fresh : ¬(rfcRun next count).any (fun e => e.1 == next + count) = true := by
    simp only [rfcRun, List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
      beq_iff_eq, not_exists, not_and]
    intro i hi
    omega
  have inside : inWindow next window (next + count) := ⟨by omega, by omega⟩
  have room : (rfcRun next count).length < capacity := by rw [rfcRun_length]; exact hc
  unfold retainByte
  have notHeld : ByteStream.Held.Has Prod.fst (rfcRun next count) (next + (count : Int), (0 : UInt8)).1 = false :=
    Bool.eq_false_iff.mpr fresh
  rw [ite_eq_left ⟨inside, room⟩, ByteStream.Held.retain_of_not_has notHeld,
    rfcRun_succ]

/-- Retaining a run of zero bytes from position `next + start` extends the run. -/
private theorem rfcRetain_run (next : Int) (window capacity : Nat) :
    ∀ (count start : Nat), start + count ≤ window → start + count ≤ capacity →
      ((List.replicate count (0 : UInt8)).zip (List.range' start count)).foldl
        (fun held entry => retainByte next window capacity held (next + entry.2) entry.1)
        (rfcRun next start) = rfcRun next (start + count)
  | 0, start, _, _ => by simp
  | count + 1, start, hw, hc => by
    simp only [List.replicate_succ, List.range'_succ, List.zip_cons_cons, List.foldl_cons]
    rw [rfcRetain_next next window capacity start (by omega) (by omega),
      rfcRetain_run next window capacity count (start + 1) (by omega) (by omega)]
    congr 1
    omega

/-- Draining an in-order run returns all its bytes and leaves nothing held. -/
private theorem rfcDrain_run : ∀ (count : Nat) (next : Int),
    drain count next (rfcRun next count) = (List.replicate count 0, next + count, [])
  | 0, next => by simp [drain, rfcRun]
  | count + 1, next => by
    rw [rfcRun_cons]
    have hfilter : (((next, (0 : UInt8)) :: rfcRun (next + 1) count).filter
        (fun e => e.1 != next)) = rfcRun (next + 1) count := by
      rw [List.filter_cons_of_neg (by simp)]
      apply List.filter_eq_self.mpr
      intro e he
      simp only [rfcRun, List.mem_map, List.mem_range] at he
      obtain ⟨i, _, rfl⟩ := he
      simp only [bne_iff_ne, ne_eq]
      omega
    simp only [drain, hfilter, rfcDrain_run count (next + 1)]
    simp only [List.find?_cons, beq_self_eq_true, List.replicate_succ, Prod.mk.injEq, true_and,
      and_true]
    omega

/-- The receive state after an in-order run of `count` zero bytes is delivered. -/
private def rfcDelivered (t : Tcb) (count : Nat) : Tcb := { t with
  held := [], ready := t.ready ++ List.replicate count 0, rcvNext := t.rcvNext + count,
  rcvWindow := t.rcvWindow - count, unackedBytes := t.unackedBytes + count,
  unackedSegments := t.unackedSegments +
    if t.localMss ≤ count ∧ t.unackedSegments < 2 then 1 else 0,
  sackTrigger := none }

/-- RFC 9293 section 3.10.7.4: an in-order run of zero bytes into an empty
    reassembly queue is delivered whole. -/
private theorem rfcReceive_run (t : Tcb) (p : Segment) (count : Nat)
    (hstate : readable t.state = true) (hdata : p.data = List.replicate count 0)
    (hcount : 0 < count) (hsyn : p.syn = false) (hseq : liftSeq t.rcvNext p.seq = t.rcvNext)
    (hheld : t.held = []) (hfin : t.heldFin = none)
    (hw : count ≤ honoredWindow t) (hc : count ≤ t.receiveCapacity - t.ready.length) :
    (receiveText t p).1 = rfcDelivered t count := by
  have hretain : retainText t p = rfcRun t.rcvNext count := by
    unfold retainText
    rw [hdata, hheld, hfin, List.zipIdx_eq_zip_range', List.length_replicate]
    simp only [Option.any_none, Bool.false_eq_true, ite_false, hsyn, hseq, Int.add_zero]
    have := rfcRetain_run t.rcvNext (honoredWindow t) (t.receiveCapacity - t.ready.length)
      count 0 (by omega) (by omega)
    simpa [rfcRun] using this
  unfold receiveText
  have hne : (p.data.isEmpty) = false := by
    rw [hdata]; cases count with
    | zero => omega
    | succ n => rfl
  have hwin : (honoredWindow t = 0) = False := by
    apply propext; constructor <;> intro h <;> first | omega | exact h.elim
  simp only [hstate, hne, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, hwin,
    hretain, rfcRun_length, hfin, Option.getD_none, hsyn, hseq]
  rw [show min count ((t.rcvNext + (count : Int) - t.rcvNext).toNat) = count by omega,
    rfcDrain_run]
  cases count with
  | zero => omega
  | succ n => simp [hdata, hfin, rfcDelivered]

/-- RFC 2018 section 7, first case: four contiguous packets advance the cumulative ACK. -/
example :
    let initial : Tcb := { state := .established, rcvNext := 5000, rcvWindow := 10000, sackPeer := true }
    let received := [5000, 5500, 6000, 6500].foldl (fun t seq =>
      (receiveText t (message (seq := seq) (data := List.replicate 500 0))).1) initial
    received.rcvNext = 7000 ∧ received.held = [] ∧ reportBlocks received = [] := by
  intro initial
  rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  rw [rfcReceive_run initial _ 500 rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide),
    rfcReceive_run (rfcDelivered initial 500) _ 500 rfl rfl (by decide) rfl (by decide) rfl rfl
      (by decide) (by decide),
    rfcReceive_run (rfcDelivered (rfcDelivered initial 500) 500) _ 500 rfl rfl (by decide) rfl
      (by decide) rfl rfl (by decide) (by decide),
    rfcReceive_run (rfcDelivered (rfcDelivered (rfcDelivered initial 500) 500) 500) _ 500 rfl rfl
      (by decide) rfl (by decide) rfl rfl (by decide) (by decide)]
  decide +kernel

/-- RFC 2018 section 7, second case: the gap leaves seven successively larger blocks. -/
example :
    ([1, 2, 3, 4, 5, 6, 7] : List Nat).map (fun count =>
      reportBlocks {
        sackPeer := true, rcvNext := 5000,
        held := rfcSackHeld ((List.range count).map (fun i => 5500 + 500 * i)),
        sackTrigger := some (5000 + 500 * count) }) =
      [[(5500, 6000)], [(5500, 6500)], [(5500, 7000)], [(5500, 7500)],
       [(5500, 8000)], [(5500, 8500)], [(5500, 9000)]] := by
  simp only [List.map_cons, List.map_nil, reportBlocks, heldBlocks, mergeBlocks]
  repeat' rw [rfcSackSort _ (by decide)]
  decide +kernel

/-- RFC 2018 section 7, third case: newest blocks precede the repeated older blocks. -/
example :
    reportBlocks {
      sackPeer := true, rcvNext := 5500,
      held := rfcSackHeld [6000], sackTrigger := some 6000 } = [(6000, 6500)] ∧
    reportBlocks {
      sackPeer := true, rcvNext := 5500,
      held := rfcSackHeld [6000, 7000], sackTrigger := some 7000,
      sackHistory := [(6000, 6500)] } = [(7000, 7500), (6000, 6500)] ∧
    reportBlocks {
      sackPeer := true, rcvNext := 5500,
      held := rfcSackHeld [6000, 7000, 8000], sackTrigger := some 8000,
      sackHistory := [(7000, 7500), (6000, 6500)] } =
      [(8000, 8500), (7000, 7500), (6000, 6500)] ∧
    reportBlocks {
      sackPeer := true, rcvNext := 5500,
      held := rfcSackHeld [6000, 6500, 7000, 8000], sackTrigger := some 6500,
      sackHistory := [(8000, 8500), (7000, 7500), (6000, 6500)] } =
      [(6000, 7500), (8000, 8500)] ∧
    reportBlocks {
      sackPeer := true, rcvNext := 7500,
      held := rfcSackHeld [8000], sackHistory := [(6000, 7500), (8000, 8500)] } =
      [(8000, 8500)] := by
  simp only [reportBlocks, heldBlocks, mergeBlocks]
  repeat' rw [rfcSackSort _ (by decide)]
  decide +kernel

end

private def rfcBefore : Engine := { pair := reusePair, tcb := rfcConfig }
private def rfcAfter : Engine := enqueue rfcBefore (step rfcConfig {} 0 .passiveOpen)
private def rfcForged : Engine := { rfcAfter with tcb := { rfcAfter.tcb with state := .established } }

/-- A named public OPEN transition is allowed; forging establishment is not. -/
example (source : IssSource) :
    EngineStep source rfcBefore (.event .passiveOpen) .none rfcAfter ∧
    ¬EngineStep source rfcBefore (.event .passiveOpen) .none rfcForged := by
  constructor
  · exact .event rfcBefore .passiveOpen {} (by simp [Allowed]) (by trivial) (Or.inl (Or.inl rfl))
      (by decide +kernel)
  · intro forged
    cases forged

/-- MUST-42: passive OPEN of an unused name with a valid local address adds a
    listener whatever the host's connections are, so LISTEN on a port
    coexists with SYN-SENT or SYN-RECEIVED records on the same local port. -/
example (h : Host) («name» : Nat) (binding : Binding) (config : Tcb) (iss : Int)
    (choice : Choice) (unused : h.nameUsed «name» = false)
    (valid : binding.address.any (fun a => decide (a ∉ h.addresses) || a.group) = false) :
    (h.open «name» binding false config iss choice).listeners = h.listeners ++
      [⟨«name», binding, { (initial config) with state := .listen, passive := true, now := h.now }⟩] := by
  simp only [Host.open, unused, valid, Bool.false_eq_true, Bool.false_and, Bool.not_false, ↓reduceIte]

end TcpSpec
