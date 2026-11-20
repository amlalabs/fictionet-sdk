import MptcpProtoSpec.EngineWire
import ByteStream.Held
import Admission.Erase
import Admission.Ids
import TcpEngineSpec.Refinement
import MptcpEngineSpec.ProtocolRules

/-!
MPTCP connection behavior from RFC 8684 sections 3, 4 and 5.

## MUST table

Wire lengths and bit requirements belong to `MptcpProtoSpec` (`decode`,
`Encodes`). The reactions to a rejected MP_CAPABLE (RFC 8684 section 3.1,
"silently ignored" and "treated as invalid and ignored") are
`CapableErrorReaction` in `MptcpEngineSpec.ProtocolRules`. This table covers
the stateful v1 endpoint. Stateless key regeneration and obsolete v0 behavior
are outside this endpoint's scope.

| RFC section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| 3, 3.4.1, 4 | Do not count non-DSS signaling duplicate ACKs as congestion | `congestionEligible`, `TcpBinding.intercepted`, `Interface.signalingStep?`, `Interface.completeSignalingAck` |
| 3 | Send at most two duplicate ACKs in a row for options alone | `emit`, `signalOption` |
| 3, 3.4.1, 3.4.2 | Validate TCP sequence and ACK before processing signals | `receive`, `tcpAcceptable`, `TcpBinding`; at the host, `Interface.TcpAccepts` and `Interface.Parts.tcpEvent` |
| 3.1 | Reply with a version at most the offered version | `receiveSyn` |
| 3.1 | Keys are unique among live connections | `startOpen`, `receiveSyn`, `tick` |
| 3.1 | Keys are hard to guess | `RandomSourceHardToGuess`; `startOpen`, `receiveSyn` check `RandomSource.keyAvailable` before every draw |
| 3.1 | Send MP_CAPABLE on the first ACK even without data | `receiveCapable` |
| 3.1 | Compromised negotiation stops MPTCP and future options | `receiveCapable`, `Allowed`, `act`, `plain` |
| 3.1 | Do not establish new paths before DSS is received | `JoinAllowed`, `receiveJoinSyn` |
| 3.1 | Do not JOIN the first source endpoint when C is set | `JoinAllowed` |
| 3.1 | SHA256-only endpoints propose H alone; ignore unsupported crypto | `flags`, `usable`, `receiveSyn`, `receiveCapable` |
| 3.1 | Token is leading 32 digest bits | `token` |
| 3.1 | IDSN is trailing 64 digest bits | `idsn` |
| 3.1 | Hash network-order key bytes and take rightmost bits for IDSN | `be64`, `token`, `idsn` |
| 3.1 | Either checksum requirement enables checksums, including A=0 then A=1 | `receiveSyn`, `receiveCapable` |
| 3.1 | Reject a checksum requirement the host will not honor | `usable`, `receiveSyn`, `receiveCapable` |
| 3.1 | Unsupported proposals get no MP_CAPABLE response | `receiveSyn` |
| 3.1 | Missing capability on a completed handshake causes regular TCP | `receiveSyn`, `receiveCapable`, `plainEstablished` |
| 3, RFC 9293 sections 3.10.7.3 and 3.10.7.4 | An opening reset fails an active open or returns a passive open to LISTEN, without establishment | `receive`, `resetOpening`, `act` |
| 3.2 | Store Address ID to address mappings, including initial ID zero | `observe`, `receiveJoinSyn`, `receiveJoin`, `receiveAddress` |
| 3.2 | ACK the final JOIN packet | `receiveJoin` |
| 3.2, RFC 9293 3.8.3 | Retransmit the final JOIN packet until its ACK, or until TCP's threshold R2 (at least three minutes) | `joinTimeout`, `Config.joinTimeoutMs`, `ValidConfig`, `joinTimeoutMinMs`, `TimersServiced` |
| 3.2 | Reset unknown-token or locally refused JOIN | `receiveJoinSyn` |
| 3.2 | Reset incorrect SYN/ACK HMAC | `receiveJoin` |
| 3.2 | Reset missing or incorrect final HMAC | `receiveJoin` |
| 3.2 | Reset SYN/ACK missing MP_JOIN | `receiveJoin` |
| 3.2 | Demultiplex SYNs by token | `receiveJoinSyn`, `Interface.Obligations.routeJoin` (host token lookup) |
| 3.2, 3.9.2 | Refuse a JOIN beyond the subflow limit with RST and MP_TCPRST "MPTCP specific error" | `Config.maxSubflows`, `liveCount`, `refuseJoinSyn`, `receiveJoinSyn`, `receiveJoinSyn_liveCount` |
| Engine capacity, RFC 8684 3.2 | Local JOIN returns busy at the subflow limit; a deferred nonce retry waits for room | `JoinAllowed`, `startJoin`, `startJoin_liveCount`, `Interface.Parts.join_busy` |
| 3.2, 3.6, 5, RFC 9293 3.6 and 3.10.7 | A subflow's state, its nonce included, ends with its TCP connection; a refused JOIN keeps none | `retire`, `finish`, `Step.live`, `retire_reset_fresh`, `retire_noncesHeld` |
| 3.4.1, 3.9.3 | Do not retry a failed JOIN to the same address and port without a refresh | `failEndpoint`, `reset`, `JoinAllowed`, `receiveAddress` |
| 3.6 | Do not re-establish a subflow the peer reset with T = 0 | `retiredNoRetry`, `JoinAllowed` |
| 3.4.2, Appendix A, RFC 9293 3.1, RFC 7323 3.2 | A REMOVE_ADDR fits the option area beside TCP timestamps | `Allowed`, `Interface.removeAddr_fits`, `Interface.Parts.remove_too_long` |
| 3.3 | Reset when a mapping checksum is missing or unnegotiated | `receiveMapping` |
| 3.3.1 | Never change a declared mapping | `Compatible`, `DispatchAllowed`, `mappingValid` |
| 3.3.1 | Do not send Urgent Pointer over data outside one contiguous mapping | `DispatchAllowed`, `dispatch` |
| 3.3.1 | Keep full DSNs internally | `State`, `wire`, `resolve` |
| 3.3.1 | Receive both sequence-number widths | `resolve`, `declaration`, `receiveAck` |
| 3.1, 3.3.1, 3.8 | A sequence number before the IDSN names no data: drop it, give no Data ACK | `resolve`, `liftSequence`, `declaration`, `receiveMapping`, `receiveAck`, `receiveFail` |
| 3.3.1 | Send full DSNs when wrapping within MSL is possible | `dispatch`, `ackValue` (always full-width) |
| 3.3.1, RFC 7323 2.3 | Promote short DSNs across wraps without false wraps on reordering | `promote`, `resolve`, `ValidConfig` (`receiveWindowMax`), `promote_window` |
| 3.3.1 | Mapping overlaps its carrying segment | `DispatchAllowed`, `mappingFits` |
| 3.3.2 | Full-width data gets a full-width Data ACK | `ackValue` |
| 3.3.2 | Accept either Data ACK width for short-width data | `receiveAck`, `resolve` |
| 3.3.2 | Do not use a connection window without a Data ACK | `receiveAck`, `receiveCapable`, `DispatchAllowed` (`peerEdge` binds only once `dataAckSeen`) |
| 3.3.2, 3.3.6 | Retain data until Data ACK and all relevant subflow ACKs or failure | `canFree`, `release`, `RetransmissionIntegrity` |
| 3.3.2 | Omission of unchanged Data ACK remains valid | `missingDataAck`, `receive` |
| 3.3.3 | Standalone DATA_FIN has SSN zero and length one | `DispatchAllowed`, `sendingDeclaration` |
| 3.3.3 | Do not close all functioning subflows with outstanding data | `DispatchAllowed`, `Allowed`, `closePaths` |
| 3.3.3 | Close all remaining subflows after DATA_FIN ACK, with queued-data exception | `receiveAck`, `closePaths` |
| 3.3.4 | Do not shrink the connection receive window's right edge | `deliver`, `TcpBinding.connectionWindow` |
| 3.3.5 | Remember each subflow receive window | `Path.window`, `receive` |
| 3.3.5 | Send capacity is at least receive capacity | `ValidConfig` |
| 3.3.6 | Retransmitting elsewhere preserves the original subflow queue | `dispatch`, `RetransmissionIntegrity`, `Progress` |
| 3.4.1 | An Address ID names the same address until removal | `Allowed`, `receiveAddress` |
| 3.4.1 | Advertisements are soft state | `receiveAddress` (retention is an input choice) |
| 3.4.1 | Refresh IDs with the same address; remove before reassigning | `Allowed`, `removeLocal`, `receiveRemove` |
| 3.4.2 | Close functioning subflows with FIN | `removeLocal`, `closePaths` |
| 3.7 | Include mapping until a Data ACK confirms the path | `DispatchAllowed` |
| 3.7 | Reset a new subflow that cannot pass Data ACKs | `missingDataAck`, `receive` |
| 3.7 | Drop out of MPTCP and fall back to regular TCP when data is ACKed without a DSS Data ACK on the first subflow before any additional subflow is added | `missingDataAck`, `receive` |
| 3.7 | Discard data at and beyond MP_FAIL and never Data ACK it | `checksumFailure`, `receiveFail`, `commitMapping` |
| 3.7, Appendix A | Respond to MP_FAIL with MP_FAIL and revert to TCP, each option on a segment it fits | `receiveFail`, `dispatch` |
| 3.7 | Noncontiguous failed data causes RST with MP_FAIL and discard, at the host that detects the checksum failure and at the host that receives the MP_FAIL | `checksumFailure`, `fallbackView`, `receivedInFlight`, `receiveFail` |
| 3.7 | After infinite mapping use only subflow ACKs | `receiveSingle`, `canFree`, `dispatch` |
| 3.7 | Never return to MPTCP after fallback | `receive`, `Allowed`, `dispatch` |
| 3.8, 3.9.3 | Reset JOIN for an unknown token, failed HMAC authentication, or missing MP_JOIN in SYN/ACK | `receiveJoin`, `receiveJoinSyn`; a token no incarnation has: `Interface.Parts.refuse`, `Interface.Obligations.host_refuse` |

Sections 3.5 and 5 have no uppercase MUST or MUST NOT; fast-close
authentication, source quality and address authentication still have the
behavior and interface duties specified below.

INTERFACE

`Initial`, `Input`, `Output`, `Step` and `ConformsExecution` describe one
connection incarnation. Inputs are application open, listen, send, receive,
close and abort requests; local path/address policy; decoded TCP packets;
TCP progress, RTO, handshake-error and failure events; and millisecond ticks.
Only a tick advances the clock; other events use the current timestamp.
Outputs are FIFO TCP transmission/keepalive requests, congestion ACK
indications and application opened, data, urgent, EOF and failure events.
`drain` takes the output queue. Scheduling choices have checked premises;
complete executions must also satisfy `Progress`.

`MptcpProtoSpec.EngineWire` owns the endpoint wire view. Its `Capable`
domain contains the v1 forms; the decoder also accepts v0 forms.
The codec handles wire lengths, reserved bits, option placement and decoding
errors; an ignored MP_CAPABLE is absent from the decoded option list.

Subflows conform to engines/tcp/verification/TcpEngineSpec.lean. The adapter delivers
only TCP-validated packets (`Interface.TcpAccepts`), retaining MPTCP options before duplicate ACK
accounting. `Segment` projects the needed `TcpSpec.Segment` fields using
lifted relative sequence positions and scaled windows. Transmit outputs
request TCP operations; TCP owns actual header sequence/ACK values, including
the TCP FIN octet, window scaling, congestion admission and retransmission
timing. TCP ACKs in-window subflow data independently of mapping acceptance,
preserves every original retransmission queue, and suppresses congestion
accounting for non-DSS MPTCP duplicate ACKs. `tcpProgress` supplies actual
post-event TCP ACK, receive-next and effective send-window state before the
next dispatch; `tcpRto` supplies RTT/backoff changes before timer service.
`handshakeAckError` reports rejected unexpected handshake ACKs. The host
endpoint indexes actual live keys/tokens and demultiplexes JOIN SYNs by token,
established traffic by tuple. The entropy service supplies hard-to-guess keys
and nonce draws. Advertisements, priorities and the original application
tuple belong to this connection, even after its initial subflow disappears.
The Lean statement of this section is `Interface` at the end of this file;
`Interface.Obligations` lists what an implementation proves.

Scope and choices

This is a stateful v1 endpoint with SHA256, the version and algorithm defined
by RFC 8684. Stateless SYN-cookie key regeneration is the alternative server
architecture of section 3.1; this endpoint retains its key. Future extension
layouts and experimental semantics have no definition in this RFC. Optional
older-version attempts are separate incarnations. TCP behavior is the lower
service above; congestion coupling and nonprescriptive path heuristics remain
policy choices. Senders use full DSNs/ACKs, expressly permitted by section
3.3.1; receivers accept both widths, including reordered wraparound.
Sequence positions are unbounded offsets from the key-derived IDSN. Both
the initial SYN and DATA_FIN occupy one data-sequence octet; TCP SYN is
relative subflow position zero. SHOULD clauses are required, with explicit
RFC exceptions such as administrator-disabled checksums retained as settings.
MAY choices remain policy parameters or permitted transitions.
-/
namespace MptcpEngine
open Classical

open MptcpSpec

/-- RFC 8684 sections 3.1 and 3.3.1: connection wire residues. -/
def wire (k : UInt64) (offset : Nat) : UInt64 := idsn k + UInt64.ofNat offset

/-- RFC 8684 section 3.3.1: choose the unique nearest serial value within
half a 32 bit space. Reordering around wrap cannot increment an epoch twice. -/
def promote (reference : Nat) (raw : Nat) (bits : Nat) : Nat :=
  let modulus := 2 ^ bits
  let base := reference / modulus * modulus + raw
  if base + modulus / 2 < reference then base + modulus
  else if reference + modulus / 2 < base then base - modulus else base

/-- A sequence position as an offset from `origin`, or `none` when it lies
before it. -/
def offsetFrom (origin candidate : Nat) : Option Nat :=
  if candidate < origin then none else some (candidate - origin)

/-- RFC 8684 section 3.3.1: read a received sequence number of `bits` bits as
the value nearest the reference, as `promote` does, and give its offset from
`origin`. `reference` is itself an offset from `origin`. The result is `none`
when that value lies before `origin`. -/
def liftSequence (origin reference raw bits : Nat) : Option Nat :=
  let absolute := origin + reference
  let modulus := 2 ^ bits
  let base := absolute / modulus * modulus + raw
  if base + modulus / 2 < absolute then offsetFrom origin (base + modulus)
  else if absolute + modulus / 2 < base then offsetFrom (origin + modulus) base
  else offsetFrom origin base

/-- RFC 8684 section 3.3.1: resolve a received data sequence number against an
unbounded connection offset. RFC 8684 section 3.1: "The SYN with MP_CAPABLE
occupies the first octet of data sequence space", at the IDSN. A number that
resolves to a place before the IDSN names no octet of the connection, so it
has no offset: `none`. Section 3.8 has the receiver drop data whose DSN is out
of the window, and it gives no Data ACK for it. -/
def resolve (k : UInt64) (reference : Nat) : SeqField → Option Nat
  | .short n => liftSequence (idsn k).toNat reference n.toNat 32
  | .long n => liftSequence (idsn k).toNat reference n.toNat 64

/-- RFC 8684 sections 3 and 4: a TCP service segment before MPTCP processing.
The adapter supplies lifted relative sequence positions and scaled windows;
no input field is an MPTCP accept, crypto, mapping or fallback verdict. -/
structure Segment where
  path : Nat
  tuple : Tuple
  syn : Bool := false
  ack : Bool := true
  rst : Bool := false
  fin : Bool := false
  seq : Nat := 1
  subAck : Nat := 1
  window : Nat := 0
  urgent : Option Nat := none
  data : Bytes := []
  options : List MptcpOption := []
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.3.1 and 3.3.3: immutable mapping declaration. -/
structure Declared where
  path : Nat
  dsn : Nat
  ssn : Nat
  dataLevelLength : Nat
  dataFin : Bool
  checksum : Option UInt16
  wide : Bool
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.3: DATA_FIN is not a TCP payload octet. -/
def Declared.dataLength (d : Declared) : Nat := d.dataLevelLength - if d.dataFin then 1 else 0
/-- RFC 8684 section 3.3.1: a finite subflow mapping interval. -/
def Declared.covers (d : Declared) (n : Nat) : Bool :=
  d.ssn ≤ n && n < d.ssn + d.dataLength

/-- RFC 8684 section 3.3.1: overlap cannot change any bound sequence position. -/
def Compatible (a b : Declared) : Prop :=
  a.path = b.path → ∀ n, a.covers n = true → b.covers n = true →
    a.dsn + (n - a.ssn) = b.dsn + (n - b.ssn)

/-- RFC 8684 section 3.3.1: "the standard TCP checksum" over the mapping
pseudo-header and the covered data. The value a sender writes is the
protocol's `dssChecksum`. -/
abbrev checksum (dsn : UInt64) (ssn : UInt32) (length : UInt16) (bytes : Bytes) : UInt16 :=
  dssChecksum dsn ssn length bytes

/-- RFC 8684 section 3.3.1: a receiver's test is the protocol's
`dssChecksumValid`: the sum over pseudo-header, checksum field and data is
all ones. -/
abbrev checksumValid (dsn : UInt64) (ssn : UInt32) (length : UInt16)
    (bytes : Bytes) (value : UInt16) : Bool :=
  decide (dssChecksumValid dsn ssn length bytes value)

/-- RFC 8684 section 3.2: the fourth ACK gates initiator data. -/
inductive PathPhase where
  | initial | joinSent | joinReceived | preEstablished | established | finSent | failed | closed
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.2 to 3.7: state belonging to one TCP subflow. -/
structure Path where
  id : Nat
  tuple : Tuple
  phase : PathPhase := .initial
  localId : UInt8 := 0
  remoteId : UInt8 := 0
  nonce : UInt32 := 0
  peerNonce : UInt32 := 0
  backup : Bool := false
  ownBackup : Bool := false
  sndNxt : Nat := 1
  sndUna : Nat := 1
  rcvNxt : Nat := 1
  window : Nat := 0
  connectionEdge : Nat := 0
  dataAckSeen : Bool := false
  rto : Nat := 1000
  due : Option Nat := none
  /-- RFC 8684 section 3.2, RFC 9293 section 3.8.3: when the JOIN handshake
  packet now awaiting its answer was first sent. -/
  handshakeSentAt : Nat := 0
  removeDue : Option Nat := none
  functioning : Bool := true
  retryAllowed : Bool := true
  /-- RFC 8684 sections 3.6 and 3.9.3: this host sent the subflow's SYN, so
  it is the one that would establish it again. -/
  opened : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4: advertised and NAT observed addresses are distinct. -/
structure KnownAddress where
  id : UInt8
  address : IpAddr
  port : UInt16
  permitted : Bool := true
  advertised : Bool := false
  observed : List Endpoint := []
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.6: every original transmission is retained separately. -/
structure Sent where
  path : Nat
  ssn : Nat
  dsn : Nat
  data : Bytes
  fin : Bool
  sentAt : Nat
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.1: first accepted octet wins, not the last duplicate. -/
structure Octet where
  offset : Nat
  byte : UInt8
  wide : Bool
  origin : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.1: unmapped TCP octets stay distinct from data queue. -/
structure SubOctet where
  path : Nat
  offset : Nat
  byte : UInt8
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1, 3.3.3 and 3.5: connection states. -/
inductive Phase where
  | closed | listen | synSent | synReceived | established | tcp | infinite
  | closing | timeWait | fastCloseWait
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1, 3.3.6 and 3.5: policy values, never receive verdicts. -/
structure Config where
  receiveBuffer : Nat := 65535
  sendBuffer : Nat := 65535
  administratorNoChecksum : Bool := false
  acceptsChecksums : Bool := true
  acceptJoins : Bool := true
  /-- RFC 8684 sections 3.2 and 3.9.2: "a limit on the number of subflows it
  will permit". A JOIN SYN that would add a subflow beyond it is refused. -/
  maxSubflows : Nat := 8
  noJoin : Bool := false
  resetTransient : Bool := false
  resetQueuedAfterDataFin : Bool := false
  /-- RFC 9293 section 3.8.3, threshold R2 as a time: how long an unanswered
  JOIN handshake packet is retransmitted before the subflow is given up. -/
  joinTimeoutMs : Nat := 180000
  fastCloseLimit : Nat := 3
  addressRetryMs : Nat := 1000
  keepaliveMs : Nat := 1000
  connectionTimeoutMs : Nat := 120000
  mslMs : Nat := 120000
  deriving DecidableEq, Repr

/-- RFC 9293 section 3.8.3: the least R2 for a JOIN handshake packet. "R2 for
a SYN segment MUST be set large enough to provide retransmission of the
segment for at least 3 minutes" (MUST-23): the JOIN SYN and SYN/ACK. For the
third packet, which RFC 8684 section 3.2 says "MUST be retransmitted if this
ACK is not received", "The value of R2 SHOULD correspond to at least 100
seconds" (SHLD-11). One threshold of three minutes covers both. -/
def joinTimeoutMinMs : Nat := 180000

/-- RFC 7323 section 2.3: "the shift count MUST be limited to 14 (which allows
windows of 2^30 = 1 GiB)". RFC 8684 section 3.3.4: the connection-level
receive window is the one the subflows advertise in that window field, so it
is below this bound. Within it a 32-bit DSN has one reading in the window and
`promote` finds it (RFC 8684 section 3.3.1, `MptcpSpec.PromoteDsn`). -/
def receiveWindowMax : Nat := 2 ^ 30

/-- RFC 8684 section 3.3.5 and timer policy: positive bounds and send
capacity. RFC 7323 section 2.3: the receive buffer is at most the largest
window TCP can advertise. RFC 8684 section 3.2 and RFC 9293 section 3.8.3: a
JOIN handshake packet is retransmitted for at least `joinTimeoutMinMs`. -/
def ValidConfig (c : Config) : Prop :=
  c.receiveBuffer ≤ c.sendBuffer ∧ c.receiveBuffer ≤ receiveWindowMax ∧
  joinTimeoutMinMs ≤ c.joinTimeoutMs ∧ 0 < c.fastCloseLimit ∧ 0 < c.addressRetryMs ∧
  0 < c.keepaliveMs ∧ 0 < c.connectionTimeoutMs ∧ 0 < c.mslMs ∧ 0 < c.maxSubflows

/-- RFC 8684 sections 3.1 and 3.2: randomness is supplied as independent
uniform key and nonce draws. Exact draws are consumed here and must be fresh;
an implementation binds this source to its cryptographic entropy service. -/
structure RandomSource where
  keys : Nat → UInt64
  nonces : Nat → UInt32
  /-- The entropy provider can refuse a key draw. A refused index is never
  consumed, installed or transmitted, including on collision retries. -/
  keyAvailable : Nat → Bool := fun _ => true

/-- RFC 8684 section 3.1: "The key MUST be hard to guess." The assumption on
the entropy service behind `RandomSource`: it is a family of sources over
equally likely seeds, and each of the first `draws` key draws is hard to
guess from the keys drawn before it and from every nonce (`keysHardToGuess`).
A run that ends in state `s` has used `s.keyDraw` key draws. Availability
implies an index within that protected range. Both key generators check it
before every draw and retry; exhaustion fails the active open or refuses
the passive SYN. An implementation binds `RandomSource` to this service. -/
def RandomSourceHardToGuess {Seed : Type} (seeds : List Seed) (draws : Nat)
    (source : Seed → RandomSource) : Prop :=
  keysHardToGuess seeds draws (fun x => (source x).keys) (fun x => (source x).nonces) ∧
  (∀ seed ∈ seeds, ∀ n, (source seed).keyAvailable n = true → n < draws) ∧
  ∀ seed ∈ seeds, ∀ other ∈ seeds, ∀ n,
    (source seed).keyAvailable n = (source other).keyAvailable n

inductive Rejection where
  | invalidInput
  /-- TCP already owns or is opening this local and remote socket pair. -/
  | tupleInUse
  /-- A `transmit` whose options the codec cannot write: it was not sent. -/
  | unsendable
  /-- The requested subflow exceeds the configured capacity. Retry later. -/
  | busy
  deriving DecidableEq, Repr

/-- RFC 8684 section 3: observable TCP requests and application deliveries. -/
inductive Output where
  | transmit (packet : Segment)
  | opened (original : Tuple) (multipath : Bool)
  | received (bytes : Bytes)
  | urgent (offset : Nat)
  | eof
  | closed
  | failed
  | refused (reason : Rejection)
  | keepalive (path : Nat)
  | congestionAck (path : Nat) (subAck : Nat)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.2: a local join command names its endpoint pair and
Address ID; routing can use any ports while the default retains first ports. -/
structure Join where
  path : Nat
  tuple : Tuple
  localId : UInt8
  remoteId : UInt8
  backup : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3 and 4: one connection incarnation, ordered queues. -/
structure State where
  config : Config
  phase : Phase := .closed
  now : Nat := 0
  original : Option Tuple := none
  initialPath : Option Nat := none
  localKey : UInt64 := 0
  /-- Set only after a successful MP_CAPABLE key draw. A plain TCP
  incarnation has no MPTCP token, even when it retains a previous key value. -/
  keyReserved : Bool := false
  peerKey : UInt64 := 0
  keyDraw : Nat := 0
  nonceDraw : Nat := 0
  liveKeys : List UInt64 := []
  liveTokens : List UInt32 := []
  usedNonces : List UInt32 := []
  checksums : Bool := true
  peerNoJoin : Bool := false
  dssSeen : Bool := false
  dataAckSeen : Bool := false
  initiator : Bool := false
  sentInfinite : Bool := false
  outInfiniteDsn : Nat := 0
  outInfiniteSsn : Nat := 0
  pendingSyn : Option Segment := none
  pendingOpen : Option Tuple := none
  pendingJoin : Option Segment := none
  pendingLocalJoin : Option Join := none
  everJoined : Bool := false
  paths : List Path := []
  /-- Above every path id this incarnation has used: an id is never reused,
  so what still names a retired path (`retire`) names no later one. -/
  nextPath : Nat := 0
  localAddresses : List KnownAddress := []
  remoteAddresses : List KnownAddress := []
  failedEndpoints : List Endpoint := []
  /-- RFC 8684 section 3.6: the paths this host opened that the peer reset
  with T = 0. Kept after the path's own state is retired. -/
  noRetry : List Tuple := []
  joinRequired : List (Endpoint × UInt8) := []
  addressPending : List (AddAddr × Nat) := []
  sendQueue : Bytes := []
  sendBase : Nat := 1
  sndNxt : Nat := 1
  sndUna : Nat := 1
  peerEdge : Nat := 1
  held : List Octet := []
  subHeld : List SubOctet := []
  fallbackHeld : List SubOctet := []
  rcvNxt : Nat := 1
  delivered : Nat := 1
  receiveEdge : Nat := 1
  mappings : List Declared := []
  sentMappings : List Declared := []
  sent : List Sent := []
  fin : Option Nat := none
  peerFin : Option Nat := none
  finAcknowledged : Bool := false
  dataFinDue : Option Nat := none
  dataFinPath : Option Nat := none
  peerFinAcknowledged : Bool := false
  eofDelivered : Bool := false
  infinitePath : Option Nat := none
  receivedInfinite : Bool := false
  infiniteDsn : Nat := 0
  infiniteSsn : Nat := 0
  failureCut : Option Nat := none
  recoverFrom : Option Nat := none
  fastPath : Option Nat := none
  fastAttempts : Nat := 0
  due : Option Nat := none
  output : List Output := []
  pendingSignals : List Segment := []
  signalCounts : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1 and 3.3: initial empty incarnation. -/
def Initial (c : Config) (keys : List UInt64) : State :=
  { config := c, liveKeys := keys, liveTokens := keys.map token, receiveEdge := 1 + c.receiveBuffer }

/-- RFC 8684 sections 3.4.1 and 3.9.1: default JOIN ports are the initial
ports, with an explicit advertised destination port taking precedence. -/
def defaultJoin (s : State) (path : Nat) (localAddr remoteAddr : IpAddr)
    (localId remoteId : UInt8) (advertisedPort : Option UInt16 := none) : Option Join :=
  s.original.map fun original =>
    { path, tuple := { localEnd := { address := localAddr, port := original.localEnd.port }, remoteEnd := { address := remoteAddr, port := advertisedPort.getD original.remoteEnd.port } }, localId, remoteId }

/-- RFC 8684 section 3.1: own checksum requirement has one named exception. -/
def flags (s : State) : FlagsV1 :=
  { checksumRequired := !s.config.administratorNoChecksum, noNewSubflowsToSource := s.config.noJoin }

/-- RFC 8684 sections 3.1 and 3.3: update one subflow, preserving all others. -/
def putPath (s : State) (p : Path) : State :=
  { s with paths := if s.paths.any (·.id == p.id)
      then s.paths.map (fun old => if old.id == p.id then p else old)
      else s.paths ++ [p], nextPath := Admission.advance s.nextPath p.id }

/-- RFC 8684 sections 3.3.3 and 3.6, RFC 9293 section 3.6: a subflow whose
TCP connection ended, by reset or after its FIN exchange. -/
def Path.ended (p : Path) : Bool := p.phase == .failed || p.phase == .closed

/-- RFC 8684 section 3.2: the subflows a connection holds: every path that
has not ended, including a JOIN in progress. -/
def liveCount (s : State) : Nat := s.paths.countP (fun p => !p.ended)

/-- RFC 8684 sections 3.4.1 and 3.9.3: remember, once, an endpoint this host
failed to join. -/
def failEndpoint (s : State) (endpoint : Endpoint) : State :=
  if s.failedEndpoints.contains endpoint then s
  else { s with failedEndpoints := s.failedEndpoints ++ [endpoint] }

/-- RFC 8684 section 3.2: local handle for an already demultiplexed subflow. -/
def getPath (s : State) (id : Nat) : Option Path := s.paths.find? (·.id == id)

/-- RFC 8684 section 3: "an MPTCP implementation SHOULD NOT send more than
two duplicate ACKs in a row for the purposes of sending MPTCP options alone".
An option that makes a segment without data such an ACK: ADD_ADDR,
REMOVE_ADDR, MP_PRIO and MP_FAIL. The others have their own rules. The DSS
carries the Data ACK, the acknowledgment itself. MP_CAPABLE and MP_JOIN ride
the handshake ACKs that sections 3.1 and 3.2 require ("it MUST include the
MP_CAPABLE on the first ACK", "the packet MUST be retransmitted if this ACK
is not received"). The ACK with MP_FASTCLOSE is resent by section 3.5's own
count, one RTO apart ("it SHOULD retransmit the MP_FASTCLOSE ... A RECOMMENDED
number is 3", `Config.fastCloseLimit`). MP_TCPRST goes on a RST, never on an
ACK. -/
def signalOption : MptcpOption → Bool
  | .addAddr _ | .removeAddr _ | .prio _ | .fail _ => true
  | .dss _ | .capable _ | .joinSyn .. | .joinSynAck .. | .joinAck _ | .fastClose _
  | .tcpRst .. | .experimental .. => false

/-- RFC 8684 section 3: append an observable transmission to the output queue.
At most two ACKs in a row that only carry signaling options (`signalOption`)
go out with the same acknowledgment number; a further one waits in
`pendingSignals` for the next tick. -/
def emit (s : State) (p : Segment) : State :=
  let path := getPath s p.path
  if path.any (fun p => p.phase == .failed || p.phase == .closed) && !p.rst then s else
  let p := { p with window := s.receiveEdge - s.rcvNxt, subAck := path.map (·.rcvNxt) |>.getD p.subAck, seq := (if p.data.isEmpty && !p.syn && !p.fin && !p.rst then (path.map (·.sndNxt)).getD p.seq else p.seq) }
  let signal := p.ack && !p.syn && !p.fin && !p.rst && p.data.isEmpty &&
    p.options.any signalOption
  let old := s.signalCounts.find? (·.1 == p.path)
  let same := old.any (fun entry => entry.2.1 == p.subAck)
  let count := if same then old.map (·.2.2) |>.getD 0 else 0
  if signal && 2 ≤ count then
    { s with pendingSignals := if s.pendingSignals.contains p then s.pendingSignals
      else s.pendingSignals ++ [p] }
  else
    let count := if signal then count + 1 else
      if !p.data.isEmpty || p.syn || p.fin || p.rst || !same then 0 else count
    { s with output := s.output ++ [.transmit p], signalCounts := s.signalCounts.filter (·.1 != p.path) ++ [(p.path, p.subAck, count)] }

/-- RFC 8684 sections 3.2, 3.6 and 3.8: reset affects only this path. A JOIN
this host sent and that failed is remembered by its endpoint (sections 3.4.1
and 3.9.3: "if an MP_JOIN fails, it SHOULD NOT attempt to connect to the same
IP address and port"); a JOIN the peer sent leaves nothing behind. -/
def reset (s : State) (p : Path) (reason : TcpRstReason)
    (extra : List MptcpOption := []) : State :=
  let s := if p.phase == .joinSent || p.phase == .preEstablished then
    { failEndpoint s p.tuple.remoteEnd with joinRequired := s.joinRequired.filter (·.1 != p.tuple.remoteEnd) } else s
  let s := putPath s { p with phase := .failed, functioning := false, due := none }
  emit s { path := p.id, tuple := p.tuple, rst := true, ack := false, seq := p.sndNxt, options := if s.phase == .tcp || s.sentInfinite || s.receivedInfinite then [] else .tcpRst s.config.resetTransient reason :: extra }

/-- RFC 8684 section 3.1: fallback after corrupted or stripped negotiation is permanent. -/
def plain (s : State) : State :=
  { s with
    phase := .tcp
    keyReserved := false
    checksums := false
    dssSeen := false
    pendingSignals := []
    addressPending := []
    joinRequired := []
    pendingLocalJoin := none
    pendingJoin := none
    pendingSyn := none
    pendingOpen := none }

/-- RFC 8684 sections 3.1 and 3.7: fallback preserves TCP establishment;
the application is notified only when the TCP handshake has completed. -/
def plainEstablished (s : State) (p : Path) (r : Segment) : State :=
  let p := { p with phase := .established, window := r.window }
  let s := putPath (plain s) p
  let s := { s with output := s.output ++ [.opened p.tuple false] }
  if r.syn then emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt }
  else s

/-- RFC 9293 sections 3.10.7.3 and 3.10.7.4: a failed active handshake
reports failure; a passive handshake returns to listening. Neither reports
establishment. Consumed entropy remains consumed when the socket is reused. -/
def resetOpening (s : State) : State :=
  let fresh := { Initial s.config s.liveKeys with
    now := s.now
    keyDraw := s.keyDraw
    nonceDraw := s.nonceDraw
    output := s.output }
  if s.initiator then { fresh with output := s.output ++ [.failed] }
  else { fresh with phase := .listen }

/-- RFC 8684 section 3.1: no extension, supported version and SHA256 proposal. -/
def usable (s : State) (f : FlagsV1) : Bool :=
  f.crypto % 2 == 1 &&
    (!f.checksumRequired || s.config.acceptsChecksums)

/-- RFC 8684 section 3.3.2: contiguous cumulative ACK computed only from held data:
the shared run scan `ByteStream.Held.advance` over held DSNs. -/
def advance (fuel : Nat) (held : List Octet) (start : Nat) : Nat :=
  ByteStream.Held.advance (·.offset) (· + 1) fuel held start

/-- RFC 8684 section 3.3.1: retain the first accepted byte at every DSN: the
shared first-copy-wins `ByteStream.Held.retain`, keyed by DSN. -/
def retain (held : List Octet) (o : Octet) : List Octet :=
  ByteStream.Held.retain (·.offset) held o

/-- RFC 8684 section 3.3.2: Data ACK needs 64 bits if any newly ACKed DSN had 64 bits. -/
def ackValue (s : State) : SeqField := .long (wire s.peerKey s.rcvNxt)

/-- RFC 8684 sections 3.3.2 and 3.3.4: shared nonshrinking receive window. -/
def acknowledge (s : State) (p : Path) : State :=
  let s := { s with peerFinAcknowledged := s.peerFinAcknowledged || s.peerFin.any (· < s.rcvNxt) }
  emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, window := s.receiveEdge - s.rcvNxt, options := if s.sentInfinite || s.receivedInfinite || s.phase == .tcp then []
      else [.dss { dataAck := some (ackValue s) }] }

/-- RFC 8684 sections 3.3.2 and 3.3.6: both ACK levels release data; an
infinite sender uses TCP ACKs alone. A failed path has no surviving obligation,
and neither has one whose state was retired (`retire`): path ids are never
reused, so a transmission whose path is absent was sent on an ended path. -/
def canFree (s : State) (offset : Nat) : Bool :=
  (s.sentInfinite || s.phase == .tcp || offset < s.sndUna) &&
    s.sent.all (fun t =>
      if t.dsn ≤ offset && offset < t.dsn + t.data.length then
        match getPath s t.path with
        | none => true
        | some p => p.phase == .failed || p.phase == .closed ||
            t.ssn + (offset - t.dsn) < p.sndUna
      else true)

/-- RFC 8684 sections 3.3.2 and 3.3.6: discard only the releasable queue prefix. -/
def release (s : State) : State :=
  let count := ((List.range s.sendQueue.length).takeWhile
    (fun i => canFree s (s.sendBase + i))).length
  { s with sendQueue := s.sendQueue.drop count, sendBase := s.sendBase + count }

/-- RFC 8684 sections 3.3.1 and 3.3.4: recover bytes independently of TCP
segment boundaries. This queue may contain unmapped and incomplete mappings. -/
def mapBytes (s : State) (d : Declared) : Option Bytes :=
  (List.range d.dataLength).mapM fun i =>
    (s.subHeld.find? (fun o => o.path == d.path && o.offset == d.ssn + i)).map (·.byte)

/-- RFC 8684 section 3.7: contiguous outstanding data permits safe fallback. -/
def contiguous (s : State) (path : Nat) : Bool :=
  let outstanding := s.sent.filter (fun t => s.sndUna < t.dsn + t.data.length)
  outstanding.all (fun a => a.path == path &&
    outstanding.all (fun b => (a.ssn : Int) - a.dsn == (b.ssn : Int) - b.dsn))

/-- RFC 8684 section 3.7: only one active path can receive an infinite mapping. -/
def onePath (s : State) (id : Nat) : Bool :=
  s.paths.all (fun p => p.id == id || p.phase == .failed || p.phase == .closed)

/-- RFC 8684 section 3.7: what this host knows of the data in flight toward
it on `path`: the subflow position and data position of every octet a
mapping received on that subflow declares and this host's Data ACK has not
passed. Data resent from a subflow that closed uncleanly shows here as
mappings whose data positions do not continue the subflow's. -/
def receivedInFlight (s : State) (path : Nat) : List (Nat × Nat) :=
  (s.mappings.filter (·.path == path)).flatMap fun m =>
    ((List.range m.dataLength).filter fun i => s.rcvNxt ≤ m.dsn + i).map fun i =>
      (m.ssn + i, m.dsn + i)

/-- RFC 8684 section 3.7: the protocol's view for a checksum failure on
`path`: the subflows that have not ended and the data in flight this host
knows of. -/
def fallbackView (s : State) (path : Nat) : FallbackView :=
  { activeSubflows := (s.paths.filter fun p => !p.ended).map (·.id)
    outstandingOffsets := receivedInFlight s path }

/-- RFC 8684 section 3.7: preserve the send queue and discard only untrusted
received octets. The failed incoming range cannot contribute to DATA_ACK.
"If it is known that all unacknowledged data in flight is contiguous ... if a
receiver identifies a checksum failure when there is only one path, it will
send back an MP_FAIL option on the subflow-level ACK"; "In the rare case that
the data is not contiguous ..., the receiver MUST close the subflow with a RST
with MP_FAIL." The test is the protocol's `FallbackView.canKeep`. -/
def checksumFailure (s : State) (d : Declared) : State :=
  let keep := (fallbackView s d.path).canKeep d.path
  let quarantine := if keep then
    s.subHeld.filter (fun x => x.path == d.path && d.ssn ≤ x.offset) else []
  let s := { s with held := s.held.filter (fun o =>
      o.offset < s.rcvNxt || o.offset < s.delivered ||
      !(o.origin.any (fun (path, ssn) => path == d.path &&
        (d.ssn ≤ ssn || d.dsn ≤ o.offset)))), subHeld := s.subHeld.filter (fun x => x.path != d.path || x.offset < d.ssn), mappings := s.mappings.filter (fun m => m.path != d.path ||
      (m.ssn < d.ssn && m.dsn < d.dsn)), fallbackHeld := s.fallbackHeld ++ quarantine }
  match getPath s d.path with
  | none => s
  | some p =>
    if keep then
      emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, options := [.fail (wire s.peerKey d.dsn)] }
    else reset s p .middleboxInterference [.fail (wire s.peerKey d.dsn)]

/-- RFC 8684 sections 3.3.1 and 3.3.3: commit only fully checksum-verified
mapping data. Without checksums, each arrived mapped byte can be committed. -/
def commitMapping (s : State) (d : Declared) : State :=
  if !s.mappings.contains d ||
      !((getPath s d.path).any (fun p => p.phase != .failed && p.phase != .closed)) then s else
  let full := mapBytes s d
  let good := match d.checksum, full with
    | none, _ => true
    | some c, some bytes => checksumValid (wire s.peerKey d.dsn)
        (UInt32.ofNat d.ssn) (UInt16.ofNat d.dataLevelLength) bytes c
    | _, _ => false
  if d.checksum.isSome && full.isSome && !good then checksumFailure s d
  else if !good then s
  else
    let held := (s.subHeld.filter (fun o => o.path == d.path && d.covers o.offset)).foldl
      (fun q o =>
        let offset := d.dsn + (o.offset - d.ssn)
        if s.delivered ≤ offset && offset < s.receiveEdge && !(s.peerFin.any (· ≤ offset)) then
          retain q ⟨offset, o.byte, d.wide, some (d.path, o.offset)⟩ else q) s.held
    let peerFin := if d.dataFin && full.isSome && d.dsn + d.dataLength < s.receiveEdge
      then some (d.dsn + d.dataLength) else s.peerFin
    let held := held.filter (fun o => !(peerFin.any (· ≤ o.offset)))
    let next := advance held.length held s.rcvNxt
    let next := if peerFin == some next then next + 1 else next
    { s with held := held, rcvNxt := next, peerFin := peerFin }

/-- RFC 8684 sections 3.3.1 and 3.3.4: a mapping can overlap segment edges,
but must overlap some carried data unless this is a standalone DATA_FIN. -/
def mappingFits (r : Segment) (d : Declared) : Bool :=
  if d.dataFin && r.data.isEmpty then d.ssn == 0 && d.dataLevelLength == 1
  else d.dataLength > 0 && d.ssn < r.seq + r.data.length && r.seq < d.ssn + d.dataLength

/-- RFC 8684 sections 3.3 and 3.3.1: construct the absolute declaration.
There is none when the mapping's DSN lies before the IDSN (`resolve`). -/
def declaration (s : State) (r : Segment) (m : Mapping) (fin : Bool) : Option Declared :=
  (resolve s.peerKey s.rcvNxt m.dsn).map fun dsn =>
    { path := r.path, dsn := dsn, ssn := if fin && r.data.isEmpty then 0 else
        promote (((getPath s r.path).map (·.rcvNxt)).getD 1) m.ssn.toNat 32, dataLevelLength := m.dataLevelLength.toNat, dataFin := fin, checksum := m.checksum, wide := match m.dsn with | .long _ => true | _ => false }

/-- RFC 8684 sections 3.3.1 and 3.8: independently validate mapped serial
numbers, immutable mappings, DATA_FIN and the receive window. -/
def mappingValid (s : State) (r : Segment) (d : Declared) : Prop :=
  mappingFits r d = true ∧ d.dataLevelLength > 0 ∧
  s.delivered ≤ d.dsn + d.dataLevelLength ∧
  (∀ old ∈ s.mappings, Compatible old d) ∧
  (d.dataFin = true → ∀ n, s.peerFin = some n → n = d.dsn + d.dataLength) ∧
  (∀ p, getPath s r.path = some p →
    (d.ssn : Int) - p.rcvNxt ≤ (d.dsn : Int) - s.rcvNxt)

/-- RFC 8684 section 3.7: where our last intact outgoing mapping on the path
starts in our data sequence space, "the most recent segment that was known to
be delivered intact (i.e., was successfully DATA_ACKed)". -/
def fallbackDsn (s : State) (p : Path) : Nat :=
  ((s.sent.filter (fun t =>
    t.path == p.id && t.dsn + t.data.length ≤ s.sndUna)).getLast?).map (·.dsn) |>.getD s.sndUna

/-- RFC 8684 section 3.7: our last intact outgoing mapping anchors fallback. -/
def fallbackMapping (s : State) (p : Path) : Mapping :=
  let previous := (s.sent.filter (fun t =>
    t.path == p.id && t.dsn + t.data.length ≤ s.sndUna)).getLast?
  { dsn := .long (wire s.localKey (fallbackDsn s p)), ssn := UInt32.ofNat (previous.map (·.ssn) |>.getD p.sndUna), dataLevelLength := 0, checksum := if s.checksums then some 0 else none }

/-- RFC 8684 section 3.7: infinite mapping is a final signal, using zero
checksum when checksums were negotiated. Never re-enter MPTCP afterward. An
infinite mapping that is not usable (more than one path, a wrong checksum
field, or a start before the IDSN) resets the subflow. -/
def receiveInfinite (s : State) (r : Segment) (m : Mapping) : State :=
  match (if onePath s r.path && (m.checksum == (if s.checksums then some 0 else none))
      then resolve s.peerKey s.rcvNxt m.dsn else none) with
  | some dsn =>
    let ssn := promote (((getPath s r.path).map (·.rcvNxt)).getD 1) m.ssn.toNat 32
    let copies := s.subHeld ++ s.fallbackHeld
    let held := copies.foldl (fun q o =>
      let offset := dsn + (o.offset - ssn)
      if o.path == r.path && ssn ≤ o.offset && s.delivered ≤ offset && offset < s.receiveEdge then
        retain q ⟨offset, o.byte, false, some (o.path, o.offset)⟩ else q) s.held
    let next := advance held.length held s.rcvNxt
    let s := { s with phase := .infinite, infinitePath := some r.path, receivedInfinite := true, infiniteDsn := dsn, infiniteSsn := ssn, held := held, rcvNxt := next, subHeld := copies, fallbackHeld := [], pendingSignals := [], addressPending := [], joinRequired := [], pendingLocalJoin := none, pendingJoin := none }
    if s.sentInfinite then s else
      match getPath s r.path with
      | none => s
      | some p =>
        let mapping := match s.recoverFrom with
          | none => fallbackMapping s p
          | some cut => { dsn := .long (wire s.localKey cut), ssn := UInt32.ofNat p.sndNxt, dataLevelLength := 0, checksum := if s.checksums then some 0 else none }
        let start := match s.recoverFrom with
          | none => fallbackDsn s p
          | some cut => cut
        let st := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { mapping := some mapping }] }
        { st with sentInfinite := true, recoverFrom := none, outInfiniteDsn := start, outInfiniteSsn := promote p.sndUna mapping.ssn.toNat 32 }
  | none => match getPath s r.path with
    | some p => reset s p .mptcpSpecific
    | none => s

/-- RFC 8684 section 3.3.1: retransmission can repeat a declaration.
Keep one copy of that declaration while still processing newly arrived bytes. -/
def recordMapping (s : State) (d : Declared) : State :=
  if s.mappings.contains d then s else { s with mappings := s.mappings ++ [d] }

theorem recordMapping_repeated (s : State) (d : Declared)
    (present : d ∈ s.mappings) : recordMapping s d = s := by
  simp [recordMapping, present]

/-- RFC 8684 sections 3.3 and 3.8: invalid mapping is ignored; checksum
presence disagreement resets the subflow. Out of window data earns no Data ACK. -/
noncomputable def receiveMapping (s : State) (r : Segment) (m : Mapping) (fin : Bool) : State :=
  if m.dataLevelLength == 0 then receiveInfinite s r m
  else if s.receivedInfinite then s
  else if m.checksum.isSome != s.checksums then
    match getPath s r.path with | some p => reset s p .mptcpSpecific | none => s
  else
    match declaration s r m fin with
    | none => s
    | some d =>
      if mappingValid s r d then
        commitMapping (recordMapping s d) d
      else s

/-- RFC 8684 section 3.3.1: a finite mapping whose checksum field is as
negotiated, whose DSN has a place in the connection and which is valid there
is recorded and committed. -/
theorem receiveMapping_valid (s : State) (r : Segment) (m : Mapping) (fin : Bool) (d : Declared)
    (finite : (m.dataLevelLength == 0) = false) (live : s.receivedInfinite = false)
    (presence : (m.checksum.isSome != s.checksums) = false)
    (declared : declaration s r m fin = some d) (valid : mappingValid s r d) :
    receiveMapping s r m fin = commitMapping (recordMapping s d) d := by
  unfold receiveMapping
  simp only [finite, live, presence, declared, valid, Bool.false_eq_true, ↓reduceIte]

/-- RFC 8684 sections 3.3.2, 3.3.5 and 3.7: process a bounded cumulative
Data ACK, update the connection window only when DSS carries that ACK. -/
def receiveAck (s : State) (r : Segment) (a : SeqField) : State :=
  if s.sentInfinite then s else
  match resolve s.localKey s.sndUna a with
  | none => s
  | some offset =>
  if offset < s.sndUna || s.sndNxt < offset then s
  else
    let s := { s with sndUna := offset, dataAckSeen := true, peerEdge := max s.peerEdge (offset + r.window), due := if offset == s.sndNxt then none else s.due, finAcknowledged := s.finAcknowledged || s.fin == some (offset - 1), dataFinDue := if s.fin == some (offset - 1) then none else s.dataFinDue }
    release <| match getPath s r.path with
      | none => s
      | some p => putPath s { p with dataAckSeen := true, connectionEdge := max p.connectionEdge (offset + r.window) }

/-- RFC 8684 section 3.3.3: an ACKed DATA_FIN closes every remaining path;
queued TCP data may use the explicitly permitted reset. -/
def closePaths (s : State) : State :=
  s.paths.foldl (fun (st : State) (p : Path) =>
    if p.phase == .closed || p.phase == .failed || p.phase == .finSent then st
    else if s.config.resetQueuedAfterDataFin && p.sndUna < p.sndNxt then
      reset st p .tooMuchOutstandingData
    else
      let st := putPath st { p with phase := .finSent, sndNxt := p.sndNxt + 1 }
      emit st { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, fin := true, window := s.receiveEdge - s.rcvNxt }) s

/-- RFC 8684 section 3.7: failure names our outgoing data. Retain it for
retransmission; the reverse MP_FAIL names the peer's incoming data space.
"the receiver of an MP_FAIL MUST also respond with an MP_FAIL in the reverse
direction and entirely revert to a regular TCP session": the answer is sent
whenever this host reverts here, also when it had sent an MP_FAIL of its own
for a checksum failure it detected.
The reverse MP_FAIL (12 octets) and the infinite mapping (a DSS of 20 octets
with a checksum) go on separate segments: together they need 32 octets, and
TCP's timestamps option leaves 30 of the 40 (RFC 9293 section 3.1, RFC 8684
Appendix A). -/
def receiveFail (s : State) (r : Segment) (raw : UInt64) : State :=
  match resolve s.localKey s.sndUna (.long raw) with
  | none => s
  | some cut =>
  if cut < s.sndUna || s.sndNxt < cut then s
  else match getPath s r.path with
    | none => s
    | some p =>
      let s := { s with failureCut := some cut }
      if onePath s p.id && contiguous s p.id then
        if s.sentInfinite then s else
        let m := fallbackMapping s p
        let start := fallbackDsn s p
        let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, options := [.fail (wire s.peerKey s.rcvNxt)] }
        let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, options := [.dss { mapping := some m }] }
        { s with phase := .infinite, infinitePath := some p.id, sentInfinite := true, outInfiniteDsn := start, outInfiniteSsn := promote p.sndUna m.ssn.toNat 32, pendingSignals := [], addressPending := [], joinRequired := [], pendingLocalJoin := none, pendingJoin := none }
      else
        let s := if onePath s p.id then { s with recoverFrom := some cut } else s
        if r.rst then s else reset s p .middleboxInterference [.fail (wire s.peerKey s.rcvNxt)]

/-- RFC 8684 section 3.7: a new authenticated sole subflow can resume a
noncontiguous failure at its failed DSN with an infinite mapping. The peer's
reverse-direction mapping remains inactive until it is received. -/
def recoverSingle (s : State) (p : Path) (cut : Nat) : State :=
  let mapping : Mapping := { dsn := .long (wire s.localKey cut), ssn := UInt32.ofNat p.sndNxt, dataLevelLength := 0, checksum := if s.checksums then some 0 else none }
  let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { mapping := some mapping }] }
  { s with phase := .infinite, infinitePath := some p.id, sentInfinite := true, outInfiniteDsn := cut, outInfiniteSsn := p.sndNxt, recoverFrom := none, pendingSignals := [], addressPending := [], joinRequired := [], pendingJoin := none, pendingLocalJoin := none }

/-- RFC 8684 section 3.5: valid peer-key proof tears down every subflow.
An invalid proof has no connection-level effect. -/
def receiveFastClose (s : State) (r : Segment) (key : UInt64) : State :=
  if key != s.localKey || !(r.ack || r.rst) then s
  else
    let st := s.paths.foldl (fun (st : State) (p : Path) =>
      if p.phase == .closed then st else reset st p .unspecified) s
    { st with phase := .closed, keyReserved := false, due := none, output := st.output ++ [.closed] }

/-- RFC 8684 section 3.4.1: advertisements are soft state, but every valid
non-echo advertisement is echoed even when local policy does not retain it. -/
def receiveAddress (s : State) (r : Segment) (a : AddAddr) (retainAddress : Bool) : State :=
  if a.echo then
    { s with addressPending := s.addressPending.filter (fun x =>
      x.1.addrId != a.addrId || x.1.addr != a.addr || x.1.port != a.port) }
  else if a.truncHmac != some (addressMac s.peerKey s.localKey a) then s
  else
    let echo := { a with echo := true, truncHmac := none }
    let s := emit s { path := r.path, tuple := r.tuple, options := [.addAddr echo], seq := (getPath s r.path).map (·.sndNxt) |>.getD 1 }
    let endpoint := { address := a.addr, port := a.port.getD r.tuple.remoteEnd.port }
    let old := s.remoteAddresses.find? (·.id == a.addrId)
    if old.any (fun o => o.advertised && o.permitted && o.address != a.addr) then s
    else
      { s with failedEndpoints := s.failedEndpoints.filter (· != endpoint), joinRequired := if old.any (fun o => o.port != endpoint.port) then
          s.joinRequired.filter (·.1 != endpoint) ++ [(endpoint, a.addrId)] else s.joinRequired, remoteAddresses := if !retainAddress then s.remoteAddresses else
          (s.remoteAddresses.filter (·.id != a.addrId)) ++
            [{ id := a.addrId, address := a.addr, port := endpoint.port, advertised := true, observed := old.map (·.observed) |>.getD [] }] }

/-- RFC 8684 section 3.4.2: remove permission for future joins, probe before
closing an existing path, and silently ignore unknown address identifiers. -/
def receiveRemove (s : State) (ids : List UInt8) : State :=
  let known := ids.filter (fun id => s.remoteAddresses.any (·.id == id))
  let s := { s with remoteAddresses := s.remoteAddresses.map (fun (a : KnownAddress) =>
    if known.contains a.id then { a with permitted := false } else a) }
  let s := { s with joinRequired := s.joinRequired.filter (fun required => !known.contains required.2) }
  s.paths.foldl (fun (st : State) (p : Path) =>
    if known.contains p.remoteId && p.functioning then
      let st := putPath st { p with removeDue := some (s.now + s.config.keepaliveMs) }
      { st with output := st.output ++ [.keepalive p.id] }
    else st) s

/-- RFC 8684 sections 3 and 4: non-DSS signaling duplicate ACKs are excluded
from TCP congestion indications. DSS-only duplicate ACKs remain eligible. -/
def congestionOptionsEligible (options : List MptcpOption) : Bool :=
  options.all fun o => match o with | .dss _ => true | _ => false

def congestionEligible (r : Segment) : Bool := congestionOptionsEligible r.options

/-- RFC 8684 section 3: process each option's concrete meaning, not a verdict. -/
noncomputable def receiveOption (retainAddress : Bool) (r : Segment) (s : State) : MptcpOption → State
  | .dss d =>
      let s := { s with dssSeen := true }
      let s := d.dataAck.map (receiveAck s r) |>.getD s
      match d.mapping with
      | none => s
      | some m => receiveMapping s r m d.dataFin
  | .prio b => match getPath s r.path with
      | none => s
      | some p => if s.phase == .infinite then s else putPath s { p with backup := b }
  | .addAddr a => if s.phase == .infinite then s else receiveAddress s r a retainAddress
  | .removeAddr ids => if s.phase == .infinite then s else receiveRemove s ids
  | .fail d => receiveFail s r d
  | .fastClose k => receiveFastClose s r k
  | .tcpRst transient _ => match getPath s r.path with
      | none => s
      | some p => if r.rst then putPath s { p with retryAllowed := transient } else s
  | _ => s

/-- RFC 8684 section 3.1: identify MP_CAPABLE without treating absence as valid. -/
def capable? (r : Segment) : Option Capable :=
  r.options.findSome? fun o => match o with | .capable c => some c | _ => none

/-- RFC 8684 section 3.2: other options do not invalidate an MP_JOIN. -/
def joinOption? (r : Segment) : Option MptcpOption :=
  r.options.find? fun o => match o with
    | .joinSyn .. | .joinSynAck .. | .joinAck .. => true
    | _ => false

/-- RFC 8684 sections 3.2 and 3.4.1: local Address IDs stay unique on the
sending host; observed translated remote addresses never allocate local IDs. -/
def localAddressId (s : State) (endpoint : Endpoint) : Option UInt8 :=
  match s.localAddresses.find? (·.address == endpoint.address) with
  | some a => some a.id
  | none => (List.range 256).find? (fun n =>
      !(s.localAddresses.any (·.id == UInt8.ofNat n))) |>.map UInt8.ofNat

/-- RFC 8684 section 3.2: update the per-connection observed source binding. -/
def observe (s : State) (p : Path) : State :=
  let old := s.remoteAddresses.find? (·.id == p.remoteId)
  let a : KnownAddress := match old with
    | some a => if a.observed.contains p.tuple.remoteEnd then a
        else { a with observed := a.observed ++ [p.tuple.remoteEnd] }
    | none => { id := p.remoteId, address := p.tuple.remoteEnd.address, port := p.tuple.remoteEnd.port, observed := [p.tuple.remoteEnd] }
  { s with remoteAddresses := s.remoteAddresses.filter (·.id != p.remoteId) ++ [a], localAddresses := if s.localAddresses.any (·.id == p.localId) then s.localAddresses
      else s.localAddresses ++ [{ id := p.localId, address := p.tuple.localEnd.address, port := p.tuple.localEnd.port }] }

/-- RFC 8684 section 3.2 and RFC 9293 sections 3.10.7.1 and 3.10.7.3:
refuse a JOIN SYN as an unopened TCP port would. The ACK covers the SYN
and any segment data; without it TCP in SYN-SENT discards the reset.
A refusal allocates no path or signaling history. -/
def refuseJoinSyn (s : State) (r : Segment) (reason : TcpRstReason) : State :=
  { s with output := s.output ++ [.transmit {
      path := r.path, tuple := r.tuple, seq := 0,
      subAck := r.seq + r.data.length + (if r.syn then 1 else 0) + (if r.fin then 1 else 0),
      rst := true, ack := true, window := s.receiveEdge - s.rcvNxt,
      options := if s.phase == .tcp || s.sentInfinite || s.receivedInfinite then []
        else [.tcpRst s.config.resetTransient reason] }] }

theorem refuseJoinSyn_no_allocation (s : State) (r : Segment) (reason : TcpRstReason) :
    { refuseJoinSyn s r reason with output := s.output } = s := rfl

/-- RFC 8684 section 3.2: MP_JOIN SYNs are demultiplexed by token, not port.
The nonce draw is consumed once; retransmission reuses the stored nonce.
A JOIN SYN beyond the subflow limit is refused with a RST whose MP_TCPRST has
the "MPTCP specific error" reason code, as section 3.2 says; a refused JOIN
keeps no state past the step (`retire`). -/
def receiveJoinSyn (random : RandomSource) (s : State) (r : Segment)
    (backup : Bool) (id : UInt8) (receiverToken nonce : UInt32) : State :=
  let ownId := localAddressId s r.tuple.localEnd
  let p : Path := { id := r.path, tuple := r.tuple, remoteId := id, localId := ownId.getD 0, phase := .joinReceived, peerNonce := nonce, nonce := random.nonces s.nonceDraw, backup := backup, window := r.window, due := some (s.now + 1000), handshakeSentAt := s.now }
  if receiverToken != token s.localKey || !s.config.acceptJoins || !s.dssSeen ||
      !(s.phase == .established || s.phase == .closing) then refuseJoinSyn s r .adminProhibited
  else if s.config.maxSubflows ≤ liveCount s then refuseJoinSyn s r .mptcpSpecific
  else if ownId.isNone then refuseJoinSyn s r .lackOfResources
  else if s.usedNonces.contains p.nonce then
    { s with nonceDraw := s.nonceDraw + 1, pendingJoin := some r }
  else
    let s := observe (putPath s p) p
    let s := { s with nonceDraw := s.nonceDraw + 1, usedNonces := s.usedNonces ++ [p.nonce], pendingJoin := none }
    emit s { path := p.id, tuple := p.tuple, syn := true, seq := 0, options := [.joinSynAck p.ownBackup p.localId
        (u64 ((joinHmac s.localKey s.peerKey p.nonce nonce).take 8)) p.nonce] }

/-- RFC 8684 section 3.2: HMAC mismatch or stripping resets only the new path. -/
def receiveJoin (s : State) (p : Path) (r : Segment) : State :=
  if (capable? r).isSome then reset s p .mptcpSpecific
  else if p.phase == .joinReceived && r.syn then
    match joinOption? r with
    | some (.joinSyn _ _ tok nonce) =>
      if tok != token s.localKey || nonce != p.peerNonce then reset s p .mptcpSpecific
      else emit s { path := p.id, tuple := p.tuple, syn := true, seq := 0, options := [.joinSynAck p.ownBackup p.localId
          (u64 ((joinHmac s.localKey s.peerKey p.nonce p.peerNonce).take 8)) p.nonce] }
    | _ => reset s p .mptcpSpecific
  else if p.phase == .joinSent then
    match joinOption? r with
    | some (.joinSynAck backup id mac nonce) =>
      if !r.syn || !r.ack ||
          mac != u64 ((joinHmac s.peerKey s.localKey nonce p.nonce).take 8) then
        reset s p .mptcpSpecific
      else
        let p := { p with phase := .preEstablished, remoteId := id, peerNonce := nonce, backup := backup, due := some (s.now + p.rto), handshakeSentAt := s.now }
        let s := observe (putPath s p) p
        emit s { path := p.id, tuple := p.tuple, options := [.joinAck ((joinHmac s.localKey s.peerKey p.nonce nonce).take 20)] }
    | _ => reset s p .mptcpSpecific
  else if p.phase == .joinReceived then
    match joinOption? r with
    | some (.joinAck mac) =>
      if r.syn || !r.ack ||
          mac != (joinHmac s.peerKey s.localKey p.peerNonce p.nonce).take 20 then
        reset s p .mptcpSpecific
      else
        let p := { p with phase := .established, due := none }
        let s := putPath { s with everJoined := true } p
        emit s { path := p.id, tuple := p.tuple }
    | _ => reset s p .mptcpSpecific
  else if p.phase == .preEstablished then
    if r.syn || !r.ack then s
    else putPath { s with everJoined := true } { p with phase := .established, due := none }
  else s

/-- RFC 8684 section 3.1: MP_CAPABLE data is the implicit first mapping. -/
noncomputable def capableMapping (s : State) (r : Segment) (length : UInt16)
    (check : Option UInt16) : State :=
  receiveMapping s r { dsn := .long (wire s.peerKey 1), ssn := 1, dataLevelLength := length, checksum := check } false

/-- RFC 8684 section 3.1: a listener selects SHA256 and an available key;
unsupported negotiation or stateless-key collision falls back to TCP. -/
def receiveSyn (random : RandomSource) (s : State) (r : Segment) : State :=
  let needsKey := (capable? r).any fun c => match c with
    | .synV1 version f => 1 ≤ version && usable s f
    | _ => false
  if needsKey && !random.keyAvailable s.keyDraw then
    emit (resetOpening s) {
      path := r.path, tuple := r.tuple, rst := true,
      seq := 0, subAck := r.seq + 1, options := [.tcpRst false .lackOfResources] }
  else
  let p : Path := { id := r.path, tuple := r.tuple, phase := .initial, window := r.window }
  let s := observe (putPath { s with original := some r.tuple, initialPath := some r.path } p) p
  match capable? r with
  | some (.synV1 version f) =>
    if version < 1 || !usable s f then
      emit (plain s) { path := r.path, tuple := r.tuple, syn := true, seq := 0 }
    else
    let key := random.keys s.keyDraw
    if s.liveKeys.contains key || s.liveTokens.contains (token key) then
      { s with keyDraw := s.keyDraw + 1, pendingSyn := some r }
    else
      let s := { s with phase := .synReceived, pendingSyn := none, localKey := key, keyReserved := true, keyDraw := s.keyDraw + 1, checksums := (flags s).checksumRequired || f.checksumRequired, peerNoJoin := f.noNewSubflowsToSource }
      emit s { path := r.path, tuple := r.tuple, syn := true, seq := 0, options := [.capable (.synAckV1 (flags s) key)] }
  | _ => emit (plain s) { path := r.path, tuple := r.tuple, syn := true, seq := 0 }

/-- RFC 8684 section 3.1: fixed result of the three-way capability handshake. -/
noncomputable def receiveCapable (s : State) (p : Path) (r : Segment) : State :=
  let p := (getPath s p.id).getD p
  if s.phase == .synSent then
    match capable? r with
    | some (.synAckV1 f key) =>
      if !r.syn || !r.ack || !usable s f || f.crypto != 1 then plainEstablished s p r
      else
        let s := { s with phase := .established, peerKey := key, peerNoJoin := f.noNewSubflowsToSource, checksums := s.checksums || f.checksumRequired, output := s.output ++ [.opened p.tuple true] }
        let p := { p with phase := .established, window := r.window }
        emit (putPath s p) { path := p.id, tuple := p.tuple, options := [.capable (.ackV1 { (flags s) with checksumRequired := s.checksums }
            s.localKey key)] }
    | _ => plainEstablished s p r
  else if s.phase == .synReceived then
    let finish (f : FlagsV1) (key echoed : UInt64) :=
      if r.syn || !r.ack || echoed != s.localKey || f.crypto != 1 ||
          f.checksumRequired != s.checksums then plainEstablished s p r
      else
        putPath { s with phase := .established, peerKey := key, output := s.output ++ [.opened p.tuple true] } { p with phase := .established, window := r.window }
    match capable? r with
    | some (.ackV1 f key echoed) => finish f key echoed
    | some (.ackDataV1 f key echoed length check) =>
      let st := finish f key echoed
      if st.phase == .established then
        let st := capableMapping st r length check
        if st.rcvNxt > s.rcvNxt &&
            (getPath st p.id).any (fun p => p.phase == .established) then
          acknowledge st ((getPath st p.id).getD p)
        else st
      else st
    | _ => plainEstablished s p r
  else
    if s.sentInfinite || s.receivedInfinite then s else
    match capable? r with
    | some (.ackDataV1 f key echoed length check) =>
      if key == s.peerKey && echoed == s.localKey && f.checksumRequired == s.checksums then
        capableMapping s r length check else plain s
    | _ => s

/-- RFC 8684 section 3.3.1: TCP ACK processing is independent of mapping;
unmapped data is retained up to the receive capacity and still TCP ACKed. -/
def bufferSubflow (s : State) (p : Path) (r : Segment) : State :=
  let incoming := r.data.zipIdx r.seq
  let held := incoming.foldl (fun q (byte, offset) =>
    if q.any (fun o => o.path == p.id && o.offset == offset) ||
        s.config.receiveBuffer ≤ q.length then q
    else q ++ [{ path := p.id, offset := offset, byte := byte }]) s.subHeld
  let offsets := held.filter (·.path == p.id) |>.map (fun o =>
    ({ offset := o.offset, byte := o.byte, wide := false } : Octet))
  let next := advance offsets.length offsets p.rcvNxt
  putPath { s with subHeld := held } { p with rcvNxt := next, sndUna := max p.sndUna (min p.sndNxt r.subAck), window := r.window, removeDue := none }

/-- RFC 8684 sections 3 and 3.4.2: input belongs to its established five tuple
and passes concrete TCP sequence and acknowledgment sanity checks. The wire
binding additionally requires normal TCP authentication and checksum checks
(`Interface.TcpAccepts`). -/
def tcpAcceptable (s : State) (p : Path) (r : Segment) : Bool :=
  p.tuple == r.tuple && (!r.ack || r.subAck ≤ p.sndNxt) &&
  (r.syn || r.seq ≤ p.rcvNxt + s.config.receiveBuffer) &&
  (!r.rst || r.seq == p.rcvNxt)

/-- RFC 8684 section 3.7: option stripping is determined from a genuine
advance of a data ACK at the TCP level, never from a duplicate TCP ACK. -/
def missingDataAck (_s : State) (p : Path) (r : Segment) : Bool :=
  !p.dataAckSeen && p.sndUna < r.subAck && 1 < r.subAck &&
    !(r.options.any fun o => match o with | .dss d => d.dataAck.isSome | _ => false)

/-- RFC 8684 sections 3.3 and 3.7: plain and infinite modes retain TCP stream
ordering and duplicate suppression. Application reads use the same queue. -/
def receiveSingle (s : State) (p : Path) (r : Segment) : State :=
  let held := (r.data.zipIdx r.seq).foldl (fun q (byte, ssn) =>
    let offset := if s.phase == .tcp then ssn else s.infiniteDsn + (ssn - s.infiniteSsn)
    if (s.phase == .tcp || s.infiniteSsn ≤ ssn) && s.delivered ≤ offset && offset < s.receiveEdge &&
        !(s.peerFin.any (· ≤ offset)) then
      retain q ⟨offset, byte, false, some (p.id, ssn)⟩ else q) s.held
  let fin := if r.fin && (s.phase == .tcp || s.infiniteSsn ≤ r.seq + r.data.length) then
      some (if s.phase == .tcp then r.seq + r.data.length
        else s.infiniteDsn + (r.seq + r.data.length - s.infiniteSsn)) else s.peerFin
  let held := held.filter (fun o => !(fin.any (· ≤ o.offset)))
  let next := advance held.length held s.rcvNxt
  let next := if fin == some next then next + 1 else next
  let s := { s with held := held, peerFin := fin, rcvNxt := next }
  if r.rst then
    { s with phase := .closed, keyReserved := false, output := s.output ++ [.failed] }
  else if !r.data.isEmpty || r.fin then acknowledge s ((getPath s p.id).getD p)
  else release s

/-- RFC 8684 section 3.5: check the connection-wide authenticated close
before accepting payload or processing any other MPTCP option. -/
def fastCloseKey? (r : Segment) : Option UInt64 :=
  r.options.findSome? fun o => match o with | .fastClose k => some k | _ => none

/-- RFC 8684 sections 3.3 to 3.7: complete an accepted established
segment after its options have been processed. This helper preserves the
receive order while allowing a caller to use the option transition's proof. -/
def completeReceive (s : State) (p : Path) (r : Segment) (previousAck : Nat) : State :=
  if s.receivedInfinite then receiveSingle s p r else
  let s := s.mappings.foldl commitMapping s
  let s := if congestionEligible r then
    { s with output := s.output ++ [.congestionAck r.path r.subAck] } else s
  let s := resetPath s p r
  let s := fallback s p r
  let s := reportUrgent s r
  let s := if s.finAcknowledged then closePaths s else s
  respond s p r previousAck
where
 resetPath (s : State) (p : Path) (r : Segment) : State :=
  if r.rst then
    if s.phase == .fastCloseWait && s.fastPath == some p.id then
      { s with phase := .closed, keyReserved := false, due := none, output := s.output ++ [.closed] }
    else putPath s { ((getPath s p.id).getD p) with
      phase := .failed, functioning := false, due := none }
  else s
 fallback (s : State) (p : Path) (r : Segment) : State :=
  if missingDataAck s p r && !r.rst then
    if s.initialPath == some p.id && !s.everJoined then
      let m := fallbackMapping s p
      let start := fallbackDsn s p
      let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { mapping := some m }] }
      { s with phase := .infinite, infinitePath := some p.id, sentInfinite := true, outInfiniteDsn := start, outInfiniteSsn := promote p.sndUna m.ssn.toNat 32, pendingSignals := [], addressPending := [], joinRequired := [], pendingLocalJoin := none, pendingJoin := none }
    else reset s p .middleboxInterference
  else s
 reportUrgent (s : State) (r : Segment) : State :=
  match r.urgent with
    | none => s
    | some n => match s.mappings.find? (fun d => d.path == r.path && d.covers n) with
      | none => s
      | some d => { s with output := s.output ++ [.urgent (d.dsn + (n - d.ssn))] }
 respond (s : State) (p : Path) (r : Segment) (previousAck : Nat) : State :=
  let finReceived := s.peerFin.isSome && r.options.any (fun o =>
    match o with | .dss d => d.dataFin | _ => false)
  let unmapped := s.subHeld.filter (fun o => o.path == p.id &&
    !s.mappings.any (fun d => d.path == p.id && d.covers o.offset))
  if !s.receivedInfinite && !r.data.isEmpty && s.config.receiveBuffer ≤ unmapped.length then
    reset { s with subHeld := s.subHeld.filter (·.path != p.id), fallbackHeld := s.fallbackHeld.filter (·.path != p.id) }
      ((getPath s p.id).getD p) .middleboxInterference
  else if !((getPath s p.id).any (fun p => p.phase != .failed && p.phase != .closed)) ||
      (r.data.isEmpty && !finReceived) || r.rst then release s
  else if (!finReceived &&
      !(List.range r.data.length).any (fun i => s.mappings.any (fun d =>
        d.path == r.path && d.covers (r.seq + i) &&
        previousAck ≤ d.dsn + (r.seq + i - d.ssn) &&
        d.dsn + (r.seq + i - d.ssn) < s.receiveEdge))) then
    emit (release s) { path := p.id, tuple := p.tuple, seq := p.sndNxt }
  else acknowledge (release s) ((getPath s p.id).getD p)

/-- Receive a segment already demultiplexed to a known subflow. -/
noncomputable def receivePath (s : State) (p : Path) (r : Segment)
    (retainAddress : Bool) : State :=
    if !tcpAcceptable s p r then s
    else if s.phase == .timeWait then
      if r.fin || r.options.any (fun o => match o with | .dss d => d.dataFin | _ => false) then
        acknowledge s p else s
    else if s.phase != .tcp && !s.sentInfinite && !s.receivedInfinite &&
        (fastCloseKey? r) == some s.localKey then receiveFastClose s r s.localKey
    else if s.phase == .fastCloseWait then
      if r.rst && s.fastPath == some p.id then
        { s with phase := .closed, keyReserved := false, due := none, output := s.output ++ [.closed] }
      else s
    else if p.phase == .joinSent || p.phase == .joinReceived || p.phase == .preEstablished then
      if r.rst then
        let transient := r.options.findSome? fun o => match o with
          | .tcpRst transient _ => some transient
          | _ => none
        let p := { p with retryAllowed := transient.getD p.retryAllowed }
        let s := putPath s { p with phase := .failed, functioning := false, due := none }
        if p.phase == .joinReceived then s
        else { failEndpoint s p.tuple.remoteEnd with joinRequired := s.joinRequired.filter (·.1 != p.tuple.remoteEnd) }
      else receiveJoin s p r
    else if r.rst && p.phase == .initial then resetOpening s
    else
      let previousAck := s.rcvNxt
      let s := bufferSubflow s p r
      if s.phase == .synSent || s.phase == .synReceived then receiveCapable s p r
      else if s.phase == .tcp then
        let s := if p.phase == .initial && r.ack && r.subAck == 1 then
          plainEstablished s p r else s
        receiveSingle s p r
      else if (joinOption? r).isSome then
        match joinOption? r with
        | some (.joinAck mac) =>
          if mac == (joinHmac s.peerKey s.localKey p.peerNonce p.nonce).take 20 then
            acknowledge s ((getPath s p.id).getD p)
          else reset s p .mptcpSpecific
        | _ => s
      else
        let s := receiveCapable s p r
        let s := r.options.foldl (receiveOption retainAddress r) s
        completeReceive s p r previousAck

/-- RFC 8684 sections 3 and 4: the complete fixed receive transition. -/
noncomputable def receive (random : RandomSource) (s : State) (r : Segment)
    (retainAddress : Bool) : State :=
  if s.phase == .closed then s
  else if s.phase == .listen then
    if r.syn && !r.ack then
      match joinOption? r with
      | some (.joinSyn b id tok nonce) => receiveJoinSyn random s r b id tok nonce
      | _ => receiveSyn random s r
    else s
  else match getPath s r.path with
  | none =>
    match joinOption? r with
    | some (.joinSyn b id tok nonce) =>
      if r.syn && !r.ack then receiveJoinSyn random s r b id tok nonce else s
    | _ => s
  | some p => receivePath s p r retainAddress

/-- RFC 8684 sections 3.3 and 3.3.8: dispatch choices are byte count, path,
mapping extent, retransmission source and the optional ACK. Every choice is
checked against data and windows; it is never a protocol decision verdict. -/
structure Dispatch where
  path : Nat
  dsn : Nat
  ssn : Nat
  count : Nat
  mappingLength : Nat
  includeMapping : Bool := true
  includeAck : Bool := true
  dataFin : Bool := false
  tcpFin : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.1: exact bytes of the queued application stream. -/
def dispatchData (s : State) (d : Dispatch) : Bytes :=
  s.sendQueue.drop (d.dsn - s.sendBase) |>.take d.count

/-- RFC 8684 sections 3.3.1 and 3.3.3: one declared mapping spans a
possibly multi-packet contiguous application range and its optional DATA_FIN. -/
def sendingDeclaration (s : State) (d : Dispatch) : Declared :=
  { path := d.path, dsn := d.dsn, ssn := d.ssn, dataLevelLength := d.mappingLength, dataFin := d.dataFin, wide := true, checksum := if s.checksums then some (checksum (wire s.localKey d.dsn)
      (UInt32.ofNat d.ssn) (UInt16.ofNat d.mappingLength)
      (s.sendQueue.drop (d.dsn - s.sendBase) |>.take
        (d.mappingLength - if d.dataFin then 1 else 0))) else none }

/-- RFC 8684 sections 3.3.1, 3.3.3, 3.3.5, 3.3.6, 3.3.8 and 3.7:
every byte is queued, within both windows, scheduled on an authenticated
usable nonbackup path if one exists, and covered by immutable mapping.

RFC 8684 section 3.1: "When A does have data to send, it must repeat the
sending of the MP_CAPABLE option from the first ACK, with additional data
parameters. This MP_CAPABLE option is used in place of the DSS". Figure 4
gives that option no DATA_FIN flag, so the initiator's first data, until a
Data ACK arrives, starts at subflow position 1 and carries no DATA_FIN; the
DATA_FIN follows in a DSS. A DATA_FIN with no data (section 3.3.3) is a DSS
with subflow sequence number 0 from the start.

RFC 8684 section 3.3.2: "an implementation MUST NOT use the RCV.WND field of
a TCP segment at the connection level if it does not also carry a DSS option
with a Data ACK field". The connection-level right edge `peerEdge` comes only
from such segments (`receiveAck`); until the first one arrives the subflow
window alone (section 3.3.5) bounds what is sent. -/
def DispatchAllowed (s : State) (d : Dispatch) : Prop :=
  ∃ p, getPath s d.path = some p ∧ p.phase = .established ∧ p.functioning = true ∧
    (s.phase = .established ∨ s.phase = .closing ∨ s.phase = .infinite ∨ s.phase = .tcp) ∧
    (s.phase = .infinite → s.infinitePath = some p.id) ∧
    (s.sentInfinite = true → s.outInfiniteSsn ≤ d.ssn ∧
      d.dsn = s.outInfiniteDsn + (d.ssn - s.outInfiniteSsn)) ∧
    (s.phase = .tcp → d.dsn = d.ssn) ∧
    (s.recoverFrom.isSome = true → onePath s p.id = false) ∧
    (p.backup = true → ∀ other ∈ s.paths, other.phase = .established → other.functioning = true → other.backup = true) ∧
    s.sendBase ≤ d.dsn ∧ d.dsn ≤ s.sndNxt ∧
    d.dsn + d.count ≤ s.sendBase + s.sendQueue.length ∧
    d.ssn ≤ p.sndNxt ∧ d.ssn + d.count ≤ p.sndUna + p.window ∧
    (s.phase ≠ .infinite → s.phase ≠ .tcp → s.dataAckSeen = true →
      d.dsn + d.count ≤ s.peerEdge) ∧
    (d.ssn < p.sndNxt → ∀ i < d.count, ∃ old ∈ s.sent, old.path = p.id ∧ old.ssn ≤ d.ssn + i ∧ d.ssn + i < old.ssn + old.data.length ∧
      old.dsn + (d.ssn + i - old.ssn) = d.dsn + i ∧
      old.data[d.ssn + i - old.ssn]? = (dispatchData s d)[i]?) ∧
    ((s.sentInfinite = true ∨ s.phase = .tcp) → d.dataFin = false) ∧
    (s.initialPath = some p.id → s.initiator = true → s.dataAckSeen = false →
      d.dsn = 1 → 0 < d.count → d.ssn = 1 ∧ d.dataFin = false) ∧
    (d.dataFin = true → d.includeMapping = true) ∧
    (d.tcpFin = true → d.dataFin = true ∧
      ∀ copy ∈ s.sent, copy.path ≠ p.id →
        copy.dsn + copy.data.length ≤ s.sndUna) ∧
    (d.dataFin = true → s.fin = some (d.dsn + d.count)) ∧
    (s.fin.isSome = true → d.dsn + d.count ≤ s.fin.getD 0) ∧
    (0 < d.count ∨ d.dataFin = true) ∧
    (s.phase ≠ .infinite → s.phase ≠ .tcp →
      (!p.dataAckSeen = true → d.includeMapping = true) ∧
      (d.includeMapping = true →
        let m := sendingDeclaration s d
        0 < m.dataLevelLength ∧ m.dataLevelLength < 65536 ∧ d.count ≤ m.dataLength ∧
        m.dataLength ≤ (s.sendQueue.drop (d.dsn - s.sendBase)).length ∧
        (d.dataFin = true → m.dataLength = d.count) ∧
        (d.count = 0 → d.dataFin = true ∧ d.ssn = 0 ∧ m.dataLevelLength = 1) ∧
        (∀ old ∈ s.sentMappings, Compatible old m)) ∧
      (d.includeMapping = false → ∀ i < d.count, ∃ old ∈ s.sentMappings, old.path = p.id ∧ old.covers (d.ssn + i) = true ∧
          old.dsn + (d.ssn + i - old.ssn) = d.dsn + i))

/-- RFC 8684 sections 3.1, 3.3 and 3.7: fixed output for permitted scheduling.
The initiator repeats MP_CAPABLE on its first mapped data until confirmed. -/
def dispatch (s : State) (d : Dispatch) : State :=
  match getPath s d.path with
  | none => s
  | some p =>
    let m := sendingDeclaration s d
    let seq : SeqField := .long (wire s.localKey d.dsn)
    let map : Mapping := { dsn := seq, ssn := UInt32.ofNat d.ssn, dataLevelLength := UInt16.ofNat m.dataLevelLength, checksum := m.checksum }
    let options := if s.phase == .infinite || s.phase == .tcp then []
      else if s.initialPath == some p.id && !s.dataAckSeen && s.initiator && d.dsn == 1 && d.ssn == 1 && !d.dataFin then
        [.capable (.ackDataV1 { (flags s) with checksumRequired := s.checksums } s.localKey s.peerKey
          (UInt16.ofNat m.dataLevelLength) m.checksum)]
      else [.dss { dataAck := if d.includeAck then some (ackValue s) else none, mapping := if d.includeMapping then some map else none, dataFin := d.dataFin }]
    let plainFin := d.tcpFin ||
      ((s.phase == .tcp || s.sentInfinite) && s.fin == some (d.dsn + d.count))
    let packet : Segment := { path := p.id, tuple := p.tuple, seq := if d.count == 0 then p.sndNxt else d.ssn, subAck := p.rcvNxt, fin := plainFin, window := s.receiveEdge - s.rcvNxt, data := dispatchData s d, options := options }
    let p := { p with sndNxt := max p.sndNxt (d.ssn + d.count) + if plainFin then 1 else 0, phase := if plainFin then .finSent else p.phase }
    let s := putPath s p
    emit { s with sndNxt := max s.sndNxt (d.dsn + d.count + if d.dataFin then 1 else 0), sentMappings := if d.includeMapping then s.sentMappings ++ [m] else s.sentMappings, sent := s.sent ++ [{ path := d.path, ssn := d.ssn, dsn := d.dsn, data := packet.data, fin := d.dataFin, sentAt := s.now }], due := some (s.now + s.config.connectionTimeoutMs), dataFinDue := if d.dataFin then some (s.now + p.rto) else s.dataFinDue, dataFinPath := if d.dataFin then some p.id else s.dataFinPath } packet

/-- RFC 8684 sections 3.1, 3.2, 3.4, 3.6 and 5: fresh nonce, confirmed DSS
path, a path id never used before, permission, no failed address retry
without refresh and no retry of a path the peer reset with T = 0; no
application accept. -/
def JoinPermitted (_random : RandomSource) (s : State) (j : Join) : Prop :=
  (s.phase = .established ∨ s.phase = .closing) ∧ s.dssSeen = true ∧
  getPath s j.path = none ∧ Admission.Unused s.nextPath j.path ∧ s.pendingLocalJoin = none ∧
  j.tuple.remoteEnd ∉ s.failedEndpoints ∧
  j.tuple ∉ s.noRetry ∧
  (s.peerNoJoin = true → ∀ t, s.original = some t → j.tuple.remoteEnd ≠ t.remoteEnd) ∧
  (∀ a ∈ s.remoteAddresses, a.id = j.remoteId → a.permitted = true) ∧
  (∀ a ∈ s.localAddresses, a.id = j.localId → a.address = j.tuple.localEnd.address)

/-- RFC 8684 section 3.2: local admission uses the same subflow limit as
peer admission. A full table returns busy before sending a SYN. -/
def JoinAllowed (random : RandomSource) (s : State) (j : Join) : Prop :=
  JoinPermitted random s j ∧ liveCount s < s.config.maxSubflows

/-- RFC 8684 section 3.2: exact token and freshly drawn nonce on MP_JOIN SYN. -/
def startJoin (random : RandomSource) (s : State) (j : Join) : State :=
  if s.config.maxSubflows ≤ liveCount s then { s with pendingLocalJoin := some j } else
  let nonce := random.nonces s.nonceDraw
  if s.usedNonces.contains nonce then
    { s with
      nonceDraw := s.nonceDraw + 1
      pendingLocalJoin := some j
      nextPath := Admission.advance s.nextPath j.path }
  else
  let p : Path := { id := j.path, tuple := j.tuple, phase := .joinSent, nonce := nonce, localId := j.localId, remoteId := j.remoteId, ownBackup := j.backup, due := some (s.now + 1000), handshakeSentAt := s.now, opened := true }
  let s := putPath { s with nonceDraw := s.nonceDraw + 1, usedNonces := s.usedNonces ++ [nonce], pendingLocalJoin := none, joinRequired := s.joinRequired.filter (·.1 != j.tuple.remoteEnd) } p
  emit s { path := j.path, tuple := j.tuple, syn := true, ack := false, seq := 0, options := [.joinSyn j.backup j.localId (token s.peerKey) nonce] }

/-- A retry waits for capacity without drawing another nonce or sending. -/
theorem startJoin_at_capacity (random : RandomSource) (s : State) (j : Join)
    (full : s.config.maxSubflows ≤ liveCount s) :
    startJoin random s j = { s with pendingLocalJoin := some j } := by
  simp only [startJoin, ite_eq_left full]

/-- RFC 8684 section 3.2: a deferred local attempt keeps its own path
handle, so a newly demultiplexed peer JOIN cannot take it. -/
theorem startJoin_collision_reserves (random : RandomSource) (s : State) (j : Join)
    (room : liveCount s < s.config.maxSubflows)
    (collision : s.usedNonces.contains (random.nonces s.nonceDraw) = true) :
    j.path < (startJoin random s j).nextPath ∧
    (startJoin random s j).pendingLocalJoin = some j ∧
    (startJoin random s j).paths = s.paths := by
  simp only [startJoin, ite_eq_right (Nat.not_le_of_lt room), collision, ↓reduceIte]
  exact ⟨Admission.lt_advance _ _, trivial, trivial⟩

/-- RFC 8684 section 3.1: a colliding key or token is discarded and another
draw is consumed before any key is exposed on the wire. -/
def startOpen (random : RandomSource) (s : State) (tuple : Tuple) : State :=
  if !random.keyAvailable s.keyDraw then resetOpening { s with initiator := true }
  else
  let key := random.keys s.keyDraw
  if s.liveKeys.contains key || s.liveTokens.contains (token key) then
    { s with keyDraw := s.keyDraw + 1, pendingOpen := some tuple }
  else
    let p : Path := { id := 0, tuple := tuple, opened := true }
    let s := observe (putPath { s with phase := .synSent, original := some tuple, initialPath := some p.id, localKey := key, keyReserved := true, keyDraw := s.keyDraw + 1, initiator := true, pendingOpen := none, checksums := (flags s).checksumRequired } p) p
    emit s { path := 0, tuple := tuple, syn := true, ack := false, seq := 0, options := [.capable (.synV1 1 (flags s))] }

/-- No emission consumes another key. -/
@[simp] theorem emit_keyDraw (s : State) (r : Segment) : (emit s r).keyDraw = s.keyDraw := by
  unfold emit
  dsimp only
  split_ifs <;> rfl

/-- Returning to a listener or reporting a failed open never refunds entropy. -/
@[simp] theorem resetOpening_keyDraw (s : State) : (resetOpening s).keyDraw = s.keyDraw := by
  unfold resetOpening
  split <;> rfl

/-- RFC 8684 section 3.1: an active draw, including a collision retry, is
within the entropy provider's protected budget, or fails without a draw. -/
theorem startOpen_draw_bound (random : RandomSource) (s : State) (tuple : Tuple) (draws : Nat)
    (before : s.keyDraw ≤ draws)
    (available : ∀ n, random.keyAvailable n = true → n < draws) :
    (startOpen random s tuple).keyDraw ≤ draws := by
  unfold startOpen
  dsimp only
  split
  · simpa only [resetOpening_keyDraw] using before
  · next h =>
    have hn : s.keyDraw < draws := available _ (by simpa using h)
    split
    · exact Nat.succ_le_of_lt hn
    · rw [emit_keyDraw]
      change s.keyDraw + 1 ≤ draws
      exact Nat.succ_le_of_lt hn

/-- RFC 8684 section 3.1: passive handshakes and their collision retries
also stop before drawing outside the protected budget. -/
theorem receiveSyn_draw_bound (random : RandomSource) (s : State) (r : Segment) (draws : Nat)
    (before : s.keyDraw ≤ draws)
    (available : ∀ n, random.keyAvailable n = true → n < draws) :
    (receiveSyn random s r).keyDraw ≤ draws := by
  unfold receiveSyn
  dsimp only
  split
  · simpa only [emit_keyDraw, resetOpening_keyDraw] using before
  · next hex =>
    split
    · next version f hc =>
      split
      · rw [emit_keyDraw]
        exact before
      · next hu =>
        change ¬ (version < 1 || !usable s f) = true at hu
        have hv : 1 ≤ version := by
          by_contra h
          have : version < 1 := by omega
          simp [this] at hu
        have hf : usable s f = true := by
          cases h : usable s f <;> simp_all
        have hav : random.keyAvailable s.keyDraw = true := by
          cases h : random.keyAvailable s.keyDraw <;> simp_all
        have hn := Nat.succ_le_of_lt (available _ hav)
        split
        · exact hn
        · rw [emit_keyDraw]
          exact hn
    · rw [emit_keyDraw]
      exact before

/-- RFC 8684 section 3.5: two allowed fast-close mechanisms. -/
inductive FastMode where
  | ack (path : Nat)
  | rst
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.5: option A retains one retransmitted path, option R
resets all immediately. All other active subflows are explicitly reset. -/
def fastClose (s : State) (mode : FastMode) : State :=
  let s := s.paths.foldl (fun (st : State) (p : Path) =>
    match mode with
    | .ack id => if p.id == id then
        emit st { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.fastClose s.peerKey] }
      else reset st p .unspecified
    | .rst => reset st p .unspecified [.fastClose s.peerKey]) s
  match mode with
  | .rst => { s with phase := .closed, keyReserved := false, due := none, output := s.output ++ [.closed] }
  | .ack id =>
    { s with phase := .fastCloseWait, fastPath := some id, fastAttempts := 0, due := some (s.now + ((getPath s id).map (·.rto) |>.getD 1000)) }

/-- RFC 8684 sections 3.1 to 3.7: timers store absolute millisecond deadlines. -/
def expired (now : Nat) (due : Option Nat) : Bool := due.any (· ≤ now)

/-- RFC 8684 section 3.3.3: DATA_FIN has FIN reliability even when its TCP
packet contains no data and no TCP FIN. Retransmit the same final DSN until
Data ACK, independently of TCP ACKs, or the connection-level send timeout. -/
def dataFinTimeout (s : State) : State :=
  if s.finAcknowledged || s.sentInfinite || s.phase == .tcp ||
      s.phase == .closed || s.phase == .fastCloseWait then { s with dataFinDue := none }
  else if !expired s.now s.dataFinDue then s
  else match s.fin, s.paths.find? (fun p => p.functioning &&
      (p.phase == .established || p.phase == .finSent)) with
    | some fin, some p =>
      let mapping : Mapping := { dsn := .long (wire s.localKey fin), ssn := 0, dataLevelLength := 1, checksum := if s.checksums then some (checksum (wire s.localKey fin) 0 1 []) else none }
      let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { dataAck := some (ackValue s), mapping := some mapping, dataFin := true }] }
      { s with dataFinDue := some (s.now + p.rto), dataFinPath := some p.id }
    | _, _ => { s with dataFinDue := some (s.now + 1000) }

/-- RFC 8684 section 3.2: retransmit the stored join proof, keeping nonces.
The fourth ACK makes the initiator's third ACK reliably delivered: "the packet
MUST be retransmitted if this ACK is not received". RFC 9293 section 3.8.3:
the subflow is given up only once the packet has gone unanswered for
threshold R2, `Config.joinTimeoutMs`, which `ValidConfig` holds to at least
three minutes. -/
def joinTimeout (s : State) (p : Path) : State :=
  if !expired s.now p.due then s
  else if p.handshakeSentAt + s.config.joinTimeoutMs ≤ s.now then reset s p .mptcpSpecific
  else
    let p := { p with due := some (s.now + p.rto) }
    let s := putPath s p
    let options : List MptcpOption := match p.phase with
      | .joinSent => [.joinSyn p.ownBackup p.localId (token s.peerKey) p.nonce]
      | .joinReceived => [.joinSynAck p.ownBackup p.localId
          (u64 ((joinHmac s.localKey s.peerKey p.nonce p.peerNonce).take 8)) p.nonce]
      | .preEstablished => [.joinAck ((joinHmac s.localKey s.peerKey p.nonce p.peerNonce).take 20)]
      | _ => []
    if options.isEmpty then s
    else emit s { path := p.id, tuple := p.tuple, syn := p.phase != .preEstablished, ack := p.phase != .joinSent, seq := if p.phase == .preEstablished then 1 else 0, options := options }

/-- RFC 8684 sections 3.3.3, 3.4.1, 3.4.2 and 3.5: tick services every
due connection timer. TCP retransmission timing belongs to the TCP binding. -/
def tick (random : RandomSource) (s : State) : State :=
  let s := tickTimers s
  if s.phase == .closed && s.pendingOpen.isNone then
    { s with pendingSignals := [], pendingSyn := none, pendingJoin := none, pendingLocalJoin := none }
  else
  let waiting := s.pendingSignals
  let s := waiting.foldl emit { s with pendingSignals := [] }
  if let some tuple := s.pendingOpen then startOpen random s tuple else
  match s.pendingSyn, s.pendingJoin, s.pendingLocalJoin with
  | some r, _, _ => receiveSyn random s r
  | _, some r, _ =>
    match joinOption? r with
    | some (.joinSyn b id tok nonce) => receiveJoinSyn random s r b id tok nonce
    | _ => { s with pendingJoin := none }
  | _, _, some j => startJoin random s j
  | _, _, _ => s
where
 tickTimers (s : State) : State :=
  let s := dataFinTimeout s
  let s := s.paths.foldl (fun (st : State) (p : Path) =>
    if expired s.now p.removeDue then
      reset st { p with removeDue := none, functioning := false } .unspecified
    else joinTimeout st p) s
  let pending := s.addressPending
  let s := pending.foldl (fun st (a, due) =>
    if s.now < due then st else
      match st.paths.find? (·.phase == .established) with
      | none => st
      | some p => emit st { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.addAddr a] }) s
  let s := { s with addressPending := pending.map (fun (a, due) =>
    (a, if due ≤ s.now then s.now + s.config.addressRetryMs else due)) }
  if !expired s.now s.due then s
  else if s.phase == .timeWait then
    if s.paths.all (·.ended) then { s with phase := .closed, keyReserved := false, due := none }
    else { s with due := none }
  else if s.phase == .fastCloseWait then
    match s.fastPath.bind (getPath s) with
    | none => { s with phase := .closed, keyReserved := false, due := none, output := s.output ++ [.closed] }
    | some p =>
      if s.config.fastCloseLimit ≤ s.fastAttempts then fastClose s .rst
      else
        let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.fastClose s.peerKey] }
        { s with fastAttempts := s.fastAttempts + 1, due := some (s.now + p.rto) }
  else
    { s with phase := .closed, keyReserved := false, due := none, output := s.output ++ [.failed] }

/-- An expired connection cannot restart a deferred SYN or JOIN. Closing
preserves the timer result and cancels work without consuming entropy. -/
theorem tick_after_closed (random : RandomSource) (s : State)
    (closed : (tick.tickTimers s).phase = .closed)
    (opening : (tick.tickTimers s).pendingOpen = none) :
    tick random s = { tick.tickTimers s with
      pendingSignals := [], pendingSyn := none, pendingJoin := none, pendingLocalJoin := none } := by
  simp only [tick, closed, opening, beq_self_eq_true, Option.isNone_none,
    Bool.and_self, ↓reduceIte]

/-- RFC 8684 section 3.3: application delivery is contiguous and exactly once. -/
def deliver (s : State) (count : Nat) : State :=
  let available := s.rcvNxt - s.delivered - if s.peerFin == some (s.rcvNxt - 1) then 1 else 0
  let count := min count available
  let bytes := (List.range count).filterMap (fun i =>
    s.held.find? (·.offset == s.delivered + i) |>.map (·.byte))
  let delivered := s.delivered + bytes.length
  let eof := s.peerFin == some delivered && !s.eofDelivered
  { s with held := s.held.filter (delivered ≤ ·.offset), subHeld := s.subHeld.filter (fun o =>
      if s.phase == .tcp then delivered ≤ o.offset
      else if s.phase == .infinite then delivered ≤ s.infiniteDsn + (o.offset - s.infiniteSsn)
      else !s.mappings.any (fun d => d.path == o.path && d.covers o.offset && d.dsn + (o.offset - d.ssn) < delivered)), delivered := delivered, receiveEdge := max s.receiveEdge (delivered + s.config.receiveBuffer), eofDelivered := s.eofDelivered || eof, output := s.output ++ (if bytes.isEmpty then [] else [.received bytes]) ++
      (if eof then [.eof] else []) }

/-- RFC 8684 sections 3, 3.3.4 and 3.3.5: actual post-event TCP state,
projected from TcpSpec.Tcb. These values come from the conforming lower run,
including FIN processing and the TCP window-update ordering tests. -/
structure TcpProgress where
  acknowledged : Nat
  receiveNext : Nat
  sendWindow : Nat
  deriving DecidableEq, Repr

/-- RFC 8684 section 3: supported application and TCP-service inputs. -/
inductive Input where
  /-- RFC 8684 section 3.1: trusted host context immediately before a key
  draw, excluding this incarnation. Applications cannot supply it. -/
  | liveKeys (keys : List UInt64)
  | listen
  | open (tuple : Tuple)
  | packet (value : Segment) (retainAddress : Bool)
  | send (bytes : Bytes)
  | dispatch (choice : Dispatch)
  | join (value : Join)
  | receive (count : Nat)
  | close
  | fastClose (mode : FastMode)
  | advertise (path : Nat) (value : AddAddr)
  | remove (path : Nat) (ids : List UInt8)
  | priority (path : Nat) (backup : Bool)
  | handshakeAckError (observedAck : Nat)
  | tcpRto (path milliseconds : Nat)
  | tcpProgress (path : Nat) (progress : TcpProgress)
  | recoverSingle (path : Nat)
  | addressInvalid (path : Nat) (id : UInt8)
  | failed (path : Nat)
  | pathClosed (path : Nat)
  | tick
  | drain
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1 and 3.4.1: local key and advertisement uniqueness.
RFC 9293 section 3.1, RFC 7323 section 3.2 and RFC 8684 Appendix A: a
REMOVE_ADDR shares the 40 option octets with TCP's own options. TCP sends its
timestamps option (10 octets) on every segment once negotiated, which
"leaves 30 bytes": the three-octet REMOVE_ADDR header and at most 27 Address
IDs (`Interface.removeAddr_fits`). A longer list is refused; the application
sends it as several commands. -/
def Allowed (random : RandomSource) (s : State) : Input → Prop
  | .liveKeys _ => True
  | .listen => s.phase = .closed ∧ s.original = none ∧ s.pendingOpen = none
  | .open _ => s.phase = .closed ∧ s.original = none ∧ s.pendingOpen = none
  | .packet _ _ => s.phase ≠ .closed
  | .send bytes => s.fin = none ∧
      (s.phase = .established ∨ s.phase = .tcp ∨ s.phase = .infinite) ∧
      s.sendQueue.length + bytes.length ≤ s.config.sendBuffer
  | .dispatch d => DispatchAllowed s d
  | .join j => JoinAllowed random s j
  | .receive _ => True
  | .close => s.fin = none ∧ (s.phase = .established ∨ s.phase = .infinite ∨ s.phase = .tcp)
  | .fastClose (.ack id) => s.phase ≠ .closed ∧ s.phase ≠ .listen ∧
      s.phase ≠ .infinite ∧ s.phase ≠ .tcp ∧
      ∃ p, getPath s id = some p ∧ p.phase = .established
  | .fastClose .rst => s.phase ≠ .closed ∧ s.phase ≠ .infinite ∧ s.phase ≠ .tcp
  | .advertise path a =>
      a.addr.Valid ∧
      (s.phase = .established ∨ s.phase = .closing) ∧
      a.echo = false ∧ a.truncHmac = some (addressMac s.localKey s.peerKey a) ∧
      (∃ p, getPath s path = some p ∧ p.phase = .established) ∧
      (∀ old ∈ s.localAddresses, old.id = a.addrId → old.address = a.addr)
  | .remove path ids => ids ≠ [] ∧ ids.length ≤ 27 ∧
      (s.phase = .established ∨ s.phase = .closing) ∧
      (∃ p, getPath s path = some p ∧ p.phase = .established) ∧
      ((∀ p ∈ s.paths, p.functioning = true → p.phase = .established → ids.contains p.localId = true) →
        ∀ t ∈ s.sent, t.dsn + t.data.length ≤ s.sndUna)
  | .addressInvalid path id =>
      (∃ p, getPath s path = some p ∧ p.phase = .established) ∧
      ((∀ p ∈ s.paths, p.functioning = true → p.phase = .established → p.localId = id) →
        ∀ t ∈ s.sent, t.dsn + t.data.length ≤ s.sndUna)
  | .priority path _ => (s.phase = .established ∨ s.phase = .closing) ∧
      ∃ p, getPath s path = some p ∧ p.phase = .established
  | .handshakeAckError ack =>
      (s.phase = .synSent ∨ s.phase = .synReceived) ∧ ack ≠ 1
  | .tcpRto path milliseconds => 0 < milliseconds ∧ ∃ p, getPath s path = some p
  | .tcpProgress path progress => ∃ p, getPath s path = some p ∧
      p.sndUna ≤ progress.acknowledged ∧ progress.acknowledged ≤ p.sndNxt ∧
      p.rcvNxt ≤ progress.receiveNext
  | .recoverSingle path => s.phase ≠ .closed ∧ s.phase ≠ .listen ∧ s.phase ≠ .tcp ∧
      ∃ p cut, getPath s path = some p ∧
        p.phase = .established ∧ s.recoverFrom = some cut ∧ onePath s path = true
  | .failed path => ∃ p, getPath s path = some p
  | .pathClosed path => ∃ p, getPath s path = some p ∧ p.phase = .finSent
  | .tick => True
  | .drain => True

/-- RFC 8684 sections 3.3.3 and 3.4.2: remove a local advertisement and close
its functioning paths with FIN, retaining a path while data is outstanding. -/
def removeLocal (s : State) (id : Nat) (ids : List UInt8) : State :=
    match getPath s id with
    | none => s
    | some p =>
      let st := emit { s with localAddresses := s.localAddresses.filter (fun a => !ids.contains a.id) }
        { path := id, tuple := p.tuple, seq := p.sndNxt, options := if s.phase == .tcp || s.phase == .infinite then [] else [.removeAddr ids] }
      s.paths.foldl (fun st affected =>
        if !ids.contains affected.localId then st
        else if affected.functioning then
          emit (putPath st { affected with phase := .finSent, sndNxt := affected.sndNxt + 1 })
            { path := affected.id, tuple := affected.tuple, seq := affected.sndNxt, fin := true }
        else reset st affected .unspecified) st

/-- RFC 8684 section 3: every admitted input has one fixed result. -/
noncomputable def act (random : RandomSource) (s : State) : Input → State
  | .liveKeys keys => { s with liveKeys := keys, liveTokens := keys.map token }
  | .listen => { s with phase := .listen, keyReserved := false }
  | .open tuple =>
    startOpen random s tuple
  | .packet r keep => receive random s r keep
  | .send bytes => { s with sendQueue := s.sendQueue ++ bytes }
  | .dispatch d => dispatch s d
  | .join j => startJoin random s j
  | .receive count => deliver s count
  | .close =>
    if s.phase == .tcp || s.sentInfinite then
      match s.paths.find? (fun p => s.phase == .tcp || s.infinitePath == some p.id) with
      | none => s
      | some p =>
        let s := { s with fin := some (s.sendBase + s.sendQueue.length) }
        if s.sndNxt < s.sendBase + s.sendQueue.length then s
        else emit (putPath s { p with phase := .finSent, sndNxt := p.sndNxt + 1 })
          { path := p.id, tuple := p.tuple, seq := p.sndNxt, fin := true }
    else { s with phase := .closing, fin := some (s.sendBase + s.sendQueue.length) }
  | .fastClose mode => fastClose s mode
  | .advertise id a =>
    match getPath s id with
    | none => s
    | some p =>
      let s := { s with addressPending := s.addressPending ++
        [(a, s.now + s.config.addressRetryMs)], localAddresses := s.localAddresses.filter (·.id != a.addrId) ++
          [{ id := a.addrId, address := a.addr, port := a.port.getD p.tuple.localEnd.port }] }
      emit s { path := id, tuple := p.tuple, seq := p.sndNxt, options := [.addAddr a] }
  | .remove id ids => removeLocal s id ids
  | .addressInvalid path id => removeLocal s path [id]
  | .priority id backup =>
    match getPath s id with
    | none => s
    | some p =>
      let s := putPath s { p with ownBackup := backup }
      emit s { path := id, tuple := p.tuple, seq := p.sndNxt, options := [.prio backup] }
  | .handshakeAckError _ => plain s
  | .tcpRto id milliseconds =>
    match getPath s id with
    | none => s
    | some p =>
      let oldRto := p.rto
      let s := putPath s { p with rto := milliseconds, due := p.due.map (fun due => due - oldRto + milliseconds) }
      let s := if s.dataFinPath == some id then { s with dataFinDue := s.dataFinDue.map (fun due => due - oldRto + milliseconds) } else s
      if s.phase == .fastCloseWait && s.fastPath == some id then
        { s with due := s.due.map (fun due => due - oldRto + milliseconds) }
      else s
  | .tcpProgress id progress =>
    match getPath s id with
    | none => s
    | some p => release (putPath s { p with sndUna := progress.acknowledged, rcvNxt := progress.receiveNext, window := progress.sendWindow })
  | .recoverSingle id =>
    match getPath s id, s.recoverFrom with
    | some p, some cut => recoverSingle s p cut
    | _, _ => s
  | .failed id =>
    match getPath s id with
    | none => s
    | some p =>
      if p.phase == .initial then resetOpening s
      else
        let s := reset s p .unacceptablePerformance
        if p.opened then failEndpoint s p.tuple.remoteEnd else s
  | .pathClosed id =>
    match getPath s id with
    | none => s
    | some p =>
      let s := putPath s { p with phase := .closed, functioning := false }
      if s.phase == .closed || s.phase == .listen then s
      else if s.phase == .tcp || s.receivedInfinite then
        { s with phase := .closed, keyReserved := false, output := s.output ++ [.closed] }
      else if s.finAcknowledged && s.peerFinAcknowledged &&
          s.paths.all (fun p => p.phase == .closed || p.phase == .failed) then
        if s.phase == .timeWait then
          if s.due.isNone then { s with phase := .closed, keyReserved := false } else s
        else
          { s with phase := .timeWait, due := some (s.now + 2 * s.config.mslMs) }
      else if s.paths.all (fun p => p.phase == .closed || p.phase == .failed) then
        { s with due := some (s.now + s.config.connectionTimeoutMs) }
      else s
  | .tick => tick random s
  | .drain => { s with output := [] }

/-- RFC 8684 section 3.6: the tuples `noRetry` holds after the ended paths
`gone` are retired. A path this host opened and the peer reset with T = 0
("the receiver of the RST segment SHOULD NOT try to re-establish a subflow
for this connection over this path") is added once. -/
def retiredNoRetry (noRetry : List Tuple) (gone : List Path) : List Tuple :=
  gone.foldl (fun kept p =>
    if p.opened && p.phase == .failed && !p.retryAllowed && !kept.contains p.tuple
    then kept ++ [p.tuple] else kept) noRetry

/-- RFC 8684 sections 3.2, 3.3.3, 3.4.1, 3.6 and 5, RFC 9293 sections 3.6 and
3.10.7: a subflow is a TCP connection, and its state ends with it. Once a
path has failed or closed (`Path.ended`), its record leaves the connection
with everything held only for it: its nonce (section 5: "The nonces are valid
for the lifetime of the TCP connection attempt"), the source endpoint observed
for it, its unmapped octets, and its queued signals and signal counts. What
the RFC keeps for the connection's lifetime stays: the endpoint of a failed
JOIN this host sent (`failedEndpoints`, set when the path failed) and a path
the peer reset with T = 0 (`noRetry`). Path ids are never reused
(`State.nextPath`), so transmissions and mappings recorded for a retired path
name no later one. The ended paths and the rows they alone own are erased
with core's `Admission.eraseWhere`. -/
def retire (s : State) : State :=
  let gone := s.paths.filter (·.ended)
  if gone.isEmpty then s else
  let kept := Admission.eraseWhere Path.ended s.paths
  let left := fun (id : Nat) => gone.any (·.id == id)
  { s with
    paths := kept
    noRetry := retiredNoRetry s.noRetry gone
    usedNonces := s.usedNonces.filter (fun n => kept.any (·.nonce == n))
    remoteAddresses := s.remoteAddresses.map (fun a =>
      { a with observed := a.observed.filter (fun e =>
          kept.any (fun p => p.remoteId == a.id && p.tuple.remoteEnd == e)) })
    subHeld := Admission.eraseWhere (fun o => left o.path) s.subHeld
    fallbackHeld := Admission.eraseWhere (fun o => left o.path) s.fallbackHeld
    pendingSignals := Admission.eraseWhere (fun r => left r.path) s.pendingSignals
    signalCounts := Admission.eraseWhere (fun c => left c.1) s.signalCounts }

/-- The paths left after retirement are the ones that have not ended. -/
theorem retire_paths (s : State) : (retire s).paths = s.paths.filter (fun p => !p.ended) := by
  unfold retire
  dsimp only
  split
  · next h =>
    have h' : s.paths.filter (·.ended) = [] := by simpa using h
    exact (Admission.eraseWhere_of_none fun p hp => by
      simpa using List.filter_eq_nil_iff.mp h' p hp).symm
  · rfl

/-- RFC 8684 section 3.2: no ended path survives retirement. -/
theorem retire_live (s : State) : ∀ p ∈ (retire s).paths, p.ended = false := by
  intro p hp
  rw [retire_paths] at hp
  exact Admission.gone_eraseWhere hp

/-- RFC 8684 sections 3.2 and 3.6: retirement leaves the path-id mark, so the id of
a retired path stays used and no later JOIN can take it (core's
`Admission.not_unused_of_le`). -/
theorem retire_nextPath (s : State) : (retire s).nextPath = s.nextPath := by
  unfold retire
  dsimp only
  split <;> rfl

/-- A path id used before retirement is not new after it. -/
theorem retire_used {s : State} {id : Nat} (used : ¬ Admission.Unused s.nextPath id) :
    ¬ Admission.Unused (retire s).nextPath id := by
  rw [retire_nextPath]
  exact used

/-- A state with no ended path is unchanged. -/
theorem retire_of_live {s : State} (h : ∀ p ∈ s.paths, p.ended = false) : retire s = s := by
  have none : (s.paths.filter (·.ended)).isEmpty = true := by
    simpa [List.filter_eq_nil_iff] using h
  unfold retire
  simp only [none, ↓reduceIte]

theorem retire_idempotent (s : State) : retire (retire s) = retire s :=
  retire_of_live (retire_live s)

/-- RFC 8684 section 3.2: every nonce the connection remembers belongs to a
path it still holds. -/
def NoncesHeld (s : State) : Prop := ∀ n ∈ s.usedNonces, ∃ p ∈ s.paths, p.nonce = n

/-- Retirement keeps `NoncesHeld`: a retired path's nonce goes with it. -/
theorem retire_noncesHeld {s : State} (h : NoncesHeld s) : NoncesHeld (retire s) := by
  unfold retire
  dsimp only
  split
  · exact h
  · intro n hn
    obtain ⟨_, hk⟩ := List.mem_filter.mp hn
    obtain ⟨p, hp, hpn⟩ := List.any_eq_true.mp hk
    exact ⟨p, hp, by simpa using hpn⟩

/-- RFC 8684 section 3.3.3: the DATA_FIN exchange ends the connection even
when individual subflows are still completing their FIN exchanges. -/
def closeConnection (s : State) : State :=
  if s.finAcknowledged && s.peerFinAcknowledged &&
      (s.phase == .established || s.phase == .closing || s.phase == .infinite) then
    { s with phase := .timeWait, due := some (s.now + 2 * s.config.mslMs), output := s.output ++ [.closed] }
  else s

theorem closeConnection_paths (s : State) : (closeConnection s).paths = s.paths := by
  unfold closeConnection
  split <;> rfl

theorem closeConnection_idempotent (s : State) :
    closeConnection (closeConnection s) = closeConnection s := by
  unfold closeConnection
  split_ifs <;> simp_all

theorem closeConnection_clear_output (s : State) :
    closeConnection { closeConnection s with output := [] } =
      { closeConnection s with output := [] } := by
  unfold closeConnection
  dsimp only
  split_ifs <;> simp_all

/-- RFC 8684 sections 3.2, 3.3.3 and 3.6: what every step ends with. Ended
paths are retired (`retire`), and the DATA_FIN exchange ends the connection
(`closeConnection`). -/
def finish (s : State) : State := closeConnection (retire s)

/-- RFC 8684 section 3.2: after a step the connection holds no ended path. -/
theorem finish_live (s : State) : ∀ p ∈ (finish s).paths, p.ended = false := by
  unfold finish
  rw [closeConnection_paths]
  exact retire_live s

theorem finish_idempotent (s : State) : finish (finish s) = finish s := by
  unfold finish
  rw [retire_of_live (s := closeConnection (retire s))
    (by rw [closeConnection_paths]; exact retire_live s)]
  exact closeConnection_idempotent _

theorem finish_clear_output (s : State) :
    finish { finish s with output := [] } = { finish s with output := [] } := by
  unfold finish
  rw [retire_of_live (s := { closeConnection (retire s) with output := [] })
    (by
      change ∀ p ∈ (closeConnection (retire s)).paths, p.ended = false
      rw [closeConnection_paths]; exact retire_live s)]
  exact closeConnection_clear_output _

/-- RFC 8684 sections 3.1 to 3.7: timed transition, outputs are queue suffix. -/
def Step (random : RandomSource) (before : State) (time : Nat) (input : Input)
    (after : State) : Prop :=
  before.now ≤ time ∧ (input ≠ .tick → time = before.now) ∧ Allowed random before input ∧
  after = finish (act random { before with now := time } input)

/-- RFC 8684 section 3.2: no step leaves an ended path in the connection. -/
theorem Step.live {random : RandomSource} {before after : State} {time : Nat} {input : Input}
    (h : Step random before time input after) : ∀ p ∈ after.paths, p.ended = false := by
  rw [h.2.2.2]
  exact finish_live _

/-- No emission changes the paths. -/
@[simp] theorem emit_paths (s : State) (r : Segment) : (emit s r).paths = s.paths := by
  unfold emit
  dsimp only
  split_ifs <;> rfl

@[simp] theorem emit_config (s : State) (r : Segment) : (emit s r).config = s.config := by
  unfold emit
  dsimp only
  split_ifs <;> rfl

@[simp] theorem failEndpoint_paths (s : State) (e : Endpoint) :
    (failEndpoint s e).paths = s.paths := by
  unfold failEndpoint
  split <;> rfl

/-- A reset changes the paths only by `putPath` of the failed path. -/
theorem reset_paths (s : State) (p : Path) (reason : TcpRstReason) (extra : List MptcpOption) :
    (reset s p reason extra).paths =
      (putPath s { p with phase := .failed, functioning := false, due := none }).paths := by
  unfold reset
  simp only [emit_paths]
  unfold putPath
  split <;> simp

/-- Replacing or adding a path that has ended adds no live subflow. -/
theorem liveCount_putPath_ended (s : State) (p : Path) (h : p.ended = true) :
    liveCount (putPath s p) ≤ liveCount s := by
  unfold liveCount putPath
  dsimp only
  split
  · generalize s.paths = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.countP_cons]
      split <;> simp_all
      omega
  · simp [List.countP_append, h]

/-- RFC 8684 section 3.2: a reset adds no live subflow. -/
theorem liveCount_reset (s : State) (p : Path) (reason : TcpRstReason)
    (extra : List MptcpOption) : liveCount (reset s p reason extra) ≤ liveCount s := by
  have h := liveCount_putPath_ended s
    { p with phase := .failed, functioning := false, due := none } (by simp [Path.ended])
  unfold liveCount at h ⊢
  rw [reset_paths]
  exact h

/-- RFC 8684 section 3.2 ("a limit on the number of subflows it will
permit"): a JOIN SYN on a new path never takes the connection's live subflows
past the limit. It adds one only below the limit; a refusal adds none. -/
theorem receiveJoinSyn_liveCount (random : RandomSource) (s : State) (r : Segment)
    (backup : Bool) (id : UInt8) (receiverToken nonce : UInt32)
    (fresh : getPath s r.path = none) :
    liveCount (receiveJoinSyn random s r backup id receiverToken nonce) ≤
      max (liveCount s) s.config.maxSubflows := by
  unfold receiveJoinSyn
  dsimp only
  split
  · exact Nat.le_max_left ..
  · split
    · exact Nat.le_max_left ..
    · next hroom =>
      split
      · exact Nat.le_max_left ..
      · split
        · exact Nat.le_max_left ..
        · have habsent : s.paths.any (fun old => old.id == r.path) = false := by
            unfold getPath at fresh
            simpa using fresh
          have hlt : liveCount s < s.config.maxSubflows := by omega
          unfold liveCount at hlt ⊢
          simp only [emit_paths, observe, putPath, habsent, Bool.false_eq_true, ↓reduceIte,
            List.countP_append, List.countP_cons, List.countP_nil]
          split <;> omega

/-- RFC 8684 section 3.2: local admission and deferred nonce retries never
add a live subflow at a full table. -/
theorem startJoin_liveCount (random : RandomSource) (s : State) (j : Join)
    (fresh : getPath s j.path = none) :
    liveCount (startJoin random s j) ≤ max (liveCount s) s.config.maxSubflows := by
  unfold startJoin
  split
  · exact Nat.le_max_left ..
  · next room =>
    dsimp only
    split
    · exact Nat.le_max_left ..
    · have absent : s.paths.any (fun old => old.id == j.path) = false := by
        unfold getPath at fresh
        simpa using fresh
      have below : liveCount s < s.config.maxSubflows := by omega
      unfold liveCount at below ⊢
      simp only [emit_paths, putPath, absent, Bool.false_eq_true, ↓reduceIte,
        List.countP_append, List.countP_cons, List.countP_nil]
      split <;> omega

/-- RFC 8684 section 3.2: a refused JOIN on a new path keeps no path state
past the step: retirement leaves exactly the paths it would have left. -/
theorem retire_reset_fresh (s : State) (p : Path) (reason : TcpRstReason)
    (extra : List MptcpOption) (fresh : getPath s p.id = none) :
    (retire (reset s p reason extra)).paths = (retire s).paths := by
  have habsent : s.paths.any (fun old => old.id == p.id) = false := by
    unfold getPath at fresh
    simpa using fresh
  rw [retire_paths, retire_paths, reset_paths]
  simp [putPath, habsent, List.filter_append, Path.ended]

/-- RFC 8684 section 3: a finite state and input trace with exact transitions. -/
structure Event where
  time : Nat
  input : Input
  state : State

/-- RFC 8684 sections 3 to 5: every event obeys the transition relation. -/
def Run (random : RandomSource) (initial : State) : List Event → Prop
  | [] => True
  | e :: rest => Step random initial e.time e.input e.state ∧ Run random e.state rest

theorem retire_now (s : State) : (retire s).now = s.now := by
  unfold retire
  dsimp only
  split <;> rfl

theorem finish_now (s : State) : (finish s).now = s.now := by
  unfold finish closeConnection
  split <;> simp [retire_now]

/-- No deadlock: every state takes `drain` at its own time. -/
theorem step_drain (random : RandomSource) (s : State) :
    Step random s s.now .drain (finish (act random { s with now := s.now } .drain)) :=
  ⟨Nat.le_refl _, fun _ => rfl, trivial, rfl⟩

set_option maxHeartbeats 2000000 in
/-- No deadlock: every state takes `tick` at any time that is not earlier. -/
theorem step_tick (random : RandomSource) (s : State) (time : Nat) (later : s.now ≤ time) :
    Step random s time .tick (finish (act random { s with now := time } .tick)) :=
  ⟨later, fun other => absurd rfl other, trivial, rfl⟩

set_option maxHeartbeats 2000000 in
/-- No deadlock: from any state, reachable or not, the engine can hand on
its outputs and then service its timers at any later time. Neither step
has a premise on queues, windows, paths or the peer. -/
theorem drain_then_tick (random : RandomSource) (s : State) (time : Nat) (later : s.now ≤ time) :
    Run random s
      [⟨s.now, .drain, finish (act random { s with now := s.now } .drain)⟩,
       ⟨time, .tick, finish (act random
          { finish (act random { s with now := s.now } .drain) with now := time } .tick)⟩] :=
  ⟨step_drain random s,
   step_tick random _ time (by rw [finish_now]; exact later), trivial⟩

/-- RFC 8684 sections 3, 3.3.4, 3.3.7, 4 and 5: concrete adapter invariants.
The packet input is a TCP service event: its TCP segment has already passed
the RFC 9293 state, checksum and sequence tests. The adapter must establish
TCP engine conformance separately and intercept MPTCP options before TCP
ordinary duplicate ACK accounting. These obligations do not admit a caller
provided accept bit. The codec supplies exactly the mirrored decoded values.
-/
structure TcpBinding (trace : List Event) : Prop where
  intercepted : ∀ i before e r keep, (trace)[i]? = some before → (trace)[i + 1]? = some e →
    e.input = .packet r keep → congestionEligible r = false →
    .congestionAck r.path r.subAck ∉ e.state.output.drop before.state.output.length
  connectionWindow : ∀ e ∈ trace, e.state.rcvNxt ≤ e.state.receiveEdge
  /-- The initial tuple stays fixed until the incarnation closes or returns
  to LISTEN, where RFC 9293 section 3.10.7.4 permits a new handshake. -/
  originalTuple : ∀ i e next, (trace)[i]? = some e → (trace)[i + 1]? = some next →
    e.state.original.isSome = true → next.state.phase ≠ .closed → next.state.phase ≠ .listen →
    next.state.original = e.state.original

/-- RFC 8684 section 3.3.6: retransmission on another path never cancels
the original TCP retransmission queue. Acknowledgment or declared failure
is required before any outstanding original transmission can disappear. -/
def RetransmissionIntegrity (trace : List Event) : Prop :=
  ∀ e ∈ trace, ∀ t ∈ e.state.sent, ∀ p, getPath e.state t.path = some p → p.phase ≠ .failed → p.phase ≠ .closed →
    ∀ i, i < t.data.length → p.sndUna ≤ t.ssn + i →
      e.state.sendBase ≤ t.dsn + i ∧
      e.state.sendQueue[t.dsn + i - e.state.sendBase]? = t.data[i]?

/-- RFC 8684 sections 3.2, 3.3.3 and 3.5: a complete observed interval
cannot pass an unserviced deadline. Ticks themselves have no arbitrary grace. -/
def TimersServiced (trace : List Event) : Prop :=
  ∀ i e next, (trace)[i]? = some e → (trace)[i + 1]? = some next →
    (expired next.time e.state.due = true ∨ expired next.time e.state.dataFinDue = true ∨
      e.state.paths.any (fun p => expired next.time p.due || expired next.time p.removeDue) = true) →
    next.input = .tick

/-- RFC 8684 sections 3 to 5: protocol conformance is the exact transition
run, concrete lower-layer binding, queue integrity and timer service. -/
def Conforms (random : RandomSource) (c : Config) (keys : List UInt64)
    (trace : List Event) : Prop :=
  ValidConfig c ∧ Run random (Initial c keys) trace ∧
  TcpBinding trace ∧ RetransmissionIntegrity trace ∧ TimersServiced trace

/-- RFC 8684 sections 3.2, 3.3.3, 3.3.6 and 3.5: complete executions have
an advancing millisecond clock, dispatch every enabled queued prefix or end
the connection, and preserve original-path retransmission until ACK/failure.
Application RECEIVE calls return immediately through act; the environment
alone decides whether to issue those calls. Timer service is required by
every finite prefix, so no infinite sequence at one timestamp can hide a
missed deadline. -/
def Progress (random : RandomSource) (events : Nat → Event) : Prop :=
  (∀ time, ∃ n, time ≤ (events n).time) ∧
  (∀ i, (∃ d, DispatchAllowed (events i).state d ∧
      d.dsn = (events i).state.sndNxt ∧ (0 < d.count ∨ d.dataFin = true)) →
    ∃ j, i < j ∧ ((events i).state.sndNxt < (events j).state.sndNxt ∨
      (events j).state.phase = .closed)) ∧
  (∀ i t, t ∈ (events i).state.sent →
    (∃ p, getPath (events i).state t.path = some p ∧ p.phase = .established ∧
      p.sndUna < t.ssn + t.data.length) →
    ∃ j, i < j ∧
      ((events j).state.phase = .closed ∨
       (∃ p, getPath (events j).state t.path = some p ∧
         (p.phase = .failed ∨ p.phase = .closed ∨ t.ssn + t.data.length ≤ p.sndUna)) ∨
       (∃ sent ∈ (events j).state.sent, sent.path = t.path ∧ sent.ssn = t.ssn ∧ sent.data = t.data ∧ t.sentAt < sent.sentAt) ∨
       getPath (events j).state t.path = none)) ∧
  (∀ i, ((events i).state.pendingSyn.isSome = true ∨
      (events i).state.pendingOpen.isSome = true ∨
      (events i).state.pendingJoin.isSome = true ∨
      (events i).state.pendingLocalJoin.isSome = true) →
    ∃ j, i < j ∧ (events j).input = .tick ∧
      Allowed random (events (j - 1)).state .tick) ∧
  (∀ i endpoint id, (endpoint, id) ∈ (events i).state.joinRequired →
    ∃ j, i ≤ j ∧
      ((∃ path ∈ (events j).state.paths, path.tuple.remoteEnd = endpoint ∧
          (path.phase = .joinSent ∨ path.phase = .preEstablished ∨ path.phase = .established)) ∨
       endpoint ∈ (events j).state.failedEndpoints ∨
       (∃ a ∈ (events j).state.remoteAddresses, a.id = id ∧ a.permitted = false) ∨
       (events j).state.phase = .closed ∨ (events j).state.phase = .infinite ∨
       (events j).state.phase = .tcp)) ∧
  (∀ i path cut, (events i).state.recoverFrom = some cut →
    (∃ p, getPath (events i).state path = some p ∧ p.phase = .established ∧
      onePath (events i).state path = true) →
    ∃ j, i < j ∧ ((events j).state.sentInfinite = true ∨
      (events j).state.phase = .closed))

/-- RFC 8684 sections 3 to 5: full behavior requires both safety and progress;
Conforms alone judges a finite observation, including an unfinished prefix. -/
def ConformsExecution (random : RandomSource) (c : Config) (keys : List UInt64)
    (events : Nat → Event) : Prop :=
  (∀ n, Conforms random c keys ((List.range n).map events)) ∧ Progress random events

-- RFC 8684 section 3.1 and RFC 6234: deterministic SHA256 known answer.
#guard sha256 "abc".toUTF8.toList ==
  [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]

/-! ## RFC examples and rejected runs

Section 3.3.3's ten data octets and one DATA_FIN are represented here
at offsets 80 through 90. The protocol checks the absolute wire DSN
example; the engine closes the queued byte stream at its final offset.
The expected state is written explicitly, independently of `act`.
-/
namespace Examples

private def dataFinBefore : State :=
  { config := {}, phase := .established, sendBase := 80, sndNxt := 80,
    sendQueue := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] }

private def dataFinAfter : State :=
  { dataFinBefore with phase := .closing, fin := some 90 }

private def dataFinRun : List Event :=
  [⟨0, .close, dataFinAfter⟩]

private def badDataFinRun : List Event :=
  [⟨0, .close, { dataFinBefore with phase := .closing, fin := some 89 }⟩]

example (random : RandomSource) : Run random dataFinBefore dataFinRun := by
  simp [Run, Step, Allowed, act, finish, closeConnection, retire, dataFinRun, dataFinBefore,
    dataFinAfter]

example (random : RandomSource) : ¬ Run random dataFinBefore badDataFinRun := by
  simp [Run, Step, Allowed, act, finish, closeConnection, retire, badDataFinRun, dataFinBefore]

example (random : RandomSource) : ¬ Allowed random dataFinAfter (.send [10]) := by
  simp [Allowed, dataFinAfter, dataFinBefore]

-- Section 3.1's checksum negotiation example: A sends A=0, B sends
-- A=1, so A's final ACK must carry A=1 and both directions use checksums.
private def tuple : Tuple :=
  ⟨⟨.v4 [192, 0, 2, 1], 1234⟩, ⟨.v4 [192, 0, 2, 2], 443⟩⟩

private def synSent : State :=
  { config := { administratorNoChecksum := true }, phase := .synSent,
    localKey := 1, checksums := false,
    paths := [{ id := 0, tuple }] }

private def checksumSynAck : Segment :=
  { path := 0, tuple, syn := true,
    options := [.capable (.synAckV1 ⟨true, false, 1⟩ 2)] }

example : (receiveCapable synSent { id := 0, tuple } checksumSynAck).checksums = true ∧
    (receiveCapable synSent { id := 0, tuple } checksumSynAck).output =
      [.opened tuple true, .transmit
        { path := 0, tuple, options := [.capable (.ackV1 ⟨true, false, 1⟩ 1 2)] }] := by
  decide

-- Section 3.2 Figure 8: the sender's nonce and key precede the peer's.
example : joinHmac 1 2 3 4 = hmacSha256
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2]
    [0, 0, 0, 3, 0, 0, 0, 4] := by rfl

-- Section 3.3.1: reordered short DSNs near a wrap retain their era.
example : promote (2 ^ 32 + 2) (2 ^ 32 - 1) 32 = 2 ^ 32 - 1 ∧
    promote (2 ^ 32 - 2) 1 32 = 2 ^ 32 + 1 := by decide

-- Section 3.4.1's refreshed port takes precedence over the initial port.
example : (defaultJoin { dataFinBefore with original := some tuple } 1
    (.v4 [192, 0, 2, 1]) (.v4 [192, 0, 2, 3]) 0 1 (some 8443)).map
      (fun j => j.tuple.remoteEnd.port) = some 8443 := by decide

-- Section 3.4's typical operation, viewed at B: A joins from A2 to B1,
-- then advertises A2 on A1-B1. Address ID two ties both signals together.
private def a1 : Endpoint := ⟨.v4 [192, 0, 2, 1], 1234⟩
private def a2 : Endpoint := ⟨.v4 [192, 0, 2, 3], 1234⟩
private def b1 : Endpoint := ⟨.v4 [192, 0, 2, 2], 443⟩
private def initialPath : Path :=
  { id := 0, tuple := ⟨b1, a1⟩, phase := .established }
private def addressBefore : State :=
  { config := {}, phase := .established, localKey := 2, peerKey := 1,
    dssSeen := true, original := some ⟨b1, a1⟩, initialPath := some 0,
    paths := [initialPath],
    localAddresses := [{ id := 0, address := b1.address, port := b1.port }],
    remoteAddresses := [{ id := 0, address := a1.address, port := a1.port, observed := [a1] }] }
private def addressRandom : RandomSource := ⟨fun _ => 2, fun _ => 4, fun _ => true⟩
private def incomingJoin : Segment :=
  { path := 1, tuple := ⟨b1, a2⟩, syn := true, ack := false, seq := 0,
    options := [.joinSyn false 2 (token 2) 3] }
private def incomingPath : Path :=
  { id := 1, tuple := ⟨b1, a2⟩, phase := .joinReceived, remoteId := 2,
    nonce := 4, peerNonce := 3, due := some 1000 }
private def joinReceived : State :=
  { addressBefore with
    paths := [initialPath, incomingPath], nextPath := 2,
    nonceDraw := 1, usedNonces := [4],
    remoteAddresses := addressBefore.remoteAddresses ++
      [{ id := 2, address := a2.address, port := a2.port, observed := [a2] }],
    output := [.transmit {
      path := 1, tuple := ⟨b1, a2⟩, syn := true, seq := 0,
      options := [.joinSynAck false 0 (u64 ((joinHmac 2 1 4 3).take 8)) 4] }],
    signalCounts := [(1, 1, 0)] }

example : receive addressRandom addressBefore incomingJoin true = joinReceived := by
  simp [receive, joinOption?, receiveJoinSyn, addressRandom, addressBefore, incomingJoin,
    localAddressId, observe, putPath, emit, getPath, joinReceived,
    incomingPath, initialPath, liveCount, Path.ended, Admission.advance]

private def incomingAck : Segment :=
  { path := 1, tuple := ⟨b1, a2⟩,
    options := [.joinAck ((joinHmac 1 2 3 4).take 20)] }
private def joinEstablished : State :=
  { joinReceived with
    everJoined := true,
    paths := [initialPath, { incomingPath with phase := .established, due := none }],
    output := joinReceived.output ++ [.transmit { path := 1, tuple := ⟨b1, a2⟩ }] }

example : receive addressRandom joinReceived incomingAck true = joinEstablished := by
  simp [receive, receivePath, tcpAcceptable, fastCloseKey?, receiveJoin, capable?, joinOption?,
    incomingAck, incomingPath, joinReceived, joinEstablished, addressBefore,
    initialPath, putPath, emit, getPath, Admission.advance]

-- RFC 8684 section 3.2: at the subflow limit the JOIN SYN is refused with a
-- RST whose MP_TCPRST says "MPTCP specific error". After the step the
-- connection holds what it held before: no path, nonce, address or failed
-- endpoint was added for the refused subflow.
private def fullBefore : State := { addressBefore with config := { maxSubflows := 1 } }

private def unacknowledgedRefusal : State :=
  { fullBefore with
    paths := [initialPath,
      { incomingPath with phase := .failed, functioning := false, due := none }],
    nextPath := 2,
    output := [.transmit {
      path := 1, tuple := ⟨b1, a2⟩, rst := true, ack := false,
      options := [.tcpRst false .mptcpSpecific] }],
    signalCounts := [(1, 1, 0)] }

private def fullRefused : State :=
  { fullBefore with output := [.transmit {
      path := 1, tuple := ⟨b1, a2⟩, seq := 0, rst := true, ack := true,
      options := [.tcpRst false .mptcpSpecific] }] }

theorem full_refusal_exact : receive addressRandom fullBefore incomingJoin true = fullRefused := by
  simp [receive, joinOption?, receiveJoinSyn, fullBefore, addressBefore,
    incomingJoin, refuseJoinSyn, getPath, fullRefused, initialPath, liveCount, Path.ended]

theorem full_refusal_rejects_unacknowledged :
    receive addressRandom fullBefore incomingJoin true ≠ unacknowledgedRefusal := by
  rw [full_refusal_exact]
  intro equal
  have impossible : 1 = 2 := congrArg (fun s : State => s.paths.length) equal
  contradiction

example : finish fullRefused = fullRefused := by
  simp [finish, closeConnection, retire, fullRefused, fullBefore, addressBefore,
    initialPath, Path.ended]

-- A refused JOIN does not use up the limit: below it, the same SYN is taken.
example : liveCount (finish joinReceived) = 2 := by rfl

-- RFC 8684 sections 3.2 and 3.6: when the joined subflow ends, its state
-- leaves the connection with its nonce and the endpoint observed for it. The
-- peer opened this subflow, so its endpoint is not remembered as failed.
example :
    let after := finish (act addressRandom joinEstablished (.failed 1))
    after.paths = [initialPath] ∧ after.usedNonces = [] ∧ after.failedEndpoints = [] ∧
      after.noRetry = [] ∧ after.signalCounts = [] ∧
      (after.remoteAddresses.find? (·.id == 2)).map (·.observed) = some [] ∧
      after.nextPath = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def a2Advertisement : AddAddr :=
  { addrId := 2, addr := a2.address, port := some a2.port,
    truncHmac := some (addressMac 1 2
      { addrId := 2, addr := a2.address, port := some a2.port }) }
private def advertisementPacket : Segment :=
  { path := 0, tuple := ⟨b1, a1⟩, options := [.addAddr a2Advertisement] }
private def advertisementEcho : Output :=
  .transmit {
    path := 0, tuple := ⟨b1, a1⟩,
    options := [.addAddr { a2Advertisement with echo := true, truncHmac := none }] }
private def addressCorrelated : State :=
  { joinEstablished with
    remoteAddresses := addressBefore.remoteAddresses ++
      [{ id := 2, address := a2.address, port := a2.port, advertised := true, observed := [a2] }],
    output := joinEstablished.output ++ [advertisementEcho],
    signalCounts := [(1, 1, 0), (0, 1, 1)] }

-- The advertisement preserves the established A2-B1 path and its observed
-- endpoint under the same Address ID. B echoes it without sending another SYN.
example : receiveAddress joinEstablished advertisementPacket a2Advertisement true =
    addressCorrelated := by
  simp [receiveAddress, joinEstablished, joinReceived, addressBefore,
    a2Advertisement, advertisementPacket, addressCorrelated, advertisementEcho,
    addressMac, initialPath, incomingPath, emit, signalOption, getPath]

example : (addressCorrelated.paths.find? (·.remoteId == 2)).map
      (fun p => (p.phase, p.tuple.remoteEnd)) = some (.established, a2) ∧
    (addressCorrelated.remoteAddresses.find? (·.id == 2)).map
      (fun a => (a.advertised, a.observed)) = some (true, [a2]) ∧
    addressCorrelated.paths.length = 2 ∧ addressCorrelated.joinRequired = [] := by
  decide

-- If B never received A's SYN, the same advertisement learns A2 without
-- inventing an observed path. B may initiate toward A2 using the original ports.
private def addressWithoutSyn : State :=
  { addressBefore with
    remoteAddresses := addressBefore.remoteAddresses ++
      [{ id := 2, address := a2.address, port := a2.port, advertised := true }],
    output := [advertisementEcho], signalCounts := [(0, 1, 1)] }
private def outgoingJoin : Join :=
  { path := 1, tuple := ⟨b1, a2⟩, localId := 0, remoteId := 2 }

example : receiveAddress addressBefore advertisementPacket a2Advertisement true =
    addressWithoutSyn := by
  simp [receiveAddress, addressBefore, a2Advertisement, advertisementPacket,
    addressWithoutSyn, advertisementEcho, addressMac, initialPath, emit, signalOption, getPath]

example : defaultJoin addressWithoutSyn 1 b1.address a2.address 0 2
      (some a2.port) = some outgoingJoin ∧
    JoinAllowed addressRandom addressWithoutSyn outgoingJoin ∧
    (addressWithoutSyn.remoteAddresses.find? (·.id == 2)).map (·.observed) = some [] ∧
    addressWithoutSyn.paths = [initialPath] := by
  simp [defaultJoin, JoinAllowed, JoinPermitted, addressWithoutSyn, addressBefore,
    outgoingJoin, initialPath, getPath, a1, a2, b1, liveCount, Path.ended, Admission.Unused]

example : (startJoin addressRandom addressWithoutSyn outgoingJoin).output =
    [advertisementEcho, .transmit {
      path := 1, tuple := ⟨b1, a2⟩, syn := true, ack := false, seq := 0,
      options := [.joinSyn false 0 (token 1) 4] }] ∧
    (getPath (startJoin addressRandom addressWithoutSyn outgoingJoin) 1).map
      (·.phase) = some .joinSent := by
  constructor <;> rfl

end Examples

/-! ## Interface

The INTERFACE section above, in Lean. An implementation (`Impl`) has its
parts (`Parts`) and the host's step (`host`). The parts are the engine for
one connection incarnation (`start`, `step`, `view`), the TCP binding below
it (`receive`, `send`, `progress`, and TCP itself, `tcp`), the host's routing
and keys (`route`, `liveKeys`), and the entropy service (`seeds`,
`entropy`). `Obligations`, at the end, lists what an implementation proves;
`Obligations.host` asks the host's step to be the composition of the parts
(`Parts.hostOf`).

* Configuration: `Config` with `ValidConfig`, and the host's live keys when
  an incarnation starts.
* Inputs: `Input`, at a millisecond time, with one `RandomSource` per run.
* Outputs: the `Output` queue in `State.output`, which `Input.drain` takes.
* Below: TCP accepts a segment on a subflow (`TcpSpec.Segment`), by its
  own checks (`TcpAccepts`: in window, RFC 5961, timestamps). The engine
  reads it as a `Segment` (`segmentOf`), with its kind-30 options decoded by
  `MptcpSpec.decode`. A `transmit` output goes to TCP as a send request: the
  `Segment`'s fields, and its options written by the codec as kind-30 TCP
  options (`SendWire`). `progressOf` reads TCP's state after an event.
* Around: the host routes JOIN SYNs by token, segments of a bound subflow
  by their tuple (`MptcpSpec.JoinDemultiplexed`,
  `MptcpSpec.EstablishedDemultiplexed`), and the SYN that opens a
  connection to a listening incarnation (`ListenRouted`). It refuses a JOIN
  SYN whose token no incarnation has with a RST carrying MP_TCPRST
  (`Parts.refuse`). It gives each new incarnation the keys of the live ones
  and its own seed.
* The host's step (`Host`, `HostInput`, `hostOf`) holds the incarnations
  and the TCP sockets of their subflows. The implementation keeps the
  incarnations, TCP's state and effects, and the host in its own types
  (`σ`, `τ`, `ε`, `η`); the spec reads them through `view`, `tcpView`,
  `effectView` and `hostView`. A TCP event on a socket runs TCP's step
  (`tcp`) on the state the host keeps for that socket. The segment it
  brings in, when TCP accepts it (`acceptedArrival`), is received (`receive`), routed (`route`) and given to the
  incarnation as a `packet`; TCP's state after the event goes to the
  incarnation that holds the subflow as `tcpProgress` (`progress`). Every
  new `transmit` output goes to TCP with the options `send` writes
  (`Host.toTcp`); every other output goes to the application
  (`Host.toApp`). -/
namespace Interface

open MptcpSpec.Interface (Decoder Encoder encodeAll CodecObligations)

/-! ### Option domains -/

/-- RFC 8684 §3.1: the v1 MP_CAPABLE forms. The v0 forms of RFC 6824 have no
engine value. -/
def capableOfWire : MptcpSpec.Capable → Option MptcpEngine.Capable
  | .synV1 v f => some (.synV1 v f)
  | .synAckV1 f k => some (.synAckV1 f k)
  | .ackV1 f a b => some (.ackV1 f a b)
  | .ackDataV1 f a b l c => some (.ackDataV1 f a b l c)
  | .synV0 .. | .synAckV0 .. | .ackV0 .. => none

/-- The wire value of an engine MP_CAPABLE. -/
def capableToWire : MptcpEngine.Capable → MptcpSpec.Capable
  | .synV1 v f => .synV1 v f
  | .synAckV1 f k => .synAckV1 f k
  | .ackV1 f a b => .ackV1 f a b
  | .ackDataV1 f a b l c => .ackDataV1 f a b l c

/-- The engine value of a decoded option: the same option, except that a v0
MP_CAPABLE has none. -/
def ofWire : MptcpSpec.MptcpOption → Option MptcpEngine.MptcpOption
  | .capable c => (capableOfWire c).map .capable
  | .joinSyn b i t n => some (.joinSyn b i t n)
  | .joinSynAck b i m n => some (.joinSynAck b i m n)
  | .joinAck m => some (.joinAck m)
  | .dss d => some (.dss d)
  | .addAddr a => some (.addAddr a)
  | .removeAddr ids => some (.removeAddr ids)
  | .prio b => some (.prio b)
  | .fail d => some (.fail d)
  | .fastClose k => some (.fastClose k)
  | .tcpRst t r => some (.tcpRst t r)
  | .experimental l p => some (.experimental l p)

/-- The value the codec writes for an engine option. -/
def toWire : MptcpEngine.MptcpOption → MptcpSpec.MptcpOption
  | .capable c => .capable (capableToWire c)
  | .joinSyn b i t n => .joinSyn b i t n
  | .joinSynAck b i m n => .joinSynAck b i m n
  | .joinAck m => .joinAck m
  | .dss d => .dss d
  | .addAddr a => .addAddr a
  | .removeAddr ids => .removeAddr ids
  | .prio b => .prio b
  | .fail d => .fail d
  | .fastClose k => .fastClose k
  | .tcpRst t r => .tcpRst t r
  | .experimental l p => .experimental l p

theorem ofWire_toWire (o : MptcpEngine.MptcpOption) : ofWire (toWire o) = some o := by
  cases o <;> first | rfl | (rename_i c; cases c <;> rfl)

theorem toWire_of_ofWire {w : MptcpSpec.MptcpOption} {o : MptcpEngine.MptcpOption}
    (h : ofWire w = some o) : toWire o = w := by
  cases w
  case capable c => cases c <;> simp [ofWire, capableOfWire] at h <;> subst h <;> rfl
  all_goals (simp [ofWire] at h; subst h; rfl)

/-! ### Below: the TCP binding -/

/-- The flags the codec reads and writes the options of `r` against (§3.1,
§3.2). -/
def flagsOf (r : Segment) : SegFlags := ⟨r.syn, r.ack, r.rst⟩

/-- The flags of a TCP segment, as the codec reads them. -/
def tcpFlags (seg : TcpSpec.Segment) : SegFlags := ⟨seg.syn, seg.header.flags.ack, seg.rst⟩

/-- RFC 9293 §3.1 and RFC 8684 §3: the TCP codec reads kind 30 as an option
it has no format for (`TcpSpec.TcpOption.unknown`). This is the whole MPTCP
option again, Kind and Length included. -/
def optionBytes : TcpSpec.TcpOption → Option Bytes
  | .unknown k d =>
    if k.toNat = mptcpKind then some (k :: UInt8.ofNat (d.length + 2) :: d) else none
  | _ => none

/-- The MPTCP options of a TCP segment, in order. -/
def rawOptions (seg : TcpSpec.Segment) : List Bytes := seg.options.filterMap optionBytes

/-- The TCP option that carries a written MPTCP option: kind 30 and the
octets after Kind and Length. -/
def tcpOptionOf (b : Bytes) : TcpSpec.TcpOption :=
  .unknown (UInt8.ofNat mptcpKind) (b.drop 2)

/-- An option the codec accepts survives the TCP option list unchanged. -/
theorem optionBytes_tcpOptionOf {ctx : SegFlags} {b : Bytes} {m : MptcpSpec.MptcpOption}
    (h : decode ctx b = .ok m) : optionBytes (tcpOptionOf b) = some b := by
  unfold decode at h
  split at h
  next k len b2 rest =>
    by_cases h1 : k.toNat ≠ mptcpKind
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
    by_cases h2 : len.toNat ≠ (k :: len :: b2 :: rest).length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h; cases h
    have hk : k.toNat = mptcpKind := Classical.not_not.mp h1
    have hl : len.toNat = (k :: len :: b2 :: rest).length := Classical.not_not.mp h2
    have ek : UInt8.ofNat mptcpKind = k := by rw [← hk, UInt8.ofNat_toNat]
    have el : UInt8.ofNat ((b2 :: rest).length + 2) = len := by
      have : (b2 :: rest).length + 2 = len.toNat := by simp only [List.length_cons] at hl ⊢; omega
      rw [this, UInt8.ofNat_toNat]
    show optionBytes (.unknown (UInt8.ofNat mptcpKind) (b2 :: rest)) = some (k :: len :: b2 :: rest)
    rw [ek]
    dsimp only [optionBytes]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk), el]
  next => cases h

/-- What the TCP binding knows of a subflow when a segment arrives, before TCP
processes it (RFC 9293 §3.3.1). `irs` is the initial receive sequence number
in TCP's frame: `(seq.toNat : Int)` of the SYN that opens the subflow, which
is TCP's `rcvNext - 1` once it has processed that SYN
(`TcpSpec.receiveSegment` sets `rcvNext := seq.toNat + 1`). `TcpSpec.Tcb`
does not keep it. `tcb` is TCP's state for the subflow in the
implementation's own type `τ`; the spec reads it as `TcpSpec.Tcb` through
the implementation's view (`Subflow.view`, `Parts.tcpView`). -/
structure Subflow (τ : Type) where
  path : Nat
  tuple : Tuple
  tcb : τ
  irs : Int

/-- Subflow `sub` with its TCP state read through `view`. -/
def Subflow.view {τ : Type} (view : τ → TcpSpec.Tcb) (sub : Subflow τ) : Subflow TcpSpec.Tcb :=
  ⟨sub.path, sub.tuple, view sub.tcb, sub.irs⟩

/-- RFC 8684 §3.3.1 and RFC 9293 §3.4: a relative subflow position (the SYN is
position 0), lifted near `base`. -/
def relative (isn base : Int) (s : TcpSpec.Seq) : Nat :=
  (TcpSpec.liftSeq base s - isn).toNat

/-- The `Segment` the engine reads for TCP segment `seg` on subflow `sub`
with engine options `options`. Positions are relative to each direction's
initial sequence number. A SYN is lifted near `irs` (before TCP processes the
opening SYN its `rcvNext` is not yet in the peer's frame), every other
segment near `rcvNext`. The send window is scaled (`TcpSpec.offeredWindow`;
a SYN's is not, RFC 7323 §2.2). The urgent pointer is the position it names:
the octet after the urgent data (RFC 9293 §3.1, §3.8.5). -/
def segmentOf (sub : Subflow TcpSpec.Tcb) (seg : TcpSpec.Segment)
    (options : List MptcpEngine.MptcpOption) : Segment :=
  let seq := relative sub.irs (if seg.syn then sub.irs else sub.tcb.rcvNext) seg.seq
  { path := sub.path, tuple := sub.tuple, syn := seg.syn, ack := seg.header.flags.ack,
    rst := seg.rst, fin := seg.fin, seq := seq,
    subAck := relative sub.tcb.iss sub.tcb.sndNext seg.header.ack,
    window := TcpSpec.offeredWindow sub.tcb seg,
    urgent := seg.urgent.map (seq + ·), data := seg.data, options := options }

/-- RFC 8684 §3 and §3.1: the engine options of a segment. They are the
options `decode` accepts, in order, as engine values. A rejected option is
absent (§3.1: "silently ignored", "treated as invalid and ignored"), and so is
a v0 MP_CAPABLE, which this v1 endpoint does not answer. -/
def optionsOf (ctx : SegFlags) (raw : List Bytes) : List MptcpEngine.MptcpOption :=
  raw.filterMap fun b => match decode ctx b with
    | .ok w => ofWire w
    | .error _ => none

/-- RFC 8684 §3.1 and RFC 6824 §3.1: the whole segment is ignored when an
option is rejected for a reason that does not allow ignoring that option
alone (a v0 SYN with B = 1). TCP must not answer such a SYN, so the binding
decides this before TCP processes the segment (`tcpStepWith`, the
`Obligations.tcp` obligation and the theorem `Obligations.tcp_ignored`), and
the host ignores the whole event (`Obligations.host_ignored`). -/
def SegmentIgnored (ctx : SegFlags) (raw : List Bytes) : Prop :=
  ∃ b ∈ raw, ∃ e, decode ctx b = .error e ∧ ¬ CapableErrorReaction ctx e .ignoreOption

/-- The segment a TCP event brings in: a SYN on a listener (`request`) or a
segment on a connection (`segment`). -/
def arrivalOf : TcpSpec.Event → Option TcpSpec.Segment
  | .request a _ => some a.segment
  | .segment a _ => some a.segment
  | _ => none

/-- An event that brings in a segment the whole of which is ignored. -/
def EventIgnored (e : TcpSpec.Event) : Prop :=
  ∃ p, arrivalOf e = some p ∧ SegmentIgnored (tcpFlags p) (rawOptions p)

/-- RFC 9293 §3.10.7.4 first to fourth steps, RFC 5961 §4 and RFC 7323 §2.4:
the checks a synchronized TCP state `t` makes on a segment `p` without RST
before it looks at the acknowledgment. The segment carries no SYN, except in
a passive SYN-RECEIVED, and there only a SYN before the window, which TCP
trims off (a SYN in the window returns TCP to LISTEN and is not taken; the
window is `TcpSpec.honoredWindow`, RFC 7323 §2.4 rule 1). It is
not a retransmitted FIN in TIME-WAIT, and it is in TCP's window, or the
window is zero and it is a segment without SYN at `rcvNext` that carries an
ACK or an urgent pointer (RFC 9293 §3.10.7.4 MUST-66 and Table 6, as
`TcpSpec.receiveSynchronized` reads them). -/
def SynchronizedSeqAccepts (t : TcpSpec.Tcb) (p : TcpSpec.Segment) : Prop :=
  (p.syn = true → t.state = .synReceived ∧ t.passive = true) ∧
    ¬ (t.state = .timeWait ∧ p.fin = true ∧
      TcpSpec.liftSeq t.rcvNext p.seq + TcpSpec.segmentLength p = t.rcvNext) ∧
    (TcpSpec.acceptable t p ∨ (t.rcvWindow = 0 ∧
      TcpSpec.liftSeq t.rcvNext p.seq = t.rcvNext ∧ p.syn = false ∧
        (p.ack.isSome = true ∨ p.urgent.isSome = true))) ∧
    ¬ (p.syn = true ∧
      TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t) (TcpSpec.liftSeq t.rcvNext p.seq))

/-- RFC 8684 §3 ("ensuring the sequence number and acknowledgment number are
within the window"), RFC 9293 §3.10.7.4 fifth step and RFC 5961 §5: a
synchronized TCP state `t` takes the acknowledgment of segment `p`. The
segment carries an ACK ("if the ACK bit is off, drop the segment"). With
RFC 5961's ACK mitigation on, the ACK is at least SND.UNA - MAX.SND.WND. In
SYN-RECEIVED it acknowledges our SYN (SND.UNA < SEG.ACK). It acknowledges
nothing beyond SND.NXT. A duplicate ACK passes: TCP ignores the ACK and
processes the rest of the segment. -/
def ackAccepts (t : TcpSpec.Tcb) (p : TcpSpec.Segment) : Bool :=
  p.ack.any fun a =>
    TcpProtoSpec.ackAction t.ackMitigation (t.state == .synReceived)
      (TcpSpec.wireSeq t.sndUna) (TcpSpec.wireSeq t.sndNext) t.maxWindow a == .process

/-- RFC 8684 §3 ("standard TCP validity checks (e.g., ensuring the sequence
number and acknowledgment number are within the window) MUST be undertaken
before processing any MPTCP signals, as described in [RFC5961]"), RFC 9293
§3.10.7.4, RFC 5961 §3 to §5, RFC 7323 §5.3 and §2.4: TCP in a synchronized
state takes segment `p` past its checks. The segment is not dropped for a
missing or stale timestamp. A RST is exact (an in-window RST that is not
exact only gets a challenge ACK). Any other segment passes the sequence
checks (`SynchronizedSeqAccepts`) and its acknowledgment is taken
(`ackAccepts`). These are exactly the segments `TcpSpec.receiveSynchronized`
processes (by `receiveReset`, or `receiveAccepted` up to `completeAck`)
rather than drops: `receiveSynchronized_accepted` and
`receiveSynchronized_dropped` prove it. -/
def SynchronizedAccepts (t : TcpSpec.Tcb) (p : TcpSpec.Segment) : Prop :=
  TcpSpec.missingTimestamp t p = false ∧ TcpSpec.pawsReject t p = false ∧
  if p.rst = true then TcpSpec.liftSeq t.rcvNext p.seq = t.rcvNext
  else SynchronizedSeqAccepts t p ∧ ackAccepts t p = true

/-- RFC 9293 §3.10.7, RFC 6191 §2 and RFC 5961: TCP state `t` (as
`TcpSpec.receiveSegment` sees it, with choice `c` and the event's `iss`)
takes segment `p` past its checks. A SYN without RST or ACK in TIME-WAIT
passes when `TcpSpec.canReopen` allows it (RFC 6191 §2, SHLD-4). A listener takes a SYN without RST or ACK
(§3.10.7.2). In SYN-SENT an acceptable ACK is required; then a RST with
an ACK resets (its ACK acknowledges our SYN; RCV.NXT is not known yet, so
its sequence number is not checked), and a SYN passes when its ACK, if any,
acknowledges our SYN (§3.10.7.3). A synchronized state passes what
`SynchronizedAccepts` passes. A closed or pending socket takes nothing
(§3.10.7.1); it answers with a RST. `receiveSegment_dropped` proves that TCP
changes no state that holds the segment's content for any other segment. -/
def SegmentAccepts (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (iss : Int) :
    Prop :=
  if t.state = .timeWait ∧ p.syn = true ∧ p.rst = false ∧ p.ack.isNone = true then
    TcpSpec.canReopen t p iss = true
  else match t.state with
  | .closed | .pending => False
  | .listen => p.rst = false ∧ p.ack = none ∧ p.syn = true
  | .synSent =>
    (p.ack.map (TcpSpec.liftSeq t.sndUna)).any (fun a => decide (a ≤ t.iss ∨ t.sndNext < a)) = false ∧
    if p.rst = true then
      (p.ack.map (TcpSpec.liftSeq t.sndUna)).isSome = true
    else p.syn = true ∧ ∀ a ∈ p.ack.map (TcpSpec.liftSeq t.sndUna), t.sndUna < a
  | _ => SynchronizedAccepts t p

/-- RFC 8684 §3, §3.3.5 and RFC 9293 §3.9.2, §3.10.7: TCP's verdict on the
segment TCP event `e` brings in, at `time`, on the state `t` the host keeps
for the socket: TCP accepts it. Checksums and malformed headers are below TCP:
a segment with either never becomes a `TcpSpec.Arrival`. TCP's own step runs
on `TcpSpec.advance t time`; during quiet time (RFC 9293 §3.4.3) it takes no
segment. A SYN on a closed socket (`request`) is accepted when TCP retains it.
A segment on a connection (`segment`) is accepted when its envelope is valid
(§3.9.2.3) and `SegmentAccepts` holds. TCP's routing bookkeeping before
`receiveSegment` changes no field `SegmentAccepts` reads
(`segmentAccepts_routed`). An event that brings in no segment is accepted for
none. -/
def TcpAccepts (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (time : TcpSpec.Tick) (e : TcpSpec.Event) : Prop :=
  TcpSpec.quietBlocked (TcpSpec.advance t time) e = false ∧
  match e with
  | .request a _ => (TcpSpec.advance t time).state = .closed ∧ TcpSpec.validEnvelope a = true ∧
      a.segment.syn = true ∧ a.segment.rst = false ∧ a.segment.ack = none
  | .segment a iss => TcpSpec.validEnvelope a = true ∧
      SegmentAccepts (TcpSpec.advance t time) c a.segment iss
  | _ => False


/-- The segment TCP event `e` brings in, when TCP accepts it (`TcpAccepts`).
Only such a segment reaches the engine (RFC 8684 §3). -/
noncomputable def acceptedArrival (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (time : TcpSpec.Tick)
    (e : TcpSpec.Event) : Option TcpSpec.Segment :=
  open Classical in if TcpAccepts t c time e then arrivalOf e else none

/-- RFC 8684 sections 3 and 4: complete an accepted signaling duplicate
ACK without invoking TCP's duplicate-ACK recovery effects. The ACK still
updates the window and SACK scoreboard and honors an explicit ECN signal.
The ordinary receive, FIN and acknowledgment primitives remain TCP's. -/
def completeSignalingAck (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (ack : Int) : TcpSpec.Tcb × List TcpSpec.Effect × Bool :=
  let started := TcpSpec.ackStart t c ack
  let accounted := TcpSpec.ackAdvance started c p ack
  let advanced := TcpSpec.reactEcn started { accounted with congestion := started.congestion } p
  let u := TcpSpec.ackFin started ack (TcpSpec.ackWindow started p ack advanced)
  let effects := [TcpSpec.Effect.pathAck (TcpSpec.wireSeq ack)] ++
    (if u.state = .closed then [.closed] else [])
  let retained := TcpSpec.retainedData t ack u
  let v := TcpSpec.receiveData retained.1 p
  let w := TcpSpec.acknowledge v.1 c (retained.2.2.join v.2.2)
  (w.1, effects ++ retained.2.1 ++ v.2.1 ++ w.2,
    decide (t.sndUna ≤ ack ∧ ack ≤ t.sndNext ∧
      (u.sndUna + (u.sndWindow : Int) < u.sndNext ∨ u.sndWindow = 0)))

/-- The signaling exception is applied only after TCP's complete validity
checks and only to a duplicate ACK. New acknowledgments, data, SYNs, FINs
and resets retain TCP's ordinary processing. -/
noncomputable def signalingStep? (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (time : TcpSpec.Tick)
    (e : TcpSpec.Event) : Option (TcpSpec.Tcb × List TcpSpec.Effect) :=
  open Classical in
  match e with
  | .segment a _ =>
    let t0 := TcpSpec.advance t time
    let routed := if !t0.routeFromUser && (a.returnRoute.isSome || t0.state == .listen) then
      { t0 with sourceRoute := a.returnRoute } else t0
    let routed := TcpSpec.updatePath routed routed.pathMtu
    let p := a.segment
    let ack := TcpSpec.liftSeq routed.sndUna (p.ack.getD (TcpSpec.wireSeq routed.sndUna))
    if TcpAccepts t c time e ∧ p.rst = false ∧ p.ack.isSome = true ∧
        TcpSpec.isDuplicateAck routed p ack = true ∧
        congestionOptionsEligible (optionsOf (tcpFlags p) (rawOptions p)) = false then
      let recent := TcpSpec.updateRecent routed p
      let u := if routed.ecnActive && !p.syn then
        { recent with echoCe := (a.ce && !p.data.isEmpty && decide (TcpSpec.acceptable routed p)) ||
          (routed.echoCe && !p.header.flags.cwr) } else recent
      let r := completeSignalingAck u c p ack
      let log := if p.windowScale.any (fun n => 14 < n) then
        [TcpSpec.Effect.scaleClamped (p.windowScale.getD 0)] else []
      let r := TcpSpec.holdAcks a.more
        ({ r.1 with lastReceived := t0.now, keepProbes := 0, keepAt := none }, log ++ r.2.1, r.2.2)
      some (TcpSpec.finalize t0 c r.2.2 r.1 r.2.1)
    else none
  | _ => none

/-- RFC 6824 section 3.1 and RFC 8684 sections 3 and 4: ignored segments
have no effects; signaling duplicate ACKs bypass congestion-loss accounting
before any fast recovery effects; all other events use TCP's step. -/
noncomputable def tcpStepWith (t : TcpSpec.Tcb) (ch : TcpSpec.Choice) (time : TcpSpec.Tick)
    (e : TcpSpec.Event) : TcpSpec.Tcb × List TcpSpec.Effect :=
  open Classical in if EventIgnored e then (t, []) else
    match signalingStep? t ch time e with
    | some result => result
    | none => TcpSpec.step t ch time e

/-- The ordinary TCP transition is retained outside the two MPTCP exceptions. -/
theorem tcpStepWith_ordinary (t : TcpSpec.Tcb) (ch : TcpSpec.Choice) (time : TcpSpec.Tick)
    (e : TcpSpec.Event) (ignored : ¬ EventIgnored e)
    (ordinary : signalingStep? t ch time e = none) :
    tcpStepWith t ch time e = TcpSpec.step t ch time e := by
  simp only [tcpStepWith, ite_eq_right_of_eq_false _ _ (eq_false ignored), ordinary]

/-- `SegmentAccepts` reads no field that TCP's routing bookkeeping before
`receiveSegment` changes (`TcpSpec.stepCore`, `segment` case). -/
theorem segmentAccepts_routed (t : TcpSpec.Tcb) (route : Option (List Nat)) (mtu : Nat)
    (c : TcpSpec.Choice) (p : TcpSpec.Segment) (iss : Int) :
    SegmentAccepts (TcpSpec.updatePath { t with sourceRoute := route } mtu) c p iss ↔
      SegmentAccepts t c p iss := Iff.rfl

/-- TCP state `u` is `t` with only its timestamp record and ECN echo changed. -/
def Refreshed (u t : TcpSpec.Tcb) : Prop :=
  ∃ ts lp e, u = { t with tsRecent := ts, lastPeerTimestamp := lp, echoCe := e }

/-- The state `TcpSpec.receiveSynchronized` hands to `receiveAccepted` is
TCP's state with its timestamp record (`updateRecent`) and ECN echo updated. -/
theorem refreshed_input (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (b X : Bool) :
    Refreshed (if b = true then { TcpSpec.updateRecent t p with echoCe := X }
      else TcpSpec.updateRecent t p) t := by
  have hr : ∃ ts lp, TcpSpec.updateRecent t p =
      { t with tsRecent := ts, lastPeerTimestamp := lp } := by
    unfold TcpSpec.updateRecent
    split
    · split
      · exact ⟨_, _, rfl⟩
      · split
        · exact ⟨t.tsRecent, _, rfl⟩
        · exact ⟨t.tsRecent, t.lastPeerTimestamp, rfl⟩
    · exact ⟨t.tsRecent, t.lastPeerTimestamp, rfl⟩
  obtain ⟨ts, lp, hu⟩ := hr
  rw [hu]
  split
  · exact ⟨ts, lp, X, rfl⟩
  · exact ⟨ts, lp, t.echoCe, rfl⟩

theorem trimSyn_ack (t : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    (TcpSpec.trimSyn t p).ack = p.ack := by
  unfold TcpSpec.trimSyn
  split <;> rfl

/-- RFC 9293 §3.10.7.4 fifth step: on a refreshed state, an acknowledgment
`ackAccepts` takes goes on to `completeAck`. -/
theorem receiveAccepted_taken (t u : TcpSpec.Tcb) (c : TcpSpec.Choice) (q : TcpSpec.Segment)
    (hu : Refreshed u t) (h : ackAccepts t q = true) :
    ∃ a, q.ack = some a ∧
      TcpSpec.receiveAccepted u c q = TcpSpec.completeAck u c q (TcpSpec.liftSeq t.sndUna a) := by
  obtain ⟨ts, lp, e, rfl⟩ := hu
  unfold ackAccepts at h
  cases hq : q.ack with
  | none => simp [hq] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simp only [hq, Option.any_some, beq_iff_eq] at h
    simp [TcpSpec.receiveAccepted, hq, h]

/-- RFC 9293 §3.10.7.4 fifth step and RFC 5961 §5: on a refreshed state, an
acknowledgment `ackAccepts` does not take drops the segment: TCP keeps the
state, and sends nothing, an ACK, or a reset. -/
theorem receiveAccepted_dropped (t u : TcpSpec.Tcb) (c : TcpSpec.Choice) (q : TcpSpec.Segment)
    (hu : Refreshed u t) (h : ackAccepts t q = false) :
    TcpSpec.receiveAccepted u c q = (u, [], false) ∨
    TcpSpec.receiveAccepted u c q = (u, [TcpSpec.acknowledgment u], false) ∨
    TcpSpec.receiveAccepted u c q = (u, TcpSpec.resetReply q, false) := by
  obtain ⟨ts, lp, e, rfl⟩ := hu
  unfold ackAccepts at h
  unfold TcpSpec.receiveAccepted
  cases hq : q.ack with
  | none => exact .inl rfl
  | some a =>
    rcases TcpSpec.ackAction_cases t.ackMitigation (t.state == .synReceived)
      (TcpSpec.wireSeq t.sndUna) (TcpSpec.wireSeq t.sndNext) t.maxWindow a with ha | ha | ha
    · simp [hq, ha] at h
    · exact .inr (.inl (by simp [ha]))
    · exact .inr (.inr (by simp [ha]))

/-- RFC 9293 §3.10.7.4 first to fourth steps: a segment without RST that
passes the timestamp and sequence checks goes on to `receiveAccepted`, on
TCP's state with its timestamp record and ECN echo refreshed. -/
theorem receiveSynchronized_seq (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (ce : Bool) (hm : TcpSpec.missingTimestamp t p = false) (hp : TcpSpec.pawsReject t p = false)
    (hrst : p.rst = false) (hseq : SynchronizedSeqAccepts t p) :
    ∃ u, Refreshed u t ∧
      TcpSpec.receiveSynchronized t c p ce = TcpSpec.receiveAccepted u c (TcpSpec.trimSyn t p) := by
  obtain ⟨hs, htw, hacc, hsw⟩ := hseq
  unfold TcpSpec.receiveSynchronized
  simp only [hm, hp, hrst, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(p.syn = true ∧
      ¬(t.state = .synReceived ∧ t.passive = true)) from fun h1 => absurd (hs h1.1) h1.2)),
    ite_eq_right_of_eq_false _ _ (eq_false htw),
    ite_eq_right_of_eq_false _ _ (eq_false (show ¬(¬TcpSpec.acceptable t p ∧ ¬(t.rcvWindow = 0 ∧
      TcpSpec.liftSeq t.rcvNext p.seq = t.rcvNext ∧ p.syn = false ∧
        (p.ack.isSome = true ∨ p.urgent.isSome = true))) from fun h3 => hacc.elim h3.1 h3.2)),
    ite_eq_right_of_eq_false _ _ (eq_false hsw)]
  exact ⟨_, refreshed_input t p _ _, rfl⟩

/-- RFC 9293 §3.10.7.4: a segment `SynchronizedAccepts` passes is processed:
a RST resets the connection (`receiveReset`), any other segment carries an
ACK and goes on to `completeAck` (the ACK, urgent, text and FIN steps). -/
theorem receiveSynchronized_accepted (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (ce : Bool) (h : SynchronizedAccepts t p) :
    (p.rst = true ∧ TcpSpec.receiveSynchronized t c p ce = TcpSpec.quiet (TcpSpec.receiveReset t)) ∨
    (p.rst = false ∧ ∃ u a, p.ack = some a ∧ TcpSpec.receiveSynchronized t c p ce =
      TcpSpec.completeAck u c (TcpSpec.trimSyn t p) (TcpSpec.liftSeq t.sndUna a)) := by
  obtain ⟨hm, hp, hr⟩ := h
  cases hrst : p.rst
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨hseq, hack⟩ := hr
    refine .inr ⟨rfl, ?_⟩
    obtain ⟨u, hu, he⟩ := receiveSynchronized_seq t c p ce hm hp hrst hseq
    have hack' : ackAccepts t (TcpSpec.trimSyn t p) = true := by
      unfold ackAccepts at hack ⊢; rw [trimSyn_ack]; exact hack
    obtain ⟨a, ha, hres⟩ := receiveAccepted_taken t u c _ hu hack'
    exact ⟨u, a, (trimSyn_ack t p).symm.trans ha, he.trans hres⟩
  · simp only [hrst, ↓reduceIte] at hr
    refine .inl ⟨rfl, ?_⟩
    unfold TcpSpec.receiveSynchronized
    simp [hm, hp, hr, hrst]

/-- RFC 9293 §3.10.7.4: a segment `SynchronizedAccepts` does not pass is
dropped. TCP keeps its state, or only refreshes its timestamp record and ECN
echo, sends an ACK, a challenge ACK or a reset, returns a passive SYN-RECEIVED
to LISTEN, or re-ACKs a retransmitted FIN in TIME-WAIT (restarting its timer);
in no case does it process the segment's acknowledgment, text or FIN. -/
theorem receiveSynchronized_dropped (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (ce : Bool) (h : ¬ SynchronizedAccepts t p) :
    TcpSpec.receiveSynchronized t c p ce = (t, [], false) ∨
    TcpSpec.receiveSynchronized t c p ce = (t, [TcpSpec.acknowledgment t], false) ∨
    TcpSpec.receiveSynchronized t c p ce = TcpSpec.quiet (TcpSpec.challenge t) ∨
    TcpSpec.receiveSynchronized t c p ce = (TcpSpec.returnToListen t, [], false) ∨
    TcpSpec.receiveSynchronized t c p ce =
      (TcpSpec.enterTimeWait (TcpSpec.updateRecent t p),
        [TcpSpec.acknowledgment (TcpSpec.enterTimeWait (TcpSpec.updateRecent t p))], false) ∨
    ∃ u, Refreshed u t ∧
      (TcpSpec.receiveSynchronized t c p ce = (u, [], false) ∨
        TcpSpec.receiveSynchronized t c p ce = (u, [TcpSpec.acknowledgment u], false) ∨
        TcpSpec.receiveSynchronized t c p ce = (u, TcpSpec.resetReply (TcpSpec.trimSyn t p), false)) := by
  unfold SynchronizedAccepts at h
  unfold TcpSpec.receiveSynchronized
  by_cases hm : TcpSpec.missingTimestamp t p = true
  · simp [hm]
  by_cases hp : TcpSpec.pawsReject t p = true
  · simp [hm, hp]
  simp only [Bool.not_eq_true] at hm hp
  simp only [hm, hp, Bool.false_eq_true, ↓reduceIte, true_and] at h ⊢
  cases hrst : p.rst
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split
    · exact .inr (.inr (.inl rfl))
    next hs =>
    split
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    next htw =>
    split
    · exact .inr (.inl rfl)
    next hacc =>
    split
    · exact .inr (.inr (.inr (.inl rfl)))
    next hsw =>
    have hseq : SynchronizedSeqAccepts t p := by
      refine ⟨fun hsyn => ?_, htw, ?_, hsw⟩
      · exact Classical.byContradiction fun hn => hs ⟨hsyn, hn⟩
      · exact Classical.byContradiction fun hn => hacc ⟨fun ha => hn (.inl ha), fun hb => hn (.inr hb)⟩
    have hack : ackAccepts t (TcpSpec.trimSyn t p) = false := by
      have : ackAccepts t p = false := by
        cases hk : ackAccepts t p
        · rfl
        · exact absurd ⟨hseq, hk⟩ h
      unfold ackAccepts at this ⊢; rw [trimSyn_ack]; exact this
    refine .inr (.inr (.inr (.inr (.inr ⟨_, ?_, receiveAccepted_dropped t _ c _ ?_ hack⟩))))
    · exact refreshed_input t p _ _
    · exact refreshed_input t p _ _
  · simp only [hrst, ↓reduceIte] at h ⊢
    split
    · next he => exact absurd he h
    split
    · exact .inr (.inr (.inl rfl))
    · exact .inl rfl

/-- RFC 9293 §3.10.7: for a segment `SegmentAccepts` does not pass, TCP's
state afterwards is its state before, the challenge-ACK throttle's update of
it, LISTEN again, TIME-WAIT restarted, or its state before with only the
timestamp record and ECN echo refreshed. TCP takes none of the segment's
acknowledgment, text or FIN. -/
theorem receiveSegment_dropped (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (iss : Int) (ce : Bool) (h : ¬ SegmentAccepts t c p iss) :
    (TcpSpec.receiveSegment t c p iss ce).1 = t ∨
    (TcpSpec.receiveSegment t c p iss ce).1 = (TcpSpec.challenge t).1 ∨
    (TcpSpec.receiveSegment t c p iss ce).1 = TcpSpec.returnToListen t ∨
    (TcpSpec.receiveSegment t c p iss ce).1 = TcpSpec.enterTimeWait (TcpSpec.updateRecent t p) ∨
    Refreshed (TcpSpec.receiveSegment t c p iss ce).1 t := by
  have sync : ¬ SynchronizedAccepts t p →
      (TcpSpec.receiveSynchronized t c p ce).1 = t ∨
      (TcpSpec.receiveSynchronized t c p ce).1 = (TcpSpec.challenge t).1 ∨
      (TcpSpec.receiveSynchronized t c p ce).1 = TcpSpec.returnToListen t ∨
      (TcpSpec.receiveSynchronized t c p ce).1 =
        TcpSpec.enterTimeWait (TcpSpec.updateRecent t p) ∨
      Refreshed (TcpSpec.receiveSynchronized t c p ce).1 t := by
    intro hs
    rcases receiveSynchronized_dropped t c p ce hs with hr | hr | hr | hr | hr | ⟨u, hu, hr⟩
    all_goals first
      | simp [hr, TcpSpec.quiet]
      | (right; right; right; right; rcases hr with hr | hr | hr <;> simpa [hr] using hu)
  unfold SegmentAccepts at h
  unfold TcpSpec.receiveSegment
  by_cases hre : t.state = .timeWait ∧ p.syn = true ∧ p.rst = false ∧ p.ack.isNone = true
  · rw [ite_eq_left hre] at h ⊢
    rw [ite_eq_right h]
    exact .inl rfl
  rw [ite_eq_right hre] at h ⊢
  cases hst : t.state <;> simp only [hst] at h ⊢ <;>
    try (first | exact sync h | exact .inl trivial | exact .inl rfl)
  · -- LISTEN
    split
    · exact .inl rfl
    next hr =>
    split
    · exact .inl rfl
    next ha =>
    split
    · next hs =>
      refine absurd ⟨by simpa using hr, ?_, hs⟩ h
      cases hx : p.ack <;> simp_all
    · exact .inl rfl
  · -- SYN-SENT
    split
    · exact .inl rfl
    next hany =>
    split
    · next hr =>
      split
      · next hx => exact absurd ⟨by simpa using hany, by simp only [hr, ↓reduceIte]; exact hx⟩ h
      · exact .inl rfl
    next hr =>
    split
    · next hs =>
      split
      · next hn => exact absurd ⟨by simpa using hany, by simp [hr, hs, hn]⟩ h
      · next a hsome =>
        split
        · next hlt => exact absurd ⟨by simpa using hany, by simp [hr, hs, hsome, hlt]⟩ h
        · exact .inl rfl
    · exact .inl rfl

/-- RFC 8684 §3.1 ("If at any point in the handshake either party thinks the
MPTCP negotiation is compromised -- for example, by a middlebox corrupting
the TCP options or by unexpected ACK numbers being present -- the host MUST
stop using MPTCP"), RFC 9293 §3.10.7.3 and §3.10.7.4: TCP in state `t`
rejects the acknowledgment of segment `p` during its handshake and answers
with a reset (`TcpSpec.resetReply`). In SYN-SENT the segment carries no RST
and its ACK is at or below ISS or beyond SND.NXT ("If SEG.ACK =< ISS or
SEG.ACK > SND.NXT, send a reset (unless the RST bit is set, if so drop the
segment and return)": a RST with such an ACK is dropped silently, and an
off-path sender could forge it, so it is no sign of a compromised
handshake). In SYN-RECEIVED the segment passes TCP's checks before the
acknowledgment (`SynchronizedSeqAccepts`, without RST) and RFC 5961's ACK
mitigation, and its ACK is outside SND.UNA < SEG.ACK =< SND.NXT.
`receiveSegment_handshakeAck` proves that TCP sends the reset, keeps its
state and does not accept the segment. -/
def HandshakeAckRejected (t : TcpSpec.Tcb) (p : TcpSpec.Segment) : Prop :=
  match t.state with
  | .synSent => p.rst = false ∧
    (p.ack.map (TcpSpec.liftSeq t.sndUna)).any (fun a => decide (a ≤ t.iss ∨ t.sndNext < a)) = true
  | .synReceived =>
    TcpSpec.missingTimestamp t p = false ∧ TcpSpec.pawsReject t p = false ∧ p.rst = false ∧
    SynchronizedSeqAccepts t p ∧
    p.ack.any (fun a => TcpProtoSpec.ackAction t.ackMitigation (t.state == .synReceived)
      (TcpSpec.wireSeq t.sndUna) (TcpSpec.wireSeq t.sndNext) t.maxWindow a == .replyRst) = true
  | _ => False

/-- RFC 9293 §3.10.7.4 fifth step: in SYN-RECEIVED, on a refreshed state, an
ACK past the mitigation check and outside SND.UNA < SEG.ACK =< SND.NXT gets
`<SEQ=SEG.ACK><CTL=RST>` and the segment is dropped. -/
theorem receiveAccepted_reset (t u : TcpSpec.Tcb) (c : TcpSpec.Choice) (q : TcpSpec.Segment)
    (hu : Refreshed u t) (_hst : t.state = .synReceived)
    (h : q.ack.any (fun a => TcpProtoSpec.ackAction t.ackMitigation (t.state == .synReceived)
      (TcpSpec.wireSeq t.sndUna) (TcpSpec.wireSeq t.sndNext) t.maxWindow a == .replyRst) = true) :
    TcpSpec.receiveAccepted u c q = (u, TcpSpec.resetReply q, false) := by
  obtain ⟨ts, lp, e, rfl⟩ := hu
  unfold TcpSpec.receiveAccepted
  cases hq : q.ack with
  | none => simp [hq] at h
  | some a =>
    simp only [hq, Option.any_some, beq_iff_eq] at h
    simp [h]

/-- RFC 9293 §3.10.7.3 and §3.10.7.4: a segment whose handshake ACK TCP
rejects (`HandshakeAckRejected`) is not accepted (`SegmentAccepts` fails). TCP
answers it with a reset and keeps its state: in SYN-SENT exactly, and in
SYN-RECEIVED up to its timestamp record and ECN echo. -/
theorem receiveSegment_handshakeAck (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (iss : Int) (ce : Bool) (h : HandshakeAckRejected t p) :
    ¬ SegmentAccepts t c p iss ∧
    (TcpSpec.receiveSegment t c p iss ce = (t, TcpSpec.resetReply p, false) ∨
      ∃ u, Refreshed u t ∧ TcpSpec.receiveSegment t c p iss ce =
        (u, TcpSpec.resetReply (TcpSpec.trimSyn t p), false)) := by
  unfold HandshakeAckRejected at h
  cases hst : t.state <;> simp only [hst] at h
  · -- SYN-SENT
    obtain ⟨-, h⟩ := h
    have hre : ¬ (t.state = .timeWait ∧ p.syn = true ∧ p.rst = false ∧ p.ack.isNone = true) := by
      rw [hst]; simp
    refine ⟨fun ha => ?_, .inl ?_⟩
    · unfold SegmentAccepts at ha
      rw [ite_eq_right hre, hst] at ha
      rw [ha.1] at h
      cases h
    · unfold TcpSpec.receiveSegment
      rw [ite_eq_right hre, hst]
      simp only [h, ↓reduceIte]
      rfl
  · -- SYN-RECEIVED
    obtain ⟨hm, hp, hrst, hseq, ha⟩ := h
    have hre : ¬ (t.state = .timeWait ∧ p.syn = true ∧ p.rst = false ∧ p.ack.isNone = true) := by
      rw [hst]; simp
    refine ⟨fun hacc => ?_, .inr ?_⟩
    · unfold SegmentAccepts at hacc
      rw [ite_eq_right hre, hst] at hacc
      obtain ⟨-, -, hx⟩ := hacc
      simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hx
      have hk := hx.2
      unfold ackAccepts at hk
      cases hq : p.ack with
      | none => simp [hq] at ha
      | some a =>
        simp only [hq, Option.any_some, beq_iff_eq] at ha hk
        rw [hst, ha] at hk
        cases hk
    · have hsync : TcpSpec.receiveSegment t c p iss ce = TcpSpec.receiveSynchronized t c p ce := by
        unfold TcpSpec.receiveSegment
        rw [ite_eq_right hre, hst]
      obtain ⟨u, hu, he⟩ := receiveSynchronized_seq t c p ce hm hp hrst hseq
      refine ⟨u, hu, ?_⟩
      rw [hsync, he]
      refine receiveAccepted_reset t u c _ hu hst ?_
      rw [trimSyn_ack]
      simpa only [hst] using ha

/-- RFC 8684 §3.1 and RFC 9293 §3.10.7.3, §3.10.7.4: the acknowledged
position, relative to ISS, of the segment TCP event `e` brings in at `time`,
on the state `t` the host keeps, when TCP takes the segment up (not in quiet
time, with a valid envelope) and rejects its acknowledgment during the
handshake (`HandshakeAckRejected`). TCP's step runs on `TcpSpec.advance t
time`, as in `TcpAccepts`. -/
noncomputable def handshakeAckOf (t : TcpSpec.Tcb) (time : TcpSpec.Tick) (e : TcpSpec.Event) : Option Nat :=
  open Classical in
  match e with
  | .segment a _ =>
    if TcpSpec.quietBlocked (TcpSpec.advance t time) e = false ∧ TcpSpec.validEnvelope a = true ∧
        HandshakeAckRejected (TcpSpec.advance t time) a.segment then
      a.segment.ack.map fun x =>
        (TcpSpec.liftSeq (TcpSpec.advance t time).sndUna x - (TcpSpec.advance t time).iss).toNat
    else none
  | _ => none

/-- A segment whose handshake ACK TCP rejects is not an accepted arrival: it
never reaches the engine as a `packet`. -/
theorem acceptedArrival_handshakeAck (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (time : TcpSpec.Tick)
    (e : TcpSpec.Event) (h : handshakeAckOf t time e ≠ none) : acceptedArrival t c time e = none := by
  unfold handshakeAckOf at h
  unfold acceptedArrival
  split at h
  · next a iss =>
    split at h
    · next hr =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      rintro ⟨-, -, hs⟩
      exact (receiveSegment_handshakeAck _ c a.segment iss false hr.2.2).1 hs
    · exact absurd rfl h
  · exact absurd rfl h
/-- RFC 8684 §3 and RFC 9293 §3.1: `opts` are the TCP options to send `r`
with. Each engine option is written by the codec for the segment's flags
(`Encodes`), in order, as a kind-30 TCP option. TCP takes the `Segment`'s
other fields as requests: it writes the header sequence and acknowledgment
numbers, scales the window, adds its own options and admits the segment
under congestion control. -/
def SendWire (r : Segment) (opts : List TcpSpec.TcpOption) : Prop :=
  ∃ wire : List Bytes, wire.length = r.options.length ∧
    (∀ p ∈ (r.options.map toWire).zip wire, Encodes (flagsOf r) p.1 p.2) ∧
    opts = wire.map tcpOptionOf

/-- RFC 8684 §3, §3.3.4 and §3.3.5: the `tcpProgress` input after TCP
processed an event on subflow `sub`, read from TCP's state `after`. It holds
the acknowledged and next expected relative positions and the scaled send
window. -/
def progressOf (sub : Subflow TcpSpec.Tcb) (after : TcpSpec.Tcb) : TcpProgress :=
  { acknowledged := (after.sndUna - after.iss).toNat,
    receiveNext := (after.rcvNext - sub.irs).toNat,
    sendWindow := after.sndWindow }

/-! ### Around: the host -/

/-- An incarnation that holds a negotiated or in-progress MPTCP key. -/
def isKeyed (s : State) : Bool := s.keyReserved

/-- TCP tuple routing also covers connections that fell back to plain TCP. -/
def isConnected (s : State) : Bool := s.phase != .closed && s.phase != .listen

/-- The incarnations that hold a key. -/
def keyed (conns : List State) : List State := conns.filter isKeyed

/-- RFC 8684 §3.1: the keys a newly installed local key must not reuse. -/
def liveKeysOf (conns : List State) : List UInt64 := (keyed conns).map (·.localKey)

/-- RFC 8684 §3.2: the keys a JOIN SYN is checked against. This host is B. -/
def joinKeysOf (s : State) : JoinKeys := { keyA := s.peerKey, keyB := s.localKey }

/-- RFC 8684 §3.2: the subflow's five-tuple. -/
def subflowTupleOf (t : Tuple) : SubflowTuple :=
  { localAddress := t.localEnd.address, remoteAddress := t.remoteEnd.address,
    localPort := t.localEnd.port, remotePort := t.remoteEnd.port }

/-- RFC 8684 §3.2: each subflow of a keyed incarnation that has not failed or
closed, bound to the incarnation's local token. This includes subflows whose
MP_JOIN is not yet authenticated (`joinSent`, `joinReceived`,
`preEstablished`): the third ACK of a JOIN, which carries HMAC-A, arrives on
such a subflow and must reach its incarnation. `EstablishedDemultiplexed`
describes `bindings` as the authenticated, live subflows; the unit report
records this as a DISAGREEMENT. -/
def bindingsOf (conns : List State) : List (SubflowTuple × UInt32) :=
  (conns.filter isConnected).flatMap fun s =>
    (s.paths.filter fun p => p.phase != .failed && p.phase != .closed).map
      fun p => (subflowTupleOf p.tuple, token s.localKey)

/-- RFC 8684 §3.2 and RFC 9293 §3.4: each subflow tuple is bound to at most
one token. TCP keeps at most one connection per socket pair, so two live
subflows never share a tuple; when a tuple is bound to two tokens no choice
of incarnation meets `EstablishedDemultiplexed`, and `routeEstablished`
asks for routing only where this holds. -/
def BoundOnce (bindings : List (SubflowTuple × UInt32)) : Prop :=
  ∀ f t u, (f, t) ∈ bindings → (f, u) ∈ bindings → t = u

/-- RFC 8684 §3.2: the engine path of the subflow with tuple `t` in
incarnation `s`. It is the path that has the tuple, or a new path id when the
incarnation has none yet (the SYN that opens the connection, which `routeOpen`
sends to a listening incarnation, or a JOIN SYN). A new id is above every id
the incarnation has used (`State.nextPath`), retired paths included. -/
def pathFor (s : State) (t : Tuple) : Nat :=
  match s.paths.find? (fun p => decide (p.tuple = t)) with
  | some p => p.id
  | none => Admission.advance s.nextPath ((s.paths.map (·.id)).foldr max 0)

theorem pathFor_fresh_ge_next (s : State) (t : Tuple)
    (fresh : s.paths.find? (fun p => decide (p.tuple = t)) = none) :
    s.nextPath ≤ pathFor s t := by
  rw [pathFor, fresh]
  exact Admission.le_advance ..

/-- The index of the first element that `p` accepts. -/
def firstIdx {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | a :: l => if p a then some 0 else (firstIdx p l).map (· + 1)

theorem firstIdx_some {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i : Nat}, firstIdx p l = some i → ∃ a, l[i]? = some a ∧ p a = true
  | [], _, h => by simp [firstIdx] at h
  | a :: l, i, h => by
    unfold firstIdx at h
    split at h
    · next ha => cases h; exact ⟨a, rfl, ha⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b, hb, hp⟩ := firstIdx_some hj
      exact ⟨b, by simpa using hb, hp⟩

theorem firstIdx_none {α : Type} {p : α → Bool} :
    ∀ {l : List α}, firstIdx p l = none → ∀ a ∈ l, p a = false
  | [], _, _, ha => by simp at ha
  | b :: l, h, a, ha => by
    unfold firstIdx at h
    split at h
    · cases h
    · next hb =>
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa using hb
      · exact firstIdx_none (by simpa using h) a ha

/-- RFC 8684 §3.2: the token a JOIN SYN names, or `none` for any other
segment. -/
def joinSynToken? (r : Segment) : Option UInt32 :=
  if r.syn && !r.ack then
    match joinOption? r with
    | some (.joinSyn _ _ tok _) => some tok
    | _ => none
  else none

theorem joinSynToken?_eq {r : Segment} {b : Bool} {id : UInt8} {tok nonce : UInt32}
    (hs : r.syn = true) (ha : r.ack = false)
    (hj : joinOption? r = some (MptcpEngine.MptcpOption.joinSyn b id tok nonce)) :
    joinSynToken? r = some tok := by
  simp [joinSynToken?, hs, ha, hj]

/-- RFC 8684 §3.1: a SYN without ACK and without MP_JOIN, which opens a
connection. -/
def isOpeningSyn (r : Segment) : Bool := r.syn && !r.ack && (joinSynToken? r).isNone

/-- RFC 8684 §3.2: some subflow tuple binding has flow `f`. -/
def Bound (bindings : List (SubflowTuple × UInt32)) (f : SubflowTuple) : Prop :=
  ∃ tok, (f, tok) ∈ bindings

/-- RFC 8684 §3.1 and RFC 9293 §3.4: incarnation `s` listens and holds the
path with tuple `t`: it took a SYN on `t` and waits for a key that collides
with no live one (`receiveSyn`, `pendingSyn`). -/
def listensFor (s : State) (t : Tuple) : Bool :=
  s.phase == .listen && s.paths.any fun p => p.tuple == t

/-- RFC 8684 §3.1: incarnation `s` listens and has taken no SYN. -/
def listensFresh (s : State) : Bool := s.phase == .listen && s.paths.isEmpty

/-- RFC 8684 §3.1 and RFC 9293 §3.4 and §3.10.7.2: the incarnation an
opening SYN on tuple `t`, whose subflow is not bound, goes to. A listening
incarnation that already holds `t` takes it (a retransmitted SYN). Otherwise
any listening incarnation that has taken no SYN takes it, and there is none
only when no incarnation listens. -/
def ListenRouted (states : List State) (t : Tuple) : Option State → Prop
  | some s => s ∈ states ∧
      (listensFor s t = true ∨ (listensFresh s = true ∧ ∀ s' ∈ states, listensFor s' t = false))
  | none => ∀ s ∈ states, listensFor s t = false ∧ listensFresh s = false

/-- RFC 9293 §3.4 and RFC 8684 §3.2: one TCP socket below the host, for one
subflow: the subflow's tuple, TCP's state for it, and its initial receive
sequence number (`Subflow.irs`) while TCP has a receive sequence (`irsAfter`,
`keptIrs`). TCP's state is the implementation's own (`τ`, read through
`Parts.tcpView`). -/
structure Socket (τ : Type) where
  tuple : Tuple
  tcb : τ
  irs : Option Int := none

/-- RFC 8684 §3 and RFC 9293 §3.9.1.2: a `transmit` output on its way to TCP:
the socket it goes out on (`tuple`), the segment, and its options as `send`
writes them. TCP sends it: it writes the header sequence and acknowledgment
numbers, scales the window, adds its own options to these and admits the
segment under congestion control (`SendWire`). -/
structure TcpRequest where
  tuple : Tuple
  segment : Segment
  options : List TcpSpec.TcpOption

/-- The host as the spec reads it: its incarnations, in order, each with the
seed of its random source; the TCP sockets of their subflows; and the queues
it hands on. The driver takes the queues (`HostInput.drain`). An
implementation keeps its host in its own type and reads it as this record
(`Impl.hostView`). The incarnations and sockets hold the parts' own states
(`σ`, `τ`), which the parts step; the queues hold what the spec reads.

* `toTcp`: the incarnations' `transmit` outputs, for TCP to send.
* `tcpEffects`: TCP's effects on each socket (segments for IP and reports),
  read through `Parts.effectView`.
* `toApp`: the incarnations' other outputs, each with its incarnation. -/
structure Host (σ τ Seed : Type) where
  conns : List (Seed × σ) := []
  sockets : List (Socket τ) := []
  toTcp : List TcpRequest := []
  tcpEffects : List (Tuple × TcpSpec.Effect) := []
  toApp : List (Nat × Output) := []

/-- RFC 9293 §3.9.1.1 and §3.10.1: TCP's state for a new socket from its
configuration `config`, as `TcpSpec.Host.open` makes it: a listener in
`LISTEN`, or a closed socket that an `activeOpen` event opens. -/
def socketTcb (config : TcpSpec.Tcb) (passive : Bool) (time : Nat) : TcpSpec.Tcb :=
  if passive then { TcpSpec.initial config with state := .listen, passive := true, now := time }
  else { TcpSpec.initial config with now := time }

/-- What the host is given. -/
inductive HostInput (Seed : Type) where
  /-- Start an incarnation with configuration `c` and a seed from the entropy
  service. It then takes `listen` or `open` as an application input. -/
  | start (c : Config) (seed : Seed)
  /-- Open a TCP socket for a subflow with tuple `tuple`, from TCP
  configuration `config`: passive for a SYN that arrived on a listening
  port, active for a `transmit` that opens a subflow (`socketTcb`). TCP
  keeps one connection per socket pair (RFC 9293 §3.4), so a second socket
  for a tuple that has one is not opened. -/
  | socket (tuple : Tuple) (config : TcpSpec.Tcb) (passive : Bool)
  /-- TCP event `event` on socket `k`, with TCP's choice `choice`: an arrival
  from IP, an application call TCP serves, or a timer. `retainAddress` is the
  `packet` input's choice for a segment the event brings in. -/
  | tcp (k : Nat) (choice : TcpSpec.Choice) (event : TcpSpec.Event) (retainAddress : Bool)
  /-- An application input for incarnation `i`. The host makes the inputs
  that come from TCP itself (`packet`, `tcpProgress`, `tcpRto`,
  `handshakeAckError`, `failed` and `pathClosed`, in `Parts.tcpEvent`);
  given here, they are ignored (`fromApplication`). -/
  | input (i : Nat) (input : Input)
  /-- The driver takes the host's queues and consumes the copies already
  handed on from the incarnations. This does not advance their clocks. -/
  | drain

/-- RFC 8684 §3, §3.1, §3.3.3 and §3.7: the inputs that come from the
application or the driver. Key snapshots come only from the host's current
incarnations. The remaining internal inputs the host derives
from TCP in `Parts.tcpEvent`: an accepted segment (`packet`), TCP's state
(`tcpProgress`), its retransmission timeout (`tcpRto`), a handshake ACK it
rejected (`handshakeAckError`), and the end of its connection (`failed`,
`pathClosed`). -/
def fromApplication : Input → Bool
  | .liveKeys .. | .packet .. | .tcpProgress .. | .tcpRto .. | .handshakeAckError .. | .failed ..
  | .pathClosed .. => false
  | _ => true

/-! ### The implementation -/

/-- The parts of an implementation of one MPTCP endpoint. `σ` is one
incarnation's state, and `view` reads it as the spec `State`. `τ` is TCP's
state for one socket and `ε` one of TCP's effects, in the implementation's
own types (RFC 8684 §3: MPTCP runs over TCP subflows; a Rust host whose TCP
is the TCP engine's translation keeps TCP's state in that engine's types).
`tcpView` and `effectView` read them as the TCP spec's `TcpSpec.Tcb` and
`TcpSpec.Effect`, as `view` does for the engine. -/
structure Parts (σ τ ε Seed : Type) where
  /-- A new incarnation, from its configuration and the host's live keys. -/
  start : Config → List UInt64 → σ
  /-- One input at a millisecond time. -/
  step : RandomSource → σ → Nat → Input → σ
  view : σ → State
  /-- The `packet` input for a segment TCP accepted, or `none` when the
  segment is ignored. -/
  receive : Subflow τ → TcpSpec.Segment → Option Segment
  /-- The TCP options to send a `transmit` output with, or `none`. -/
  send : Segment → Option (List TcpSpec.TcpOption)
  /-- The `tcpProgress` input after TCP processed an event, from TCP's state
  after it. -/
  progress : Subflow τ → τ → TcpProgress
  /-- TCP's state for a new socket from TCP configuration `config`, passive
  or active, at a millisecond time (`socketTcb`). -/
  openSocket : TcpSpec.Tcb → Bool → Nat → τ
  /-- TCP's step on this host's MPTCP sockets (listeners and subflows), with
  the binding's check of each arriving segment before TCP processes it. -/
  tcp : τ → TcpSpec.Choice → TcpSpec.Tick → TcpSpec.Event → τ × List ε
  /-- TCP's state as the TCP spec's. -/
  tcpView : τ → TcpSpec.Tcb
  /-- TCP's effect as the TCP spec's. -/
  effectView : ε → TcpSpec.Effect
  /-- The incarnation a segment belongs to, as an index into the host's list.
  It reads the segment's tuple, flags and options; the host receives the
  segment on path 0 and picks the path after routing (`Parts.dispatch`). -/
  route : List σ → Segment → Option Nat
  /-- The current keys supplied to a fresh-key attempt. -/
  liveKeys : List σ → List UInt64
  /-- The entropy service: equally likely seeds, and the draws each gives. -/
  seeds : List Seed
  entropy : Seed → RandomSource

/-- TCP's step `tcp` with its effects read as the TCP spec's: the new state,
in the implementation's type, and the effects. -/
def Parts.tcpResult {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (t : τ) (ch : TcpSpec.Choice)
    (time : TcpSpec.Tick) (e : TcpSpec.Event) : τ × List TcpSpec.Effect :=
  let r := impl.tcp t ch time e
  (r.1, r.2.map impl.effectView)

/-- An implementation of one MPTCP endpoint: its parts and the host, whose
state `η` is the implementation's own. `hostView` reads it as a `Host`;
`Obligations.empty` and `Obligations.host` ask the host to start empty and
its step to be the composition of the parts (`Parts.hostOf`), as read. -/
structure Impl (σ τ ε η Seed : Type) extends Parts σ τ ε Seed where
  /-- The host before any input. -/
  empty : η
  /-- The host's step at a millisecond time. -/
  host : η → Nat → HostInput Seed → η
  /-- The host as the spec reads it. -/
  hostView : η → Host σ τ Seed


/-- The states reached from `start c keys` by admitted inputs. -/
inductive Impl.Reachable {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (c : Config)
    (keys : List UInt64) (random : RandomSource) : σ → Prop where
  | start : impl.Reachable c keys random (impl.start c keys)
  | step {st : σ} {time : Nat} {input : Input} : impl.Reachable c keys random st →
      (impl.view st).now ≤ time → (input ≠ .tick → time = (impl.view st).now) →
      Allowed random (impl.view st) input →
      impl.Reachable c keys random (impl.step random st time input)

/-- The events of applying `(time, input)` pairs in turn from `st`. -/
def Impl.events {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (random : RandomSource) :
    σ → List (Nat × Input) → List Event
  | _, [] => []
  | st, (time, input) :: rest =>
    let next := impl.step random st time input
    ⟨time, input, impl.view next⟩ :: impl.events random next rest

/-- Each input is admitted where it is applied. -/
def Impl.Admits {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (random : RandomSource) :
    σ → List (Nat × Input) → Prop
  | _, [] => True
  | st, (time, input) :: rest =>
    ((impl.view st).now ≤ time ∧ (input ≠ .tick → time = (impl.view st).now) ∧
      Allowed random (impl.view st) input) ∧
    impl.Admits random (impl.step random st time input) rest

/-- The adapter's receive with decoder `dec`: ignore the segment, or decode
its options and project it. -/
noncomputable def receiveWith (dec : Decoder) (sub : Subflow TcpSpec.Tcb) (seg : TcpSpec.Segment) :
    Option Segment :=
  if ∃ b ∈ rawOptions seg, ∃ e, dec (tcpFlags seg) b = .error e ∧
      ¬ CapableErrorReaction (tcpFlags seg) e .ignoreOption then
    none
  else
    some (segmentOf sub seg ((rawOptions seg).filterMap fun b =>
      match dec (tcpFlags seg) b with
      | .ok w => ofWire w
      | .error _ => none))

/-- The adapter's send with encoder `enc`. -/
def sendWith (enc : Encoder) (r : Segment) : Option (List TcpSpec.TcpOption) :=
  (encodeAll enc (flagsOf r) (r.options.map toWire)).map (·.map tcpOptionOf)

private theorem mem_zip_of_mem {α β : Type} :
    ∀ {l : List α} {w : List β}, l.length = w.length → ∀ {m}, m ∈ l → ∃ b, (m, b) ∈ l.zip w
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], hl, _, _ => by simp at hl
  | a :: l, b :: w, hl, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨b, by simp⟩
    · obtain ⟨c, hc⟩ := mem_zip_of_mem (by simpa using hl) hm
      exact ⟨c, by simp [hc]⟩

/-- A decoder that meets the codec obligations gives a receive that meets
the receive obligations below. -/
theorem receiveWith_obligations {dec : Decoder} {enc : Encoder}
    (h : CodecObligations dec enc) :
    (∀ sub seg r, receiveWith dec sub seg = some r →
      r = segmentOf sub seg (optionsOf (tcpFlags seg) (rawOptions seg))) ∧
    (∀ sub seg, SegmentIgnored (tcpFlags seg) (rawOptions seg) →
      receiveWith dec sub seg = none) ∧
    (∀ sub seg, ¬ SegmentIgnored (tcpFlags seg) (rawOptions seg) →
      (receiveWith dec sub seg).isSome) := by
  have hd : dec = decode := by funext ctx b; exact h.decoder ctx b
  subst hd
  refine ⟨fun sub seg r hr => ?_, fun sub seg hi => ?_, fun sub seg hi => ?_⟩
  · unfold receiveWith at hr
    split at hr
    · cases hr
    · cases hr; rfl
  · unfold receiveWith
    split
    · rfl
    · next hn => exact absurd hi hn
  · unfold receiveWith
    split
    · next hy => exact absurd hy hi
    · rfl

/-- An encoder that meets the codec obligations gives a send that meets the
send obligations below. -/
theorem sendWith_obligations {dec : Decoder} {enc : Encoder}
    (h : CodecObligations dec enc) :
    (∀ r opts, sendWith enc r = some opts → SendWire r opts) ∧
    (∀ r, (∃ opts, SendWire r opts) → (sendWith enc r).isSome) := by
  refine ⟨fun r opts hs => ?_, fun r ⟨opts, wire, hl, hz, _⟩ => ?_⟩
  · unfold sendWith at hs
    obtain ⟨wire, he, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨hl, hz⟩ := h.encodeAll_each he
    exact ⟨wire, by simpa using hl.symm, hz, rfl⟩
  · unfold sendWith
    rw [Option.isSome_map]
    apply h.encodeAll_complete
    intro m hm
    obtain ⟨b, hb⟩ := mem_zip_of_mem (by simpa using hl.symm) hm
    exact ⟨b, hz _ hb⟩

/-! ### The host composed -/

/-- An input incarnation `s` admits at `time`: the time does not go back, an
input other than `tick` comes at the incarnation's own time, and the input is
`Allowed`. -/
def Admitted (random : RandomSource) (s : State) (time : Nat) (input : Input) : Prop :=
  s.now ≤ time ∧ (input ≠ .tick → time = s.now) ∧ Allowed random s input

/-- Local resource exhaustion is retryable. A JOIN with invalid arguments
or time remains an invalid-input refusal. -/
noncomputable def rejectionOf (random : RandomSource) (s : State) (time : Nat) : Input → Rejection
  | .join j => if time = s.now ∧ JoinPermitted random s j ∧
      s.config.maxSubflows ≤ liveCount s then .busy else .invalidInput
  | _ => .invalidInput

/-- RFC 8684 §3: the outputs an incarnation step added, the suffix of the
queue after the queue before it (`Step`). -/
def newOutputs (before after : State) : List Output := after.output.drop before.output.length

/-- The `TcpRequest` for output `o`, when `o` is a `transmit` whose options
`send` writes. -/
def Parts.requestOf {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) : Output → Option TcpRequest
  | .transmit r => (impl.send r).map fun opts => ⟨r.tuple, r, opts⟩
  | _ => none

/-- What the application is told for output `o` of incarnation `i`: nothing
for a `transmit` that `send` writes, `refused unsendable` for one it cannot
write, and every other output itself. -/
def Parts.reportOf {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (i : Nat) :
    Output → Option (Nat × Output)
  | .transmit r => if (impl.send r).isSome then none else some (i, .refused .unsendable)
  | o => some (i, o)

/-- RFC 8684 §3 and RFC 9293 §3.1: hand on the outputs `outs` of incarnation
`i`. A `transmit` goes to TCP with the options `send` writes (`toTcp`). One
whose options cannot be written is not sent, and the application is told so
(`refused unsendable`): no output is dropped silently. Every other output
goes to the application (`toApp`). -/
def Parts.deliverOne {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (i : Nat) :
    Output → Host σ τ Seed
  | .transmit r => match impl.send r with
    | some opts => { h with toTcp := h.toTcp ++ [⟨r.tuple, r, opts⟩] }
    | none => { h with toApp := h.toApp ++ [(i, .refused .unsendable)] }
  | o => { h with toApp := h.toApp ++ [(i, o)] }

/-- `deliverOne` for each output, in order. -/
def Parts.deliver {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (i : Nat) :
    List Output → Host σ τ Seed
  | [] => h
  | o :: rest => impl.deliver (impl.deliverOne h i o) i rest

/-- Apply an admitted input and hand on its new outputs. A full JOIN table
reports busy; other invalid application inputs report invalidInput. A
refused command preserves the incarnation and TCP request queue. -/
noncomputable def Parts.feed {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (time : Nat)
    (i : Nat) (x : Input) : Host σ τ Seed :=
  match h.conns[i]? with
  | none => h
  | some e =>
    open Classical in
    if Admitted (impl.entropy e.1) (impl.view e.2) time x then
      let st := impl.step (impl.entropy e.1) e.2 time x
      impl.deliver { h with conns := h.conns.set i (e.1, st) } i
        (newOutputs (impl.view e.2) (impl.view st))
    else if fromApplication x then
      { h with toApp := h.toApp ++ [(i, .refused (rejectionOf (impl.entropy e.1)
          (impl.view e.2) time x))] }
    else h

/-- Invalid application commands have an observable refusal and no protocol
state or TCP request change. TCP-derived notifications have their own rules. -/
theorem Parts.denied_application_input {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i : Nat) (input : Input) (entry : Seed × σ)
    (present : h.conns[i]? = some entry) (application : fromApplication input = true)
    (invalid : ¬ Allowed (impl.entropy entry.1) (impl.view entry.2) input) :
    let after := impl.feed h time i input
    after.conns = h.conns ∧ after.toTcp = h.toTcp ∧
      after.toApp = h.toApp ++ [(i, .refused
        (rejectionOf (impl.entropy entry.1) (impl.view entry.2) time input))] := by
  have denied : ¬ Admitted (impl.entropy entry.1) (impl.view entry.2) time input := by
    rintro ⟨_, _, admitted⟩
    exact invalid admitted
  simp [Parts.feed, present, denied, application]

/-- RFC 8684 section 3.2 and the local capacity contract: a permitted JOIN
at a full table returns busy, sends no SYN and changes no incarnation. -/
theorem Parts.join_busy {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i : Nat) (j : Join) (entry : Seed × σ)
    (present : h.conns[i]? = some entry) (clock : time = (impl.view entry.2).now)
    (permitted : JoinPermitted (impl.entropy entry.1) (impl.view entry.2) j)
    (full : (impl.view entry.2).config.maxSubflows ≤ liveCount (impl.view entry.2)) :
    let after := impl.feed h time i (.join j)
    after.conns = h.conns ∧ after.toTcp = h.toTcp ∧
      after.toApp = h.toApp ++ [(i, .refused .busy)] := by
  have denied : ¬ Allowed (impl.entropy entry.1) (impl.view entry.2) (.join j) := by
    rintro ⟨_, room⟩
    omega
  have capacity : time = (impl.view entry.2).now ∧
      JoinPermitted (impl.entropy entry.1) (impl.view entry.2) j ∧
      (impl.view entry.2).config.maxSubflows ≤ liveCount (impl.view entry.2) :=
    ⟨clock, permitted, full⟩
  simpa only [rejectionOf, ite_eq_left capacity] using
    impl.denied_application_input h time i (.join j) entry present rfl denied

/-- RFC 8684 section 3.4.2 and RFC 9293 section 3.1: an oversized removal
command is refused before changing an incarnation or queuing a TCP request. -/
theorem Parts.remove_too_long {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i path : Nat) (ids : Bytes) (entry : Seed × σ)
    (present : h.conns[i]? = some entry) (tooLong : 27 < ids.length) :
    let after := impl.feed h time i (.remove path ids)
    after.conns = h.conns ∧ after.toTcp = h.toTcp ∧
      after.toApp = h.toApp ++ [(i, .refused .invalidInput)] :=
  impl.denied_application_input h time i _ entry present rfl
    (fun admitted => Nat.not_le_of_lt tooLong admitted.2.1)

/-- RFC 9293 section 3.1, RFC 7323 section 3.2 and RFC 8684 section 3.4.2 and
Appendix A: every admitted REMOVE_ADDR fits the TCP option area beside TCP's
timestamps option. `other` stands for the 10 timestamp octets and the padding
that ends the options on a 32-bit boundary. -/
theorem removeAddr_fits (ctx : SegFlags) (ids : Bytes) (nonempty : ids ≠ [])
    (fits : ids.length ≤ 27) :
    ∃ other : Bytes, 10 ≤ other.length ∧
      EncodesOptions ctx [.removeAddr ids]
        [[30, UInt8.ofNat (ids.length + 3), 0x40] ++ ids] other := by
  refine ⟨List.replicate (10 + (4 - (ids.length + 13) % 4) % 4) 1, by simp, rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact removeAddr_encodes ctx ids nonempty (by omega)
  · simp
    omega
  · simp
    omega

/-- RFC 8684 section 3.4.1: a malformed address has the same checked refusal. -/
theorem Parts.advertise_invalid_address {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i path : Nat) (address : AddAddr) (entry : Seed × σ)
    (present : h.conns[i]? = some entry) (invalid : ¬ address.addr.Valid) :
    let after := impl.feed h time i (.advertise path address)
    after.conns = h.conns ∧ after.toTcp = h.toTcp ∧
      after.toApp = h.toApp ++ [(i, .refused .invalidInput)] :=
  impl.denied_application_input h time i _ entry present rfl (fun admitted => invalid admitted.1)

/-- The only operations that may install a new local key. -/
def drawsKey (s : State) : Input → Bool
  | .open _ => s.phase == .closed && s.original.isNone && s.pendingOpen.isNone
  | .packet r _ => s.phase == .listen && r.syn && !r.ack
  | .tick => s.pendingOpen.isSome || s.pendingSyn.isSome
  | _ => false

def needsKeys (s : State) (time : Nat) (input : Input) : Bool :=
  decide (s.now ≤ time) && drawsKey s input

/-- RFC 8684 section 3.1: listeners created before other connections draw
their keys, and deferred collisions, see the current host at each attempt.
An automatic tick before another input may also draw a key. -/
noncomputable def Parts.refreshKeys {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i : Nat) (x : Input) : Host σ τ Seed :=
  match h.conns[i]? with
  | none => h
  | some e =>
    let s := impl.view e.2
    if needsKeys s time x then
      impl.feed h s.now i (.liveKeys (impl.liveKeys ((h.conns.eraseIdx i).map (·.2))))
    else h

/-- Apply one input with the keys held by the other incarnations at its
actual draw point. -/
noncomputable def Parts.giveOne {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i : Nat) (x : Input) : Host σ τ Seed :=
  impl.feed (impl.refreshKeys h time i x) time i x

/-- An automatic tick and the input that follows it each see the current
host and the incarnation state at that step. -/
noncomputable def Parts.give {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (time : Nat)
    (i : Nat) (x : Input) : Host σ τ Seed :=
  match h.conns[i]? with
  | none => h
  | some e =>
    if (impl.view e.2).now < time ∧ x ≠ .tick then
      impl.giveOne (impl.giveOne h time i .tick) time i x
    else impl.giveOne h time i x

/-- The `packet` input for TCP segment `seg` on subflow `sub`, and the
incarnation it goes to. The segment is received (`receive`, on path 0),
routed (`route`), and given to the incarnation on the path its tuple has
there (`pathFor`). `none` when the segment is ignored or no incarnation
takes it. -/
def Parts.dispatch {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (sub : Subflow τ)
    (seg : TcpSpec.Segment) (keep : Bool) : Option (Nat × Input) :=
  (impl.receive { sub with path := 0 } seg).bind fun r =>
    (impl.route (h.conns.map (·.2)) r).bind fun i =>
      h.conns[i]?.map fun e => (i, .packet { r with path := pathFor (impl.view e.2) sub.tuple } keep)

/-- A path of `s` with tuple `t` that has not failed or closed. -/
def livePath (t : Tuple) (p : Path) : Bool :=
  p.tuple == t && p.phase != .failed && p.phase != .closed

/-- RFC 8684 §3.2: the incarnation, and its path, that holds the live subflow
with tuple `t`: the incarnation `tcpProgress` for that subflow goes to. -/
def ownerOf (states : List State) (t : Tuple) : Option (Nat × Nat) :=
  (firstIdx (fun s => s.paths.any (livePath t)) states).bind fun i =>
    states[i]?.bind fun s => (s.paths.find? (livePath t)).map fun p => (i, p.id)

/-- TCP reserves a tuple before emitting its SYN. A collision retry keeps
the reservation while its subflow is waiting for entropy. -/
def claimsTuple (s : State) (t : Tuple) : Bool :=
  s.paths.any (livePath t) || s.pendingOpen == some t ||
    s.pendingLocalJoin.any (fun j => j.tuple == t) ||
    s.pendingJoin.any (fun r => r.tuple == t)

def openingTuple : Input → Option Tuple
  | .open t => some t
  | .join j => some j.tuple
  | _ => none

/-- RFC 9293 section 3.4 and RFC 8684 section 3.2: a host application
command cannot use a socket pair already held by a live or pending subflow. -/
def Parts.tupleInUse {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (x : Input) : Bool :=
  (openingTuple x).any fun t => h.conns.any fun e => claimsTuple (impl.view e.2) t

/-- RFC 9293 §3.10.7.2, §3.10.7.3, §3.10.7.4 and RFC 6191 §2: TCP in state
`t` takes the accepted SYN `seg` as the start of a new receive sequence. It
does so on a closed socket (`request`), on a listener, in SYN-SENT, and when
the SYN reopens TIME-WAIT. In any other state TCP accepts a SYN only in a
passive SYN-RECEIVED, and only one that lies before the window
(`SynchronizedSeqAccepts`): TCP trims the SYN off, processes the rest of the
segment and stays in the connection it has, so no sequence starts. A SYN in
the window there returns TCP to LISTEN, but TCP does not accept it, so it
never reaches `irsAfter`; the next SYN TCP accepts on the listener does. -/
def opensReceive (t : TcpSpec.Tcb) (seg : TcpSpec.Segment) : Bool :=
  seg.syn && !seg.rst && (t.state == .closed || t.state == .listen || t.state == .synSent ||
    t.state == .timeWait)

/-- RFC 8684 §3.3.1 and RFC 9293 §3.4, §3.10.7: the initial receive sequence
number of a socket in TCP state `t`, with `irs` kept so far, for an event
that brings in `arrival`, the segment TCP accepted (`acceptedArrival`). An
accepted SYN that starts a new receive sequence (`opensReceive`) sets it, in
TCP's frame (`TcpSpec.receiveSegment` then sets `rcvNext := seq.toNat + 1`);
otherwise it is the one kept. -/
def irsAfter (t : TcpSpec.Tcb) (irs : Option Int) : Option TcpSpec.Segment → Option Int
  | some seg => if opensReceive t seg then some (seg.seq.toNat : Int) else irs
  | none => irs

/-- RFC 9293 §3.3.2 and §3.10.7: the initial receive sequence number the host
keeps after TCP's step to state `after`. TCP has a receive sequence from
SYN-RECEIVED on; when it is back in CLOSED, LISTEN or SYN-SENT (a reset, a
close, a passive SYN-RECEIVED returned to LISTEN), the number is forgotten,
and the next accepted SYN sets it again. PENDING retains the request's SYN
and its number until TCP processes it on `accept`. -/
def keptIrs (after : TcpSpec.Tcb) (irs : Option Int) : Option Int :=
  match after.state with
  | .closed | .listen | .synSent => none
  | _ => irs

theorem keptIrs_none (after : TcpSpec.Tcb) : keptIrs after none = none := by
  unfold keptIrs; split <;> rfl

/-- RFC 8684 §3.3.1 and RFC 9293 §3.10.7.3: the base positions on a socket
in TCP state `t` are relative to: its initial receive sequence number `irs`,
or, before TCP has one (SYN-SENT, where TCP accepts a RST that answers our
SYN), `rcvNext - 1`. Before a SYN, TCP's `rcvNext` is position 1, the engine's
`Path.rcvNxt` before any segment, so the RST that answers our SYN is at the
position the engine expects (`tcpAcceptable`). -/
def frameBase (t : TcpSpec.Tcb) (irs : Option Int) : Int := irs.getD (t.rcvNext - 1)

/-- The subflow an event on socket `sock` is read against, with initial
receive sequence number `irs` (`frameBase`), with TCP's state read through
`view`. Its path is set by `dispatch`. -/
def Socket.subflow {τ : Type} (view : τ → TcpSpec.Tcb) (sock : Socket τ) (irs : Option Int) :
    Subflow τ :=
  ⟨0, sock.tuple, sock.tcb, frameBase (view sock.tcb) irs⟩

/-- A reset accepted at TCP's receive position before any SYN projects to
the initial path's receive position, independent of the old TCP counters. -/
theorem segmentOf_beforeSyn_reset {τ : Type} (view : τ → TcpSpec.Tcb) (sock : Socket τ)
    (seg : TcpSpec.Segment) (options : List MptcpEngine.MptcpOption) (hs : seg.syn = false)
    (hr : TcpSpec.liftSeq (view sock.tcb).rcvNext seg.seq = (view sock.tcb).rcvNext) :
    (segmentOf ((sock.subflow view none).view view) seg options).seq = 1 := by
  simp only [segmentOf, Socket.subflow, Subflow.view, frameBase, Option.getD_none, hs,
    Bool.false_eq_true, ↓reduceIte, relative, hr]
  omega

/-- RFC 8684 §3.2: TCP segment `seg` on subflow `sub` is a JOIN SYN that no
incarnation of host `h` takes: received as a JOIN SYN, it is routed to none.
`Obligations.unknownJoin_iff` proves that this holds exactly when no keyed
incarnation has the token it names. -/
def Parts.unknownJoin {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (sub : Subflow τ)
    (seg : TcpSpec.Segment) : Bool :=
  match impl.receive { sub with path := 0 } seg with
  | none => false
  | some r => (joinSynToken? r).isSome &&
      ((impl.route (h.conns.map (·.2)) r).bind fun i => h.conns[i]?).isNone

/-- The JOIN SYN the host refuses on subflow `sub`: the accepted arrival
`arrival`, when it is a JOIN SYN no incarnation takes (`unknownJoin`). -/
def Parts.joinRefused {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (sub : Subflow τ) :
    Option TcpSpec.Segment → Option TcpSpec.Segment
  | some seg => if impl.unknownJoin h sub seg then some seg else none
  | none => none

/-- RFC 8684 §3.2 ("the receiver will send back a reset (RST) signal,
analogous to an unknown port in TCP, containing an MP_TCPRST option (Section
3.6) with an 'MPTCP specific error' reason code") and §3.6: the engine
segment whose options are the host's refusal of a JOIN SYN on tuple `t`. Its
MP_TCPRST has T = 0: the error is not transient. -/
def refusalSegment (t : Tuple) : Segment :=
  { path := 0, tuple := t, ack := false, rst := true, seq := 0,
    options := [.tcpRst false .mptcpSpecific] }

/-- Effect `e` with TCP options `opts` added, when it is a segment. -/
def withOptions (opts : List TcpSpec.TcpOption) : TcpSpec.Effect → TcpSpec.Effect
  | .segment q => .segment { q with options := q.options ++ opts }
  | e => e

/-- TCP's reset for a closed port in answer to segment `seg`
(`TcpSpec.resetReply`), with TCP options `opts` added, on tuple `t`. -/
def refusalEffects (t : Tuple) (opts : List TcpSpec.TcpOption) (seg : TcpSpec.Segment) :
    List (Tuple × TcpSpec.Effect) :=
  ((TcpSpec.resetReply seg).map (withOptions opts)).map fun effect => (t, effect)

/-- RFC 8684 §3.2 and §3.9 ("Unknown token in MP_JOIN ...: send RST
(analogous to TCP's behavior on an unknown port)"), RFC 9293 §3.10.7.1: the
host refuses JOIN SYN `seg` on tuple `t`. It queues TCP's reset for a closed
port (`TcpSpec.resetReply`), with the MP_TCPRST option of `refusalSegment` as
`send` writes it. TCP does not process the SYN, so the socket's state is
unchanged and no SYN/ACK is sent; no incarnation is told. -/
def Parts.refuse {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (t : Tuple)
    (seg : TcpSpec.Segment) : Host σ τ Seed :=
  { h with tcpEffects := h.tcpEffects ++ refusalEffects t ((impl.send (refusalSegment t)).getD []) seg }

/-- Give the `packet` input for TCP segment `seg` on subflow `sub` to its
incarnation (`dispatch`), when there is one. -/
noncomputable def Parts.arrive {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time : Nat) (sub : Subflow τ) (seg : TcpSpec.Segment) (keep : Bool) : Host σ τ Seed :=
  match impl.dispatch h sub seg keep with
  | none => h
  | some (i, x) => impl.give h time i x

/-- RFC 8684 §3, §3.3.4 and §3.3.5: report TCP's state `after` on the subflow
with tuple `t` to the incarnation that holds it. -/
noncomputable def Parts.report {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time : Nat) (t : Tuple) (after : τ) (irs : Int) : Host σ τ Seed :=
  match ownerOf (h.conns.map fun c => impl.view c.2) t with
  | none => h
  | some (i, path) => impl.give h time i (.tcpProgress path (impl.progress ⟨path, t, after, irs⟩ after))

/-- The host after TCP's step on socket `k`: TCP's new state and initial
receive sequence number kept, its effects queued. -/
def Host.afterTcp {σ τ Seed : Type} (h : Host σ τ Seed) (k : Nat) (sock : Socket τ)
    (result : τ × List TcpSpec.Effect) (irs : Option Int) : Host σ τ Seed :=
  { h with
    sockets := h.sockets.set k ⟨sock.tuple, result.1, irs⟩,
    tcpEffects := h.tcpEffects ++ result.2.map fun effect => (sock.tuple, effect) }

/-- RFC 9293 §3.3.2: TCP in state `t` holds a connection on its socket: it is
neither CLOSED nor LISTEN. -/
def connected (t : TcpSpec.Tcb) : Bool := t.state != .closed && t.state != .listen

/-- How TCP's connection on a subflow ended. -/
inductive PathEnd where
  /-- After the FIN exchange (RFC 9293 §3.6, §3.10.7.4). -/
  | closed
  /-- By a reset, a timeout, a refusal or an abort, or by a passive
  SYN-RECEIVED returning to LISTEN (RFC 9293 §3.8.3, §3.10.5, §3.10.7). -/
  | failed
  deriving DecidableEq, Repr

/-- RFC 9293 §3.3.2, §3.6, §3.8.3, §3.10.5 and §3.10.7, RFC 6191 §2: how
TCP's step from state `before` to `after`, with effects `effects`, ends the
connection TCP held on a socket, if it does. The connection ends when TCP
leaves it for CLOSED or LISTEN, or when a SYN reopens TIME-WAIT. It failed
when TCP reports a reset (`Effect.reset`: an exact RST, a retransmission or
keep-alive timeout, a refused request, an abort), and when a passive
SYN-RECEIVED returns to LISTEN, which TCP does without telling its user
(§3.10.7.4). It closed when TCP reports the connection closed
(`Effect.closed`) or leaves TIME-WAIT, which TCP enters only after both FINs. -/
def pathEndOf (before after : TcpSpec.Tcb) (effects : List TcpSpec.Effect) : Option PathEnd :=
  if connected before && (!connected after || (before.state == .timeWait && after.state != .timeWait))
  then some (if effects.contains .reset then .failed
    else if effects.contains .closed || before.state == .timeWait then .closed
    else .failed)
  else none

/-- RFC 8684 §3.3.3 and §3.7: the input that tells path `p` its subflow ended
as `e`: `pathClosed` after the FIN exchange of a path whose FIN the engine
sent (`finSent`), and `failed` otherwise. -/
def endInput (p : Path) : PathEnd → Input
  | .closed => if p.phase == .finSent then .pathClosed p.id else .failed p.id
  | .failed => .failed p.id

/-- RFC 6298 §2 and RFC 8684 §3: TCP's retransmission timeout in state `t`, in
whole milliseconds, rounded up, so that the engine's timers derived from it
(`Path.rto`) never run out before TCP's. -/
def rtoMs (t : TcpSpec.Tcb) : Nat := t.rtt.rto

/-- RFC 8684 §3: the `tcpRto` input for path `p` after TCP's step to state
`after`, when TCP's timeout differs from the one the path holds. -/
def rtoInput (after : TcpSpec.Tcb) (p : Path) : Option Input :=
  if p.rto = rtoMs after then none else some (.tcpRto p.id (rtoMs after))

/-- RFC 8684 §3: give the incarnation that holds the live subflow with tuple
`t` (`ownerOf`) the input `f` makes from that subflow's path, when `f` makes
one. -/
noncomputable def Parts.tell {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (time : Nat)
    (t : Tuple) (f : Path → Option Input) : Host σ τ Seed :=
  match ownerOf (h.conns.map fun c => impl.view c.2) t with
  | none => h
  | some (i, id) =>
    match (h.conns[i]?.bind fun c => getPath (impl.view c.2) id).bind f with
    | none => h
    | some x => impl.give h time i x

/-- RFC 8684 §3.3.3 and §3.7: tell the incarnation that holds the subflow
with tuple `t` that TCP's connection for it ended (`endInput`). -/
noncomputable def Parts.endPath {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time : Nat) (t : Tuple) : Option PathEnd → Host σ τ Seed
  | none => h
  | some e => impl.tell h time t fun p => some (endInput p e)

/-- RFC 8684 §3, §3.1, §3.3.3 and §3.7, RFC 9293 §3.10: what the host does on
socket `sock` (index `k`) after TCP's step `result` and before the segment
the event brings in goes to the engine. It keeps TCP's new state and the
initial receive sequence number while TCP has a receive sequence (`keptIrs`),
and queues TCP's effects.

`reopens` is set when the segment is an accepted SYN that starts a new
receive sequence (`opensReceive`): on a closed socket or a listener, in
SYN-SENT, and when it reopens TIME-WAIT (RFC 9293 §3.10.7.2, §3.10.7.3, RFC
6191 §2). Then the end of TCP's connection, if its step ends one, goes before
the SYN (`endPath`), so that the SYN belongs to the new connection. Only the
TIME-WAIT reopen has an end to tell: in CLOSED and LISTEN TCP holds no
connection, so there is none (`pathEndOf_notConnected`); in SYN-SENT an
accepted SYN continues the connection TCP opened, so it has no old
connection end to report. A handshake ACK TCP rejected (`ack`,
`handshakeAckOf`) goes as `handshakeAckError`. -/
noncomputable def Parts.beforeArrival {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time k : Nat) (sock : Socket τ) (result : τ × List TcpSpec.Effect)
    (irs : Option Int) (reopens : Bool) (ack : Option Nat) : Host σ τ Seed :=
  let h := h.afterTcp k sock result (keptIrs (impl.tcpView result.1) irs)
  let h := if reopens then
      impl.endPath h time sock.tuple
        (pathEndOf (impl.tcpView sock.tcb) (impl.tcpView result.1) result.2)
    else h
  match ack with
  | none => h
  | some a => impl.tell h time sock.tuple fun _ => some (.handshakeAckError a)

/-- RFC 8684 §3, §3.3.3 to §3.3.5 and §3.7: what the host does on socket
`sock` after the segment the event brings in went to the engine. TCP's state
after the step goes as `tcpProgress` when the socket has an initial receive
sequence number (`report`), TCP's retransmission timeout as `tcpRto` when it
changed (`rtoInput`), and the end of TCP's connection, unless it went first
(`reopens`), as `pathClosed` or `failed` (`endPath`). -/
noncomputable def Parts.afterArrival {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time : Nat) (sock : Socket τ) (result : τ × List TcpSpec.Effect)
    (irs : Option Int) (reopens : Bool) : Host σ τ Seed :=
  let h := match irs with
    | none => h
    | some irs => impl.report h time sock.tuple result.1 irs
  let h := impl.tell h time sock.tuple (rtoInput (impl.tcpView result.1))
  if reopens then h
  else impl.endPath h time sock.tuple
    (pathEndOf (impl.tcpView sock.tcb) (impl.tcpView result.1) result.2)

/-- RFC 8684 §3, §3.1, §3.2, §3.3.3 to §3.3.5 and §3.7, RFC 6824 §3.1 and RFC
9293 §3.10: TCP event `e` on socket `k` at `time`. An event that brings in a
segment to ignore as a whole (`EventIgnored`) has no effect at all. Otherwise
only the segment TCP accepts (`acceptedArrival`, TCP's verdict `TcpAccepts`
on the state the host keeps for the socket) counts as arriving; a segment TCP
drops never reaches the engine (RFC 8684 §3, RFC 5961).

The socket's initial receive sequence number for the event is `irsAfter`:
an accepted SYN that starts a receive sequence sets it.

* An accepted JOIN SYN that no incarnation takes (`joinRefused`) is refused:
  the host sends a RST with MP_TCPRST (`refuse`), and TCP does not step.
* Otherwise TCP steps (`tcp`, read through `tcpResult`) on the state the
  host keeps for the socket, and the engine learns from TCP everything it
  takes as input from it. The checks below read TCP's state through
  `tcpView`.
  1. `beforeArrival`: TCP's new state and effects are kept. For an accepted
     SYN that starts a receive sequence (`reopens`), the end of TCP's
     connection goes before it: the TIME-WAIT connection the SYN reopens. A
     handshake ACK TCP
     rejected (`handshakeAckOf`, RFC 8684 §3.1) goes as
     `handshakeAckError`.
  2. Every accepted segment goes to its incarnation as a `packet`
     (`dispatch`), read against TCP's state before the event
     (`Socket.subflow`). This includes the RST that answers our SYN in
     SYN-SENT (RFC 8684 §3.2, §3.6), before TCP has a receive sequence.
  3. `afterArrival`: TCP's state goes as `tcpProgress` when the socket has an
     initial receive sequence number, its retransmission timeout as `tcpRto`
     when it changed, and the end of its connection (`pathEndOf`: a reset, a
     timeout, a close, a return to LISTEN) as `pathClosed` or `failed`. -/
noncomputable def Parts.tcpEvent {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time k : Nat) (ch : TcpSpec.Choice) (e : TcpSpec.Event) (keep : Bool) : Host σ τ Seed :=
  open Classical in
  if EventIgnored e then h else
  match h.sockets[k]? with
  | none => h
  | some sock =>
    let t := impl.tcpView sock.tcb
    let arrival := acceptedArrival t ch time e
    let irs := irsAfter t sock.irs arrival
    match impl.joinRefused h (sock.subflow impl.tcpView irs) arrival with
    | some seg => impl.refuse h sock.tuple seg
    | none =>
      let result := impl.tcpResult sock.tcb ch time e
      let reopens := arrival.any (opensReceive t)
      let g := impl.beforeArrival h time k sock result irs reopens
        (handshakeAckOf t time e)
      let g := match arrival with
        | none => g
        | some seg => impl.arrive g time (sock.subflow impl.tcpView irs) seg keep
      impl.afterArrival g time sock result irs reopens

/-- RFC 8684 §3 to §3.3.5: the host's step as the composition of the parts.
A new incarnation starts with the live keys and its own seed. Before each
possible draw, `give` refreshes the keys from the other current incarnations. -/
noncomputable def Parts.hostOf {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time : Nat) : HostInput Seed → Host σ τ Seed
  | .start c seed =>
    { h with conns := h.conns ++ [(seed, impl.start c (impl.liveKeys (h.conns.map (·.2))))] }
  | .socket t config passive =>
    if h.sockets.any (·.tuple == t) then h
    else { h with sockets := h.sockets ++ [{ tuple := t, tcb := impl.openSocket config passive time }] }
  | .tcp k ch e keep => impl.tcpEvent h time k ch e keep
  | .input i x =>
    if fromApplication x then
      if h.conns[i]?.isSome && impl.tupleInUse h x then
        { h with toApp := h.toApp ++ [(i, .refused .tupleInUse)] }
      else impl.give h time i x
    else h
  | .drain =>
    { h with
      conns := h.conns.map (fun (seed, st) =>
        (seed, impl.step (impl.entropy seed) st (impl.view st).now .drain))
      toTcp := [], tcpEffects := [], toApp := [] }

/-- RFC 9293 section 3.4: a conflicting active open or local JOIN returns
the duplicate-connection refusal without allocating or queuing a SYN. -/
theorem Parts.host_rejects_claimed_tuple {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i : Nat) (x : Input) (t : Tuple)
    (present : h.conns[i]?.isSome = true)
    (request : openingTuple x = some t)
    (claimed : ∃ e ∈ h.conns, claimsTuple (impl.view e.2) t = true) :
    impl.hostOf h time (.input i x) =
      { h with toApp := h.toApp ++ [(i, .refused .tupleInUse)] } := by
  have app : fromApplication x = true := by
    cases x <;> simp_all [openingTuple, fromApplication]
  have inUse : impl.tupleInUse h x = true := by
    simp only [Parts.tupleInUse, request, Option.any_some, List.any_eq_true]
    exact claimed
  simp only [Parts.hostOf, app, present, inUse, Bool.true_and, ↓reduceIte]

/-- The hosts reached from the empty host by host inputs, every incarnation
with configuration `c`. A seed comes from the entropy service (`seeds`). -/
inductive Impl.HostReachable {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (c : Config) :
    η → Prop where
  | empty : impl.HostReachable c impl.empty
  | start {h : η} {time : Nat} {seed : Seed} : impl.HostReachable c h →
      seed ∈ impl.seeds → impl.HostReachable c (impl.host h time (.start c seed))
  | step {h : η} {time : Nat} {x : HostInput Seed} : impl.HostReachable c h →
      (∀ c' seed, x ≠ .start c' seed) → impl.HostReachable c (impl.host h time x)

/-- What an implementation proves, for configuration `c` and runs of at most
`draws` key draws.

* `start`, `step`: the engine is the spec's transition system on every
  reachable state.
* `receiveSound`, `receiveIgnored`, `receiveComplete`: the binding gives the
  engine exactly the projection of each segment TCP accepted, and ignores
  exactly the segments §3.1 says to ignore.
* `sendSound`, `sendComplete`: the options sent are the codec's writing of
  the engine's options, and an output whose options can be written is sent.
* `progress`: the binding reports TCP's actual state.
* `openSocket`, `tcp`: TCP below, in the implementation's own types and read
  through `tcpView` and `effectView`, opens sockets as the TCP spec does,
  ignores a `SegmentIgnored` segment as a whole, excludes signaling duplicate
  ACKs from loss recovery before effects, and otherwise uses TCP's own step
  (`Obligations.tcp_ignored`, `tcpStepWith_ordinary`). This is the TCP engine's
  refinement, reused on the host's MPTCP sockets.
* `routeJoin`, `routeEstablished`, `routeOpen`, `liveKeys`: the host routes
  JOIN SYNs by token, segments of a bound subflow by tuple, and the SYN that
  opens a connection to a listening incarnation; it gives each new
  incarnation the live keys, refreshed at every possible draw.
* `entropy`: the keys are hard to guess.
* `empty`, `host`: the host, in the implementation's own type and read
  through `hostView`, starts empty and steps as `hostOf`, the composition of
  the parts above. It is what makes the other fields constrain a run: TCP's
  state is what `tcp`
  computes (`Obligations.host_tcp`), arriving segments reach the engine
  through `receive` and `route` (`Obligations.dispatch_segment`), every
  segment TCP accepts does, the RST that answers our SYN included
  (`Obligations.host_accepted`), and only those do
  (`Obligations.host_dropped`), a JOIN SYN whose token
  no incarnation has gets a RST with MP_TCPRST (`Obligations.host_refuse`,
  `Obligations.unknownJoin_iff`), outputs
  reach TCP through `send` (`Obligations.deliver_toTcp`), and the live keys
  and seeds reach the incarnations (`Obligations.host_start`,
  `Obligations.hostReachable`). -/
structure Obligations {σ τ ε η Seed : Type} (c : Config) (draws : Nat) (impl : Impl σ τ ε η Seed) :
    Prop where
  /-- RFC 8684 §3.1 and §3.3: a new incarnation is `Initial`. -/
  start : ∀ keys, impl.view (impl.start c keys) = Initial c keys
  /-- RFC 8684 §3 to §5: every admitted input has the spec's result. -/
  step : ValidConfig c → ∀ keys random st time input, impl.Reachable c keys random st →
    (impl.view st).now ≤ time → (input ≠ .tick → time = (impl.view st).now) →
    Allowed random (impl.view st) input →
    impl.view (impl.step random st time input) =
      finish (act random { impl.view st with now := time } input)
  /-- RFC 8684 §3 and §4: a delivered segment is the projection of the TCP
  segment with its decoded options. -/
  receiveSound : ∀ sub seg r, impl.receive sub seg = some r →
    r = segmentOf (sub.view impl.tcpView) seg (optionsOf (tcpFlags seg) (rawOptions seg))
  /-- RFC 8684 §3.1 and RFC 6824 §3.1: a segment to ignore is not delivered. -/
  receiveIgnored : ∀ sub seg, SegmentIgnored (tcpFlags seg) (rawOptions seg) →
    impl.receive sub seg = none
  /-- Every other segment TCP accepted is delivered. -/
  receiveComplete : ∀ sub seg, ¬ SegmentIgnored (tcpFlags seg) (rawOptions seg) →
    (impl.receive sub seg).isSome
  /-- RFC 8684 §3: the options sent are the codec's writing, in order. -/
  sendSound : ∀ r opts, impl.send r = some opts → SendWire r opts
  /-- An output whose options can be written is sent. -/
  sendComplete : ∀ r, (∃ opts, SendWire r opts) → (impl.send r).isSome
  /-- RFC 8684 §3, §3.3.4 and §3.3.5: TCP's actual state after an event. -/
  progress : ∀ sub after,
    impl.progress sub after = progressOf (sub.view impl.tcpView) (impl.tcpView after)
  /-- RFC 9293 §3.9.1.1 and §3.10.1: a new socket's TCP state is the TCP
  spec's (`socketTcb`). -/
  openSocket : ∀ config passive time,
    impl.tcpView (impl.openSocket config passive time) = socketTcb config passive time
  /-- RFC 6824 §3.1 and RFC 9293 §3.10: TCP on the host's MPTCP sockets
  silently ignores a segment to ignore before it processes it,
  excludes signaling duplicate ACKs from loss recovery, and otherwise uses
  TCP's step, as read through `tcpView` and `effectView`. -/
  tcp : ∀ t ch time e,
    (impl.tcpView (impl.tcpResult t ch time e).1, (impl.tcpResult t ch time e).2) =
      tcpStepWith (impl.tcpView t) ch time e
  /-- RFC 8684 §3.2: a JOIN SYN goes to the incarnation whose token it names,
  and to none when no keyed incarnation has that token; the host then refuses
  it (`Parts.refuse`, `Obligations.host_refuse`). -/
  routeJoin : ∀ conns r b id tok nonce, r.syn = true → r.ack = false →
    joinOption? r = some (MptcpEngine.MptcpOption.joinSyn b id tok nonce) →
    JoinDemultiplexed ((keyed (conns.map impl.view)).map joinKeysOf)
      (MptcpSpec.MptcpOption.joinSyn b id tok nonce)
      ((impl.route conns r).bind fun i => conns[i]?.map fun st => joinKeysOf (impl.view st))
  /-- RFC 8684 §3.2: any segment but a JOIN SYN, and an opening SYN only when
  its tuple is bound, goes to the incarnation its tuple is bound to, and to
  none when no binding has that tuple. Asked where each tuple is bound once
  (`BoundOnce`). -/
  routeEstablished : ∀ conns r, joinSynToken? r = none →
    (isOpeningSyn r = true → Bound (bindingsOf (conns.map impl.view)) (subflowTupleOf r.tuple)) →
    BoundOnce (bindingsOf (conns.map impl.view)) →
    EstablishedDemultiplexed (bindingsOf (conns.map impl.view)) (subflowTupleOf r.tuple)
      ((impl.route conns r).bind fun i => conns[i]?.map fun st => token (impl.view st).localKey)
  /-- RFC 8684 §3.1 and RFC 9293 §3.10.7.2: an opening SYN whose tuple is not
  bound goes to a listening incarnation (`ListenRouted`). -/
  routeOpen : ∀ conns r, isOpeningSyn r = true →
    ¬ Bound (bindingsOf (conns.map impl.view)) (subflowTupleOf r.tuple) →
    ListenRouted (conns.map impl.view) r.tuple
      ((impl.route conns r).bind fun i => conns[i]?.map impl.view)
  /-- RFC 8684 §3.1: fresh-key attempts see the other current incarnations' keys. -/
  liveKeys : ∀ conns, impl.liveKeys conns = liveKeysOf (conns.map impl.view)
  /-- RFC 8684 §3.1: "The key MUST be hard to guess." -/
  entropy : RandomSourceHardToGuess impl.seeds draws impl.entropy
  /-- The host starts with no incarnation, socket or queued item. -/
  empty : impl.hostView impl.empty = {}
  /-- RFC 8684 §3 to §3.3.5: the host's step is the composition of the
  parts. -/
  host : ∀ h time x, impl.hostView (impl.host h time x) = impl.hostOf (impl.hostView h) time x

/-- TCP's state and effects obey the complete MPTCP binding, including the
signaling duplicate-ACK exception, through the implementation's views. -/
theorem Obligations.tcpResult_step {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) {e : TcpSpec.Event}
    (t : τ) (ch : TcpSpec.Choice) (time : TcpSpec.Tick) :
    impl.tcpView (impl.tcpResult t ch time e).1 = (tcpStepWith (impl.tcpView t) ch time e).1 ∧
      (impl.tcpResult t ch time e).2 = (tcpStepWith (impl.tcpView t) ch time e).2 := by
  have := h.tcp t ch time e
  rw [← this]
  exact ⟨rfl, rfl⟩

/-- RFC 8684 §3.1: a new incarnation starts as `Initial` with the keys of the
host's live incarnations. -/
theorem Obligations.host_start {σ τ ε η Seed : Type} {c : Config} {draws : Nat} {impl : Impl σ τ ε η Seed}
    (h : Obligations c draws impl) (hs : η) (time : Nat) (seed : Seed) :
    (impl.hostView (impl.host hs time (.start c seed))).conns =
      (impl.hostView hs).conns ++
        [(seed, impl.start c (impl.liveKeys ((impl.hostView hs).conns.map (·.2))))] ∧
    impl.view (impl.start c (impl.liveKeys ((impl.hostView hs).conns.map (·.2)))) =
      Initial c (liveKeysOf (((impl.hostView hs).conns.map (·.2)).map impl.view)) := by
  refine ⟨by rw [h.host]; rfl, ?_⟩
  rw [h.start, h.liveKeys]

/-- RFC 8684 §3 and §3.2: a segment reaches an incarnation of the host as the
projection of the TCP segment, with its decoded options, on the path its
tuple has in that incarnation. -/
theorem Obligations.dispatch_segment {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) {hs : Host σ τ Seed} {sub : Subflow τ}
    {seg : TcpSpec.Segment} {keep : Bool} {i : Nat} {input : Input}
    (hd : impl.dispatch hs sub seg keep = some (i, input)) :
    ∃ e, hs.conns[i]? = some e ∧ impl.route (hs.conns.map (·.2))
        (segmentOf ({ sub with path := 0 }.view impl.tcpView) seg
          (optionsOf (tcpFlags seg) (rawOptions seg))) = some i ∧
      input = .packet (segmentOf
        ({ sub with path := pathFor (impl.view e.2) sub.tuple }.view impl.tcpView) seg
        (optionsOf (tcpFlags seg) (rawOptions seg))) keep := by
  simp only [Parts.dispatch, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
  obtain ⟨r, hr, j, hj, e, he, hie⟩ := hd
  cases hie
  have := h.receiveSound _ _ _ hr
  subst this
  exact ⟨e, he, hj, rfl⟩

theorem Impl.deliver_conns {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (i : Nat) :
    ∀ (outs : List Output) (h : Host σ τ Seed),
      (impl.deliver h i outs).conns = h.conns ∧ (impl.deliver h i outs).sockets = h.sockets
  | [], _ => ⟨rfl, rfl⟩
  | o :: rest, h => by
    have hone : (impl.deliverOne h i o).conns = h.conns ∧
        (impl.deliverOne h i o).sockets = h.sockets := by
      unfold Parts.deliverOne
      split
      · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have := impl.deliver_conns i rest (impl.deliverOne h i o)
    exact ⟨this.1.trans hone.1, this.2.trans hone.2⟩

theorem Impl.deliverOne_toTcp {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (i : Nat)
    (o : Output) : (impl.deliverOne h i o).toTcp = h.toTcp ++ (impl.requestOf o).toList := by
  cases o with
  | transmit r =>
    simp only [Parts.deliverOne, Parts.requestOf]
    cases impl.send r <;> simp
  | _ => simp [Parts.deliverOne, Parts.requestOf]

/-- RFC 8684 §3: the requests a delivery hands to TCP are the `transmit`
outputs, in order, each with the options `send` writes. -/
theorem Impl.deliver_toTcp {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (i : Nat) :
    ∀ (outs : List Output) (h : Host σ τ Seed),
      (impl.deliver h i outs).toTcp = h.toTcp ++ outs.filterMap impl.requestOf
  | [], _ => by simp [Parts.deliver]
  | o :: rest, h => by
    unfold Parts.deliver
    rw [impl.deliver_toTcp i rest, impl.deliverOne_toTcp]
    cases hq : impl.requestOf o <;> simp [hq]

theorem Impl.deliverOne_toApp {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (i : Nat)
    (o : Output) : (impl.deliverOne h i o).toApp = h.toApp ++ (impl.reportOf i o).toList := by
  cases o with
  | transmit r =>
    simp only [Parts.deliverOne, Parts.reportOf]
    cases impl.send r <;> simp
  | _ => simp [Parts.deliverOne, Parts.reportOf]

/-- RFC 8684 §3: what a delivery tells the application, in order. -/
theorem Impl.deliver_toApp {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (i : Nat) :
    ∀ (outs : List Output) (h : Host σ τ Seed),
      (impl.deliver h i outs).toApp = h.toApp ++ outs.filterMap (impl.reportOf i)
  | [], _ => by simp [Parts.deliver]
  | o :: rest, h => by
    unfold Parts.deliver
    rw [impl.deliver_toApp i rest, impl.deliverOne_toApp]
    cases hq : impl.reportOf i o <;> simp [hq]

/-- RFC 8684 §3: no `transmit` is dropped silently. Each one a delivery
hands on either reaches TCP as a request for that segment, or the
application is told it was not sent. -/
theorem Impl.deliver_accounted {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed)
    (h : Host σ τ Seed) (i : Nat) (outs : List Output) (r : Segment)
    (emitted : .transmit r ∈ outs) :
    (∃ request ∈ (impl.deliver h i outs).toTcp, request.segment = r) ∨
      (i, .refused .unsendable) ∈ (impl.deliver h i outs).toApp := by
  rw [impl.deliver_toTcp, impl.deliver_toApp]
  cases hsend : impl.send r with
  | some opts =>
    exact .inl ⟨⟨r.tuple, r, opts⟩,
      List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, emitted, by simp [Parts.requestOf, hsend]⟩),
      rfl⟩
  | none =>
    exact .inr (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_, emitted, by simp [Parts.reportOf, hsend]⟩))

/-- RFC 8684 §3: every request a delivery hands to TCP is a `transmit` output
on its own tuple with the codec's writing of its options, and every
`transmit` whose options can be written is handed to TCP. -/
theorem Obligations.deliver_toTcp {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (hs : Host σ τ Seed) (i : Nat)
    (outs : List Output) :
    (∀ q ∈ (impl.deliver hs i outs).toTcp, q ∈ hs.toTcp ∨
      (.transmit q.segment ∈ outs ∧ q.tuple = q.segment.tuple ∧ SendWire q.segment q.options)) ∧
    (∀ r, .transmit r ∈ outs → (∃ opts, SendWire r opts) →
      ∃ q ∈ (impl.deliver hs i outs).toTcp, q.segment = r) := by
  rw [impl.deliver_toTcp]
  refine ⟨fun q hq => ?_, fun r hr hw => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact .inl hq
    · obtain ⟨o, ho, hoq⟩ := List.mem_filterMap.mp hq
      cases o with
      | transmit r =>
        obtain ⟨opts, hopts, rfl⟩ := Option.map_eq_some_iff.mp hoq
        exact .inr ⟨ho, rfl, h.sendSound _ _ hopts⟩
      | _ => cases hoq
  · obtain ⟨opts, hopts⟩ := Option.isSome_iff_exists.mp (h.sendComplete r hw)
    refine ⟨⟨r.tuple, r, opts⟩, List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hr, ?_⟩), rfl⟩
    simp [Parts.requestOf, hopts]

theorem Impl.feed_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (time i : Nat)
    (x : Input) : (impl.feed h time i x).sockets = h.sockets := by
  unfold Parts.feed
  split
  · rfl
  · split
    · exact (impl.deliver_conns i _ _).2
    · split <;> rfl

theorem Impl.refreshKeys_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed)
    (h : Host σ τ Seed) (time i : Nat) (x : Input) :
    (impl.refreshKeys h time i x).sockets = h.sockets := by
  unfold Parts.refreshKeys
  split
  · rfl
  · dsimp only
    split
    · exact impl.feed_sockets ..
    · rfl

theorem Impl.give_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (time i : Nat)
    (x : Input) : (impl.give h time i x).sockets = h.sockets := by
  unfold Parts.give
  split
  · rfl
  · split <;> simp only [Parts.giveOne, Impl.feed_sockets, Impl.refreshKeys_sockets]

theorem Impl.arrive_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (time : Nat)
    (sub : Subflow τ) (seg : TcpSpec.Segment) (keep : Bool) :
    (impl.arrive h time sub seg keep).sockets = h.sockets := by
  unfold Parts.arrive
  split
  · rfl
  · exact impl.give_sockets _ _ _ _

theorem Impl.report_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (time : Nat)
    (t : Tuple) (after : τ) (irs : Int) :
    (impl.report h time t after irs).sockets = h.sockets := by
  unfold Parts.report
  split
  · rfl
  · exact impl.give_sockets _ _ _ _

theorem Impl.tell_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (time : Nat)
    (t : Tuple) (f : Path → Option Input) : (impl.tell h time t f).sockets = h.sockets := by
  unfold Parts.tell
  split
  · rfl
  · split
    · rfl
    · exact impl.give_sockets _ _ _ _

theorem Impl.endPath_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed) (time : Nat)
    (t : Tuple) (e : Option PathEnd) : (impl.endPath h time t e).sockets = h.sockets := by
  unfold Parts.endPath
  split
  · rfl
  · exact impl.tell_sockets _ _ _ _

theorem Impl.beforeArrival_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed)
    (time k : Nat) (sock : Socket τ) (result : τ × List TcpSpec.Effect)
    (irs : Option Int) (reopens : Bool) (ack : Option Nat) :
    (impl.beforeArrival h time k sock result irs reopens ack).sockets =
      (h.afterTcp k sock result (keptIrs (impl.tcpView result.1) irs)).sockets := by
  cases reopens <;> cases ack <;>
    simp only [Parts.beforeArrival, Bool.false_eq_true, ↓reduceIte, Impl.tell_sockets,
      Impl.endPath_sockets]

theorem Impl.afterArrival_sockets {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (h : Host σ τ Seed)
    (time : Nat) (sock : Socket τ) (result : τ × List TcpSpec.Effect)
    (irs : Option Int) (reopens : Bool) :
    (impl.afterArrival h time sock result irs reopens).sockets = h.sockets := by
  cases irs <;> cases reopens <;>
    simp only [Parts.afterArrival, Bool.false_eq_true, ↓reduceIte, Impl.tell_sockets,
      Impl.endPath_sockets, Impl.report_sockets]

/-- RFC 9293 §3.10 and RFC 8684 §3.3.1: after a TCP event on a socket that
does not bring in a segment to ignore or a JOIN SYN to refuse, the host keeps
TCP's step of the state it kept for that socket, whose view obeys the MPTCP
TCP binding, including its signaling exception. The socket's initial receive sequence number is set by an
accepted SYN that starts a receive sequence (`irsAfter`) and kept while TCP
has one (`keptIrs`). -/
theorem Obligations.host_tcp {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (hs : η) (time k : Nat)
    (ch : TcpSpec.Choice) (e : TcpSpec.Event) (keep : Bool) (sock : Socket τ)
    (hk : (impl.hostView hs).sockets[k]? = some sock) (he : ¬ EventIgnored e)
    (hn : impl.joinRefused (impl.hostView hs)
      (sock.subflow impl.tcpView (irsAfter (impl.tcpView sock.tcb) sock.irs
        (acceptedArrival (impl.tcpView sock.tcb) ch time e)))
      (acceptedArrival (impl.tcpView sock.tcb) ch time e) = none) :
    ∃ after, (impl.hostView (impl.host hs time (.tcp k ch e keep))).sockets[k]? =
        some ⟨sock.tuple, after, keptIrs (impl.tcpView after)
          (irsAfter (impl.tcpView sock.tcb) sock.irs
            (acceptedArrival (impl.tcpView sock.tcb) ch time e))⟩ ∧
      impl.tcpView after = (tcpStepWith (impl.tcpView sock.tcb) ch time e).1 := by
  refine ⟨(impl.tcpResult sock.tcb ch time e).1, ?_,
    (h.tcpResult_step sock.tcb ch _).1⟩
  rw [h.host]
  have hlen : k < (impl.hostView hs).sockets.length := (List.getElem?_eq_some_iff.mp hk).1
  have hset : ∀ g : Host σ τ Seed, g.sockets = ((impl.hostView hs).afterTcp k sock
      (impl.tcpResult sock.tcb ch time e)
      (keptIrs (impl.tcpView (impl.tcpResult sock.tcb ch time e).1)
        (irsAfter (impl.tcpView sock.tcb) sock.irs
          (acceptedArrival (impl.tcpView sock.tcb) ch time e)))).sockets →
      g.sockets[k]? =
        some ⟨sock.tuple, (impl.tcpResult sock.tcb ch time e).1,
          keptIrs (impl.tcpView (impl.tcpResult sock.tcb ch time e).1)
            (irsAfter (impl.tcpView sock.tcb) sock.irs
              (acceptedArrival (impl.tcpView sock.tcb) ch time e))⟩ := by
    intro g hg
    rw [hg]
    simp [Host.afterTcp, hlen]
  simp only [Parts.hostOf, Parts.tcpEvent, he, ↓reduceIte, hk, hn]
  apply hset
  rw [Impl.afterArrival_sockets]
  split
  · rw [Impl.beforeArrival_sockets]
  · rw [Impl.arrive_sockets, Impl.beforeArrival_sockets]

/-- The incarnations of a host each run with the random source of a seed
from the entropy service, from a state reachable from `start`. -/
def Impl.HostInv {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) (c : Config) (h : Host σ τ Seed) : Prop :=
  ∀ e ∈ h.conns, e.1 ∈ impl.seeds ∧ ∃ keys, impl.Reachable c keys (impl.entropy e.1) e.2

theorem Impl.feed_inv {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) {c : Config} {h : Host σ τ Seed}
    (hi : impl.HostInv c h) (time i : Nat) (x : Input) : impl.HostInv c (impl.feed h time i x) := by
  unfold Parts.feed
  split
  · exact hi
  · next old hold =>
    split
    · next hadm =>
      intro e he
      rw [(impl.deliver_conns i _ _).1] at he
      rcases List.mem_or_eq_of_mem_set he with he | he
      · exact hi e he
      · subst he
        obtain ⟨hseed, keys, hreach⟩ := hi old (List.mem_of_getElem? hold)
        obtain ⟨hle, ht, ha⟩ := hadm
        exact ⟨hseed, keys, .step hreach hle ht ha⟩
    · split <;> exact hi

theorem Impl.refreshKeys_inv {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed)
    {c : Config} {h : Host σ τ Seed} (hi : impl.HostInv c h) (time i : Nat) (x : Input) :
    impl.HostInv c (impl.refreshKeys h time i x) := by
  unfold Parts.refreshKeys
  split
  · exact hi
  · dsimp only
    split
    · exact impl.feed_inv hi _ _ _
    · exact hi

theorem Impl.give_inv {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) {c : Config} {h : Host σ τ Seed}
    (hi : impl.HostInv c h) (time i : Nat) (x : Input) : impl.HostInv c (impl.give h time i x) := by
  have giveOne {g : Host σ τ Seed} (hg : impl.HostInv c g) (x : Input) :
      impl.HostInv c (impl.giveOne g time i x) :=
    impl.feed_inv (impl.refreshKeys_inv hg time i x) time i x
  unfold Parts.give
  split
  · exact hi
  · split
    · exact giveOne (giveOne hi .tick) x
    · exact giveOne hi x

theorem Impl.tell_inv {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) {c : Config} {h : Host σ τ Seed}
    (hi : impl.HostInv c h) (time : Nat) (t : Tuple) (f : Path → Option Input) :
    impl.HostInv c (impl.tell h time t f) := by
  unfold Parts.tell
  split
  · exact hi
  · split
    · exact hi
    · exact impl.give_inv hi _ _ _

theorem Impl.endPath_inv {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) {c : Config} {h : Host σ τ Seed}
    (hi : impl.HostInv c h) (time : Nat) (t : Tuple) (e : Option PathEnd) :
    impl.HostInv c (impl.endPath h time t e) := by
  unfold Parts.endPath
  split
  · exact hi
  · exact impl.tell_inv hi _ _ _

theorem Impl.tcpEvent_inv {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) {c : Config} {h : Host σ τ Seed}
    (hi : impl.HostInv c h) (time k : Nat) (ch : TcpSpec.Choice) (e : TcpSpec.Event)
    (keep : Bool) : impl.HostInv c (impl.tcpEvent h time k ch e keep) := by
  have before : ∀ sock result irs reopens ack,
      impl.HostInv c (impl.beforeArrival h time k sock result irs reopens ack) := by
    intro sock result irs reopens ack
    have h1 : impl.HostInv c (h.afterTcp k sock result (keptIrs (impl.tcpView result.1) irs)) := hi
    cases reopens <;> cases ack <;>
      simp only [Parts.beforeArrival, Bool.false_eq_true, ↓reduceIte]
    · exact h1
    · exact impl.tell_inv h1 _ _ _
    · exact impl.endPath_inv h1 _ _ _
    · exact impl.tell_inv (impl.endPath_inv h1 _ _ _) _ _ _
  have after : ∀ g, impl.HostInv c g → ∀ sock result irs reopens,
      impl.HostInv c (impl.afterArrival g time sock result irs reopens) := by
    intro g hg sock result irs reopens
    have hr : ∀ t after i, impl.HostInv c (impl.report g time t after i) := by
      intro t after i
      unfold Parts.report
      split
      · exact hg
      · exact impl.give_inv hg _ _ _
    cases irs <;> cases reopens <;>
      simp only [Parts.afterArrival, Bool.false_eq_true, ↓reduceIte]
    · exact impl.endPath_inv (impl.tell_inv hg _ _ _) _ _ _
    · exact impl.tell_inv hg _ _ _
    · exact impl.endPath_inv (impl.tell_inv (hr _ _ _) _ _ _) _ _ _
    · exact impl.tell_inv (hr _ _ _) _ _ _
  unfold Parts.tcpEvent
  split
  · exact hi
  · split
    · exact hi
    · next sock _ =>
      dsimp only
      split
      · exact hi
      · apply after
        split
        · exact before _ _ _ _ _
        · unfold Parts.arrive
          split
          · exact before _ _ _ _ _
          · exact impl.give_inv (before _ _ _ _ _) _ _ _

/-- RFC 8684 §3.1: every incarnation of a reachable host runs with the random
source of a seed from the entropy service, and is a reachable state of the
engine from `start`. -/
theorem Obligations.hostReachable {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) {hs : η}
    (hr : impl.HostReachable c hs) : impl.HostInv c (impl.hostView hs) := by
  induction hr with
  | empty => intro e he; rw [h.empty] at he; cases he
  | @start hs time seed _ hseed ih =>
    intro e he
    rw [(h.host_start hs time seed).1] at he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨hseed, _, .start⟩
  | @step hs time x _ hx ih =>
    rw [h.host]
    cases x with
    | start c' seed => exact absurd rfl (hx c' seed)
    | socket => simp only [Parts.hostOf]; split <;> exact ih
    | tcp => exact impl.tcpEvent_inv ih _ _ _ _ _
    | input i y =>
      simp only [Parts.hostOf]
      split
      · split
        · exact ih
        · exact impl.give_inv ih _ _ _
      · exact ih
    | drain =>
      intro e he
      simp only [Parts.hostOf] at he
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
      obtain ⟨hseed, keys, reached⟩ := ih old hold
      exact ⟨hseed, keys, .step reached (Nat.le_refl _) (fun _ => rfl) True.intro⟩

/-- Every admitted transition returns a state in which finalization has
already run, so consuming its output cannot trigger a second close. -/
theorem Obligations.reachable_finished {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (valid : ValidConfig c)
    {keys : List UInt64} {random : RandomSource} {st : σ}
    (reached : impl.Reachable c keys random st) : finish (impl.view st) = impl.view st := by
  cases reached with
  | start => rw [h.start]; rfl
  | step hr hle ht ha =>
    rw [h.step valid _ _ _ _ _ hr hle ht ha]
    exact finish_idempotent _

/-- Consuming an incarnation's output preserves its complete protocol state. -/
theorem Obligations.drain_step {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (valid : ValidConfig c)
    {keys : List UInt64} {random : RandomSource} {st : σ}
    (reached : impl.Reachable c keys random st) :
    impl.view (impl.step random st (impl.view st).now .drain) =
      { impl.view st with output := [] } := by
  rw [h.step valid keys random st (impl.view st).now .drain reached
    (Nat.le_refl _) (fun _ => rfl) True.intro]
  change finish { impl.view st with output := [] } = _
  have normalized := h.reachable_finished valid reached
  calc
    _ = finish { finish (impl.view st) with output := [] } := by rw [normalized]
    _ = { finish (impl.view st) with output := [] } := finish_clear_output _
    _ = { impl.view st with output := [] } := by rw [normalized]

/-- Host queue consumption also consumes every incarnation's handed-on
outputs; the engine cannot retain an ever-growing copy of that history. -/
theorem Obligations.host_drain {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (valid : ValidConfig c)
    {hs : η} (reached : impl.HostReachable c hs) (time : Nat) :
    ∀ e ∈ (impl.hostView (impl.host hs time .drain)).conns, (impl.view e.2).output = [] := by
  rw [h.host]
  intro e he
  simp only [Parts.hostOf] at he
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, keys, hr⟩ := h.hostReachable reached old hold
  rw [h.drain_step valid hr]

/-- An admitted input on a reachable state is a `Step`. -/
theorem Obligations.step_Step {σ τ ε η Seed : Type} {c : Config} {draws : Nat} {impl : Impl σ τ ε η Seed}
    (h : Obligations c draws impl) (hc : ValidConfig c) {keys : List UInt64}
    {random : RandomSource} {st : σ} {time : Nat} {input : Input}
    (hr : impl.Reachable c keys random st) (hle : (impl.view st).now ≤ time)
    (ht : input ≠ .tick → time = (impl.view st).now)
    (ha : Allowed random (impl.view st) input) :
    Step random (impl.view st) time input (impl.view (impl.step random st time input)) :=
  ⟨hle, ht, ha, h.step hc keys random st time input hr hle ht ha⟩

/-- The implementation's events are a spec `Run` from `Initial`. -/
theorem Obligations.run {σ τ ε η Seed : Type} {c : Config} {draws : Nat} {impl : Impl σ τ ε η Seed}
    (h : Obligations c draws impl) (hc : ValidConfig c) (keys : List UInt64)
    (random : RandomSource) (steps : List (Nat × Input))
    (ha : impl.Admits random (impl.start c keys) steps) :
    Run random (Initial c keys) (impl.events random (impl.start c keys) steps) := by
  have go : ∀ (steps : List (Nat × Input)) (st : σ), impl.Reachable c keys random st →
      impl.Admits random st steps → Run random (impl.view st) (impl.events random st steps) := by
    intro steps
    induction steps with
    | nil => intro _ _ _; trivial
    | cons x rest ih =>
      obtain ⟨time, input⟩ := x
      intro st hr ⟨⟨hle, ht, hal⟩, hrest⟩
      exact ⟨h.step_Step hc hr hle ht hal, ih _ (.step hr hle ht hal) hrest⟩
  have := go steps _ .start ha
  rwa [h.start] at this

/-- The spec's own transition system meets `start` and `step`. -/
theorem start_step_of_spec {τ ε η Seed : Type} (impl : Impl State τ ε η Seed) (c : Config)
    (hs : impl.start = Initial) (hv : impl.view = id)
    (ht : impl.step = fun random s time input => finish (act random { s with now := time } input)) :
    (∀ keys, impl.view (impl.start c keys) = Initial c keys) ∧
    (∀ keys random st time input, impl.Reachable c keys random st →
      (impl.view st).now ≤ time → (input ≠ .tick → time = (impl.view st).now) →
      Allowed random (impl.view st) input →
      impl.view (impl.step random st time input) =
        finish (act random { impl.view st with now := time } input)) := by
  refine ⟨fun keys => by simp [hs, hv], fun keys random st time input _ _ _ _ => by simp [hv, ht]⟩

/-- RFC 6824 §3.1: an event that brings in a segment to ignore leaves TCP's
state as it was, as read, and sends nothing. -/
theorem Obligations.tcp_ignored {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) {e : TcpSpec.Event}
    (he : EventIgnored e) (t : τ) (ch : TcpSpec.Choice) (time : TcpSpec.Tick) :
    impl.tcpView (impl.tcp t ch time e).1 = impl.tcpView t ∧ (impl.tcp t ch time e).2 = [] := by
  have := h.tcp t ch time e
  unfold tcpStepWith at this
  rw [ite_eq_left_of_eq_true _ _ (eq_true he)] at this
  simp only [Parts.tcpResult, Prod.mk.injEq, List.map_eq_nil_iff] at this
  exact this

/-- RFC 6824 §3.1: a TCP event that brings in a segment to ignore leaves the
host as it was: no incarnation, socket or queue changes. -/
theorem Obligations.host_ignored {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (hs : η) (time k : Nat)
    (ch : TcpSpec.Choice) (e : TcpSpec.Event) (keep : Bool) (he : EventIgnored e) :
    impl.hostView (impl.host hs time (.tcp k ch e keep)) = impl.hostView hs := by
  rw [h.host]
  simp [Parts.hostOf, Parts.tcpEvent, he]

/-- RFC 8684 §3, §3.1 and RFC 5961: a TCP event whose segment TCP does not
accept gives no incarnation a `packet`. The host keeps TCP's step and its
effects (the TCP spec's step, as read: `Obligations.tcpResult_step`), tells a
rejected handshake ACK, and then reports TCP's state, its retransmission
timeout and the end of its connection to the incarnation holding the
subflow, as for an event that brings in no segment. -/
theorem Obligations.host_dropped {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (hs : η) (time k : Nat)
    (ch : TcpSpec.Choice) (e : TcpSpec.Event) (keep : Bool) (sock : Socket τ)
    (hk : (impl.hostView hs).sockets[k]? = some sock) (he : ¬ EventIgnored e)
    (hd : ¬ TcpAccepts (impl.tcpView sock.tcb) ch time e) :
    impl.hostView (impl.host hs time (.tcp k ch e keep)) =
      let step := impl.tcpResult sock.tcb ch time e
      impl.afterArrival (impl.beforeArrival (impl.hostView hs) time k sock step sock.irs false
          (handshakeAckOf (impl.tcpView sock.tcb) time e))
        time sock step sock.irs false := by
  have ha : acceptedArrival (impl.tcpView sock.tcb) ch time e = none := by
    simp [acceptedArrival, hd]
  rw [h.host]
  simp only [Parts.hostOf, Parts.tcpEvent, he, ↓reduceIte, hk, ha, irsAfter,
    Parts.joinRefused, Option.any_none]

/-- RFC 8684 §3, §3.2 and §3.6: a TCP event whose segment `seg` TCP accepts,
and which the host does not refuse, gives `seg` to its incarnation
(`arrive`, then `dispatch_segment`), read against TCP's state before the
event. This holds before TCP has a receive sequence too: the RST that answers
our SYN in SYN-SENT reaches the engine. No handshake ACK error is told (TCP
took the ACK, `acceptedArrival_handshakeAck`). TCP's state, its
retransmission timeout and the end of its connection follow
(`afterArrival`); for a SYN that starts a receive sequence (`opensReceive`),
the end of TCP's connection, which only a TIME-WAIT reopen has, is told
before it (`beforeArrival`). -/
theorem Obligations.host_accepted {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (hs : η) (time k : Nat)
    (ch : TcpSpec.Choice) (e : TcpSpec.Event) (keep : Bool) (sock : Socket τ)
    (hk : (impl.hostView hs).sockets[k]? = some sock) (he : ¬ EventIgnored e)
    (seg : TcpSpec.Segment)
    (ha : acceptedArrival (impl.tcpView sock.tcb) ch time e = some seg)
    (hn : impl.unknownJoin (impl.hostView hs)
      (sock.subflow impl.tcpView (irsAfter (impl.tcpView sock.tcb) sock.irs (some seg))) seg =
        false) :
    impl.hostView (impl.host hs time (.tcp k ch e keep)) =
      let step := impl.tcpResult sock.tcb ch time e
      let irs := irsAfter (impl.tcpView sock.tcb) sock.irs (some seg)
      let reopens := opensReceive (impl.tcpView sock.tcb) seg
      impl.afterArrival
        (impl.arrive (impl.beforeArrival (impl.hostView hs) time k sock step irs reopens none)
          time (sock.subflow impl.tcpView irs) seg keep)
        time sock step irs reopens := by
  have hh : handshakeAckOf (impl.tcpView sock.tcb) time e = none :=
    Classical.byContradiction fun hx => by
      rw [acceptedArrival_handshakeAck _ ch _ e hx] at ha
      cases ha
  rw [h.host]
  simp only [Parts.hostOf, Parts.tcpEvent, he, ↓reduceIte, hk, ha, Parts.joinRefused, hn,
    Bool.false_eq_true, hh, Option.any_some]

/-- RFC 8684 §3.3.3 and §3.7: telling the end of TCP's connection gives the
incarnation that holds the live subflow (`ownerOf`) the input for that
subflow's path (`endInput`). -/
theorem Parts.endPath_owner {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed) (time : Nat)
    (t : Tuple) (e : PathEnd) (i id : Nat) (st : Seed × σ) (p : Path)
    (ho : ownerOf (h.conns.map fun c => impl.view c.2) t = some (i, id))
    (hi : h.conns[i]? = some st) (hp : getPath (impl.view st.2) id = some p) :
    impl.endPath h time t (some e) = impl.give h time i (endInput p e) := by
  simp only [Parts.endPath, Parts.tell, ho, hi, Option.bind_some, hp]

/-- When no incarnation holds a live subflow with the socket's tuple and the
socket has no initial receive sequence number, nothing after the arrival
reaches an incarnation. -/
theorem Parts.afterArrival_noOwner {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed) (h : Host σ τ Seed)
    (time : Nat) (sock : Socket τ) (result : τ × List TcpSpec.Effect) (reopens : Bool)
    (ho : ownerOf (h.conns.map fun c => impl.view c.2) sock.tuple = none) :
    impl.afterArrival h time sock result none reopens = h := by
  cases reopens
  · simp only [Parts.afterArrival, Parts.endPath, Parts.tell, ho, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  · simp only [Parts.afterArrival, Parts.tell, ho, ↓reduceIte]

/-- RFC 9293 §3.8.3, §3.10.5 and §3.10.7: a step that leaves a connection for
CLOSED and reports a reset (a RST, a timeout, a refusal, an abort) ends the
subflow as failed. -/
theorem pathEndOf_reset (before after : TcpSpec.Tcb) (effects : List TcpSpec.Effect)
    (hc : connected before = true) (ha : after.state = .closed)
    (hr : TcpSpec.Effect.reset ∈ effects) : pathEndOf before after effects = some .failed := by
  simp only [connected, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  simp [pathEndOf, connected, hc, ha, hr]

/-- RFC 9293 §3.10.7.4: a passive SYN-RECEIVED that returns to LISTEN, which
TCP does with no effect, ends the subflow as failed. -/
theorem pathEndOf_returnToListen (t : TcpSpec.Tcb) (hs : t.state = .synReceived) :
    pathEndOf t (TcpSpec.returnToListen t) [] = some .failed := by
  simp [pathEndOf, connected, hs, TcpSpec.returnToListen]

/-- RFC 9293 §3.6, §3.10.7.4 and RFC 6191 §2: a step that leaves TIME-WAIT
(its timer, a RST, a SYN that reopens it) and reports no reset ends the
subflow as closed. -/
theorem pathEndOf_timeWait (before after : TcpSpec.Tcb) (effects : List TcpSpec.Effect)
    (hb : before.state = .timeWait) (ha : after.state ≠ .timeWait)
    (hr : TcpSpec.Effect.reset ∉ effects) : pathEndOf before after effects = some .closed := by
  simp [pathEndOf, connected, hb, ha, hr]

/-- A step between two states that both hold a connection, other than one
out of TIME-WAIT, ends nothing. -/
theorem pathEndOf_none (before after : TcpSpec.Tcb) (effects : List TcpSpec.Effect)
    (ha : connected after = true) (hb : before.state ≠ .timeWait) :
    pathEndOf before after effects = none := by
  simp [pathEndOf, ha, hb]

/-- RFC 9293 §3.3.2: a step from CLOSED or LISTEN, where TCP holds no
connection, ends nothing. So for an accepted SYN on a closed socket or a
listener, `beforeArrival` has no end to tell before it. -/
theorem pathEndOf_notConnected (before after : TcpSpec.Tcb) (effects : List TcpSpec.Effect)
    (hb : connected before = false) : pathEndOf before after effects = none := by
  simp [pathEndOf, hb]

/-- RFC 8684 §3.2: the host refuses exactly the JOIN SYNs whose token no keyed
incarnation has. -/
theorem Obligations.unknownJoin_iff {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (hs : Host σ τ Seed) (sub : Subflow τ)
    (seg : TcpSpec.Segment) :
    impl.unknownJoin hs sub seg = true ↔
      ∃ r b id tok nonce, impl.receive { sub with path := 0 } seg = some r ∧
        r.syn = true ∧ r.ack = false ∧
        joinOption? r = some (MptcpEngine.MptcpOption.joinSyn b id tok nonce) ∧
        ¬ ∃ k ∈ (keyed ((hs.conns.map (·.2)).map impl.view)).map joinKeysOf, token k.keyB = tok := by
  have sel : ∀ r b id tok nonce, r.syn = true → r.ack = false →
      joinOption? r = some (MptcpEngine.MptcpOption.joinSyn b id tok nonce) →
      (((impl.route (hs.conns.map (·.2)) r).bind fun i => hs.conns[i]?).isNone = true ↔
        ¬ ∃ k ∈ (keyed ((hs.conns.map (·.2)).map impl.view)).map joinKeysOf, token k.keyB = tok) := by
    intro r b id tok nonce hsyn hack hj
    have hr := h.routeJoin (hs.conns.map (·.2)) r b id tok nonce hsyn hack hj
    cases hroute : impl.route (hs.conns.map (·.2)) r with
    | none => simpa [hroute, JoinDemultiplexed] using hr
    | some i =>
      simp only [hroute, Option.bind_some, List.getElem?_map] at hr ⊢
      cases hc : hs.conns[i]? with
      | none => simpa [hc, JoinDemultiplexed] using hr
      | some e =>
        simp only [hc, Option.map_some, JoinDemultiplexed] at hr
        simp only [Option.isNone_some, Bool.false_eq_true, false_iff, Classical.not_not]
        exact ⟨_, hr.1, hr.2⟩
  constructor
  · intro hu
    unfold Parts.unknownJoin at hu
    split at hu
    · cases hu
    · next r hrecv =>
      simp only [Bool.and_eq_true] at hu
      obtain ⟨tok, htok⟩ := Option.isSome_iff_exists.mp hu.1
      unfold joinSynToken? at htok
      split at htok
      · next hsa =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsa
        split at htok
        · next b id tok' nonce hj =>
          cases htok
          exact ⟨r, b, id, tok, nonce, hrecv, hsa.1, hsa.2, hj,
            (sel r b id tok nonce hsa.1 hsa.2 hj).mp hu.2⟩
        · cases htok
      · cases htok
  · rintro ⟨r, b, id, tok, nonce, hrecv, hsyn, hack, hj, hn⟩
    unfold Parts.unknownJoin
    rw [hrecv]
    simp only [joinSynToken?_eq hsyn hack hj, Option.isSome_some, Bool.true_and]
    exact (sel r b id tok nonce hsyn hack hj).mpr hn

/-- RFC 8684 §3.6, Figure 15: the MP_TCPRST of `refusalSegment` has a
writing: Kind 30, Length 4, subtype 8 with T = 0, and reason 1 ("MPTCP
specific error"). -/
theorem refusal_sendWire (t : Tuple) : SendWire (refusalSegment t) [tcpOptionOf [30, 4, 0x80, 1]] :=
  ⟨[[30, 4, 0x80, 1]], rfl, by
    intro p hp
    simp only [refusalSegment, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hp
    subst hp
    show Encodes ⟨false, false, true⟩ (.tcpRst false .mptcpSpecific) [30, 4, 0x80, 1]
    refine ⟨rfl, ?_, trivial, rfl⟩
    simp [MptcpSpec.senderReservedZero, MptcpSpec.stJoin, MptcpSpec.stDss, MptcpSpec.stAddAddr,
      MptcpSpec.stTcpRst], rfl⟩

/-- RFC 8684 §3.2, §3.6 and §3.9: a JOIN SYN the host refuses gets TCP's
reset for a closed port, carrying the codec's writing of MP_TCPRST with
reason "MPTCP specific error". No incarnation, socket or other queue
changes, so TCP sends no SYN/ACK. -/
theorem Obligations.host_refuse {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (h : Obligations c draws impl) (hs : η) (time k : Nat)
    (ch : TcpSpec.Choice) (e : TcpSpec.Event) (keep : Bool) (sock : Socket τ)
    (hk : (impl.hostView hs).sockets[k]? = some sock) (he : ¬ EventIgnored e)
    (seg : TcpSpec.Segment)
    (hr : impl.joinRefused (impl.hostView hs)
      (sock.subflow impl.tcpView (irsAfter (impl.tcpView sock.tcb) sock.irs
        (acceptedArrival (impl.tcpView sock.tcb) ch time e)))
      (acceptedArrival (impl.tcpView sock.tcb) ch time e) = some seg) :
    ∃ opts, SendWire (refusalSegment sock.tuple) opts ∧
      impl.hostView (impl.host hs time (.tcp k ch e keep)) =
        { impl.hostView hs with
          tcpEffects := (impl.hostView hs).tcpEffects ++ refusalEffects sock.tuple opts seg } := by
  obtain ⟨opts, hopts⟩ := Option.isSome_iff_exists.mp
    (h.sendComplete (refusalSegment sock.tuple) ⟨_, refusal_sendWire sock.tuple⟩)
  refine ⟨opts, h.sendSound _ _ hopts, ?_⟩
  rw [h.host]
  simp only [Parts.hostOf, Parts.tcpEvent, he, ↓reduceIte, hk, hr, Parts.refuse, hopts,
    Option.getD_some]

/-! ### The obligations can be met -/

/-- A live subflow of `s` with flow `f`. -/
def bindsFlow (s : State) (f : SubflowTuple) : Bool :=
  isConnected s && s.paths.any fun p =>
    p.phase != .failed && p.phase != .closed && subflowTupleOf p.tuple == f

theorem bindsFlow_bound {σ : Type} {view : σ → State} {conns : List σ} {st : σ}
    {f : SubflowTuple} (hst : st ∈ conns) (hb : bindsFlow (view st) f = true) :
    (f, token (view st).localKey) ∈ bindingsOf (conns.map view) := by
  simp only [bindsFlow, Bool.and_eq_true, List.any_eq_true] at hb
  obtain ⟨hkey, p, hpm, hlive⟩ := hb
  simp only [beq_iff_eq] at hlive
  simp only [bindingsOf, List.mem_flatMap, List.mem_filter, List.mem_map,
    Prod.mk.injEq]
  exact ⟨view st, ⟨⟨st, hst, rfl⟩, hkey⟩, p, ⟨hpm, by simp [hlive.1.1, hlive.1.2]⟩, hlive.2, rfl⟩

theorem not_bound_of_firstIdx {σ : Type} {view : σ → State} {conns : List σ}
    {f : SubflowTuple} (hf : firstIdx (fun st => bindsFlow (view st) f) conns = none) :
    ¬ Bound (bindingsOf (conns.map view)) f := by
  rintro ⟨t, ht⟩
  simp only [bindingsOf, List.mem_flatMap, List.mem_filter, List.mem_map,
    Prod.mk.injEq] at ht
  obtain ⟨s, ⟨⟨st, hst, rfl⟩, hkey⟩, p, ⟨hp, hlive⟩, hflow, _⟩ := ht
  have := firstIdx_none hf st hst
  simp only [bindsFlow, hkey, Bool.true_and, List.any_eq_false] at this
  exact this p hp (by simpa [hflow] using hlive)

/-- A route that meets `routeJoin`, `routeEstablished` and `routeOpen`: a
JOIN SYN goes to the first keyed incarnation with its token; any other
segment to the first incarnation its tuple is bound to; an opening SYN whose
tuple is not bound to the first listening incarnation that holds its tuple,
or else the first that has taken no SYN. -/
def routeBy {σ : Type} (view : σ → State) (conns : List σ) (r : Segment) : Option Nat :=
  match joinSynToken? r with
  | some tok => firstIdx (fun st => isKeyed (view st) && token (view st).localKey == tok) conns
  | none =>
    match firstIdx (fun st => bindsFlow (view st) (subflowTupleOf r.tuple)) conns with
    | some i => some i
    | none =>
      if isOpeningSyn r then
        match firstIdx (fun st => listensFor (view st) r.tuple) conns with
        | some i => some i
        | none => firstIdx (fun st => listensFresh (view st)) conns
      else none

theorem routeBy_join {σ : Type} (view : σ → State) (conns : List σ) (r : Segment)
    (b : Bool) (id : UInt8) (tok nonce : UInt32) (hs : r.syn = true) (ha : r.ack = false)
    (hj : joinOption? r = some (MptcpEngine.MptcpOption.joinSyn b id tok nonce)) :
    JoinDemultiplexed ((keyed (conns.map view)).map joinKeysOf)
      (MptcpSpec.MptcpOption.joinSyn b id tok nonce)
      ((routeBy view conns r).bind fun i => conns[i]?.map fun st => joinKeysOf (view st)) := by
  simp only [routeBy, joinSynToken?_eq hs ha hj]
  cases hf : firstIdx (fun st => isKeyed (view st) && token (view st).localKey == tok) conns with
  | none =>
    simp only [JoinDemultiplexed, Option.bind_none]
    rintro ⟨k, hk, htok⟩
    simp only [keyed, List.mem_map, List.mem_filter] at hk
    obtain ⟨s, ⟨⟨st, hst, rfl⟩, hkey⟩, rfl⟩ := hk
    have := firstIdx_none hf st hst
    simp [hkey, joinKeysOf] at this htok
    exact this htok
  | some i =>
    obtain ⟨st, hst, hp⟩ := firstIdx_some hf
    simp only [Option.bind_some, hst, Option.map_some, JoinDemultiplexed]
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨?_, by simpa [joinKeysOf] using hp.2⟩
    simp only [keyed, List.mem_map, List.mem_filter]
    exact ⟨view st, ⟨⟨st, List.mem_of_getElem? hst, rfl⟩, hp.1⟩, rfl⟩

theorem routeBy_established {σ : Type} (view : σ → State) (conns : List σ) (r : Segment)
    (hj : joinSynToken? r = none)
    (ho : isOpeningSyn r = true → Bound (bindingsOf (conns.map view)) (subflowTupleOf r.tuple))
    (hb : BoundOnce (bindingsOf (conns.map view))) :
    EstablishedDemultiplexed (bindingsOf (conns.map view)) (subflowTupleOf r.tuple)
      ((routeBy view conns r).bind fun i => conns[i]?.map fun st => token (view st).localKey) := by
  simp only [routeBy, hj]
  cases hf : firstIdx (fun st => bindsFlow (view st) (subflowTupleOf r.tuple)) conns with
  | none =>
    have hn := not_bound_of_firstIdx hf
    have hno : isOpeningSyn r = false := by
      cases h : isOpeningSyn r
      · rfl
      · exact absurd (ho h) hn
    simp only [hno, Bool.false_eq_true, ↓reduceIte, EstablishedDemultiplexed, Option.bind_none]
    exact hn
  | some i =>
    obtain ⟨st, hst, hp⟩ := firstIdx_some hf
    simp only [Option.bind_some, hst, Option.map_some, EstablishedDemultiplexed]
    have hmem := bindsFlow_bound (List.mem_of_getElem? hst) hp
    exact ⟨hmem, fun u hu => hb _ _ _ hu hmem⟩

theorem routeBy_open {σ : Type} (view : σ → State) (conns : List σ) (r : Segment)
    (ho : isOpeningSyn r = true)
    (hn : ¬ Bound (bindingsOf (conns.map view)) (subflowTupleOf r.tuple)) :
    ListenRouted (conns.map view) r.tuple
      ((routeBy view conns r).bind fun i => conns[i]?.map view) := by
  have hj : joinSynToken? r = none := by
    simp only [isOpeningSyn, Bool.and_eq_true, Option.isNone_iff_eq_none] at ho
    exact ho.2
  have hf : firstIdx (fun st => bindsFlow (view st) (subflowTupleOf r.tuple)) conns = none := by
    cases hf : firstIdx (fun st => bindsFlow (view st) (subflowTupleOf r.tuple)) conns with
    | none => rfl
    | some i =>
      obtain ⟨st, hst, hp⟩ := firstIdx_some hf
      exact absurd ⟨_, bindsFlow_bound (List.mem_of_getElem? hst) hp⟩ hn
  simp only [routeBy, hj, hf, ho, ↓reduceIte]
  cases hl : firstIdx (fun st => listensFor (view st) r.tuple) conns with
  | some i =>
    obtain ⟨st, hst, hp⟩ := firstIdx_some hl
    simp only [Option.bind_some, hst, Option.map_some, ListenRouted]
    exact ⟨List.mem_map_of_mem (List.mem_of_getElem? hst), .inl hp⟩
  | none =>
    have hnl := firstIdx_none hl
    cases hfr : firstIdx (fun st => listensFresh (view st)) conns with
    | some i =>
      obtain ⟨st, hst, hp⟩ := firstIdx_some hfr
      simp only [Option.bind_some, hst, Option.map_some, ListenRouted]
      refine ⟨List.mem_map_of_mem (List.mem_of_getElem? hst), .inr ⟨hp, ?_⟩⟩
      intro s' hs'
      obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hs'
      exact hnl st' hst'
    | none =>
      simp only [Option.bind_none, ListenRouted]
      intro s hs
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
      exact ⟨hnl st hst, firstIdx_none hfr st hst⟩

/-- The parts of the spec's own engine, with the adapter built from a
codec. -/
noncomputable def specParts {Seed : Type} (dec : Decoder) (enc : Encoder) (seeds : List Seed)
    (entropy : Seed → RandomSource) : Parts State TcpSpec.Tcb TcpSpec.Effect Seed where
  start := Initial
  step := fun random s time input => finish (act random { s with now := time } input)
  view := id
  receive := receiveWith dec
  send := sendWith enc
  progress := progressOf
  openSocket := socketTcb
  tcp := tcpStepWith
  tcpView := id
  effectView := id
  route := routeBy id
  liveKeys := liveKeysOf
  seeds := seeds
  entropy := entropy

/-- The spec's own engine, with the host composed from its parts and kept as
the `Host` record itself. -/
noncomputable def specImpl {Seed : Type} (dec : Decoder) (enc : Encoder) (seeds : List Seed)
    (entropy : Seed → RandomSource) :
    Impl State TcpSpec.Tcb TcpSpec.Effect (Host State TcpSpec.Tcb Seed) Seed :=
  let parts := specParts dec enc seeds entropy
  { toParts := parts, empty := {}, host := parts.hostOf, hostView := id }

/-- Every obligation can be met together: the spec's own engine, a codec that
meets `CodecObligations` and an entropy service whose keys are hard to guess
meet the whole structure. -/
theorem obligations_of_spec {Seed : Type} {dec : Decoder} {enc : Encoder}
    (hcodec : CodecObligations dec enc) (c : Config) (draws : Nat) (seeds : List Seed)
    (entropy : Seed → RandomSource) (hent : RandomSourceHardToGuess seeds draws entropy) :
    Obligations c draws (specImpl dec enc seeds entropy) := by
  obtain ⟨rs, ri, rc⟩ := receiveWith_obligations hcodec
  obtain ⟨ss, sc⟩ := sendWith_obligations hcodec
  refine
    { start := fun keys => rfl
      step := fun _ keys random st time input _ _ _ _ => rfl
      receiveSound := rs
      receiveIgnored := ri
      receiveComplete := rc
      sendSound := ss
      sendComplete := sc
      progress := fun _ _ => rfl
      openSocket := fun _ _ _ => rfl
      tcp := fun _ _ _ _ => by simp [Parts.tcpResult, specImpl, specParts]
      routeJoin := fun conns r b aid tok nonce hs ha hj => ?_
      routeEstablished := fun conns r hj ho hb => ?_
      routeOpen := fun conns r ho hn => ?_
      liveKeys := fun conns => by simp [specImpl, specParts]
      entropy := hent
      empty := rfl
      host := fun h time x => rfl }
  · have := routeBy_join id conns r b aid tok nonce hs ha hj
    simpa [specImpl, specParts] using this
  · have := routeBy_established id conns r hj (by simpa [specImpl, specParts] using ho)
      (by simpa [specImpl, specParts] using hb)
    simpa [specImpl, specParts] using this
  · have := routeBy_open id conns r ho (by simpa [specImpl, specParts] using hn)
    simpa [specImpl, specParts] using this

namespace Examples

-- RFC 6824 §3.1: a v0 MP_CAPABLE has no engine value.
example : ofWire (.capable (.synV0 ⟨false, 1⟩ 1)) = none := rfl

-- RFC 8684 §3.1 Figure 4 through TCP: the v1 SYN arrives as TCP option kind
-- 30 beside an MSS option, and is read back as the engine's SYN option.
private def synSegment : TcpSpec.Segment :=
  { header := { seq := 1000, flags := { syn := true } },
    options := [.mss 1460, .unknown 30 [1, 1]] }

example : rawOptions synSegment = [[30, 4, 1, 1]] := by decide
example : optionsOf (tcpFlags synSegment) (rawOptions synSegment) =
    [.capable (.synV1 1 ⟨false, false, 1⟩)] := by decide

private def tuple : Tuple := ⟨⟨.v4 [192, 0, 2, 2], 443⟩, ⟨.v4 [192, 0, 2, 1], 1234⟩⟩

-- The SYN is relative position 0 of the peer's direction.
example : (segmentOf ⟨0, tuple, {}, 1000⟩ synSegment []).seq = 0 := by decide

-- RFC 9293 §3.4 and RFC 8684 §3.3.1 with a peer ISN of 2^31 + 5, in the upper
-- half of the sequence space. TCP's state after the SYN comes from
-- `TcpSpec.receiveSegment` on a listener.
private def highIsn : TcpSpec.Segment :=
  { header := { seq := 2147483653, flags := { syn := true } } }
private def highSub : Subflow TcpSpec.Tcb := ⟨0, tuple, { state := .listen }, 2147483653⟩
private def afterHighIsn : TcpSpec.Tcb :=
  (TcpSpec.receiveSegment { state := .listen } {} highIsn 0).1

-- TCP stores rcvNext unlifted, one past the SYN.
example : afterHighIsn.rcvNext = 2147483654 := by rfl
-- The SYN is position 0.
example : (segmentOf highSub highIsn []).seq = 0 := by decide
-- After the SYN, TCP expects position 1.
example : (progressOf highSub afterHighIsn).receiveNext = 1 := by rfl
-- The first data octet after the SYN is position 1.
example : (segmentOf { highSub with tcb := afterHighIsn }
    { header := { seq := 2147483654, flags := { ack := true } }, data := [7] } []).seq = 1 := by
  rfl

-- RFC 8684 §3.1: the opening MP_CAPABLE SYN, as the engine reads it, is an
-- opening SYN. With one closed incarnation and one listening incarnation,
-- the route sends it to the listener (index 1); with no listener, nowhere.
private def openingSyn : Segment :=
  { path := 0, tuple := tuple, syn := true, ack := false, seq := 0,
    options := [.capable (.synV1 1 ⟨false, false, 1⟩)] }
private def listener : State := { Initial {} [] with phase := .listen }

example : isOpeningSyn openingSyn = true := by decide
example : routeBy id [Initial {} [], listener] openingSyn = some 1 := by decide
example : routeBy id [Initial {} []] openingSyn = none := by decide
-- The listener then takes the SYN (`receiveSyn`): it leaves `listen`.
example : (receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ listener openingSyn false).phase = .synReceived := by
  decide

-- RFC 6824 §3.1: a v0 SYN with B = 1 is ignored as a whole.
example : SegmentIgnored ⟨true, false, false⟩
    [[30, 12, 0x00, 0x41, 0, 0, 0, 0, 0, 0, 0, 1]] :=
  ⟨_, List.mem_singleton_self _, _, rfl, by simp [CapableErrorReaction]⟩

-- RFC 8684 §3.1: a v1 SYN with B = 1 only loses its MP_CAPABLE, which makes
-- the handshake a regular TCP one.
example : ¬ SegmentIgnored ⟨true, false, false⟩ [[30, 4, 0x01, 0x41]] := by
  rintro ⟨b, hb, e, he, hn⟩
  simp only [List.mem_singleton] at hb
  subst hb
  have hdec : decode ⟨true, false, false⟩ [30, 4, 0x01, 0x41] =
      .error (.capableExtensibility 1) := by rfl
  rw [hdec] at he
  cases he
  exact hn (by simp [CapableErrorReaction])
example : optionsOf ⟨true, false, false⟩ [[30, 4, 0x01, 0x41]] = [] := by decide

-- RFC 8684 §3 and RFC 5961: on an established subflow expecting position
-- 1000 with a 1000-octet window, an old duplicate at 900 that carries an
-- MP_PRIO fails TCP's checks, so it never reaches the engine
-- (`Obligations.host_dropped`); the same segment at 1000 passes.
private def established : TcpSpec.Tcb :=
  { state := .established, rcvNext := 1000, rcvWindow := 1000, maxRcvRight := 2000 }
private def prioAt (seq : TcpSpec.Seq) : TcpSpec.Segment :=
  { header := { seq := seq, flags := { ack := true } }, data := [7],
    options := [.unknown 30 [0x50]] }

example : ¬ SynchronizedAccepts established (prioAt 900) := by
  unfold SynchronizedAccepts SynchronizedSeqAccepts; decide
example : SynchronizedAccepts established (prioAt 1000) := by
  unfold SynchronizedAccepts SynchronizedSeqAccepts; decide

-- RFC 8684 §3.2: a JOIN SYN naming token 7 finds no incarnation on a host
-- whose only incarnation is not keyed, so the route is none and the host
-- refuses it with a RST carrying MP_TCPRST "MPTCP specific error"
-- (`Obligations.host_refuse`).
private def joinSyn : Segment :=
  { path := 0, tuple := tuple, syn := true, ack := false, seq := 0,
    options := [.joinSyn false 1 7 99] }

example : joinSynToken? joinSyn = some 7 := by decide
example : routeBy id [Initial {} []] joinSyn = none := by decide
example : (refusalSegment tuple).options = [.tcpRst false .mptcpSpecific] := rfl

-- RFC 6191 §2 and RFC 9293 §3.10.7: a SYN that reopens TIME-WAIT starts a
-- new receive sequence, so the socket's initial receive sequence number
-- becomes the SYN's (5000), not the old connection's (1000).
private def synAt (seq : TcpSpec.Seq) : TcpSpec.Segment :=
  { header := { seq := seq, flags := { syn := true } } }

example : irsAfter { state := .timeWait } (some 1000) (some (synAt 5000)) = some 5000 := by decide
-- RFC 9293 §3.10.7.4 in a passive SYN-RECEIVED: IRS 1000, so TCP expects
-- 1001 with a 1000-octet window; our ISS is 100 and our SYN is not yet
-- acknowledged. A SYN in the window returns TCP to LISTEN with no effect.
-- TCP does not accept that SYN, so `irsAfter` never sees it. The end of the
-- connection (`pathEndOf`) is a failure, which the host tells the
-- incarnation as `failed` (`endInput`). Back in LISTEN the number is
-- forgotten, and the next SYN TCP accepts there sets it.
private def synRcvdTcb : TcpSpec.Tcb :=
  { state := .synReceived, passive := true, iss := 100, sndUna := 100, sndNext := 101,
    rcvNext := 1001, rcvWindow := 1000 }

example : ¬ SynchronizedAccepts synRcvdTcb (synAt 1001) := by
  unfold SynchronizedAccepts SynchronizedSeqAccepts; decide
example : TcpSpec.receiveSegment synRcvdTcb {} (synAt 1001) 0 =
    (TcpSpec.returnToListen synRcvdTcb, [], false) := rfl
example : pathEndOf synRcvdTcb (TcpSpec.returnToListen synRcvdTcb) [] = some .failed :=
  pathEndOf_returnToListen _ rfl
example : keptIrs (TcpSpec.returnToListen synRcvdTcb) (some 1000) = none := rfl
example : irsAfter { state := .listen } none (some (synAt 5000)) = some 5000 := by decide

-- The listener of the earlier example took the opening SYN on path 0 and is
-- in `synReceived`. TCP's return to LISTEN returns the engine to its listener.
private noncomputable def openedListener : State :=
  receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ listener openingSyn false

example : ∃ p, getPath openedListener 0 = some p ∧
    endInput p .failed = .failed 0 ∧ Allowed ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ openedListener (.failed 0) :=
  ⟨_, rfl, rfl, _, rfl⟩
example : (act ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ openedListener (.failed 0)).phase = .listen ∧
    (act ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ openedListener (.failed 0)).paths = [] ∧
    (act ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ openedListener (.failed 0)).output = openedListener.output := by
  exact ⟨rfl, rfl, rfl⟩

-- A SYN before the window (at 1000, with one data octet at 1001 and an ACK
-- of our SYN) is accepted: TCP trims the SYN off, takes the rest and
-- completes the handshake. No sequence starts, so the IRS stays 1000.
private def earlySyn : TcpSpec.Segment :=
  { header := { seq := 1000, ack := 101, flags := { syn := true, ack := true } }, data := [7] }

example : SynchronizedAccepts synRcvdTcb earlySyn := by
  unfold SynchronizedAccepts SynchronizedSeqAccepts; decide
example : irsAfter synRcvdTcb (some 1000) (some earlySyn) = some 1000 := by decide
example : (TcpSpec.receiveSegment synRcvdTcb {} earlySyn 0).1.state = .established := by decide

-- RFC 8684 §3.1 and RFC 9293 §3.10.7.4: the same segment with ACK 105, past
-- SND.NXT, is a handshake ACK TCP rejects: TCP answers with a reset to 105
-- and does not accept the segment. The host tells the incarnation
-- `handshakeAckError 5`, five past our ISS.
private def badAck : TcpSpec.Segment :=
  { header := { seq := 1001, ack := 105, flags := { ack := true } }, data := [7] }

example : HandshakeAckRejected synRcvdTcb badAck := by
  unfold HandshakeAckRejected SynchronizedSeqAccepts synRcvdTcb; decide
example : ¬ SynchronizedAccepts synRcvdTcb badAck := by
  unfold SynchronizedAccepts SynchronizedSeqAccepts; decide
example : (TcpSpec.receiveSegment synRcvdTcb {} badAck 0).2.1 = TcpSpec.resetReply badAck := by
  decide
example : (badAck.ack.map fun x => (TcpSpec.liftSeq synRcvdTcb.sndUna x - synRcvdTcb.iss).toNat) =
    some 5 := by decide

-- In SYN-SENT (ISS 100, SND.NXT 101) a SYN/ACK acknowledging 100, our ISS
-- itself, is rejected the same way (§3.10.7.3).
example : HandshakeAckRejected { state := .synSent, iss := 100, sndUna := 100, sndNext := 101 }
    { header := { seq := 5000, ack := 100, flags := { syn := true, ack := true } } } := by
  unfold HandshakeAckRejected; decide

-- A segment without ACK in an established connection is dropped (RFC 9293
-- §3.10.7.4 fifth step), and so never reaches the engine.
example : ¬ SynchronizedAccepts established
    { header := { seq := 1000 }, data := [7], options := [.unknown 30 [0x50]] } := by
  unfold SynchronizedAccepts SynchronizedSeqAccepts; decide

-- RFC 8684 §3.2 and §3.6: in SYN-SENT (our ISS 100, TCP's rcvNext 0) the
-- peer refuses our JOIN SYN with a RST, ACK 101, carrying MP_TCPRST with
-- reason "MPTCP specific error". TCP accepts it, and with no initial receive
-- sequence number yet it reaches the engine at position 1, acknowledging
-- position 1, with its MP_TCPRST: the position a `joinSent` path expects.
private def synSentTcb : TcpSpec.Tcb :=
  { state := .synSent, iss := 100, sndUna := 100, sndNext := 101 }
private def joinRefusal : TcpSpec.Segment :=
  { header := { seq := 0, ack := 101, flags := { rst := true, ack := true } },
    options := [.unknown 30 [0x80, 1]] }
private def unacknowledgedJoinRefusal : TcpSpec.Segment :=
  { joinRefusal with header := { joinRefusal.header with
      flags := { joinRefusal.header.flags with ack := false } } }
private def joinSentPath : Path :=
  { id := 0, tuple := tuple, phase := .joinSent, opened := true }
private def refusalRead : Segment :=
  segmentOf (Socket.subflow id ⟨tuple, synSentTcb, none⟩ none) joinRefusal
    (optionsOf (tcpFlags joinRefusal) (rawOptions joinRefusal))

theorem refused_syn_ack_required :
    SegmentAccepts synSentTcb {} joinRefusal 0 ∧
    (TcpSpec.receiveSegment synSentTcb {} joinRefusal 0).1.state = .closed ∧
    ¬ SegmentAccepts synSentTcb {} unacknowledgedJoinRefusal 0 ∧
    (TcpSpec.receiveSegment synSentTcb {} unacknowledgedJoinRefusal 0).1 = synSentTcb := by
  refine ⟨?_, by decide +kernel, ?_, rfl⟩
  · unfold SegmentAccepts
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    exact ⟨by decide, by decide⟩
  · simp [SegmentAccepts, synSentTcb, unacknowledgedJoinRefusal, joinRefusal,
      TcpSpec.Segment.ack, TcpSpec.Segment.rst, TcpSpec.Segment.syn]
example : refusalRead.seq = 1 ∧ refusalRead.subAck = 1 ∧ refusalRead.rst = true := by decide
example : refusalRead.options = [.tcpRst false .mptcpSpecific] := by decide
example : tcpAcceptable (Initial {} []) joinSentPath refusalRead = true := by decide

-- TCP reopens TIME-WAIT with a different SYN. The binding uses that SYN's
-- number for the SYN itself, progress, and the following data octet.
private def reusable : TcpSpec.Tcb :=
  { state := .timeWait, iss := 100, sndNext := 101, rcvNext := 1001 }
private def reopened : TcpSpec.Tcb :=
  (TcpSpec.receiveSegment reusable {} (synAt 5000) 200).1
private def reopenedSub : Subflow TcpSpec.Tcb :=
  ⟨0, tuple, reusable, (irsAfter reusable (some 1000) (some (synAt 5000))).getD 0⟩

example : SegmentAccepts reusable {} (synAt 5000) 200 := by
  change TcpSpec.canReopen reusable (synAt 5000) 200 = true
  decide
example : reopened.state = .synReceived ∧ reopened.rcvNext = 5001 := by decide
example : keptIrs reopened (some reopenedSub.irs) = some 5000 ∧
    (segmentOf reopenedSub (synAt 5000) []).seq = 0 ∧
    (progressOf reopenedSub reopened).receiveNext = 1 ∧
    (segmentOf { reopenedSub with tcb := reopened }
      { header := { seq := 5001 }, data := [7] } []).seq = 1 := by decide

-- A passive SYN-RECEIVED reset returns to LISTEN. A later SYN establishes
-- a fresh frame even though the TCP listener still holds old counters.
private def passiveTcb : TcpSpec.Tcb :=
  { state := .synReceived, passive := true, rcvNext := 1001, rcvWindow := 1000 }
private def passiveReset : TcpSpec.Segment :=
  { header := { seq := 1001, flags := { rst := true } } }
private def listeningAgain : TcpSpec.Tcb :=
  (TcpSpec.receiveSegment passiveTcb {} passiveReset 0).1

example : listeningAgain.state = .listen ∧ keptIrs listeningAgain (some 1000) = none := by
  decide
example : let irs := irsAfter listeningAgain (keptIrs listeningAgain (some 1000)) (some (synAt 5000))
    let sub : Subflow TcpSpec.Tcb := ⟨0, tuple, listeningAgain, irs.getD 0⟩
    let after := (TcpSpec.receiveSegment listeningAgain {} (synAt 5000) 200).1
    (segmentOf sub (synAt 5000) []).seq = 0 ∧
      (progressOf sub after).receiveNext = 1 := by decide

-- A closed socket opened actively forgets the earlier connection's IRS;
-- the new SYN/ACK establishes the new receive frame.
private def activeAgain : TcpSpec.Tcb :=
  (TcpSpec.step { state := .closed, rcvNext := 1001 } {} 0 (.activeOpen 200 false)).1
private def newSynAck : TcpSpec.Segment :=
  { header := { seq := 5000, ack := 201, flags := { syn := true, ack := true } } }

example : activeAgain.state = .synSent ∧ keptIrs activeAgain (some 1000) = none := by decide
example : let irs := irsAfter activeAgain (keptIrs activeAgain (some 1000)) (some newSynAck)
    let sub : Subflow TcpSpec.Tcb := ⟨0, tuple, activeAgain, irs.getD 0⟩
    let after := (TcpSpec.receiveSegment activeAgain {} newSynAck 200).1
    after.state = .established ∧ (segmentOf sub newSynAck []).seq = 0 ∧
      (progressOf sub after).receiveNext = 1 := by decide

-- A passive request retains its SYN while pending. Its later accept must
-- keep that number through to TCP's first receive progress.
private def pendingRequest : TcpSpec.Tcb :=
  (TcpSpec.step {} {} 0 (.request { segment := synAt 5000 } 10)).1
private def acceptedRequest : TcpSpec.Tcb :=
  (TcpSpec.step pendingRequest {} 0 (.accept 200)).1

example : pendingRequest.state = .pending ∧
    keptIrs pendingRequest (irsAfter {} none (some (synAt 5000))) = some 5000 ∧
    keptIrs acceptedRequest (keptIrs pendingRequest (some 5000)) = some 5000 ∧
    (progressOf ⟨0, tuple, pendingRequest, 5000⟩ acceptedRequest).receiveNext = 1 := by decide

-- The SYN-SENT refusal reaches dispatch with its MP_TCPRST intact even
-- before an IRS exists; it belongs to the incarnation's JOIN path.
private def joinState : State :=
  { Initial {} [] with phase := .established, paths := [joinSentPath] }

example : routeBy id [joinState] refusalRead = some 0 := by decide
example : (receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ joinState refusalRead false).failedEndpoints =
    [tuple.remoteEnd] := by rfl
example : ((receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ joinState refusalRead false).paths.map (·.phase)) =
    [.failed] := by rfl

private noncomputable def refusalParts : Parts State TcpSpec.Tcb TcpSpec.Effect Unit :=
  specParts decode (fun _ _ => none) [] (fun _ => ⟨fun _ => 7, fun _ => 0, fun _ => true⟩)
private def refusalHost : Host State TcpSpec.Tcb Unit :=
  { conns := [((), joinState)], sockets := [⟨tuple, synSentTcb, none⟩] }

-- RFC 8684 section 3.6: a permanent refusal prevents another JOIN on the
-- same path even after address discovery refreshes failedEndpoints. The step
-- retires the failed path and keeps its tuple in `noRetry` (the last example
-- below).
example : ((receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ joinState refusalRead false).paths.map
    (·.retryAllowed)) = [false] := rfl
example : ((receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ joinState
    { refusalRead with options := [.tcpRst true .mptcpSpecific] } false).paths.map
    (·.retryAllowed)) = [true] := rfl

private def openingState (active : Bool) : State :=
  { Initial {} [] with
    phase := if active then .synSent else .synReceived
    initiator := active
    original := some tuple
    initialPath := some 0
    paths := [{ id := 0, tuple }] }

private def openingHost (active : Bool) : Host State TcpSpec.Tcb Unit :=
  { conns := [((), openingState active)], sockets :=
    [if active then ⟨tuple, synSentTcb, none⟩ else ⟨tuple, passiveTcb, some 1000⟩] }

-- A reset is handled before plain-TCP negotiation fallback.
example : (receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ (openingState true) refusalRead false).phase = .closed ∧
    (receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ (openingState true) refusalRead false).output = [.failed] :=
  ⟨rfl, rfl⟩
example : (receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ (openingState false) refusalRead false).phase = .listen ∧
    (receive ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ (openingState false) refusalRead false).output = [] :=
  ⟨rfl, rfl⟩

-- Exercise the composition from a TCP event with no IRS all the way to
-- failure. Once the path has ended, TCP's end report cannot process it again.
private theorem refusal_result (st : State)
    (route : routeBy id [st] refusalRead = some 0)
    (hpath : pathFor st tuple = 0)
    (hadm : Admitted ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ st 0 (.packet refusalRead false))
    (hno : ownerOf [refusalParts.step ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ st 0
      (.packet refusalRead false)] tuple = none) :
    (refusalParts.tcpEvent { refusalHost with conns := [((), st)] } 0 0 {}
      (.segment { segment := joinRefusal } 0) false).conns =
      [((), refusalParts.step ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ st 0 (.packet refusalRead false))] := by
  let refusalHost : Host State TcpSpec.Tcb Unit :=
    { conns := [((), st)], sockets := [⟨tuple, synSentTcb, none⟩] }
  change (refusalParts.tcpEvent refusalHost 0 0 {}
    (.segment { segment := joinRefusal } 0) false).conns = _
  have hi : ¬ SegmentIgnored (tcpFlags joinRefusal) (rawOptions joinRefusal) := by
    rintro ⟨b, hb, e, he, _⟩
    have hb' : b = [30, 4, 0x80, 1] := by
      simpa [rawOptions, optionBytes, joinRefusal, mptcpKind] using hb
    subst b
    change (Except.ok (.tcpRst false .mptcpSpecific) : Except DecodeError MptcpSpec.MptcpOption) =
      .error e at he
    cases he
  have he : ¬ EventIgnored (.segment { segment := joinRefusal } 0) := by
    simpa [EventIgnored, arrivalOf] using hi
  have ha : acceptedArrival synSentTcb {} (0 : TcpSpec.Tick)
      (.segment { segment := joinRefusal } 0) =
      some joinRefusal := by
    unfold acceptedArrival
    rw [ite_eq_left_of_eq_true _ _ (eq_true ?_)]
    · rfl
    · unfold TcpAccepts
      refine ⟨by decide, by decide, ?_⟩
      unfold SegmentAccepts
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
      exact ⟨by decide, by decide⟩
  let sub := (Socket.mk tuple synSentTcb none).subflow id none
  have hr : refusalParts.receive sub joinRefusal = some refusalRead := by
    change receiveWith decode sub joinRefusal = some refusalRead
    unfold receiveWith
    have hi' := hi
    unfold SegmentIgnored at hi'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hi')]
    rfl
  have hj : refusalParts.joinRefused refusalHost sub (some joinRefusal) = none := by
    simp only [Parts.joinRefused, Parts.unknownJoin]
    change (if (match refusalParts.receive sub joinRefusal with
      | none => false
      | some r => (joinSynToken? r).isSome &&
          ((refusalParts.route (refusalHost.conns.map (·.2)) r).bind fun i =>
            refusalHost.conns[i]?).isNone) = true then some joinRefusal else none) = none
    rw [hr]
    rfl
  let result := refusalParts.tcpResult synSentTcb {} (0 : TcpSpec.Tick)
    (.segment { segment := joinRefusal } 0)
  let g := refusalHost.afterTcp 0 ⟨tuple, synSentTcb, none⟩ result
    (keptIrs (refusalParts.tcpView result.1) none)
  have hd : refusalParts.dispatch g sub joinRefusal false =
      some (0, .packet refusalRead false) := by
    unfold Parts.dispatch
    change (refusalParts.receive sub joinRefusal).bind _ = _
    rw [hr]
    simp only [Option.bind_some]
    have hrouting : refusalParts.route (g.conns.map (·.2)) refusalRead = some 0 := route
    rw [hrouting]
    change some (0, Input.packet { refusalRead with path := pathFor st tuple } false) = _
    rw [hpath]
    rfl
  have hh : handshakeAckOf synSentTcb (0 : TcpSpec.Tick)
      (.segment { segment := joinRefusal } 0) = none :=
    Classical.byContradiction fun hx => by
      rw [acceptedArrival_handshakeAck synSentTcb {} _ _ hx] at ha
      cases ha
  have hv : refusalParts.tcpView synSentTcb = synSentTcb := rfl
  simp only [Parts.tcpEvent, he, ↓reduceIte, refusalHost, List.getElem?_cons_zero, hv]
  rw [ha]
  have hirs : irsAfter synSentTcb none (some joinRefusal) = none := rfl
  rw [hirs, hh]
  change (match refusalParts.joinRefused refusalHost sub (some joinRefusal) with
    | some seg => refusalParts.refuse refusalHost tuple seg
    | none => refusalParts.afterArrival (refusalParts.arrive g 0 sub joinRefusal false) 0
        ⟨tuple, synSentTcb, none⟩ result none false).conns = _
  rw [hj]
  simp only [Parts.arrive, hd]
  have refresh : refusalParts.refreshKeys g 0 0 (.packet refusalRead false) = g := by
    simp [Parts.refreshKeys, needsKeys, g, Host.afterTcp, refusalHost, drawsKey,
      show refusalRead.syn = false from rfl]
  have give : refusalParts.give g 0 0 (.packet refusalRead false) =
      refusalParts.feed g 0 0 (.packet refusalRead false) := by
    unfold Parts.give
    simp only [g, Host.afterTcp, refusalHost, List.getElem?_cons_zero]
    rw [ite_eq_right (by intro advance; have clock := hadm.1; omega)]
    change refusalParts.feed (refusalParts.refreshKeys g 0 0 (.packet refusalRead false))
      0 0 (.packet refusalRead false) = _
    rw [refresh]
    rfl
  rw [give]
  change ((refusalParts.afterArrival (refusalParts.feed g 0 0 (.packet refusalRead false)) 0
    ⟨tuple, synSentTcb, none⟩ result none false).conns) = _
  have hX : (refusalParts.feed g 0 0 (.packet refusalRead false)).conns =
      [((), refusalParts.step ⟨fun _ => 7, fun _ => 0, fun _ => true⟩ st 0 (.packet refusalRead false))] := by
    simp only [Parts.feed, g, Host.afterTcp, refusalHost, List.getElem?_cons_zero]
    split
    · exact (Impl.deliver_conns (specImpl decode (fun _ _ => none) [] (fun _ => ⟨fun _ => 7, fun _ => 0, fun _ => true⟩)) 0 _ _).1
    · next hn => exact False.elim (hn hadm)
  -- After the RST the JOIN path has failed, so the subflow has no live owner
  -- left: the reset that TCP reports (`pathEndOf`) and its timeout change
  -- reach no incarnation a second time.
  rw [Parts.afterArrival_noOwner]
  · exact hX
  · rw [hX]; exact hno

example : ((refusalParts.tcpEvent refusalHost 0 0 {}
    (.segment { segment := joinRefusal } 0) false).conns.map
    (fun e => (e.2.failedEndpoints, e.2.noRetry, e.2.paths))) =
    [([tuple.remoteEnd], [tuple], [])] := by
  change ((refusalParts.tcpEvent { refusalHost with conns := [((), joinState)] } 0 0 {}
    (.segment { segment := joinRefusal } 0) false).conns.map _) = _
  rw [refusal_result joinState (by decide) rfl
    ⟨by decide, fun _ => rfl, by change Phase.established ≠ .closed; decide⟩ (by rfl)]
  rfl

-- The TCP event delivers the accepted reset before reporting TCP's close.
example : ((refusalParts.tcpEvent (openingHost true) 0 0 {}
    (.segment { segment := joinRefusal } 0) false).conns.map
    (fun e => (e.2.phase, e.2.output))) = [(.closed, [.failed])] := by
  change ((refusalParts.tcpEvent { refusalHost with conns := [((), openingState true)] } 0 0 {}
    (.segment { segment := joinRefusal } 0) false).conns.map _) = _
  rw [refusal_result (openingState true) (by decide) rfl
    ⟨by decide, fun _ => rfl, by change Phase.synSent ≠ .closed; decide⟩ (by rfl)]
  rfl

end Examples

end Interface
end MptcpEngine
