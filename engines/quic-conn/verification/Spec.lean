import Std.Tactic

/-!
Connection obligations from RFC 9000, RFC 9001 and RFC 9002.

This specification has no dependency on a Rust translation. Packet protection
and TLS authentication are input facts, not implementations of cryptography:
a packet event says which key generation authenticated it, and TLS events say
which secrets and which handshake outcome TLS produced. Recovery is a
neighboring machine: its notifications are constrained below (RecoveryContract)
and its RTT estimator and controller are given as reference definitions.
Stream frames are delivered to the stream machine without interpreting them.
Times and durations are nanoseconds. Transport parameters in milliseconds are
converted where they are used.

Scope. The parts of RFC 9000, RFC 9001 and RFC 9002 that a stock QUIC version 1
client or server connection uses: the handshake over Initial and Handshake
packets, separate TLS read and write levels, CRYPTO buffering, transport
parameters, connection IDs (NEW_CONNECTION_ID, RETIRE_CONNECTION_ID and the
preferred_address connection ID), PATH_CHALLENGE responses, NEW_TOKEN, key
update, AEAD confidentiality and integrity limits, packet number encoding and
decoding, ACK generation, idle timeout, immediate close with its closing and
draining states, detection of stateless resets, anti-amplification, datagram
size rules, congestion admission, PTO probes and the recovery interface.

Left out, with reasons:
* 0-RTT (RFC 9001 sections 4.6 and 4.7): this engine never offers or accepts
  early data. It holds no 0-RTT keys, so 0-RTT packets are never decrypted.
* Initiating connection migration and path validation (RFC 9000 sections 8.2.1
  and 9): the connection stays on its handshake path and never sends
  PATH_CHALLENGE. Answering a peer's PATH_CHALLENGE is in scope. Address
  changes are seen by the endpoint, which owns sockets and routing.
* Sending stateless resets, Version Negotiation and Retry, and Retry integrity
  checking (RFC 9000 sections 6, 10.3 and 17.2.5; RFC 9001 section 5.8): these
  are endpoint duties performed without connection state. The connection takes
  a Retry the endpoint has already validated.
* Path MTU discovery (RFC 9000 sections 14.2 to 14.4): optional; the connection
  keeps a fixed maximum datagram size of at least 1200 bytes.
* ECN validation (RFC 9000 section 13.4): optional; ACK ECN counts are passed to
  recovery unchanged.
* QUIC version 2 (RFC 9369) and extensions (DATAGRAM, ACK frequency): other
  documents.
* Stream, flow-control and stream-limit frames: the stream machine.

Where the RFCs give a choice (MAY, or a SHOULD the engine may decline), the
relation allows each permitted outcome; where this specification adopts a
SHOULD as its rule, the definition says so.
-/

namespace QuicSpec

/-- RFC 9000 sections 5 and 7: the initiating and accepting endpoints. -/
inductive Role where
  | client | server
  deriving DecidableEq

/-- RFC 9000 section 7: the role of the other endpoint. -/
def Role.peer : Role → Role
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

/-- RFC 9000 section 10: states in which the connection still processes frames. -/
def Live (s : State) : Prop :=
  s = .handshaking ∨ s = .active ∨ s = .confirmed

/-- RFC 9000 section 10.2: closing and draining retain state until a deadline. -/
def Retiring (s : State) : Prop := s = .closing ∨ s = .draining

/-- RFC 9000 section 20; RFC 9001 sections 4.8 and 6: transport error codes,
TLS alerts (CRYPTO_ERROR), unknown transport codes and application codes. -/
inductive Error where
  | noError | internal | connectionRefused | flowControl | streamLimit | streamState
  | finalSize | frameEncoding | transportParameter | connectionIdLimit | protocolViolation
  | invalidToken | applicationError | cryptoBuffer | keyUpdate | aeadLimit | noViablePath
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
  | .crypto alert => 0x100 + alert
  | .other code => code
  | .application code => code

/-- RFC 9000 section 19.19: type 0x1c carries transport codes, 0x1d application codes. -/
def Error.Transport : Error → Prop
  | .application _ => False
  | _ => True

/-- RFC 9000 sections 10.1, 10.3.1 and 12.3; RFC 9001 section 6.6: ways the
connection ends without sending CONNECTION_CLOSE. -/
inductive Silent where
  | idle | numbers | keys | reset
  deriving DecidableEq

/-- RFC 9001 section 5.3: AEAD functions QUIC version 1 can negotiate.
TLS_AES_128_CCM_8_SHA256 "MUST NOT be negotiated" and is absent. -/
inductive Aead where
  | aes128Gcm | aes256Gcm | chacha20Poly1305 | aes128Ccm
  deriving DecidableEq

/-- RFC 9001 section 6.6: n packets protected with one key exceed the
confidentiality limit: 2^23 for AES-GCM, 2^21.5 for AES-CCM (n^2 > 2^43),
and none for ChaCha20-Poly1305 ("can be disregarded"). -/
def ExceedsConfidentiality : Aead → Nat → Prop
  | .aes128Gcm, n => 2^23 < n
  | .aes256Gcm, n => 2^23 < n
  | .chacha20Poly1305, _ => False
  | .aes128Ccm, n => 2^43 < n * n

/-- RFC 9001 section 6.6: n failed decryptions exceed the integrity limit:
2^52 for AES-GCM, 2^36 for ChaCha20-Poly1305, 2^21.5 for AES-CCM. -/
def ExceedsIntegrity : Aead → Nat → Prop
  | .aes128Gcm, n => 2^52 < n
  | .aes256Gcm, n => 2^52 < n
  | .chacha20Poly1305, n => 2^36 < n
  | .aes128Ccm, n => 2^43 < n * n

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
  maxIdleTimeout : Nat
  maxUdpPayload : Nat
  ackDelayExponent : Nat
  maxAckDelay : Nat
  activeIdLimit : Nat
  bidiStreams : Nat
  uniStreams : Nat
  numericValues : List Nat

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
  ∀ n ∈ p.numericValues, n < 2^62

/-- RFC 9000 section 7.3: the authenticated connection IDs match those used in
Initial packets, and retry_source_connection_id is present exactly after a
Retry. A violation is TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION. -/
def IdsMatch (receiver : Role) (original peer : List UInt8)
    (retry : Option (List UInt8)) (p : Parameters) : Prop :=
  p.sourceId = some peer ∧
  (receiver = .client → p.originalId = some original ∧ p.retryId = retry)

/-- RFC 9000 section 18.2: the values this endpoint advertises in its own
transport parameters. Times are milliseconds; 0 disables the idle timeout. -/
structure Local where
  maxIdleTimeout : Nat
  maxAckDelay : Nat
  activeIdLimit : Nat

/-- RFC 9000 sections 12.3 and 17.1: a reservation takes any unused number at
or above the counter, below 2^62-1, and consumes it even if sealing fails. -/
inductive Reserve : Nat → Nat → Nat → Prop where
  | next (above : n ≤ number) (room : number + 1 < 2^62) : Reserve n number (number + 1)

/-- RFC 9000 section 17.1 and Appendix A.3: closest candidate, with the higher
candidate chosen at the half-window tie, subject to the packet number bound. -/
def DecodeNumber (truncated bits expected : Nat) : Nat :=
  let window := 2^bits
  let candidate := expected / window * window + truncated
  if candidate + window / 2 ≤ expected ∧ candidate + window < 2^62 then
    candidate + window
  else if expected + window / 2 < candidate ∧ window ≤ candidate then
    candidate - window
  else candidate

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

/-- RFC 9000 section 7.5: "Implementations MUST support buffering at least
4096 bytes of data received in out-of-order CRYPTO frames." A frame exceeds
that minimum when, even after inserting it, it ends more than 4096 bytes past
every gap-free run from the cursor. Only then may the buffer be exceeded. -/
def BeyondWindow (c : Crypto) (offset : Nat) (data : List UInt8) : Prop :=
  ∀ t k, Insert c offset data t → Frontier t k → k + 4096 < offset + data.length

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

/-- RFC 9000 sections 12.4 and 19: connection frames and opaque stream frames.
Stream, flow-control and stream-limit frames (types 0x04, 0x05 and 0x08 to
0x17) are `stream` and belong to the stream machine. CONNECTION_CLOSE 0x1c
carries a frame type and both variants carry a reason phrase. -/
inductive Frame where
  | padding | ping
  | ack (ranges : List (Nat × Nat)) (delay : Nat) (ecn : Option (Nat × Nat × Nat))
  | crypto (offset : Nat) (data : List UInt8)
  | newToken (token : List UInt8)
  | newConnectionId (sequence retirePriorTo : Nat) (cid resetToken : List UInt8)
  | retireConnectionId (sequence : Nat)
  | pathChallenge (data : List UInt8)
  | pathResponse (data : List UInt8)
  | transportClose (error : Error) (frameType : Nat) (reason : List UInt8)
  | applicationClose (code : Nat) (reason : List UInt8)
  | handshakeDone
  | stream (payload : List UInt8)
  | unknown (kind : Nat)
  deriving DecidableEq

/-- RFC 9000 Table 3 and sections 12.5, 19.7 and 19.20: frames allowed in each
packet number space for a sender role. Only CONNECTION_CLOSE 0x1c, PADDING,
PING, ACK and CRYPTO may appear in Initial and Handshake packets; NEW_TOKEN and
HANDSHAKE_DONE are server-only. -/
def FrameAllowed (sender : Role) (space : Space) : Frame → Prop
  | .padding | .ping | .ack .. | .crypto .. | .transportClose .. => True
  | .applicationClose .. | .stream .. | .newConnectionId .. | .retireConnectionId ..
  | .pathChallenge .. | .pathResponse .. => space = .application
  | .newToken .. | .handshakeDone => space = .application ∧ sender = .server
  | .unknown _ => False

/-- RFC 9000 section 13.2 and Table 3: PADDING, ACK and CONNECTION_CLOSE do
not elicit ACKs; every other frame does. -/
def Eliciting : Frame → Bool
  | .padding | .ack .. | .transportClose .. | .applicationClose .. => false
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
  | .ack ranges delay ecn => AckRanges ranges ∧ delay < 2^62 ∧
      ∀ e1 e2 ce, ecn = some (e1, e2, ce) → e1 < 2^62 ∧ e2 < 2^62 ∧ ce < 2^62
  | .crypto offset data => offset + data.length < 2^62
  | .newToken token => token.length < 2^62
  | .newConnectionId sequence retire cid token => sequence < 2^62 ∧ retire ≤ sequence ∧
      1 ≤ cid.length ∧ cid.length ≤ 20 ∧ token.length = 16
  | .retireConnectionId sequence => sequence < 2^62
  | .pathChallenge data | .pathResponse data => data.length = 8
  | .transportClose error frameType reason => error.Transport ∧ error.code < 2^62 ∧
      frameType < 2^62 ∧ reason.length < 2^62
  | .applicationClose code reason => code < 2^62 ∧ reason.length < 2^62
  | .unknown _ => False
  | _ => True

/-- RFC 9000 sections 5.2, 12, 17 and 17.1; RFC 9001 sections 5 and 6:
packet metadata after header protection removal. `number` is the recovered
packet number from `bits` and `truncated`. For 1-RTT packets `generation` is
the key generation whose AEAD check the packet was tried against (the key phase
bit selects among previous, current and next keys). `authenticated` says whether
the AEAD check passed. `leadId` is the Destination Connection ID of the first
packet in the same UDP datagram. Each coalesced packet is its own event. -/
structure Packet where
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

/-- RFC 9000 sections 17.2 and 17.3.1: header fields the sender chooses.
`sourceId` is used in long headers, `token` in Initial packets and `keyPhase`
in short headers. -/
structure Header where
  destinationId : List UInt8
  sourceId : List UInt8
  token : List UInt8
  bits : Nat
  truncated : Nat
  keyPhase : Bool
  deriving DecidableEq

/-- RFC 9000 sections 12.3 and 13.3; RFC 9002 section 2: retained send data,
with the 1-RTT key generation that protected the packet. -/
structure Sent where
  bytes : Nat
  time : Nat
  generation : Nat
  frames : List Frame
  acknowledged : Bool
  lost : Bool

/-- RFC 9000 sections 12.2 and 14.1: a packet placed in the UDP datagram being built. -/
structure Outgoing where
  space : Space
  bytes : Nat
  eliciting : Bool
  pathResponse : Bool
  destinationId : List UInt8

/-- RFC 9000 sections 5, 7, 8, 10, 12 and 13; RFC 9001 sections 4, 5 and 6:
connection state. `received` is a monotone history, even when an implementation
evicts records; `receiveFloor` allows bounded duplicate suppression. Peer
connection IDs other than sequence number 0 (the handshake ID, `peerId`) are
in `peerIds`; local ones other than 0 (`localId`) are in `localIds`. -/
structure Machine where
  role : Role
  phase : State
  version : Nat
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
  next : Space → Nat
  readKeys : Space → Bool
  writeKeys : Space → Bool
  discarded : Space → Bool
  sealed : Space → Nat
  authFailures : Nat
  generation : Nat
  phaseFirstSent : Option Nat
  phaseFirstReceived : Option Nat
  previousKeys : Bool
  updateUnacked : Bool
  received : Space → Nat → Bool
  largestReceived : Space → Option Nat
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
  ackPending : Space → Bool
  ackDeadline : Space → Option Nat
  peerIds : Nat → Option (List UInt8 × List UInt8)
  peerSeqBound : Nat
  retirePriorTo : Nat
  peerRetired : Nat → Bool
  retireQueue : Nat → Bool
  usedIds : List (List UInt8)
  localIds : Nat → Option (List UInt8 × List UInt8)
  localIssued : Nat
  localSentBound : Nat
  localQueue : Nat → Bool
  localRetired : Nat → Bool
  tokenQueue : List (List UInt8)
  pathResponses : List (List UInt8)
  receivedBytes : Nat
  sentBytes : Nat
  validated : Bool
  now : Nat
  idleStart : Nat
  idleArmed : Bool
  pto : Nat
  closeDeadline : Option Nat
  closeError : Error
  closeReason : List UInt8
  closePending : Bool
  donePending : Bool
  maxDatagram : Nat
  window : Nat
  inFlight : Nat
  recoveryDeadline : Option Nat
  recoveryCredit : Bool
  probeOwed : Option Space
  probeBudget : Nat
  datagram : List Outgoing
  datagramProbe : Bool

/-- RFC 9000 section 5.1: the peer connection ID with a sequence number. -/
def PeerCid (s : Machine) (seq : Nat) : Option (List UInt8) :=
  if seq = 0 then some s.peerId else (s.peerIds seq).map Prod.fst

/-- RFC 9000 sections 10.3 and 18.2: the stateless reset token for a peer
connection ID; sequence 0 takes the server's stateless_reset_token. -/
def PeerToken (s : Machine) (seq : Nat) : Option (List UInt8) :=
  if seq = 0 then s.parameters.bind (·.resetToken) else (s.peerIds seq).map Prod.snd

/-- RFC 9000 sections 5.1.1 and 5.1.2: a peer connection ID is active when it
is known, not below the largest Retire Prior To, and not retired locally. -/
def ActivePeer (s : Machine) (seq : Nat) : Bool :=
  (PeerCid s seq).isSome && decide (s.retirePriorTo ≤ seq) && !s.peerRetired seq

/-- RFC 9000 section 5.1.1: the number of active peer connection IDs. -/
def ActivePeerCount (s : Machine) : Nat :=
  ((List.range s.peerSeqBound).filter (ActivePeer s)).length

/-- RFC 9000 section 5.1.2: retirements still to be sent or acknowledged. -/
def RetireBacklog (s : Machine) : Nat :=
  ((List.range s.peerSeqBound).filter s.retireQueue).length

/-- RFC 9000 sections 5.1.2 and 7.2: a Destination Connection ID the endpoint
may send with: any active peer connection ID. During the handshake that is
only `peerId`, which a client sets from the first Initial or Retry. -/
def UsableDestination (s : Machine) (cid : List UInt8) : Prop :=
  ∃ seq, ActivePeer s seq = true ∧ PeerCid s seq = some cid

/-- RFC 9000 section 5.1.1: a local connection ID with a sequence number. -/
def LocalCid (s : Machine) (seq : Nat) : Option (List UInt8) :=
  if seq = 0 then some s.localId else (s.localIds seq).map Prod.fst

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
  (s.role = .server ∧ cid = s.initialId)

/-- RFC 9002 sections 2, 7 and 6.4: only outstanding ack-eliciting or padded
packets contribute to bytes in flight; loss and ACK remove a packet once. -/
def OutstandingBytes (record : Sent) : Nat :=
  if record.acknowledged || record.lost then 0
  else if CountsInFlight record.frames then record.bytes else 0

/-- RFC 9002 sections 4.1 and 6.4: flight accounting for one number space. -/
def SpaceFlight (s : Machine) (space : Space) : Nat :=
  ((List.range (s.next space)).map (fun n =>
    ((s.sent space n).map OutstandingBytes).getD 0)).sum

/-- RFC 9002 section 7: congestion control uses a path-wide flight total,
even though loss and acknowledgment are tracked in separate number spaces. -/
def FlightBytes (s : Machine) : Nat :=
  SpaceFlight s .initial + SpaceFlight s .handshake + SpaceFlight s .application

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

/-- RFC 9001 section 6.6: the next packet under this key would exceed the
confidentiality limit, so these keys can protect no more packets. -/
def KeysSpent (s : Machine) (space : Space) : Prop :=
  ExceedsConfidentiality s.aead (s.sealed space + 1)

/-- RFC 9001 sections 6.1 and 6.6: a key update is possible once confirmed and,
after an earlier update, once a packet sent in the current phase is acknowledged. -/
def UpdatePermitted (s : Machine) : Prop :=
  s.phase = .confirmed ∧
  (s.generation = 0 ∨ ∃ first, s.phaseFirstSent = some first ∧
    ∃ k, first ≤ k ∧ s.peerAcked .application k = true)

/-- RFC 9001 section 6.6: "If a key update is not possible or integrity limits
are reached, the endpoint MUST stop using the connection." Keys of Initial and
Handshake packets are never updated (section 6.1). -/
def Unusable (s : Machine) : Prop :=
  ∃ space, s.writeKeys space = true ∧ KeysSpent s space ∧
    (space ≠ .application ∨ s.phase ≠ .confirmed)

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
    s.idleStart + max (timeout * 1000000) (3 * s.pto) < time

/-- RFC 9000 section 10.3.1: a datagram tail is a stateless reset when it
equals the token of an active peer connection ID this endpoint has used. -/
def ResetMatches (s : Machine) (tail : List UInt8) : Prop :=
  ∃ seq cid, ActivePeer s seq = true ∧ PeerCid s seq = some cid ∧ cid ∈ s.usedIds ∧
    PeerToken s seq = some tail

/-- RFC 9000 sections 5.3 and 10.2; RFC 9001 section 4.1; RFC 9002
Appendix A: outputs to UDP, TLS, streams, the application, the endpoint
(tokens for future connections) and recovery. -/
inductive Effect where
  | transmit (space : Space) (number bytes : Nat) (header : Header) (frames : List Frame)
  | datagram (bytes : Nat)
  | authenticated
  | established
  | closed (error : Error)
  | silent (reason : Silent)
  | streamClosed
  | crypto (space : Space) (offset : Nat) (data : List UInt8)
  | stream (data : List UInt8)
  | token (token : List UInt8)
  | recoverySent (space : Space) (number bytes : Nat) (eliciting flight : Bool)
  | recoveryAck (space : Space) (ranges : List (Nat × Nat)) (delay : Nat)
      (ecn : Option (Nat × Nat × Nat))
  | recoveryDiscard (space : Space)
  | recoveryHandshakeKeys
  | recoveryConfirmed
  | recoveryTime
  | feedback (space : Space) (number : Nat) (acknowledged : Bool)
  deriving DecidableEq

/-- RFC 9000 sections 7, 10 and 13; RFC 9001 sections 4.1 and 6; RFC 9002
Appendix A: stimuli at the boundaries of the connection. `reset` carries the
last 16 bytes of a datagram whose first packet could not be decrypted.
`flush` closes the UDP datagram built from the preceding sends. -/
inductive Event where
  | clock (now : Nat)
  | datagram (bytes : Nat)
  | packet (packet : Packet)
  | reset (tail : List UInt8)
  | readSecret (space : Space)
  | writeSecret (space : Space)
  | parameters (parameters : Parameters)
  | complete (sentFinished verifiedFinished : Bool)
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
  | buffer

/-- RFC 9000 section 12.3: updating one number space leaves others independent. -/
def setAt [DecidableEq ι] (f : ι → α) (key : ι) (value : α) : ι → α :=
  fun i => if i = key then value else f i

/-- RFC 9001 section 4.9; RFC 9002 section 6.4: remove keys and pending
retransmissions without resetting the space's packet number counter. -/
def discard (s : Machine) (space : Space) : Machine :=
  { s with readKeys := setAt s.readKeys space false,
           writeKeys := setAt s.writeKeys space false,
           discarded := setAt s.discarded space true,
           sent := setAt s.sent space (fun _ => none),
           inFlight := s.inFlight - SpaceFlight s space,
           ackPending := setAt s.ackPending space false,
           ackDeadline := setAt s.ackDeadline space none,
           probeOwed := if s.probeOwed = some space then none else s.probeOwed }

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

/-- RFC 9000 sections 12.3, 17.2 and 17.2.2: header checks before packet
processing. Failure means the packet is dropped (or, for a missing key, may be
buffered by the endpoint, RFC 9001 section 4.1.4). The packet number must be
the recovery of the header bits (section 17.1). A client accepts any Source
Connection ID in Initial packets until it processes one (section 7.2). 1-RTT
packets are not processed before handshake completion (RFC 9001 section 5.7),
and only previous, current or next keys are tried (RFC 9001 section 6.3). -/
def Routable (s : Machine) (p : Packet) : Prop :=
  (p.space = .application ∨ p.version = s.version) ∧
  AcceptsDestination s p.destinationId ∧
  (p.space = .application ∨ p.sourceId = some s.peerId ∨
    s.role = .client ∧ p.space = .initial ∧ s.authenticated = false) ∧
  p.fixedBit = true ∧ s.readKeys p.space = true ∧
  p.bits ∈ [8, 16, 24, 32] ∧ p.truncated < 2^p.bits ∧
  p.number = DecodeNumber p.truncated p.bits (Expected s p.space) ∧ p.number < 2^62 ∧
  0 < p.bytes ∧ p.bytes ≤ p.datagramBytes ∧
  (p.space = .application → s.phase ≠ .handshaking) ∧
  (p.space = .application → s.generation ≤ p.generation + 1 ∧ p.generation ≤ s.generation + 1 ∧
    (p.generation + 1 = s.generation → s.previousKeys = true))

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
             previousKeys := true, updateUnacked := true }
  else if p.space = .application ∧ p.generation = s.generation then
    { s with phaseFirstReceived := some ((s.phaseFirstReceived.map (min p.number)).getD p.number) }
  else s

/-- RFC 9000 sections 12.3 and 19.3: ACKs report only processed packets in their own space.
The ACK Delay value is not constrained: section 13.2.5 only says an endpoint
"SHOULD include buffering delays caused by unavailability of decryption keys". -/
def TruthfulAck (s : Machine) (space : Space) (ranges : List (Nat × Nat)) : Prop :=
  AckRanges ranges ∧ ∀ n, Covers ranges n → s.received space n = true

/-- RFC 9000 sections 10.2.3 and 19.19: the CONNECTION_CLOSE frames that carry
a close. Outside 1-RTT an application close "MUST be replaced by a
CONNECTION_CLOSE of type 0x1c" with a cleared reason phrase; APPLICATION_ERROR is
the code it SHOULD use, and any transport code is permitted. -/
def CloseFrame (space : Space) (error : Error) (reason : List UInt8) : Frame → Prop
  | .applicationClose code phrase =>
      space = .application ∧ error = .application code ∧ phrase = reason
  | .transportClose code _ phrase =>
      code.Transport ∧
      ((error.Transport ∧ code = error ∧ phrase = reason) ∨
       (∃ app, error = .application app ∧ space ≠ .application ∧ phrase = []))
  | _ => False

/-- RFC 9000 sections 10.2, 12.5, 13.3, 19.7, 19.15 to 19.18; RFC 9001
sections 4.1.2 and 4.1.3: what the endpoint may put in a packet. ACKs are
truthful; CRYPTO bytes are the level's own bytes; NEW_TOKEN, NEW_CONNECTION_ID,
RETIRE_CONNECTION_ID and PATH_RESPONSE carry queued information; HANDSHAKE_DONE
comes from a confirmed server; a terminating connection sends only its
CONNECTION_CLOSE and PADDING (section 14.1 padding for Initial datagrams). -/
def SendFrame (s : Machine) (space : Space) (frame : Frame) : Prop :=
  FrameAllowed s.role space frame ∧
  (Retiring s.phase → frame = .padding ∨ CloseFrame space s.closeError s.closeReason frame) ∧
  match frame with
  | .ack ranges _ _ => TruthfulAck s space ranges
  | .crypto offset data => offset + data.length < 2^62 ∧
      ∀ i b, data[i]? = some b → s.sendData space (offset + i) = some b
  | .handshakeDone => s.role = .server ∧ s.phase = .confirmed ∧ s.donePending = true
  | .stream _ => Live s.phase ∧ (s.phase ≠ .handshaking ∨ s.role = .server)
  | .newToken token => s.role = .server ∧ token ≠ [] ∧ token ∈ s.tokenQueue
  | .newConnectionId sequence retire cid token =>
      1 ≤ sequence ∧ s.localIds sequence = some (cid, token) ∧ retire = 0
  | .retireConnectionId sequence => s.peerId ≠ [] ∧ s.peerRetired sequence = true
  | .pathResponse data => data ∈ s.pathResponses
  | .pathChallenge _ => False
  | .transportClose .. | .applicationClose .. => Retiring s.phase ∧ s.closePending = true
  | _ => True

/-- RFC 9001 section 4.9: "Only ACK frames and retransmissions of data in
CRYPTO frames are sent at a previous encryption level. These packets MAY also
include PADDING frames." CRYPTO bytes always travel at their own level
(section 4.1.3). RFC 9000 section 10.2.3 permits closing at lower levels, and
RFC 9002 section 6.2.4 permits a PING probe in the space whose PTO expired. -/
def OldLevelFrame (s : Machine) (space : Space) (frame : Frame) : Prop :=
  ∀ higher, space.rank < higher.rank → s.writeKeys higher = true →
    match frame with
    | .padding | .ack .. | .crypto .. | .transportClose .. => True
    | .ping => s.probeOwed = some space
    | _ => False

/-- RFC 9000 section 8.1; RFC 9002 sections 6.2.4 and 7: all server sends,
including probes and close, obey amplification; an in-flight packet fits the
window unless it is an ack-eliciting PTO probe or the one packet allowed when
entering recovery. -/
def SendPermit (s : Machine) (bytes : Nat) (frames : List Frame) : Prop :=
  (s.role = .server → s.validated = false → s.sentBytes + bytes ≤ 3 * s.receivedBytes) ∧
  (InFlight frames → s.inFlight + bytes ≤ s.window ∨
    (frames.any Eliciting = true ∧ 0 < s.probeBudget) ∨ s.recoveryCredit = true)

/-- RFC 9000 sections 5.1.2 and 13.3; RFC 9001 section 4.1.2: an acknowledged
frame's information is delivered and no longer queued. -/
def acknowledgeFrame (s : Machine) (space : Space) : Frame → Machine
  | .crypto offset data =>
      { s with sendAcked := setAt s.sendAcked space (fun n =>
          if offset ≤ n ∧ n < offset + data.length then true else s.sendAcked space n) }
  | .handshakeDone => { s with donePending := false }
  | .retireConnectionId sequence => { s with retireQueue := setAt s.retireQueue sequence false }
  | .newConnectionId sequence .. => { s with localQueue := setAt s.localQueue sequence false }
  | .newToken token => { s with tokenQueue := s.tokenQueue.erase token }
  | _ => s

/-- RFC 9000 section 13.3: each frame in an acknowledged packet contributes its
information, rather than retransmitting packet bytes. -/
def acknowledge (s : Machine) (space : Space) (frames : List Frame) : Machine :=
  frames.foldl (fun current frame => acknowledgeFrame current space frame) s

/-- RFC 9000 section 13.3: lost information is queued again: HANDSHAKE_DONE
"MUST be retransmitted until it is acknowledged"; NEW_CONNECTION_ID,
RETIRE_CONNECTION_ID and NEW_TOKEN are retransmitted when lost; PATH_RESPONSE
is "sent just once"; CRYPTO bytes stay at their offsets and level. -/
def loseFrame (s : Machine) : Frame → Machine
  | .handshakeDone => { s with donePending := true }
  | .retireConnectionId sequence => { s with retireQueue := setAt s.retireQueue sequence true }
  | .newConnectionId sequence .. => { s with localQueue := setAt s.localQueue sequence true }
  | .newToken token => { s with tokenQueue := s.tokenQueue ++ [token] }
  | _ => s

/-- RFC 9000 section 13.3: requeue the information of a lost packet. -/
def lose (s : Machine) (record : Sent) : Machine :=
  record.frames.foldl loseFrame s

/-- RFC 9000 sections 13.2.1 and 18.2: ack-eliciting Initial and Handshake
packets are acknowledged immediately, 1-RTT ones within this endpoint's
advertised max_ack_delay. -/
def ackDue (s : Machine) (space : Space) : Nat :=
  if space = .application then s.now + s.config.maxAckDelay * 1000000
  else s.now

/-- RFC 9000 sections 7.2, 8.1, 10.1, 13.2 and 17.1: record successful
processing, restart the idle timer, keep the earliest outstanding ACK deadline,
take the server's Source Connection ID at a client, track the largest number,
and validate the peer address on a Handshake packet. -/
def recordReceive (s : Machine) (p : Packet) : Machine :=
  let eliciting := p.frames.any Eliciting
  { s with authenticated := true,
           peerId := if s.role = .client ∧ p.space = .initial then p.sourceId.getD s.peerId else s.peerId,
           received := setAt s.received p.space (setAt (s.received p.space) p.number true),
           largestReceived := setAt s.largestReceived p.space
             (some (((s.largestReceived p.space).map (max p.number)).getD p.number)),
           ackPending := setAt s.ackPending p.space (s.ackPending p.space || eliciting),
           ackDeadline := setAt s.ackDeadline p.space
             (if eliciting then some ((s.ackDeadline p.space).getD (ackDue s p.space))
              else s.ackDeadline p.space),
           idleStart := s.now, idleArmed := false,
           validated := s.validated || p.space == .handshake }

/-- RFC 9000 section 5.3: report the first successfully unprotected packet
once. This transport observation does not assert TLS peer authentication. -/
def authenticationEffect (s : Machine) : List Effect :=
  if s.authenticated then [] else [.authenticated]

/-- RFC 9000 sections 5.1.2, 8.2.2 and 13.3: sending a frame removes its
information from the send queues until a loss puts it back. -/
def sendFrameState (s : Machine) : Frame → Machine
  | .pathResponse data => { s with pathResponses := s.pathResponses.erase data }
  | .retireConnectionId sequence => { s with retireQueue := setAt s.retireQueue sequence false }
  | .newConnectionId sequence .. =>
      { s with localQueue := setAt s.localQueue sequence false,
               localSentBound := max s.localSentBound (sequence + 1) }
  | .newToken token => { s with tokenQueue := s.tokenQueue.erase token }
  | .handshakeDone => { s with donePending := false }
  | _ => s

/-- RFC 9000 sections 10.1, 12.2, 12.3 and 13; RFC 9001 sections 4.9.1, 6.1
and 6.2: recording a sent packet. The client's first Handshake packet discards
Initial keys. Only an ACK carried by this packet clears the pending ACK timer.
The first ack-eliciting packet since the last receipt restarts the idle timer. -/
def recordSend (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) : Machine :=
  let eliciting := frames.any Eliciting
  let hasAck := frames.any (fun f => match f with | .ack .. => true | _ => false)
  let acksTrigger := match s.phaseFirstReceived with
    | some first => frames.any (fun f => match f with
        | .ack ranges _ _ => ranges.any (fun range => decide (range.1 ≤ first ∧ first ≤ range.2))
        | _ => false)
    | none => false
  let base := frames.foldl sendFrameState s
  let target := { base with
    next := setAt s.next space (number + 1),
    sealed := setAt s.sealed space (s.sealed space + 1),
    sentBytes := s.sentBytes + bytes,
    sent := setAt s.sent space (setAt (s.sent space) number
      (some ⟨bytes, s.now, s.generation, frames, false, false⟩)),
    inFlight := if CountsInFlight frames then s.inFlight + bytes else s.inFlight,
    ackPending := setAt s.ackPending space (if hasAck then false else s.ackPending space),
    ackDeadline := setAt s.ackDeadline space (if hasAck then none else s.ackDeadline space),
    closePending := if s.phase = .draining then false else s.closePending,
    phaseFirstSent := if space = .application ∧ s.phaseFirstSent = none then some number
      else s.phaseFirstSent,
    updateUnacked := if space = .application ∧ acksTrigger = true then false else s.updateUnacked,
    usedIds := header.destinationId :: s.usedIds,
    idleStart := if eliciting ∧ s.idleArmed = false then s.now else s.idleStart,
    idleArmed := s.idleArmed || eliciting,
    probeOwed := if s.probeOwed = some space ∧ eliciting then none else s.probeOwed,
    recoveryCredit := if CountsInFlight frames then false else s.recoveryCredit,
    datagram := s.datagram ++
      [⟨space, bytes, eliciting, frames.any (fun f => match f with | .pathResponse _ => true | _ => false),
        header.destinationId⟩],
    datagramProbe := s.datagramProbe || (eliciting && decide (0 < s.probeBudget)) }
  if s.role = .client ∧ space = .handshake then discard target .initial else target

/-- RFC 9002 section 7.2: the recommended initial window in terms of the
sender's maximum datagram size. -/
def InitialWindow (maxDatagram : Nat) : Nat :=
  min (10 * maxDatagram) (max (2 * maxDatagram) 14720)

/-- RFC 9000 section 5.1.2 and section 19.15: add a peer connection ID. A
repeated or conflicting sequence number keeps the first value. An increased
Retire Prior To retires every known ID below it, and a new ID below the largest
Retire Prior To is retired at once; each such retirement is queued once. -/
def addPeerId (s : Machine) (seq retire : Nat) (cid token : List UInt8) : Machine :=
  let limit := max s.retirePriorTo retire
  let fresh := seq ≠ 0 ∧ s.peerIds seq = none
  let peerIds := if fresh then setAt s.peerIds seq (some (cid, token)) else s.peerIds
  let known : Nat → Bool := fun n => n == 0 || (peerIds n).isSome
  { s with peerIds := peerIds,
           peerSeqBound := max s.peerSeqBound (seq + 1),
           retirePriorTo := limit,
           peerRetired := fun n => s.peerRetired n || (decide (n < limit) && known n),
           retireQueue := fun n => s.retireQueue n ||
             (decide (n < limit) && known n && !s.peerRetired n) }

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
window for the maximum datagram size (RFC 9002 section 7.2). -/
def initial (role : Role) (aead : Aead) (config : Local) (localId original peer token : List UInt8)
    (maxDatagram : Nat) : Machine :=
  { role, phase := .handshaking, version := 1, aead,
    config := { config with activeIdLimit := max 2 config.activeIdLimit },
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
    ackPending := fun _ => false, ackDeadline := fun _ => none,
    peerIds := fun _ => none, peerSeqBound := 1, retirePriorTo := 0,
    peerRetired := fun _ => false, retireQueue := fun _ => false, usedIds := [],
    localIds := fun _ => none, localIssued := 1, localSentBound := 1,
    localQueue := fun _ => false, localRetired := fun _ => false,
    tokenQueue := [], pathResponses := [],
    receivedBytes := 0, sentBytes := 0, validated := false, now := 0,
    idleStart := 0, idleArmed := false, pto := 0,
    closeDeadline := none, closeError := .noError, closeReason := [],
    closePending := false, donePending := false, maxDatagram := max 1200 maxDatagram,
    window := InitialWindow (max 1200 maxDatagram), inFlight := 0, recoveryDeadline := none, recoveryCredit := false,
    probeOwed := none, probeBudget := 0, datagram := [], datagramProbe := false }

/-- RFC 9000 sections 5.1 and 7.2: a client's first Destination Connection ID
"MUST be at least 8 bytes in length"; connection IDs are at most 20 bytes. -/
def InitialChoice (role : Role) (localId original : List UInt8) : Prop :=
  localId.length ≤ 20 ∧ original.length ≤ 20 ∧ (role = .client → 8 ≤ original.length)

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
      (oldLevel : p.space.rank < s.tlsReadLevel.rank → offset + data.length ≤ s.receiveHigh p.space) :
      FrameStep s p (.crypto offset data) []
        { s with
          crypto := setAt s.crypto p.space target,
          receiveHigh := setAt s.receiveHigh p.space (max (s.receiveHigh p.space) (offset + data.length)) }
  | cryptoDiscard (complete : s.phase ≠ .handshaking)
      (unable : s.cryptoDiscarding = true ∨ BeyondWindow (s.crypto p.space) offset data)
      (oldLevel : p.space.rank < s.tlsReadLevel.rank → offset + data.length ≤ s.receiveHigh p.space) :
      FrameStep s p (.crypto offset data) [] { s with cryptoDiscarding := true }
  | ack (valid : AckRanges ranges) :
      FrameStep s p (.ack ranges delay ecn)
        [.recoveryAck p.space ranges
          (delay * 2^((s.parameters.map (·.ackDelayExponent)).getD 3) * 1000) ecn]
        { s with peerAcked := setAt s.peerAcked p.space (fun n => s.peerAcked p.space n ||
            (ranges.any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2)) &&
              (s.sent p.space n).isSome)) }
  | ackConfirms (valid : AckRanges ranges) (client : s.role = .client)
      (active : s.phase = .active) (level : p.space = .application)
      (oneRtt : ∃ n record, Covers ranges n ∧ s.sent .application n = some record) :
      FrameStep s p (.ack ranges delay ecn)
        [.recoveryAck p.space ranges
          (delay * 2^((s.parameters.map (·.ackDelayExponent)).getD 3) * 1000) ecn,
         .recoveryConfirmed, .recoveryDiscard .handshake]
        (discard
          { s with
            phase := .confirmed,
            peerAcked := setAt s.peerAcked p.space (fun n => s.peerAcked p.space n ||
              (ranges.any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2)) &&
                (s.sent p.space n).isSome)) } .handshake)
  | newToken (client : s.role = .client) (nonempty : token ≠ []) :
      FrameStep s p (.newToken token) [.token token] s
  | newConnectionId (nonzero : s.peerId ≠ [])
      (limit : ActivePeerCount (addPeerId s seq retire cid token) ≤ s.config.activeIdLimit) :
      FrameStep s p (.newConnectionId seq retire cid token) [] (addPeerId s seq retire cid token)
  | retireConnectionId (nonzero : s.localId ≠ []) (issued : seq < s.localSentBound) :
      FrameStep s p (.retireConnectionId seq) []
        { s with localRetired := setAt s.localRetired seq true }
  | pathChallenge : FrameStep s p (.pathChallenge data) []
      { s with pathResponses := s.pathResponses ++ [data] }
  | pathResponse : FrameStep s p (.pathResponse data) [] s
  | transportClose (lasting : 3 * s.pto ≤ period) :
      FrameStep s p (.transportClose error frameType reason)
        [.closed error, .streamClosed] (draining s response period)
  | applicationClose (level : p.space = .application) (lasting : 3 * s.pto ≤ period) :
      FrameStep s p (.applicationClose code reason)
        [.closed (.application code), .streamClosed] (draining s response period)
  | handshakeDone (client : s.role = .client)
      (complete : s.phase = .active ∨ s.phase = .confirmed) :
      FrameStep s p .handshakeDone [.recoveryConfirmed, .recoveryDiscard .handshake]
        (discard { s with phase := .confirmed } .handshake)
  | stream (complete : s.phase = .active ∨ s.phase = .confirmed) :
      FrameStep s p (.stream data) [.stream data] s

/-- RFC 9000 sections 5.1, 7.5, 13.1, 19.7, 19.15, 19.16 and 19.18; RFC 9001
sections 4.1.3 and 6.2: errors found while processing a frame. Errors marked
"MAY" in the RFC have a FrameStep alternative; the others do not. -/
inductive FrameFail : Machine → Packet → Frame → Error → Prop where
  /- RFC 9000 section 13.1: an ACK for an unsent packet SHOULD be
  PROTOCOL_VIOLATION "if it is able to detect the condition". -/
  | ackUnsent (valid : AckRanges ranges)
      (unsent : ∃ n, Covers ranges n ∧ s.sent p.space n = none) :
      FrameFail s p (.ack ranges delay ecn) .protocolViolation
  /- RFC 9001 section 6.2: MAY treat an ACK under old keys for newer-key packets
  as KEY_UPDATE_ERROR. -/
  | ackOldKeys (level : p.space = .application) (covered : Covers ranges n)
      (sent : s.sent .application n = some record) (newer : p.generation < record.generation) :
      FrameFail s p (.ack ranges delay ecn) .keyUpdate
  /- RFC 9000 section 7.5: during the handshake an exceeded buffer that is not
  expanded MUST close; afterwards closing is one permitted choice. -/
  | crypto (beyond : BeyondWindow (s.crypto p.space) offset data) (keep : s.cryptoDiscarding = false) :
      FrameFail s p (.crypto offset data) .cryptoBuffer
  /- RFC 9000 section 19.6: beyond 2^62-1, FRAME_ENCODING_ERROR (a malformed
  frame) or CRYPTO_BUFFER_EXCEEDED. -/
  | cryptoLimit (large : 2^62 ≤ offset + data.length) :
      FrameFail s p (.crypto offset data) .cryptoBuffer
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
  /- RFC 9000 section 19.18: this endpoint never sends PATH_CHALLENGE, so a
  PATH_RESPONSE never matches; it MAY be PROTOCOL_VIOLATION. -/
  | unmatchedResponse : FrameFail s p (.pathResponse data) .protocolViolation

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

/-- RFC 9000 sections 10.2.3, 12.2, 14.1 and 17.2.2: packets the endpoint may
discard after authentication: a small server Initial (MUST discard), a client
Initial carrying a token, a packet whose Destination Connection ID differs from
the first in its datagram ("SHOULD ignore"), and Initial packets with errors,
since Initial packets lack authentication. -/
def MayDiscard (s : Machine) (p : Packet) : Prop :=
  SmallInitial s p ∨ ClientToken s p ∨ p.destinationId ≠ p.leadId ∨
  (p.space = .initial ∧
    ((∃ error, PacketError s p error) ∨ ∃ error, Frames (applyGeneration s p) p p.frames (.error error)))

/-- RFC 9000 sections 8.2.2 and 8.1: a PATH_RESPONSE datagram need not reach
1200 bytes when expanding it would exceed the anti-amplification limit. -/
def ExpansionBlocked (s : Machine) (bytes : Nat) : Prop :=
  s.role = .server ∧ s.validated = false ∧ 3 * s.receivedBytes < s.sentBytes + (1200 - bytes)

/-- RFC 9000 sections 10, 12, 13, 14 and 17; RFC 9001 sections 4, 5 and 6; RFC
9002 sections 6 and 7: one connection transition and its observable effects.
Invalid local scheduling (no keys, no credit, no window) is not an enabled
transition. Buffer and clock events give progress in every retained state;
closed has no steps. Implementation conformance is not asserted here. -/
inductive Step : Machine → Event → List Effect → Machine → Prop where
  | buffer (retained : s.phase ≠ .closed) : Step s .buffer [] s
  -- RFC 9000 section 8.1: count each attributed UDP datagram once, before its
  -- packet events, including datagrams that cannot be decrypted.
  | datagram (retained : s.phase ≠ .closed) :
      Step s (.datagram bytes) [] { s with receivedBytes := s.receivedBytes + bytes }
  | clock (retained : s.phase ≠ .closed)
      (notDue : ¬ (Retiring s.phase ∧ ∃ d, s.closeDeadline = some d ∧ d ≤ max s.now now))
      (notIdle : ¬ IdleDue s (max s.now now)) :
      Step s (.clock now)
        (if (s.recoveryDeadline.isSome && decide (s.recoveryDeadline.getD 0 ≤ max s.now now))
         then [.recoveryTime] else []) { s with now := max s.now now }
  | expire (retiring : Retiring s.phase) (deadline : s.closeDeadline = some d)
      (due : d ≤ max s.now now) :
      Step s (.clock now) [] { silence s with now := max s.now now }
  -- RFC 9000 section 10.1: idle connections are "silently closed".
  | idle (due : IdleDue s (max s.now now)) :
      Step s (.clock now) [.silent .idle, .streamClosed] { silence s with now := max s.now now }
  | close (live : Live s.phase) (code : error.code < 2^62) (phrase : reason.length < 2^62)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.close error reason) [.closed error, .streamClosed] (closing s error reason period)
  -- RFC 9001 section 4.8: every alert is fatal; a generic alert such as
  -- handshake_failure (40) MAY replace the specific one.
  | alert (live : Live s.phase) (valid : alert < 256) (generic : sent = alert ∨ sent = 40)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.alert alert) [.closed (.crypto sent), .streamClosed] (closing s (.crypto sent) [] period)
  | parameters (live : Live s.phase) (once : s.parameters = none)
      (values : ParameterValues s.role p)
      (ids : IdsMatch s.role s.originalId s.peerId s.retryId p) :
      Step s (.parameters p) []
        { s with parameters := some p,
                 peerIds := match p.preferredAddress with
                   | some address => setAt s.peerIds 1 (some address)
                   | none => s.peerIds,
                 peerSeqBound := if p.preferredAddress.isSome then max s.peerSeqBound 2 else s.peerSeqBound }
  -- RFC 9000 sections 7.3, 7.4 and 18.2: invalid values are
  -- TRANSPORT_PARAMETER_ERROR; mismatched connection IDs are that or
  -- PROTOCOL_VIOLATION; duplicates SHOULD be an error.
  | badParameters (live : Live s.phase)
      (bad : (s.parameters ≠ none ∨ ¬ ParameterValues s.role p ∨ ¬ p.identifiers.Nodup) ∧
          error = .transportParameter ∨
        ¬ IdsMatch s.role s.originalId s.peerId s.retryId p ∧
          (error = .transportParameter ∨ error = .protocolViolation))
      (lasting : 3 * s.pto ≤ period) :
      Step s (.parameters p) [.closed error, .streamClosed] (closing s error [] period)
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
  | completeClient (client : s.role = .client) (phase : s.phase = .handshaking)
      (parameters : ∃ p, s.parameters = some p)
      (keys : s.writeKeys .handshake = true ∧ s.writeKeys .application = true ∧
        s.readKeys .application = true) :
      Step s (.complete true true) [.established]
        { s with phase := .active, tlsReadLevel := .application }
  -- RFC 9001 sections 4.1.2 and 4.9.2: the server is confirmed at completion,
  -- MUST send HANDSHAKE_DONE and discards its Handshake keys.
  | completeServer (server : s.role = .server) (phase : s.phase = .handshaking)
      (parameters : ∃ p, s.parameters = some p)
      (keys : s.writeKeys .handshake = true ∧ s.writeKeys .application = true ∧
        s.readKeys .application = true) :
      Step s (.complete true true) [.established, .recoveryConfirmed, .recoveryDiscard .handshake]
        (discard
          { s with
            phase := .confirmed, validated := true, donePending := true,
            tlsReadLevel := .application } .handshake)
  -- RFC 9001 section 8.2: a ClientHello or EncryptedExtensions without
  -- quic_transport_parameters "MUST close the connection with an error of type 0x016d".
  | missingParameters (phase : s.phase = .handshaking) (absent : s.parameters = none)
      (lasting : 3 * s.pto ≤ period) :
      Step s (.complete true true) [.closed (.crypto 109), .streamClosed]
        (closing s (.crypto 109) [] period)
  | read (live : Live s.phase) : Step s (.read space more) []
      { s with readCredit := setAt s.readCredit space (s.readCredit space + more) }
  -- RFC 9001 section 4.1.3: TLS bytes join the current sending level.
  | write (live : Live s.phase) (level : space = s.tlsWriteLevel) (keys : s.writeKeys space = true)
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
      (within : ¬ ExceedsIntegrity s.aead (s.authFailures + 1)) :
      Step s (.packet p) [] { s with authFailures := s.authFailures + 1 }
  | integrityLimit (live : Live s.phase) (routable : Routable s p) (failed : p.authenticated = false)
      (exceeded : ExceedsIntegrity s.aead (s.authFailures + 1))
      (lasting : 3 * s.pto ≤ period) :
      Step s (.packet p) [.closed .aeadLimit, .streamClosed]
        (closing { s with authFailures := s.authFailures + 1 } .aeadLimit [] period)
  | duplicate (live : Live s.phase) (routable : Routable s p) (authentic : p.authenticated = true)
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
      (frames : Frames (applyGeneration s p) p p.frames (.ok out target)) :
      Step s (.packet p)
        (authenticationEffect s ++ out ++
          (if s.role = .server ∧ p.space = .handshake then [.recoveryDiscard .initial] else []))
        (if s.role = .server ∧ p.space = .handshake
         then discard (recordReceive target p) .initial else recordReceive target p)
  | badPacket (live : Live s.phase) (routable : Routable s p) (authentic : p.authenticated = true)
      (fresh : Fresh s p)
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
      (close : (∃ error frameType reason, Frame.transportClose error frameType reason ∈ p.frames) ∨
        (∃ code reason, Frame.applicationClose code reason ∈ p.frames)) :
      Step s (.packet p) [] (draining s none 0)
  | drainingPacket (phase : s.phase = .draining) : Step s (.packet p) [] s
  -- RFC 9000 section 10.3.1: a matching token MUST enter draining and send
  -- nothing more; tokens of unused or retired IDs MUST NOT match.
  | reset (receiving : Live s.phase ∨ s.phase = .closing) (found : ResetMatches s tail) :
      Step s (.reset tail) [.silent .reset, .streamClosed] (draining s none 0)
  | noReset (retained : s.phase ≠ .closed)
      (ignored : ¬ ResetMatches s tail ∨ s.phase = .draining) :
      Step s (.reset tail) [] s
  | send (sending : Live s.phase ∨ Retiring s.phase ∧ s.closePending = true)
      (keys : s.writeKeys space = true) (reserve : Reserve (s.next space) number after)
      (applicationReady : space = .application → s.phase ≠ .handshaking ∨ s.role = .server)
      (fresh : ¬ KeysSpent s space) (usable : ¬ Unusable s)
      (nonempty : frames ≠ [])
      (framesValid : ∀ f ∈ frames, SendFrame s space f)
      (encoded : ∀ f ∈ frames, WellFormedFrame f)
      (oldLevel : ∀ f ∈ frames, OldLevelFrame s space f)
      (headerOk : UsableDestination s header.destinationId ∧
        (space ≠ .application → header.sourceId = s.localId) ∧
        (space = .initial → header.token = s.token) ∧
        (space = .application → header.keyPhase = decide (s.generation % 2 = 1)) ∧
        NumberEncoding s space number header.bits header.truncated)
      (noAckLoop : Live s.phase → frames.any Eliciting = false → s.ackPending space = true)
      (ackOnly : Live s.phase → frames.any Eliciting = false →
        ∃ ranges delay ecn, Frame.ack ranges delay ecn ∈ frames)
      (doneFirst : s.donePending = true → space = .application →
        Live s.phase → Frame.handshakeDone ∈ frames)
      (firstCrypto : s.role = .client → space = .initial → (∀ k, s.sent .initial k = none) →
        Live s.phase → ∃ data, Frame.crypto 0 data ∈ frames ∧ data ≠ [])
      (lastShort : ∀ q ∈ s.datagram, q.space ≠ .application)
      (sameId : ∀ q ∈ s.datagram, q.destinationId = header.destinationId)
      (packetSize : 0 < bytes ∧ (s.datagram.map (·.bytes)).sum + bytes ≤ s.maxDatagram ∧
        (s.datagram.map (·.bytes)).sum + bytes ≤ (s.parameters.map (·.maxUdpPayload)).getD 65527)
      (permit : SendPermit s bytes frames) :
      Step s (.send space number bytes header frames)
        ([.transmit space number bytes header frames,
          .recoverySent space number bytes (frames.any Eliciting) (CountsInFlight frames)] ++
          (if s.role = .client ∧ space = .handshake then [.recoveryDiscard .initial] else []))
        (recordSend s space number bytes header frames)
  -- RFC 9000 sections 8.2.2, 10.2.3, 12.2 and 14.1: a closing endpoint answers
  -- with one datagram, which may coalesce CONNECTION_CLOSE at several levels
  -- (a draining endpoint sends at most a single packet). A client's datagrams carrying
  -- Initial packets, a server's carrying ack-eliciting Initial packets and any
  -- carrying PATH_RESPONSE (unless amplification forbids) reach 1200 bytes.
  | flush (sending : s.phase ≠ .closed) (built : s.datagram ≠ [])
      (size : bytes = (s.datagram.map (·.bytes)).sum)
      (clientInitial : s.role = .client → (∃ q ∈ s.datagram, q.space = .initial) → 1200 ≤ bytes)
      (serverInitial : s.role = .server →
        (∃ q ∈ s.datagram, q.space = .initial ∧ q.eliciting = true) → 1200 ≤ bytes)
      (pathResponse : (∃ q ∈ s.datagram, q.pathResponse = true) → 1200 ≤ bytes ∨ ExpansionBlocked s bytes) :
      Step s (.flush bytes) [.datagram bytes]
        { s with datagram := [], datagramProbe := false,
                 closePending := if s.phase = .closing then false else s.closePending,
                 probeBudget := if s.datagramProbe then s.probeBudget - 1 else s.probeBudget }
  | sealFailure (live : Live s.phase) (keys : s.writeKeys space = true)
      (reserve : Reserve (s.next space) number after) (fresh : ¬ KeysSpent s space) :
      Step s (.sealFailure space number) []
        { s with
          next := setAt s.next space after,
          sealed := setAt s.sealed space (s.sealed space + 1) }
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
  | acked (live : Live s.phase) (sent : s.sent space number = some record)
      (observed : s.peerAcked space number = true) :
      Step s (.acked space number) [.feedback space number true]
        (acknowledge { s with
          inFlight := s.inFlight - OutstandingBytes record,
          sent := setAt s.sent space
            (setAt (s.sent space) number (some { record with acknowledged := true })) }
          space record.frames)
  | lost (live : Live s.phase) (sent : s.sent space number = some record)
      (unacked : record.acknowledged = false) :
      Step s (.lost space number) [.feedback space number false]
        (lose { s with
          inFlight := s.inFlight - OutstandingBytes record,
          sent := setAt s.sent space
            (setAt (s.sent space) number (some { record with lost := true })) } record)
  -- RFC 9002 sections 6.2.1 and 6.2.4: no Application PTO before confirmation;
  -- a PTO owes one ack-eliciting probe and allows two probe datagrams.
  | probe (live : Live s.phase) (keys : s.writeKeys space = true)
      (confirmation : space = .application → s.phase = .confirmed) :
      Step s (.probe space) [] { s with probeOwed := some space, probeBudget := 2 }
  -- RFC 9000 sections 7.2, 8.1.2 and 17.2.5: at most one Retry, before any
  -- server packet, with a nonempty token; the client takes the new
  -- connection ID and token, keeps its packet numbers and derives new Initial keys.
  | retry (client : s.role = .client) (phase : s.phase = .handshaking)
      (first : s.retryId = none) (beforeServer : s.authenticated = false)
      (nonemptyToken : token ≠ []) (cid : peer.length ≤ 20) :
      Step s (.retry peer token) [.recoveryDiscard .initial]
        { s with
          peerId := peer, initialId := peer, retryId := some peer, token := token,
          readKeys := setAt s.readKeys .initial true, writeKeys := setAt s.writeKeys .initial true,
          sealed := setAt s.sealed .initial 0, sent := setAt s.sent .initial (fun _ => none),
          inFlight := s.inFlight - SpaceFlight s .initial, recoveryDeadline := none }
  -- RFC 9000 section 12.3: "maintaining a minimum packet number below which
  -- all packets are immediately dropped", never above the next expected number.
  | forget (live : Live s.phase) (raise : s.receiveFloor space ≤ floor)
      (seen : floor ≤ Expected s space) :
      Step s (.forget space floor) [] { s with receiveFloor := setAt s.receiveFloor space floor }
  -- RFC 9001 section 6.1: initiating a key update toggles the key phase and
  -- updates both send and receive keys; old receive keys are retained.
  | keyUpdate (live : Live s.phase) (permitted : UpdatePermitted s) :
      Step s .keyUpdate []
        { s with generation := s.generation + 1, sealed := setAt s.sealed .application 0,
                 phaseFirstSent := none, phaseFirstReceived := none,
                 previousKeys := true, updateUnacked := false }
  -- RFC 9001 section 6.1: "An endpoint MUST retain old keys until it has
  -- successfully unprotected a packet sent using the new keys."
  | dropOldKeys (live : Live s.phase) (retained : s.previousKeys = true)
      (unprotected : s.phaseFirstReceived ≠ none) :
      Step s .dropOldKeys [] { s with previousKeys := false }
  -- RFC 9000 sections 5.1.1 and 19.15: a new local connection ID, sequence
  -- numbers increase by one, never more than the peer's limit, never from an
  -- endpoint using a zero-length connection ID.
  | issue (live : Live s.phase) (nonzero : s.localId ≠ []) (parameters : s.parameters = some p)
      (length : 1 ≤ cid.length ∧ cid.length ≤ 20) (tokenLength : token.length = 16)
      (unique : ∀ seq, LocalCid s seq ≠ some cid)
      (limit : ActiveLocalCount s + 1 ≤ p.activeIdLimit) :
      Step s (.issue cid token) []
        { s with localIds := setAt s.localIds s.localIssued (some (cid, token)),
                 localQueue := setAt s.localQueue s.localIssued true,
                 localIssued := s.localIssued + 1 }
  -- RFC 9000 section 5.1.2: retiring a peer connection ID; another stays active.
  | retire (live : Live s.phase) (nonzero : s.peerId ≠ []) (active : ActivePeer s seq = true)
      (other : ∃ seq', seq' ≠ seq ∧ ActivePeer s seq' = true) :
      Step s (.retire seq) []
        { s with peerRetired := setAt s.peerRetired seq true,
                 retireQueue := setAt s.retireQueue seq true }
  -- RFC 9000 sections 8.1.3 and 19.7: a server MAY give tokens for later connections.
  | newToken (live : Live s.phase) (server : s.role = .server) (nonempty : token ≠ []) :
      Step s (.newToken token) [] { s with tokenQueue := s.tokenQueue ++ [token] }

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

/-- RFC 9000 section 7.5: a CRYPTO frame that ends within 4096 bytes of the
delivery cursor is never beyond the minimum buffer, so CRYPTO_BUFFER_EXCEEDED
is not permitted for it. -/
theorem crypto_window_floor (c : Crypto) (bound : offset + data.length < 2^62)
    (near : offset + data.length ≤ c.delivered + 4096) :
    ¬ BeyondWindow c offset data := by
  intro beyond
  obtain ⟨t, h⟩ := insert_exists c offset data bound
  have frontier : Frontier t t.delivered := ⟨Nat.le_refl _, fun i lower upper => by omega⟩
  have := beyond t t.delivered h frontier
  rw [h.2.1] at this
  omega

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
theorem send_frames_stable (s : Machine) (frames : List Frame) :
    (frames.foldl sendFrameState s).phase = s.phase ∧
    (frames.foldl sendFrameState s).closeDeadline = s.closeDeadline := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (sendFrameState s frame)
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
  have base := send_frames_stable s frames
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
@[simp] theorem record_receive_next : (recordReceive s p).next = s.next := rfl

/-- RFC 9000 section 12.3: every step, including Retry and failed sealing,
preserves or increases each local packet number counter. -/
theorem step_numbers (h : Step s event out t) (space : Space) : s.next space ≤ t.next space := by
  cases h <;> try exact Nat.le_refl _
  case receive frames =>
    have same := frames_next frames
    rw [(apply_generation_stable _ _).1] at same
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
  cases h <;> simp_all [Live, Retiring, IdleDue]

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
  case completeClient => exact False.elim (notLive (by simp_all [Live]))
  case completeServer => exact False.elim (notLive (by simp_all [Live]))
  case missingParameters => exact False.elim (notLive (by simp_all [Live]))
  case retry => exact False.elim (notLive (by simp_all [Live]))
  case send =>
    rw [(record_send_stable).1, (record_send_stable).2]
    exact .inr ⟨retiring, deadline⟩
  case flush => exact .inr ⟨retiring, deadline⟩
  case keysExhausted => exact .inl rfl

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
  start : ∃ role aead config localId original peer token maxDatagram,
    InitialChoice role localId original ∧
    state 0 = initial role aead config localId original peer token maxDatagram
  valid : ∀ n, Step (state n) (event n) (output n) (state (n + 1)) ∨
    ((state n).phase = .closed ∧ state (n + 1) = state n ∧ output n = [])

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

/-- RFC 9000 sections 8.1, 12.2 and 17: an attributed datagram is counted
once, all its decoded packets share its UDP size and know the first packet's
Destination Connection ID, and a short-header packet must be last. -/
def Datagram (s : Machine) (bytes : Nat) (packets : List Packet) (out : List Effect) (t : Machine) : Prop :=
  ∃ lead rest, packets = lead :: rest ∧
  (∀ p ∈ packets, p.datagramBytes = bytes ∧ p.leadId = lead.destinationId) ∧
  (∀ before p after, packets = before ++ p :: after → p.space = .application → after = []) ∧
  ∃ credited, Step s (.datagram bytes) [] credited ∧ Packets credited packets out t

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
    SendPermit s bytes frames ∧ (∀ f ∈ frames, SendFrame s space f) := by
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
  | flush _ _ _ clientInitial => exact clientInitial client initialPacket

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

/-- RFC 9000 section 8.1; RFC 9002 sections 6.2.4 and 7: the endpoint can put a
full-sized ack-eliciting packet in a space now: it is live, holds usable write
keys, has room under amplification, and the window or a PTO probe admits it. -/
def Sendable (s : Machine) (space : Space) : Prop :=
  Live s.phase ∧ s.writeKeys space = true ∧ ¬ KeysSpent s space ∧ ¬ Unusable s ∧
  (s.role = .server → s.validated = false → s.sentBytes + 1200 ≤ 3 * s.receivedBytes) ∧
  (s.inFlight + 1200 ≤ s.window ∨ 0 < s.probeBudget)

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
immediately: a pending ACK is sent before time passes its deadline, unless the
keys are gone, the connection ends, or amplification forbids any packet. -/
def AckDuty (run : Run) : Prop :=
  ∀ n space deadline, Live (run.state n).phase →
    (run.state n).ackPending space = true → (run.state n).ackDeadline space = some deadline →
    ∃ m, n ≤ m ∧ (run.state m).now ≤ deadline ∧
      ((∃ number bytes header frames ranges delay ecn,
          Effect.transmit space number bytes header frames ∈ run.output m ∧
          Frame.ack ranges delay ecn ∈ frames) ∨
        (run.state m).writeKeys space = false ∨ ¬ Live (run.state m).phase ∨
        ((run.state m).role = .server ∧ (run.state m).validated = false ∧
          3 * (run.state m).receivedBytes ≤ (run.state m).sentBytes))

/-- RFC 9000 section 8.2.2: "An endpoint MUST NOT delay transmission of a
packet containing a PATH_RESPONSE frame unless constrained by congestion
control": every 1-RTT packet sent within the congestion window while a
response is queued carries it. -/
def PathResponseDuty (run : Run) : Prop :=
  ∀ n m data number bytes header frames, n ≤ m →
    (∀ k, n ≤ k → k ≤ m → data ∈ (run.state k).pathResponses) →
    run.event m = .send .application number bytes header frames →
    Effect.transmit .application number bytes header frames ∈ run.output m →
    (run.state m).inFlight + bytes ≤ (run.state m).window →
    Frame.pathResponse data ∈ frames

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

/-- RFC 9000 sections 8.1, 8.2.2, 13.2.1 and 13.3; RFC 9001 section 4.1.2;
RFC 9002 section 6.2.4: the send obligations an engine must meet in every run,
beyond the safety of each step. -/
structure EngineDuties (run : Run) : Prop where
  crypto : CryptoDuty run
  done : DoneDuty run
  acks : AckDuty run
  pathResponses : PathResponseDuty run
  probes : ProbeDuty run
  queues : QueueDuty run

/-- RFC 9002 section 6.2 and RFC 9000 section 8.1: the environment repeatedly
gives send opportunities while a CRYPTO byte is outstanding: the recovery
neighbor fires PTO probes (which the window cannot block) and the peer's
datagrams lift the server's amplification limit. -/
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

/-- RFC 9001 sections 4.1 and 4.8: TLS fairness assumes that initialization,
ordered CRYPTO input and the TLS scheduler eventually yield Finished completion
or an alert on a suffix that remains handshaking. It assumes a responsive peer
and successful authentication or an explicit TLS error, not handshake success.
Without a responsive peer, the idle timeout (RFC 9000 section 10.1) ends the
connection instead; see `idle_silent`. -/
def TlsFair (run : Run) : Prop :=
  ∀ start, (∀ n, start ≤ n → (run.state n).phase = .handshaking) →
    ∃ n, start ≤ n ∧
      (run.event n = .complete true true ∨ ∃ alert, run.event n = .alert alert)

/-- RFC 9001 section 4.1.1 and section 8.2: Finished completion leaves the
handshake phase, by completing or by the missing_extension close. -/
theorem completion_leaves_handshake (step : Step s (.complete true true) out t) :
    t.phase ≠ .handshaking := by
  cases step <;> simp [discard, closing]

/-- RFC 9001 section 4.8: a TLS alert terminates the handshake. -/
theorem alert_leaves_handshake (step : Step s (.alert alert) out t) :
    t.phase ≠ .handshaking := by
  cases step
  simp [closing]

/-- RFC 9001 sections 4.1 and 4.8: with fair TLS service, a connection
eventually leaves handshaking, by completion or a connection error. -/
theorem handshake_progress (run : Run) (fair : TlsFair run) (start : Nat) :
    ∃ n, start ≤ n ∧ (run.state n).phase ≠ .handshaking := by
  classical
  apply Classical.byContradiction
  intro absent
  have pending : ∀ n, start ≤ n → (run.state n).phase = .handshaking := by
    intro n order
    by_cases phase : (run.state n).phase = .handshaking
    · exact phase
    · exact False.elim (absent ⟨n, order, phase⟩)
  obtain ⟨n, order, event⟩ := fair start pending
  have phase := pending n order
  have next := pending (n + 1) (by omega)
  rcases run.valid n with step | ⟨closed, _, _⟩
  · rcases event with complete | ⟨alert, error⟩
    · rw [complete] at step
      exact completion_leaves_handshake step next
    · rw [error] at step
      exact alert_leaves_handshake step next
  · simp_all

/-- RFC 9001 sections 4.1.3 and 4.1.4 (Figure 5): a server that installed 1-RTT
write keys while its receiving level is still Handshake accepts the client's
Finished at the Handshake level. Only reads move the receiving level. -/
theorem server_reads_finished (level : s.tlsReadLevel = .handshake)
    (space : p.space = .handshake) (keep : s.cryptoDiscarding = false)
    (insert : Insert (s.crypto .handshake) offset data target) :
    ∃ t, FrameStep s p (.crypto offset data) [] t := by
  refine ⟨_, .crypto keep (by rw [space]; exact insert) ?_⟩
  intro old
  rw [space, level] at old
  exact absurd old (Nat.lt_irrefl _)

/-- RFC 9000 section 8.2.2: a PATH_CHALLENGE queues exactly its data for one
PATH_RESPONSE. -/
theorem challenge_queues (h : FrameStep s p (.pathChallenge data) out t) :
    t.pathResponses = s.pathResponses ++ [data] ∧ out = [] := by
  cases h
  exact ⟨rfl, rfl⟩

/-- RFC 9001 section 6.6: a failed decryption that exceeds the integrity limit
always ends processing with AEAD_LIMIT_REACHED. -/
theorem integrity_closes (h : Step s (.packet p) out t) (live : Live s.phase)
    (routable : Routable s p) (failed : p.authenticated = false)
    (exceeded : ExceedsIntegrity s.aead (s.authFailures + 1)) :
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
      cases frame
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
        cases frame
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
  case receive framesStep =>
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

/-- RFC 9001 section 4.1.2: confirmation fairness assumes that, if a client
never confirms or terminates, the peer eventually sends HANDSHAKE_DONE and the
path and input scheduler deliver a fresh authenticated packet containing it,
and the endpoint does not exercise a permitted discard of that packet. -/
def ConfirmationFair (run : Run) : Prop :=
  ∀ start, (run.state start).role = .client → (run.state start).phase = .active →
    (∀ n, start ≤ n → (run.state n).phase ≠ .confirmed ∧ Live (run.state n).phase) →
    ∃ n p, start ≤ n ∧ run.event n = .packet p ∧
      (run.state n).role = .client ∧ (run.state n).phase = .active ∧
      p.space = .application ∧ Frame.handshakeDone ∈ p.frames ∧
      Routable (run.state n) p ∧ p.authenticated = true ∧ Fresh (run.state n) p ∧
      ¬ MayDiscard (run.state n) p

/-- RFC 9001 section 4.1.2: a completed client eventually confirms or
terminates under peer, path and input scheduling fairness. -/
theorem confirmation_progress (run : Run) (fair : ConfirmationFair run)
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
  obtain ⟨n, p, order, event, role, phase, level, member, routable, authentic, fresh, kept⟩ :=
    fair start client active pending
  rcases run.valid n with step | ⟨closed, _, _⟩
  · rw [event] at step
    exact absent ⟨n + 1, by omega,
      done_packet_resolves step role phase member routable authentic fresh kept⟩
  · have live := (pending n order).2
    simp [Live, closed] at live

/-- RFC 9002 section 5: the path-wide RTT quantities consumed by loss
detection. These belong to the recovery neighbor, not the connection's storage. -/
structure Rtt where
  sampled : Bool
  latest : Nat
  minimum : Nat
  smoothed : Nat
  variance : Nat

/-- RFC 9002 sections 5.3 and 6.2.2: "the initial RTT SHOULD be set to 333 milliseconds". -/
def initialRtt : Rtt := ⟨false, 0, 0, 333000000, 166500000⟩

/-- RFC 9002 sections 5.1 to 5.3: an RTT sample updates the estimator. The
first sample initializes it. Later samples update the unadjusted minimum; the
ACK delay MAY be ignored for Initial packets (`ignoreInitial`), is used
unclamped before confirmation (the SHOULD to ignore max_ack_delay), is clamped
to max_ack_delay after confirmation, and is never subtracted below min_rtt.
The order follows the section 5.3 text: smoothed_rtt first, then rttvar from
the new smoothed_rtt. Before confirmation a sample MAY be ignored when the
adjustment would undercut min_rtt (`skip`). -/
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
           variance := (3 * rtt.variance + (smoothed - adjusted) + (adjusted - smoothed)) / 4 })
  | skip (sampled : rtt.sampled = true) (unconfirmed : confirmed = false)
      (undercut : sample < min rtt.minimum sample + delay) :
      RttUpdate rtt space sample delay maxAckDelay confirmed { rtt with latest := sample }

/-- RFC 9002 sections 6.1.1 and 6.1.2: recommended packet threshold three,
time threshold nine eighths of the larger RTT, and at least 1 ms granularity. -/
def LossDelay (rtt : Rtt) : Nat := max (9 * max rtt.latest rtt.smoothed / 8) 1000000

/-- RFC 9002 section 6.1: loss requires an unacknowledged packet in flight
and an acknowledged later packet in the same space, plus either threshold.
peerAcked is set when the ACK reaches recovery, before its notifications are
pulled, so the notification order does not manufacture a later acknowledgment. -/
def LossAllowed (s : Machine) (rtt : Rtt) (space : Space) (number : Nat) (record : Sent) : Prop :=
  record.acknowledged = false ∧ record.lost = false ∧ InFlight record.frames ∧
  ∃ later, number < later ∧ s.peerAcked space later = true ∧
    (number + 3 ≤ later ∨ record.time + LossDelay rtt ≤ s.now)

/-- RFC 9002 sections 6.2.1 and 6.2.2: PTO includes ACK delay only for
Application data after confirmation, and backs off exponentially. -/
def PtoPeriod (rtt : Rtt) (space : Space) (confirmed : Bool) (maxAckDelay count : Nat) : Nat :=
  (rtt.smoothed + max (4 * rtt.variance) 1000000 +
    if space = .application ∧ confirmed = true then maxAckDelay else 0) * 2^count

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
requires belongs to the recovery neighbor's controller. -/
def PersistentCongestion (s : Machine) (rtt : Rtt) (firstSample maxAckDelay start finish : Nat) : Prop :=
  firstSample < start ∧ start < finish ∧
  3 * (rtt.smoothed + max (4 * rtt.variance) 1000000 + maxAckDelay) < finish - start ∧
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

/-- RFC 9002 sections 5, 6 and 7; RFC 9000 section 8.1: obligations on the
recovery neighbor's notification history. `estimates` is its path RTT history.
Loss follows the thresholds; a probe follows an expired timer and is never for
Application data before confirmation; the reported PTO is a PTO period of the
current estimates; on a client without acknowledged Handshake packets the
anti-deadlock probe goes to Initial without Handshake keys, otherwise to
Handshake. PTO alone does not declare loss or close the connection. -/
structure RecoveryContract (run : Run) (estimates : Nat → Rtt) : Prop where
  loss : ∀ n space number, run.event n = .lost space number →
    ∃ record, (run.state n).sent space number = some record ∧
      LossAllowed (run.state n) (estimates n) space number record
  probe : ∀ n space, run.event n = .probe space →
    ∃ deadline, (run.state n).recoveryDeadline = some deadline ∧ deadline ≤ (run.state n).now
  ptoAmplification : ∀ n space, run.event n = .probe space →
    (run.state n).role = .server → (run.state n).validated = false →
      (run.state n).sentBytes < 3 * (run.state n).receivedBytes
  pto : ∀ n deadline window flight pto entering,
    run.event n = .recovery deadline window flight pto entering →
    ∃ space count, pto = PtoPeriod (estimates n) space
      (decide ((run.state n).phase = .confirmed))
      (((run.state n).parameters.map (·.maxAckDelay)).getD 25 * 1000000) count
  antiDeadlock : ∀ n space, run.event n = .probe space → (run.state n).role = .client →
    (run.state n).phase = .handshaking →
    (∀ number, (run.state n).peerAcked .handshake number = false) →
    (space = .initial ∨ space = .handshake) ∧
    (space = .initial ↔ (run.state n).writeKeys .handshake = false)

/-- RFC 9002 section 6.1.2: the loss time threshold cannot undercut the
timer's granularity, independently of the measured RTT. -/
theorem loss_delay_granularity (rtt : Rtt) : 1000000 ≤ LossDelay rtt :=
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
    next.smoothed = (7 * rtt.smoothed + (sample - delay)) / 8 ∨ next = { rtt with latest := sample } := by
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
  simp [PtoPeriod, notApplication]

/-- RFC 9002 section 6.2.1: each additional unacknowledged PTO doubles
the backoff; packet number spaces do not reset the shared count. -/
theorem pto_backoff : PtoPeriod rtt space confirmed maxAckDelay (count + 1) =
    2 * PtoPeriod rtt space confirmed maxAckDelay count := by
  simp only [PtoPeriod, Nat.pow_succ]
  ac_rfl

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

end QuicSpec
