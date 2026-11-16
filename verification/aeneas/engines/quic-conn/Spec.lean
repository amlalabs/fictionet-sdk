import Std.Tactic

/-!
Connection obligations from RFC 9000, RFC 9001 and RFC 9002.

This specification has no dependency on a Rust translation. Packet protection
and TLS authentication are input facts, not implementations of cryptography.
Recovery is a neighboring machine: its notifications are constrained below;
its RTT estimator and controller are not implemented by this connection.
Stream payloads are delivered to the stream machine without interpreting them.
Times and durations are nanoseconds, matching the engine's clock.

The implemented slice has no early data, migration, key update, idle timer or
stateless reset. Version negotiation and Retry integrity belong to the endpoint.
RFC 9000 does not draw a connection state diagram: the six phases below combine
its closing states with the completion and confirmation states of RFC 9001.
-/

namespace QuicSpec

/-- RFC 9000 sections 5 and 7: the initiating and accepting endpoints. -/
inductive Role where
  | client | server
  deriving DecidableEq

/-- RFC 9001 sections 4.1.1 and 4.1.2; RFC 9000 section 10.2. -/
inductive State where
  | handshaking | active | confirmed | closing | draining | closed
  deriving DecidableEq

/-- RFC 9000 section 12.3: independent Initial, Handshake and Application spaces. -/
inductive Space where
  | initial | handshake | application
  deriving DecidableEq

/-- RFC 9001 section 4.1.4: encryption levels progress from Initial through
Handshake to Application; early data is not implemented by this engine. -/
def Space.rank : Space → Nat
  | .initial => 0
  | .handshake => 1
  | .application => 2

/-- RFC 9000 section 10.2: application and TLS delivery cease on termination. -/
def Live (s : State) : Prop :=
  s = .handshaking ∨ s = .active ∨ s = .confirmed

/-- RFC 9000 section 10.2: closing and draining retain state until a deadline. -/
def Retiring (s : State) : Prop := s = .closing ∨ s = .draining

/-- RFC 9000 sections 11 and 20; RFC 9001 section 4.8: transport close reasons. -/
inductive Error where
  | internal | frameEncoding | transportParameter | protocolViolation
  | cryptoBuffer | keyLimit | crypto (alert : Nat) | application (code : Nat)
  deriving DecidableEq

/-- RFC 9000 section 20; RFC 9001 section 4.8: TLS alerts occupy 0x100..0x1ff. -/
def Error.code : Error → Nat
  | .internal => 1
  | .frameEncoding => 7
  | .transportParameter => 8
  | .protocolViolation => 10
  | .cryptoBuffer => 13
  | .keyLimit => 15
  | .crypto alert => 256 + alert
  | .application code => code

/-- RFC 9000 sections 7.3, 7.4 and 18.2: decoded peer values include defaults.
Unknown parameters are ignored after checking the entire identifier list. -/
structure Parameters where
  identifiers : List Nat
  sourceId : Option (List UInt8)
  originalId : Option (List UInt8)
  retryId : Option (List UInt8)
  resetToken : Option (List UInt8)
  preferredAddress : Bool
  maxUdpPayload : Nat
  ackDelayExponent : Nat
  maxAckDelay : Nat
  activeIdLimit : Nat
  bidiStreams : Nat
  uniStreams : Nat
  numericValues : List Nat

/-- RFC 9000 sections 7.3, 7.4.1 and 18.2: duplicates, role restrictions,
authenticated connection identifiers, Retry presence, sizes and numeric limits. -/
def ValidParameters (receiver : Role) (original peer : List UInt8)
    (retry : Option (List UInt8)) (p : Parameters) : Prop :=
  p.identifiers.Nodup ∧ (∀ id ∈ p.identifiers, id < 2^62) ∧
  (15 ∈ p.identifiers ↔ p.sourceId.isSome = true) ∧
  (0 ∈ p.identifiers ↔ p.originalId.isSome = true) ∧
  (16 ∈ p.identifiers ↔ p.retryId.isSome = true) ∧
  (2 ∈ p.identifiers ↔ p.resetToken.isSome = true) ∧
  (13 ∈ p.identifiers ↔ p.preferredAddress = true) ∧
  (3 ∉ p.identifiers → p.maxUdpPayload = 65527) ∧
  (10 ∉ p.identifiers → p.ackDelayExponent = 3) ∧
  (11 ∉ p.identifiers → p.maxAckDelay = 25) ∧
  (14 ∉ p.identifiers → p.activeIdLimit = 2) ∧
  (8 ∉ p.identifiers → p.bidiStreams = 0) ∧
  (9 ∉ p.identifiers → p.uniStreams = 0) ∧
  p.sourceId = some peer ∧ peer.length ≤ 20 ∧
  (receiver = .client → p.originalId = some original ∧ original.length ≤ 20 ∧
    p.retryId = retry) ∧
  (receiver = .server → p.originalId = none ∧ p.retryId = none ∧
    p.resetToken = none ∧ p.preferredAddress = false) ∧
  (∀ token, p.resetToken = some token → token.length = 16) ∧
  (∀ cid, p.retryId = some cid → cid.length ≤ 20) ∧
  1200 ≤ p.maxUdpPayload ∧ p.maxUdpPayload < 2^62 ∧
  p.ackDelayExponent ≤ 20 ∧ p.maxAckDelay < 2^14 ∧
  2 ≤ p.activeIdLimit ∧ p.activeIdLimit < 2^62 ∧
  p.bidiStreams ≤ 2^60 ∧ p.uniStreams ≤ 2^60 ∧
  ∀ n ∈ p.numericValues, n < 2^62

/-- RFC 9000 section 12.3: a reservation consumes its nonce even if sealing fails. -/
inductive Reserve : Nat → Nat → Nat → Prop where
  | next (room : n < 2^62) : Reserve n n (n + 1)

/-- RFC 9000 section 17.1: an encoded number uses one to four bytes and more
than twice the distance to the largest acknowledged number, or to zero. -/
def NumberEncoding (number largestAcked bits truncated : Nat) : Prop :=
  bits ∈ [8, 16, 24, 32] ∧ truncated = number % 2^bits ∧
  2 * (number - largestAcked) < 2^bits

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

/-- RFC 9001 section 4.1.3; RFC 9000 section 19.6: offsets are per level,
not stream flow control, and there is no FIN or final size. -/
structure Crypto where
  capacity : Nat
  bytes : Nat → Option UInt8
  delivered : Nat

/-- RFC 9001 section 4.1.3; RFC 9000 section 19.6: retain the first accepted
byte on overlap; a range beyond the buffer produces CRYPTO_BUFFER_EXCEEDED. -/
def Insert (s : Crypto) (offset : Nat) (data : List UInt8) (t : Crypto) : Prop :=
  offset + data.length ≤ s.capacity ∧ offset + data.length < 2^62 ∧
  t.capacity = s.capacity ∧ t.delivered = s.delivered ∧
  ∀ i, t.bytes i = match s.bytes i with
    | some b => some b
    | none => if offset ≤ i then data[i - offset]? else none

/-- RFC 9001 sections 4.1.3 and 4.1.4: only contiguous bytes at the current
cursor can reach TLS, once, in order, under their original encryption level. -/
def Deliver (s : Crypto) (data : List UInt8) (t : Crypto) : Prop :=
  t.bytes = s.bytes ∧ t.capacity = s.capacity ∧
  t.delivered = s.delivered + data.length ∧ t.delivered ≤ s.capacity ∧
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

/-- RFC 9000 sections 12.4, 12.5 and 19: connection frames and opaque stream
frames. Stream reset and flow-control semantics belong to the stream machine. -/
inductive Frame where
  | padding | ping
  | ack (ranges : List (Nat × Nat)) (delay : Nat) (ce : Option Nat)
  | crypto (offset : Nat) (data : List UInt8)
  | transportClose (error : Error)
  | applicationClose (code : Nat)
  | handshakeDone
  | stream (payload : List UInt8)
  | unknown (kind : Nat)
  deriving DecidableEq

/-- RFC 9000 Table 3 and section 19.20: direction is the sender's role;
HANDSHAKE_DONE is server-only, Application-only, after completion. -/
def FrameAllowed (sender : Role) (space : Space) : Frame → Prop
  | .padding | .ping | .ack .. | .crypto .. | .transportClose .. => True
  | .applicationClose .. | .stream .. => space = .application
  | .handshakeDone => space = .application ∧ sender = .server
  | .unknown _ => False

/-- RFC 9000 section 13.2: PADDING, ACK and CONNECTION_CLOSE do not elicit ACKs. -/
def Eliciting : Frame → Bool
  | .padding | .ack .. | .transportClose .. | .applicationClose .. => false
  | _ => true

/-- RFC 9002 section 2; RFC 9000 section 13.2.7: PADDING counts in flight. -/
def InFlight (frames : List Frame) : Prop :=
  frames.any (fun f => Eliciting f || f == .padding) = true

/-- RFC 9000 sections 16, 19.3, 19.6 and 19.19: frame fields decoded as
QUIC variable-length integers stay in their representable ranges. -/
def WellFormedFrame : Frame → Prop
  | .ack ranges delay ce => AckRanges ranges ∧ delay < 2^62 ∧
      ∀ value, ce = some value → value < 2^62
  | .crypto offset data => offset < 2^62 ∧ data.length < 2^62
  | .transportClose error => error.code < 2^62
  | .applicationClose code => code < 2^62
  | .unknown _ => False
  | _ => True

/-- RFC 9000 sections 5.2, 12 and 17; RFC 9001 section 5: metadata after
header protection and AEAD checking. Authentication does not mean peer identity:
Initial protection is publicly derivable. Each coalesced packet has its own event. -/
structure Packet where
  space : Space
  number : Nat
  bytes : Nat
  datagramBytes : Nat
  version : Nat
  destinationId : List UInt8
  sourceId : Option (List UInt8)
  fixedBit : Bool
  reservedZero : Bool
  authenticated : Bool
  frames : List Frame

/-- RFC 9000 sections 12.3 and 13.3; RFC 9002 section 2: retained send data. -/
structure Sent where
  bytes : Nat
  time : Nat
  frames : List Frame
  acknowledged : Bool
  lost : Bool

/-- RFC 9000 sections 5, 7, 10, 12 and 13; RFC 9001 section 4.1:
connection state, bounded CRYPTO storage and recovery boundary observations.
received is a monotone semantic history, even when an implementation evicts
records; receiveFloor allows safe bounded duplicate suppression. -/
structure Machine where
  role : Role
  phase : State
  version : Nat
  localId : List UInt8
  initialId : List UInt8
  originalId : List UInt8
  peerId : List UInt8
  retryId : Option (List UInt8)
  retryToken : List UInt8
  authenticated : Bool
  parameters : Option Parameters
  next : Space → Nat
  readKeys : Space → Bool
  writeKeys : Space → Bool
  discarded : Space → Bool
  sealed : Space → Nat
  received : Space → Nat → Bool
  receiveFloor : Space → Nat
  crypto : Space → Crypto
  receiveHigh : Space → Nat
  tlsReadLevel : Space
  readCredit : Space → Nat
  sendOffset : Space → Nat
  sendData : Space → Nat → Option UInt8
  sendAcked : Space → Nat → Bool
  peerAcked : Space → Nat → Bool
  sent : Space → Nat → Option Sent
  ackPending : Space → Bool
  ackDeadline : Space → Option Nat
  receivedBytes : Nat
  sentBytes : Nat
  validated : Bool
  now : Nat
  pto : Nat
  closingPeriod : Nat
  closeDeadline : Option Nat
  closeError : Error
  closePending : Bool
  donePending : Bool
  window : Nat
  inFlight : Nat
  recoveryDeadline : Option Nat
  probe : Option Space
  probeBudget : Nat

/-- RFC 9002 sections 2, 7 and 6.4: only outstanding ack-eliciting or padded
packets contribute to bytes in flight; loss and ACK remove a packet once. -/
def OutstandingBytes (record : Sent) : Nat :=
  if record.acknowledged || record.lost then 0
  else if record.frames.any (fun f => Eliciting f || f == .padding) then record.bytes else 0

/-- RFC 9002 sections 4.1 and 6.4: flight accounting for one number space. -/
def SpaceFlight (s : Machine) (space : Space) : Nat :=
  ((List.range (s.next space)).map (fun n =>
    ((s.sent space n).map OutstandingBytes).getD 0)).sum

/-- RFC 9002 section 7: congestion control uses a path-wide flight total,
even though loss and acknowledgment are tracked in separate number spaces. -/
def FlightBytes (s : Machine) : Nat :=
  SpaceFlight s .initial + SpaceFlight s .handshake + SpaceFlight s .application

/-- RFC 9000 sections 5.3 and 10.2; RFC 9001 section 4.1; RFC 9002
Appendix A: outputs to UDP, TLS, streams, the application and recovery. -/
inductive Effect where
  | transmit (space : Space) (number bytes : Nat) (frames : List Frame)
  | authenticated
  | established
  | closed (error : Error)
  | streamClosed
  | crypto (space : Space) (offset : Nat) (data : List UInt8)
  | stream (data : List UInt8)
  | recoverySent (space : Space) (number bytes : Nat) (eliciting flight : Bool)
  | recoveryAck (space : Space) (ranges : List (Nat × Nat)) (delay : Nat) (ce : Option Nat)
  | recoveryDiscard (space : Space)
  | recoveryHandshakeKeys
  | recoveryConfirmed
  | recoveryTime
  | feedback (space : Space) (number : Nat) (acknowledged : Bool)
  deriving DecidableEq

/-- RFC 9000 sections 7 and 10; RFC 9001 section 4.1; RFC 9002
Appendix A: stimuli at the same boundaries as the connection's Rust inputs.
Local buffer returns and credit grants have no wire meaning. -/
inductive Event where
  | clock (now : Nat)
  | datagram (bytes : Nat)
  | packet (packet : Packet)
  | secrets (space : Space)
  | parameters (parameters : Parameters)
  | complete (sentFinished verifiedFinished : Bool)
  | read (space : Space) (more : Nat)
  | write (space : Space) (data : List UInt8)
  | deliver (space : Space) (data : List UInt8)
  | send (space : Space) (bytes : Nat) (frames : List Frame)
  | sealFailure (space : Space)
  | close (error : Error)
  | alert (alert : Nat)
  | recovery (deadline : Option Nat) (window flight : Nat)
  | acked (space : Space) (number : Nat)
  | lost (space : Space) (number : Nat)
  | probe (space : Space)
  | retry (peerId token : List UInt8)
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
           ackDeadline := setAt s.ackDeadline space none }

/-- RFC 9000 section 10.2: entering closing starts a deadline at least three
PTOs away; closing responses and transition to draining cannot extend it. -/
def closing (s : Machine) (error : Error) : Machine :=
  { s with phase := .closing, closeError := error, closePending := true,
           closeDeadline := some (s.now + s.closingPeriod) }

/-- RFC 9000 section 10.2.2: receiving a close enters draining, retaining any
earlier closing deadline, and does not queue a response in this permitted choice. -/
def draining (s : Machine) (error : Error) : Machine :=
  { s with phase := .draining, closeError := error, closePending := false,
           closeDeadline := some (s.closeDeadline.getD (s.now + s.closingPeriod)) }

/-- RFC 9000 sections 12.3 and 17.2.2: drop before processing on header,
key, AEAD or minimum Initial datagram failure. Reserved bits are checked only
after authentication; a nonzero authenticated reserved field is an error. -/
def Protected (s : Machine) (p : Packet) : Prop :=
  (p.space = .application ∨ p.version = s.version) ∧
  (p.destinationId = s.localId ∨ s.role = .server ∧ p.destinationId = s.initialId) ∧
  (p.space = .application ∨ p.sourceId = some s.peerId ∨
    s.role = .client ∧ p.space = .initial ∧ s.authenticated = false) ∧
  p.fixedBit = true ∧ p.authenticated = true ∧
  s.readKeys p.space = true ∧ p.number < 2^62 ∧
  0 < p.bytes ∧ p.bytes ≤ p.datagramBytes ∧
  (p.space = .initial → s.role = .server → 1200 ≤ p.datagramBytes) ∧
  (p.space = .application → s.phase ≠ .handshaking)

/-- RFC 9000 sections 12.3 and 13.1: duplicate suppression follows AEAD and
includes all packet numbers forgotten below the receive floor. -/
def Fresh (s : Machine) (p : Packet) : Prop :=
  s.receiveFloor p.space ≤ p.number ∧ s.received p.space p.number = false

/-- RFC 9000 sections 12.3 and 19.3: do not acknowledge numbers never sent;
the packet carrying the ACK determines the only space it can acknowledge. -/
def ValidAck (s : Machine) (space : Space) (ranges : List (Nat × Nat)) : Prop :=
  AckRanges ranges ∧ ∀ n, Covers ranges n → ∃ record, s.sent space n = some record

/-- RFC 9000 sections 13.2.1, 13.2.5 and 13.2.6: ACKs report only processed
packets in their own space; Initial and Handshake ACK delay is zero. -/
def TruthfulAck (s : Machine) (space : Space)
    (ranges : List (Nat × Nat)) (delay : Nat) : Prop :=
  AckRanges ranges ∧ (∀ n, Covers ranges n → s.received space n = true) ∧
  (space ≠ .application → delay = 0)

/-- RFC 9000 sections 10.2.3 and 19.19: conceal application error details
outside 1-RTT using APPLICATION_ERROR in a transport close. -/
def CloseFrame (space : Space) : Error → Frame
  | .application code => if space = .application then .applicationClose code
      else .transportClose (.application 12)
  | error => .transportClose error

/-- RFC 9000 sections 10.2, 12.5 and 13.3; RFC 9001 sections 4.1.2 and
4.1.3: only truthful ACKs, original CRYPTO bytes at their original level,
server HANDSHAKE_DONE after completion, and only close frames while closing. -/
def SendFrame (s : Machine) (space : Space) (frame : Frame) : Prop :=
  FrameAllowed s.role space frame ∧
  (s.phase = .closing → frame = CloseFrame space s.closeError) ∧
  match frame with
  | .ack ranges delay _ => TruthfulAck s space ranges delay
  | .crypto offset data => offset + data.length < 2^62 ∧
      ∀ i b, data[i]? = some b → s.sendData space (offset + i) = some b
  | .handshakeDone => s.role = .server ∧ s.phase = .confirmed ∧ s.donePending = true
  | .stream _ => s.phase = .active ∨ s.phase = .confirmed
  | .transportClose _ | .applicationClose _ =>
      s.phase = .closing ∧ frame = CloseFrame space s.closeError
  | _ => True

/-- RFC 9001 section 4.9: old keys remain usable only for ACKs and CRYPTO
retransmissions, with padding. RFC 9000 section 10.2.3 additionally permits
closing at the levels a handshaking peer can decrypt. -/
def OldLevelFrame (s : Machine) (space : Space) (frame : Frame) : Prop :=
  ∀ higher, space.rank < higher.rank → s.writeKeys higher = true →
    match frame with
    | .padding | .ack .. | .transportClose .. => True
    | .crypto offset data => ∀ i, i < data.length →
        ∃ number record start chunk, s.sent space number = some record ∧
          Frame.crypto start chunk ∈ record.frames ∧
          start ≤ offset + i ∧ offset + i < start + chunk.length
    | _ => False

/-- RFC 9000 section 8.1; RFC 9002 sections 7 and 6.2.4: all server sends,
including probes and close, obey amplification; ACK-only and close packets
are not congestion controlled; at most two PTO probes may exceed the window. -/
def SendPermit (s : Machine) (bytes : Nat) (flight probe : Prop) : Prop :=
  (s.role = .server → s.validated = false → s.sentBytes + bytes ≤ 3 * s.receivedBytes) ∧
  (flight → s.inFlight + bytes ≤ s.window ∨ probe)

/-- RFC 9000 section 13.3: mark CRYPTO bytes acknowledged without changing
their value; acknowledgments cannot be undone by a later loss notification. -/
def acknowledgeFrame (s : Machine) (space : Space) : Frame → Machine
  | .crypto offset data =>
      { s with sendAcked := setAt s.sendAcked space (fun n =>
          if offset ≤ n ∧ n < offset + data.length then true else s.sendAcked space n) }
  | .handshakeDone => { s with donePending := false }
  | _ => s

/-- RFC 9000 section 13.3: each retransmittable frame in an acknowledged
packet contributes its information, rather than retransmitting packet bytes. -/
def acknowledge (s : Machine) (space : Space) (frames : List Frame) : Machine :=
  frames.foldl (fun current frame => acknowledgeFrame current space frame) s

/-- RFC 9000 section 13.3; RFC 9001 section 4.1.2: lost HANDSHAKE_DONE is
queued again; CRYPTO bytes remain available at their original offsets and level. -/
def lose (s : Machine) (record : Sent) : Machine :=
  { s with donePending := s.donePending || record.frames.contains .handshakeDone }

/-- RFC 9000 sections 13.2.1 and 13.2.2: immediate ACKs before 1-RTT,
otherwise within the local default max_ack_delay of twenty-five milliseconds. -/
def ackDue (s : Machine) (space : Space) : Nat :=
  if space = .application then s.now + 25000000
  else s.now

/-- RFC 9000 sections 13.2 and 12.3: record successful processing, preserve
the earliest outstanding ACK deadline and schedule only ack-eliciting packets. -/
def recordReceive (s : Machine) (p : Packet) : Machine :=
  let eliciting := p.frames.any Eliciting
  { s with authenticated := true,
           peerId := if s.role = .client ∧ p.space = .initial then p.sourceId.getD s.peerId else s.peerId,
           received := setAt s.received p.space (setAt (s.received p.space) p.number true),
           ackPending := setAt s.ackPending p.space (s.ackPending p.space || eliciting),
           ackDeadline := setAt s.ackDeadline p.space
             (if eliciting then some ((s.ackDeadline p.space).getD (ackDue s p.space))
              else s.ackDeadline p.space) }

/-- RFC 9000 section 5.3: report the first successfully unprotected packet
once. This transport observation does not assert TLS peer authentication. -/
def authenticationEffect (s : Machine) : List Effect :=
  if s.authenticated then [] else [.authenticated]

/-- RFC 9000 sections 12.3 and 13; RFC 9001 section 4.9.1: sending the
client's first Handshake packet discards Initial keys and recovery records.
Only an ACK actually carried by this packet clears the pending ACK timer. -/
def recordSend (s : Machine) (space : Space) (bytes : Nat) (frames : List Frame) : Machine :=
  let target := { s with
    next := setAt s.next space (s.next space + 1)
    sealed := setAt s.sealed space (s.sealed space + 1)
    sentBytes := s.sentBytes + bytes
    sent := setAt s.sent space (setAt (s.sent space) (s.next space)
      (some ⟨bytes, s.now, frames, false, false⟩))
    inFlight := if frames.any (fun f => Eliciting f || f == .padding)
      then s.inFlight + bytes else s.inFlight
    ackPending := setAt s.ackPending space
      (if frames.any (fun f => match f with | .ack .. => true | _ => false)
       then false else s.ackPending space)
    ackDeadline := setAt s.ackDeadline space
      (if frames.any (fun f => match f with | .ack .. => true | _ => false)
       then none else s.ackDeadline space)
    closePending := if s.phase = .closing then false else s.closePending
    donePending := if frames.contains .handshakeDone then false else s.donePending
    probeBudget := if s.probe = some space then s.probeBudget - 1 else s.probeBudget }
  if s.role = .client ∧ space = .handshake then discard target .initial else target

/-- RFC 9000 sections 7, 12.3 and 18.2; RFC 9001 section 5.2; RFC 9002
section 7.2: initial connection, Initial keys already derived from the selected
destination identifier, zero counters, default ACK parameters and initial window.
The caller selects a buffer capacity and a closing period of at least three PTOs. -/
def initial (role : Role) (localId original peer : List UInt8) (capacity pto period : Nat) : Machine :=
  { role, phase := .handshaking, version := 1, localId, initialId := original,
    originalId := original, peerId := peer, retryId := none, retryToken := [], authenticated := false,
    parameters := none, next := fun _ => 0,
    readKeys := fun space => space == .initial, writeKeys := fun space => space == .initial,
    discarded := fun _ => false, sealed := fun _ => 0, received := fun _ _ => false,
    receiveFloor := fun _ => 0,
    crypto := fun _ => ⟨capacity, fun _ => none, 0⟩,
    receiveHigh := fun _ => 0, tlsReadLevel := .initial,
    readCredit := fun _ => 0, sendOffset := fun _ => 0, sendData := fun _ _ => none,
    sendAcked := fun _ _ => false, sent := fun _ _ => none,
    peerAcked := fun _ _ => false,
    ackPending := fun _ => false, ackDeadline := fun _ => none,
    receivedBytes := 0, sentBytes := 0, validated := false, now := 0,
    pto, closingPeriod := period, closeDeadline := none, closeError := .internal,
    closePending := false, donePending := false, window := 12000, inFlight := 0,
    recoveryDeadline := none, probe := none, probeBudget := 0 }

/-- RFC 9000 sections 12.5, 13.2.6 and 19; RFC 9001 section 4.1:
frame processing is separate from packet authentication and duplicate checks. -/
inductive FrameStep : Machine → Space → Frame → List Effect → Machine → Prop where
  | padding : FrameStep s space .padding [] s
  | ping : FrameStep s space .ping [] s
  | crypto (insert : Insert (s.crypto space) offset data target)
      (oldLevel : space.rank < s.tlsReadLevel.rank → offset + data.length ≤ s.receiveHigh space) :
      FrameStep s space (.crypto offset data) []
        { s with
          crypto := setAt s.crypto space target,
          receiveHigh := setAt s.receiveHigh space (max (s.receiveHigh space) (offset + data.length)) }
  | ack (valid : ValidAck s space ranges)
      (bounded : delay < 2^62) (ecn : ∀ n, ce = some n → n < 2^62) :
      FrameStep s space (.ack ranges delay ce)
        [.recoveryAck space ranges
          (if space = .application then delay * 1000 * 2^((s.parameters.map (·.ackDelayExponent)).getD 3)
           else 0) ce]
        { s with peerAcked := setAt s.peerAcked space (fun n => s.peerAcked space n ||
            ranges.any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2))) }
  | transportClose : FrameStep s space (.transportClose error)
      [.closed error, .streamClosed] (draining s error)
  | applicationClose (level : space = .application) :
      FrameStep s space (.applicationClose code)
        [.closed (.application code), .streamClosed] (draining s (.application code))
  | handshakeDone (level : space = .application) (client : s.role = .client)
      (complete : s.phase = .active ∨ s.phase = .confirmed) :
      FrameStep s space .handshakeDone [.recoveryConfirmed, .recoveryDiscard .handshake]
        (discard { s with phase := .confirmed } .handshake)
  | stream (level : space = .application)
      (complete : s.phase = .active ∨ s.phase = .confirmed) :
      FrameStep s space (.stream data) [.stream data] s

/-- RFC 9000 sections 12.4, 12.5 and 10.2.2: process complete frames in
order; after CONNECTION_CLOSE, no remaining frame is delivered. -/
inductive Frames : Machine → Space → List Frame → List Effect → Machine → Prop where
  | nil : Frames s space [] [] s
  | cons (live : Live s.phase) (frame : FrameStep s space f out middle)
      (rest : Frames middle space fs tail target) :
      Frames s space (f :: fs) (out ++ tail) target
  | stop (retiring : Retiring s.phase) : Frames s space fs [] s

/-- RFC 9000 sections 11, 12.4, 12.5 and 19: authenticated semantic errors
are connection errors, not a reason to treat unauthenticated input as valid. -/
inductive FrameError : Machine → Space → List Frame → Error → Prop where
  | empty : FrameError s space [] .protocolViolation
  | encoding (member : f ∈ fs) (bad : ¬ WellFormedFrame f) :
      FrameError s space fs .frameEncoding
  | wrongLevel (member : f ∈ fs)
      (encoded : WellFormedFrame f)
      (bad : ¬ FrameAllowed (if s.role = .client then .server else .client) space f) :
      FrameError s space fs .protocolViolation
  | ack (member : Frame.ack ranges delay ce ∈ fs) (rangesValid : AckRanges ranges)
      (bad : ¬ ValidAck s space ranges) :
      FrameError s space fs .protocolViolation
  | crypto (member : Frame.crypto offset data ∈ fs)
      (offsetValid : offset + data.length < 2^62)
      (large : (s.crypto space).capacity < offset + data.length) :
      FrameError s space fs .cryptoBuffer
  | cryptoOffset (member : Frame.crypto offset data ∈ fs)
      (large : 2^62 ≤ offset + data.length) : FrameError s space fs .frameEncoding
  | oldLevel (member : Frame.crypto offset data ∈ fs)
      (old : space.rank < s.tlsReadLevel.rank) (extension : s.receiveHigh space < offset + data.length) :
      FrameError s space fs .protocolViolation
  | prematureDone (member : Frame.handshakeDone ∈ fs) (early : s.phase = .handshaking) :
      FrameError s space fs .protocolViolation

/-- RFC 9000 sections 10.2, 12 and 13; RFC 9001 section 4:
one connection transition and all observable effects. Invalid local scheduling
(no keys, no credit or no send window) is not an enabled transition. Buffers and
clock events provide progress in every retained state; closed has no steps.
The relation intentionally specifies RFC obligations even where the current Rust
may fail them; no implementation conformance theorem is asserted here. -/
inductive Step : Machine → Event → List Effect → Machine → Prop where
  | buffer (retained : s.phase ≠ .closed) : Step s .buffer [] s
  -- RFC 9000 section 8.1: account each attributed UDP datagram once, before
  -- its individual packet events; this includes datagrams that cannot decrypt.
  | datagram (receiving : Live s.phase ∨ s.phase = .closing) :
      Step s (.datagram bytes) [] { s with receivedBytes := s.receivedBytes + bytes }
  | clock (retained : s.phase ≠ .closed)
      (notDue : ¬ (Retiring s.phase ∧ ∃ d, s.closeDeadline = some d ∧ d ≤ max s.now now)) :
      Step s (.clock now)
        (if (s.recoveryDeadline.isSome && decide (s.recoveryDeadline.getD 0 ≤ max s.now now))
         then [.recoveryTime] else []) { s with now := max s.now now }
  | expire (retiring : Retiring s.phase) (deadline : s.closeDeadline = some d)
      (due : d ≤ max s.now now) :
      Step s (.clock now) []
        { s with
          phase := .closed, now := max s.now now,
          closePending := false, readKeys := fun _ => false, writeKeys := fun _ => false }
  | close (live : Live s.phase) (period : 3 * s.pto ≤ s.closingPeriod)
      (code : error.code < 2^62) :
      Step s (.close error) [.closed error, .streamClosed] (closing s error)
  | alert (live : Live s.phase) (period : 3 * s.pto ≤ s.closingPeriod)
      (valid : alert < 256) :
      Step s (.alert alert) [.closed (.crypto alert), .streamClosed] (closing s (.crypto alert))
  | parameters (live : Live s.phase) (once : s.parameters = none)
      (valid : ValidParameters s.role s.originalId s.peerId s.retryId p) :
      Step s (.parameters p) [] { s with parameters := some p }
  | badParameters (live : Live s.phase)
      (bad : s.parameters ≠ none ∨ ¬ ValidParameters s.role s.originalId s.peerId s.retryId p)
      (period : 3 * s.pto ≤ s.closingPeriod) :
      Step s (.parameters p) [.closed .transportParameter, .streamClosed]
        (closing s .transportParameter)
  | secrets (live : Live s.phase) (notInitial : space ≠ .initial)
      (fresh : s.discarded space = false ∧ s.readKeys space = false ∧ s.writeKeys space = false)
      (increasing : s.tlsReadLevel.rank < space.rank)
      (consumed : ∀ older, older.rank < space.rank → (s.crypto older).delivered = s.receiveHigh older) :
      Step s (.secrets space) (if space = .handshake then [.recoveryHandshakeKeys] else [])
        { s with readKeys := setAt s.readKeys space true, writeKeys := setAt s.writeKeys space true,
                 tlsReadLevel := space }
  | unreadOldLevel (live : Live s.phase) (old : older.rank < space.rank)
      (unread : (s.crypto older).delivered < s.receiveHigh older)
      (period : 3 * s.pto ≤ s.closingPeriod) :
      Step s (.secrets space) [.closed .protocolViolation, .streamClosed] (closing s .protocolViolation)
  | completeClient (client : s.role = .client) (phase : s.phase = .handshaking)
      (parameters : ∃ p, s.parameters = some p)
      (keys : s.writeKeys .handshake = true ∧ s.writeKeys .application = true) :
      Step s (.complete true true) [.established] { s with phase := .active }
  | completeServer (server : s.role = .server) (phase : s.phase = .handshaking)
      (parameters : ∃ p, s.parameters = some p)
      (keys : s.writeKeys .handshake = true ∧ s.writeKeys .application = true) :
      Step s (.complete true true) [.established, .recoveryConfirmed, .recoveryDiscard .handshake]
        (discard { s with phase := .confirmed, validated := true, donePending := true } .handshake)
  | read (live : Live s.phase) : Step s (.read space more) []
      { s with readCredit := setAt s.readCredit space (s.readCredit space + more) }
  | write (live : Live s.phase) (keys : s.writeKeys space = true)
      (highest : ∀ higher, space.rank < higher.rank → s.writeKeys higher = false)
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
  | drop (live : Live s.phase) (bad : ¬ Protected s p) : Step s (.packet p) [] s
  | duplicate (live : Live s.phase) (protection : Protected s p) (old : ¬ Fresh s p) :
      Step s (.packet p) [] s
  | receive (live : Live s.phase) (protection : Protected s p) (fresh : Fresh s p)
      (period : 3 * s.pto ≤ s.closingPeriod)
      (notServerHandshake : s.role ≠ .server ∨ p.space ≠ .handshake)
      (reserved : p.reservedZero = true) (nonempty : p.frames ≠ [])
      (allowed : ∀ f ∈ p.frames, FrameAllowed (if s.role = .client then .server else .client) p.space f)
      (encoded : ∀ f ∈ p.frames, WellFormedFrame f)
      (frames : Frames s p.space p.frames out target) :
      Step s (.packet p) (authenticationEffect s ++ out)
        (recordReceive { target with validated := target.validated || (p.space == .handshake) } p)
  | receiveHandshake (server : s.role = .server) (live : Live s.phase)
      (period : 3 * s.pto ≤ s.closingPeriod)
      (protection : Protected s p) (fresh : Fresh s p) (level : p.space = .handshake)
      (reserved : p.reservedZero = true) (nonempty : p.frames ≠ [])
      (allowed : ∀ f ∈ p.frames, FrameAllowed .client p.space f)
      (encoded : ∀ f ∈ p.frames, WellFormedFrame f)
      (frames : Frames s p.space p.frames out target) :
      Step s (.packet p) (authenticationEffect s ++ out ++ [.recoveryDiscard .initial])
        (discard (recordReceive { target with validated := true } p) .initial)
  | badPacket (live : Live s.phase) (protection : Protected s p) (fresh : Fresh s p)
      (bad : p.reservedZero = false ∨ FrameError s p.space p.frames error)
      (reason : p.reservedZero = false → error = .protocolViolation)
      (period : 3 * s.pto ≤ s.closingPeriod) :
      Step s (.packet p) (authenticationEffect s ++ [.closed error, .streamClosed])
        (closing { s with authenticated := true } error)
  | closingPacket (phase : s.phase = .closing) :
      Step s (.packet p) [] { s with closePending := true }
  | closingPeer (phase : s.phase = .closing) (protection : Protected s p)
      (close : Frame.transportClose error ∈ p.frames) :
      Step s (.packet p) [] (draining s error)
  | drainingPacket (phase : s.phase = .draining) : Step s (.packet p) [] s
  | send (sending : Live s.phase ∨ s.phase = .closing)
      (keys : s.writeKeys space = true) (room : s.next space < 2^62)
      (applicationReady : space = .application → s.phase ≠ .handshaking)
      (limit : s.sealed space < 2^23) (nonempty : frames ≠ [])
      (framesValid : ∀ f ∈ frames, SendFrame s space f)
      (encoded : ∀ f ∈ frames, WellFormedFrame f)
      (oldLevel : ∀ f ∈ frames, OldLevelFrame s space f)
      (closeReady : s.phase = .closing → s.closePending = true)
      (noAckLoop : Live s.phase → frames.any Eliciting = false → s.ackPending space = true)
      (ackOnly : s.phase ≠ .closing → frames.any Eliciting = false →
        ∃ ranges delay ce, Frame.ack ranges delay ce ∈ frames)
      (doneFirst : s.donePending = true → space = .application →
        s.phase ≠ .closing → Frame.handshakeDone ∈ frames)
      (initialSize : space = .initial → 1200 ≤ bytes)
      (packetSize : 0 < bytes ∧ bytes ≤ (s.parameters.map (·.maxUdpPayload)).getD 65527)
      (permit : SendPermit s bytes (InFlight frames)
        (s.probe = some space ∧ 0 < s.probeBudget)) :
      Step s (.send space bytes frames)
        ([.transmit space (s.next space) bytes frames,
         .recoverySent space (s.next space) bytes (frames.any Eliciting)
           (frames.any (fun f => Eliciting f || f == .padding))] ++
          (if s.role = .client ∧ space = .handshake then [.recoveryDiscard .initial] else []))
        (recordSend s space bytes frames)
  | sealFailure (live : Live s.phase) (keys : s.writeKeys space = true)
      (room : s.next space < 2^62) (limit : s.sealed space < 2^23) :
      Step s (.sealFailure space) []
        { s with
          next := setAt s.next space (s.next space + 1),
          sealed := setAt s.sealed space (s.sealed space + 1) }
  | exhaust (live : Live s.phase) (exhausted : 2^62 ≤ s.next space) :
      Step s (.send space bytes frames) [.closed .keyLimit, .streamClosed]
        { s with phase := .closed, readKeys := fun _ => false, writeKeys := fun _ => false }
  | keyLimit (live : Live s.phase) (exhausted : 2^23 ≤ s.sealed space)
      (period : 3 * s.pto ≤ s.closingPeriod) :
      Step s (.send space bytes frames) [.closed .keyLimit, .streamClosed] (closing s .keyLimit)
  | recovery (live : Live s.phase) (minimum : 2400 ≤ window)
      (accounting : flight = FlightBytes s) : Step s (.recovery deadline window flight) []
      { s with recoveryDeadline := deadline, window := window, inFlight := flight }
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
  | probe (live : Live s.phase) (keys : s.writeKeys space = true)
      (confirmation : space = .application → s.phase = .confirmed) :
      Step s (.probe space) [] { s with probe := some space, probeBudget := 2 }
  | retry (client : s.role = .client) (phase : s.phase = .handshaking)
      (first : s.retryId = none) (beforeServer : s.authenticated = false)
      (nonemptyToken : token ≠ []) (cid : peer.length ≤ 20) :
      Step s (.retry peer token) [.recoveryDiscard .initial]
        { s with
          peerId := peer, initialId := peer, retryId := some peer, retryToken := token,
          readKeys := setAt s.readKeys .initial true, writeKeys := setAt s.writeKeys .initial true,
          sealed := setAt s.sealed .initial 0, sent := setAt s.sent .initial (fun _ => none),
          inFlight := 0, recoveryDeadline := none }

/-- RFC 9000 section 12.3: selecting a space reads its own updated value. -/
@[simp] theorem setAt_same [DecidableEq ι] (f : ι → α) (key : ι) (value : α) :
    setAt f key value key = value := by simp [setAt]

/-- RFC 9000 section 12.3: updates do not cross number spaces. -/
theorem setAt_other [DecidableEq ι] (f : ι → α) (key other : ι) (value : α)
    (different : other ≠ key) : setAt f key value other = f other := by simp [setAt, different]

/-- RFC 9000 section 12.3: a reserved number is bounded and its successor
strictly increases, including reservations whose packet cannot be encrypted. -/
theorem reserve_strict (h : Reserve before number after) :
    number < 2^62 ∧ number = before ∧ before < after := by
  cases h with | next room => exact ⟨room, rfl, Nat.lt_succ_self _⟩

/-- RFC 9000 section 19.6: a bounded CRYPTO insertion always has a result. -/
theorem insert_exists (s : Crypto) (offset : Nat) (data : List UInt8)
    (room : offset + data.length ≤ s.capacity) (bound : offset + data.length < 2^62) :
    ∃ t, Insert s offset data t := by
  refine ⟨⟨s.capacity, fun i => match s.bytes i with
    | some b => some b
    | none => if offset ≤ i then data[i - offset]? else none, s.delivered⟩,
    room, bound, rfl, rfl, ?_⟩
  intro i
  rfl

/-- RFC 9000 section 19.6: overlap cannot replace an already accepted byte. -/
theorem insert_preserves (h : Insert s offset data t) (present : s.bytes i = some b) :
    t.bytes i = some b := by
  rw [h.2.2.2.2 i, present]

/-- RFC 9001 section 4.1.3: TLS delivery advances only over available bytes
and remains inside the buffer. -/
theorem delivery_bounded (h : Deliver s data t) :
    s.delivered ≤ t.delivered ∧ t.delivered ≤ s.capacity := by
  obtain ⟨_, _, cursor, bound, _⟩ := h
  omega

/-- RFC 9001 section 4.1.3: a nonempty delivery strictly advances the cursor. -/
theorem delivery_strict (h : Deliver s data t) (nonempty : data ≠ []) :
    s.delivered < t.delivered := by
  have positive : 0 < data.length := List.length_pos_iff.mpr nonempty
  have cursor := h.2.2.1
  omega

/-- RFC 9000 section 19.3: a valid ACK has at least one range. -/
theorem ack_nonempty (h : AckRanges ranges) : ranges ≠ [] := by
  intro empty
  subst ranges
  exact h

/-- RFC 9000 section 19.20: clients cannot send HANDSHAKE_DONE. -/
theorem handshake_done_server (h : FrameAllowed role space .handshakeDone) :
    role = .server ∧ space = .application := ⟨h.2, h.1⟩

/-- RFC 9000 section 10.2: retained termination states cannot deliver data. -/
theorem retiring_not_live (h : Retiring phase) : ¬ Live phase := by
  cases phase <;> simp_all [Live, Retiring]

/-- RFC 9001 section 4.9: discarding a space preserves its nonce counter. -/
@[simp] theorem discard_next : (discard s space).next = s.next := rfl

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

/-- RFC 9000 section 12.3: sending consumes exactly the selected nonce. -/
theorem record_send_next :
    (recordSend s space bytes frames).next = setAt s.next space (s.next space + 1) := by
  simp only [recordSend]
  split <;> rfl

/-- RFC 9000 section 10.2: sending a closing response does not extend its timer. -/
theorem record_send_stable :
    (recordSend s space bytes frames).phase = s.phase ∧
    (recordSend s space bytes frames).closeDeadline = s.closeDeadline := by
  simp only [recordSend]
  split <;> exact ⟨rfl, rfl⟩

/-- RFC 9000 section 12.3: processing peer frames never spends local nonces. -/
theorem frame_next (h : FrameStep s space frame out t) : t.next = s.next := by
  cases h <;> rfl

/-- RFC 9000 section 12.3: this also holds for every frame in a packet. -/
theorem frames_next (h : Frames s space frames out t) : t.next = s.next := by
  induction h with
  | nil => rfl
  | stop => rfl
  | cons _ frame _ ih => exact ih.trans (frame_next frame)

/-- RFC 9000 section 12.3: every step, including Retry and failed sealing,
preserves or increases each local packet number counter. -/
theorem step_numbers (h : Step s event out t) (space : Space) : s.next space ≤ t.next space := by
  cases h <;> try exact Nat.le_refl _
  case receive frames =>
    exact Nat.le_of_eq (congrFun (frames_next frames).symm space)
  case receiveHandshake frames =>
    exact Nat.le_of_eq (congrFun (frames_next frames).symm space)
  case send =>
    rw [record_send_next]
    simp only [setAt]
    split <;> simp_all
  case sealFailure =>
    simp only [setAt]
    split <;> simp_all
  case acked =>
    change s.next space ≤ (acknowledge _ _ _).next space
    rw [(acknowledge_stable _ _ _).2.1]
    exact Nat.le_refl _

/-- RFC 9000 section 10.2: discarded connection state has no transitions. -/
theorem closed_no_step (h : Step s event out t) (closed : s.phase = .closed) : False := by
  cases h <;> simp_all [Live, Retiring]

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

/-- RFC 9000 section 10.2: even without buffers, every retained state has
an enabled clock transition, including expiration exactly at the deadline. -/
theorem clock_total (s : Machine) (now : Nat) (retained : s.phase ≠ .closed) :
    ∃ out t, Step s (.clock now) out t := by
  classical
  by_cases due : Retiring s.phase ∧ ∃ d, s.closeDeadline = some d ∧ d ≤ max s.now now
  · obtain ⟨phase, d, deadline, time⟩ := due
    exact ⟨_, _, .expire phase deadline time⟩
  · exact ⟨_, _, .clock retained due⟩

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
  case closingPacket => exact .inr ⟨retiring, deadline⟩
  case closingPeer => simp [draining, deadline, Retiring]
  case drainingPacket => exact .inr ⟨retiring, deadline⟩
  case completeClient => exact False.elim (notLive (by simp_all [Live]))
  case completeServer => exact False.elim (notLive (by simp_all [Live]))
  case retry => exact False.elim (notLive (by simp_all [Live]))
  case send =>
    rw [(record_send_stable).1, (record_send_stable).2]
    exact .inr ⟨retiring, deadline⟩

/-- RFC 9000 section 10.2: a due clock event necessarily releases retained
termination state. The transition does not depend on network or TLS activity. -/
theorem expired_clock (h : Step s (.clock now) out t) (retiring : Retiring s.phase)
    (deadline : s.closeDeadline = some d) (due : d ≤ now) : t.phase = .closed := by
  cases h with
  | clock _ notDue =>
      exact False.elim (notDue ⟨retiring, d, deadline, Nat.le_trans due (Nat.le_max_right _ _)⟩)
  | expire => rfl

/-- RFC 9000 sections 10.2 and 13.3: executions extend a discarded state by
silent stuttering so eventual properties also describe finite connections. -/
structure Run where
  state : Nat → Machine
  event : Nat → Event
  output : Nat → List Effect
  valid : ∀ n, Step (state n) (event n) (output n) (state (n + 1)) ∨
    ((state n).phase = .closed ∧ state (n + 1) = state n ∧ output n = [])

/-- RFC 9000 section 10.2: time fairness means that on a suffix which never
discards the connection, clock events with arbitrarily large times are supplied.
This is a scheduler and clock assumption; it assumes no closing result. -/
def TimeFair (run : Run) : Prop :=
  ∀ start, (∀ n, start ≤ n → (run.state n).phase ≠ .closed) →
    ∀ deadline, ∃ n now, start ≤ n ∧ run.event n = .clock now ∧ deadline ≤ now

/-- RFC 9000 section 13.2.1: the scheduler must service pending ACKs by
their deadline. This safety obligation excludes intentionally delayed ACKs;
closed connections and amplification-blocked servers cannot send an ACK.
An unavailable output buffer does not enlarge the advertised ACK delay. -/
def TimelyAcks (run : Run) : Prop :=
  ∀ n space deadline, Live (run.state n).phase →
    (run.state n).ackPending space = true → (run.state n).ackDeadline space = some deadline →
    (run.state n).writeKeys space = true →
    ((run.state n).role = .server → (run.state n).validated = false →
      (run.state n).sentBytes < 3 * (run.state n).receivedBytes) →
    (run.state n).now ≤ deadline

/-- RFC 9000 section 12.2: individual coalesced packets are processed
independently. A failed AEAD check for one does not skip the remainder.
Draining and discarded connections can stop because they discard all input. -/
inductive Packets : Machine → List Packet → List Effect → Machine → Prop where
  | nil : Packets s [] [] s
  | cons (packet : Step s (.packet p) head middle)
      (rest : Packets middle ps tail t) : Packets s (p :: ps) (head ++ tail) t
  | stop (terminal : s.phase = .draining ∨ s.phase = .closed) : Packets s ps [] s

/-- RFC 9000 sections 8.1, 12.2 and 17: an attributed datagram is counted
once, all its decoded packets share its UDP size, and a short-header packet
must be last. Packet handles represent complete packet boundaries, not fragments. -/
def Datagram (s : Machine) (bytes : Nat) (packets : List Packet) (out : List Effect) (t : Machine) : Prop :=
  packets ≠ [] ∧ (∀ p ∈ packets, p.datagramBytes = bytes) ∧
  (∀ before p after, packets = before ++ p :: after → p.space = .application → after = []) ∧
  ∃ credited, Step s (.datagram bytes) [] credited ∧ Packets credited packets out t

/-- RFC 9000 section 12.2: failed protection on the first coalesced packet
preserves processing of the remaining packets and their output. -/
theorem coalesced_continue (live : Live s.phase) (bad : ¬ Protected s packet)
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

/-- RFC 9000 section 12.3: an emitted packet uses the pre-step counter,
and the post-step counter is strictly greater in that same space. -/
theorem sent_strict (h : Step s (.send space bytes frames) out t)
    (emitted : Effect.transmit space number bytes frames ∈ out) :
    number = s.next space ∧ number < t.next space := by
  cases h
  case send =>
    have numberEq : number = s.next space := by
      by_cases dropped : s.role = .client ∧ space = .handshake <;> simpa [dropped] using emitted
    refine ⟨numberEq, ?_⟩
    rw [record_send_next, setAt_same, numberEq]
    exact Nat.lt_succ_self _
  case exhaust => simp at emitted
  case keyLimit => simp at emitted

/-- RFC 9000 section 12.3: distinct transmissions in one space along a run
have strictly increasing numbers. Retransmitted information gets a new nonce. -/
theorem no_number_reuse (run : Run) (order : first < second)
    (firstEvent : run.event first = .send space bytes frames)
    (firstSent : Effect.transmit space firstNumber bytes frames ∈ run.output first)
    (secondEvent : run.event second = .send space otherBytes otherFrames)
    (secondSent : Effect.transmit space secondNumber otherBytes otherFrames ∈ run.output second) :
    firstNumber < secondNumber := by
  have firstStep : Step (run.state first) (.send space bytes frames)
      (run.output first) (run.state (first + 1)) := by
    rcases run.valid first with step | ⟨_, _, silent⟩
    · simpa [firstEvent] using step
    · simp [silent] at firstSent
  have secondStep : Step (run.state second) (.send space otherBytes otherFrames)
      (run.output second) (run.state (second + 1)) := by
    rcases run.valid second with step | ⟨_, _, silent⟩
    · simpa [secondEvent] using step
    · simp [silent] at secondSent
  have firstBound := (sent_strict firstStep firstSent).2
  have secondNumberEq := (sent_strict secondStep secondSent).1
  have monotone := run_numbers run (first + 1) second (by omega) space
  omega

/-- RFC 9000 section 8.1; RFC 9002 sections 6.2.4 and 7: every actual send
satisfies amplification and congestion admission and its frame safety rules. -/
theorem send_limits (h : Step s (.send space bytes frames) out t)
    (emitted : Effect.transmit space number bytes frames ∈ out) :
    SendPermit s bytes (InFlight frames) (s.probe = some space ∧ 0 < s.probeBudget) ∧
    (∀ f ∈ frames, SendFrame s space f) := by
  cases h
  case send => exact ⟨by assumption, by assumption⟩
  case exhaust => simp at emitted
  case keyLimit => simp at emitted

/-- RFC 9000 section 10.2.1: a terminating connection can emit only its
CONNECTION_CLOSE, and draining cannot emit any packet. -/
theorem retiring_send_only_close (h : Step s (.send space bytes frames) out t)
    (retiring : Retiring s.phase)
    (emitted : Effect.transmit space number bytes frames ∈ out) :
    s.phase = .closing ∧ ∀ f ∈ frames, f = CloseFrame space s.closeError := by
  have notLive := retiring_not_live retiring
  have permitted := (send_limits h emitted).2
  cases h
  case send =>
    have phase : s.phase = .closing := Or.resolve_left (by assumption) notLive
    exact ⟨phase, fun f member => (permitted f member).2.1 phase⟩
  case exhaust => simp at emitted
  case keyLimit => simp at emitted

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
(key discard), or connection termination. Initial bytes need not get an ACK
before successful handshake progress makes their retransmission unnecessary. -/
def Resolved (s : Machine) (space : Space) (offset : Nat) : Prop :=
  s.sendAcked space offset = true ∨ s.discarded space = true ∨ ¬ Live s.phase

/-- RFC 9000 section 13.3; RFC 9002 section 6.2.4: sender fairness assumes
that an outstanding queued byte on an indefinitely live connection is repeatedly
sent. This explicitly requires available UDP buffers, permitted amplification,
window or PTO opportunities, and a scheduler that services retransmissions. -/
def RetransmissionFair (run : Run) : Prop :=
  ∀ start space offset, offset < (run.state start).sendOffset space →
    (∀ n, start ≤ n → ¬ Resolved (run.state n) space offset) →
    ∀ cutoff, ∃ n number bytes frames, max start cutoff ≤ n ∧
      Effect.transmit space number bytes frames ∈ run.output n ∧ CarriesByte frames offset

/-- RFC 9000 section 13.3; RFC 9002 section 6: responsive-path fairness
assumes that infinitely repeated transmissions of a byte eventually produce
a delivered ACKed recovery notification for a retained packet carrying it.
It includes peer processing, reverse-path delivery and recovery output service;
neither an unreliable network nor QUIC alone promises this assumption. -/
def AcknowledgmentFair (run : Run) : Prop :=
  ∀ start space offset,
    (∀ cutoff, ∃ n number bytes frames, max start cutoff ≤ n ∧
      Effect.transmit space number bytes frames ∈ run.output n ∧ CarriesByte frames offset) →
    ∃ n number record, start ≤ n ∧ run.event n = .acked space number ∧
      (run.state n).sent space number = some record ∧ CarriesByte record.frames offset

/-- RFC 9000 section 13.3; RFC 9001 section 4.9: byte progress over runs,
with sender scheduling and responsive-path fairness stated separately. -/
theorem crypto_progress (run : Run) (sender : RetransmissionFair run)
    (path : AcknowledgmentFair run) (queued : offset < (run.state start).sendOffset space) :
    ∃ n, start ≤ n ∧ Resolved (run.state n) space offset := by
  classical
  apply Classical.byContradiction
  intro absent
  have outstanding : ∀ n, start ≤ n → ¬ Resolved (run.state n) space offset := by
    intro n order resolved
    exact absent ⟨n, order, resolved⟩
  obtain ⟨n, number, record, order, event, sent, carries⟩ :=
    path start space offset (sender start space offset queued outstanding)
  rcases run.valid n with step | ⟨closed, _, _⟩
  · rw [event] at step
    exact outstanding (n + 1) (by omega) (Or.inl (acked_byte step sent carries))
  · apply outstanding n order
    exact Or.inr (Or.inr (by simp [closed, Live]))

/-- RFC 9001 sections 4.1 and 4.8: TLS fairness assumes that initialization,
ordered CRYPTO input and the TLS scheduler eventually yield Finished completion
or an alert on a suffix that remains handshaking. It assumes a responsive peer
and successful authentication or an explicit TLS error, not handshake success. -/
def TlsFair (run : Run) : Prop :=
  ∀ start, (∀ n, start ≤ n → (run.state n).phase = .handshaking) →
    ∃ n, start ≤ n ∧
      (run.event n = .complete true true ∨ ∃ alert, run.event n = .alert alert)

/-- RFC 9001 section 4.1.1: Finished completion leaves the handshake phase. -/
theorem completion_leaves_handshake (step : Step s (.complete true true) out t) :
    t.phase ≠ .handshaking := by
  cases step <;> simp [discard]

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

/-- RFC 9001 section 4.1.2; RFC 9000 section 19.20: a client processing
HANDSHAKE_DONE reaches confirmed and discards its Handshake keys. -/
theorem frames_done_confirm (frames : Frames s .application [.handshakeDone] out t)
    (active : s.phase = .active) : t.phase = .confirmed := by
  cases frames with
  | cons _ frame rest =>
      cases frame
      cases rest with
      | nil => rfl
      | stop retiring => simp [Retiring, discard] at retiring
  | stop retiring => simp [Retiring, active] at retiring

/-- RFC 9000 section 19.20: HANDSHAKE_DONE by itself is a valid frame for
an active client, not an encoding, role or early-confirmation error. -/
theorem done_no_error (client : s.role = .client) (active : s.phase = .active) :
    ¬ FrameError s .application [.handshakeDone] error := by
  intro bad
  cases bad <;> simp_all [WellFormedFrame, FrameAllowed]

/-- RFC 9001 section 4.1.2: an authenticated fresh HANDSHAKE_DONE input
confirms the client; failed protection and duplicate inputs cannot impersonate it. -/
theorem done_packet_confirms (step : Step s (.packet p) out t)
    (client : s.role = .client) (active : s.phase = .active)
    (level : p.space = .application) (frames : p.frames = [.handshakeDone])
    (protection : Protected s p) (fresh : Fresh s p) (reserved : p.reservedZero = true) :
    t.phase = .confirmed := by
  have noError : ∀ error, ¬ FrameError s p.space p.frames error := by
    intro error
    rw [level, frames]
    exact done_no_error client active
  cases step <;> try contradiction
  case receive framesStep =>
    rw [level, frames] at framesStep
    have confirmed := frames_done_confirm framesStep active
    exact confirmed
  case receiveHandshake => simp_all
  case badPacket => simp_all
  case closingPacket => simp_all
  case closingPeer => simp_all
  case drainingPacket => simp_all

/-- RFC 9000 section 10.2.2: frames after a peer close cannot leave draining. -/
theorem frames_retiring (frames : Frames s space fs out t) (retiring : Retiring s.phase) :
    Retiring t.phase := by
  cases frames with
  | nil => exact retiring
  | stop => exact retiring
  | cons live _ _ => exact False.elim (retiring_not_live retiring live)

/-- RFC 9001 section 4.1.2; RFC 9000 section 10.2: a completed connection
does not return to handshaking while processing frames. -/
theorem frame_completed (frame : FrameStep s space f out t)
    (completed : s.phase = .active ∨ s.phase = .confirmed) :
    (t.phase = .active ∨ t.phase = .confirmed) ∨ Retiring t.phase := by
  cases frame <;> try exact .inl completed
  case transportClose => exact .inr (by simp [Retiring, draining])
  case applicationClose => exact .inr (by simp [Retiring, draining])
  case handshakeDone => exact .inl (.inr rfl)

/-- RFC 9001 section 4.1.2: once confirmed, subsequent frames either keep
confirmation or terminate; an accompanying ACK or STREAM cannot undo it. -/
theorem frames_confirmed (frames : Frames s space fs out t) (confirmed : s.phase = .confirmed) :
    t.phase = .confirmed ∨ Retiring t.phase := by
  induction frames with
  | nil => exact .inl confirmed
  | stop retiring => exact .inr retiring
  | cons _ frame rest ih =>
      cases frame <;> try exact ih confirmed
      case transportClose => exact .inr (frames_retiring rest (by simp [Retiring, draining]))
      case applicationClose => exact .inr (frames_retiring rest (by simp [Retiring, draining]))
      case handshakeDone => exact ih rfl

/-- RFC 9001 section 4.1.2: HANDSHAKE_DONE may accompany other frames.
It confirms unless an earlier or later CONNECTION_CLOSE terminates processing. -/
theorem frames_done_resolves (frames : Frames s space fs out t)
    (member : Frame.handshakeDone ∈ fs)
    (completed : s.phase = .active ∨ s.phase = .confirmed) :
    t.phase = .confirmed ∨ Retiring t.phase := by
  induction frames with
  | nil => simp at member
  | stop retiring => exact .inr retiring
  | cons _ frame rest ih =>
      rcases List.mem_cons.mp member with head | tail
      · cases head
        cases frame
        exact frames_confirmed rest rfl
      · rcases frame_completed frame completed with stillCompleted | retiring
        · exact ih tail stillCompleted
        · exact .inr (frames_retiring rest retiring)

/-- RFC 9001 section 4.1.2; RFC 9000 sections 10 and 11: a fresh protected
packet containing HANDSHAKE_DONE confirms an active client or closes it on
another frame's error, including when the packet also carries ACK or STREAM. -/
theorem done_packet_resolves (step : Step s (.packet p) out t)
    (client : s.role = .client) (active : s.phase = .active)
    (level : p.space = .application) (member : Frame.handshakeDone ∈ p.frames)
    (protection : Protected s p) (fresh : Fresh s p) :
    t.phase = .confirmed ∨ ¬ Live t.phase := by
  cases step <;> try contradiction
  case receive framesStep =>
    rw [level] at framesStep
    have result := frames_done_resolves framesStep member (.inl active)
    rcases result with confirmed | retiring
    · exact .inl confirmed
    · exact .inr (retiring_not_live retiring)
  case receiveHandshake => simp_all
  case badPacket => exact .inr (by simp [closing, Live])
  case closingPacket => simp_all
  case closingPeer => simp_all
  case drainingPacket => simp_all

/-- RFC 9001 section 4.1.2: confirmation fairness assumes that, if a client
never confirms or terminates, the peer eventually sends HANDSHAKE_DONE and the
path and input scheduler deliver a fresh authenticated packet containing it.
This is stronger than time fairness and does not assume client confirmation. -/
def ConfirmationFair (run : Run) : Prop :=
  ∀ start, (run.state start).role = .client → (run.state start).phase = .active →
    (∀ n, start ≤ n → (run.state n).phase ≠ .confirmed ∧ Live (run.state n).phase) →
    ∃ n p, start ≤ n ∧ run.event n = .packet p ∧
      (run.state n).role = .client ∧ (run.state n).phase = .active ∧
      p.space = .application ∧ Frame.handshakeDone ∈ p.frames ∧
      Protected (run.state n) p ∧ Fresh (run.state n) p ∧ p.reservedZero = true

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
  obtain ⟨n, p, order, event, role, phase, level, member, protection, fresh, _reserved⟩ :=
    fair start client active pending
  rcases run.valid n with step | ⟨closed, _, _⟩
  · rw [event] at step
    exact absent ⟨n + 1, by omega, done_packet_resolves step role phase level member protection fresh⟩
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

/-- RFC 9002 sections 5.3 and 6.2.2: the recommended initial RTT is 333 ms. -/
def initialRtt : Rtt := ⟨false, 0, 0, 333000000, 166500000⟩

/-- RFC 9002 sections 5.1 through 5.3: the first sample initializes the
estimator; later samples update the unadjusted minimum, ignore Initial and
Handshake ACK delay, clamp confirmed Application delay to max_ack_delay and
never subtract delay below min_rtt. Integer rounding uses nanoseconds. -/
def UpdateRtt (rtt : Rtt) (space : Space) (sample delay maxAckDelay : Nat)
    (confirmed : Bool) : Rtt :=
  if rtt.sampled then
    let minimum := min rtt.minimum sample
    let delay := if space = .application then
        if confirmed then min delay maxAckDelay else delay
      else 0
    let adjusted := if minimum + delay ≤ sample then sample - delay else sample
    { sampled := true, latest := sample, minimum,
      smoothed := (7 * rtt.smoothed + adjusted) / 8,
      variance := (3 * rtt.variance + (rtt.smoothed - adjusted) + (adjusted - rtt.smoothed)) / 4 }
  else ⟨true, sample, sample, sample, sample / 2⟩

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

/-- RFC 9002 section 7.2: recommended initial and mandatory minimum windows
are expressed in terms of the sender's maximum datagram size. -/
def InitialWindow (maxDatagram : Nat) : Nat :=
  min (10 * maxDatagram) (max (2 * maxDatagram) 14720)

/-- RFC 9002 sections 7.3.1 and 7.3.2: the example NewReno controller does
not grow while application-limited or for packets sent before recovery began;
otherwise growth follows slow start or congestion avoidance. Other congestion
controllers are allowed by the RFC and are not constrained to this example. -/
def RenoAckWindow (window threshold maxDatagram ackedBytes : Nat)
    (limited recovering : Bool) : Nat :=
  if limited || recovering then window
  else if window < threshold then window + ackedBytes
  else window + maxDatagram * ackedBytes / window

/-- RFC 9002 sections 7.3.2 and 7.3.3: NewReno halves once per recovery
epoch, never below two datagrams. Further loss in that epoch does not halve again. -/
def RenoLossWindow (window maxDatagram : Nat) (alreadyRecovering : Bool) : Nat :=
  if alreadyRecovering then window else max (window / 2) (2 * maxDatagram)

/-- RFC 9002 sections 7.6.1 and 7.6.2: persistent congestion spans more
than three unbacked-off PTO durations, uses max_ack_delay regardless of space,
contains two lost ack-eliciting packets after the first RTT sample, and contains
no acknowledged packet between their send times. All spaces share this test. -/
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

/-- RFC 9002 section 7.6.2: persistent congestion requires collapsing the
window to its two-datagram minimum, rather than repeatedly halving it. -/
def PersistentWindow (maxDatagram window : Nat) : Prop := window = 2 * maxDatagram

/-- RFC 9002 sections 5, 6 and 7: obligations on the recovery neighbor's
notification history. estimates is its path RTT history; proving that history
follows UpdateRtt requires the recovery source, outside this connection engine.
PTO alone must not declare a packet lost or close a connection. Step.probe
therefore changes only probe credit, and Step.clock does not close live phases. -/
structure RecoveryContract (run : Run) (estimates : Nat → Rtt) : Prop where
  loss : ∀ n space number, run.event n = .lost space number →
    ∃ record, (run.state n).sent space number = some record ∧
      LossAllowed (run.state n) (estimates n) space number record
  probe : ∀ n space, run.event n = .probe space →
    ∃ deadline, (run.state n).recoveryDeadline = some deadline ∧ deadline ≤ (run.state n).now
  ptoAmplification : ∀ n space, run.event n = .probe space →
    (run.state n).role = .server → (run.state n).validated = false →
      (run.state n).sentBytes < 3 * (run.state n).receivedBytes

/-- RFC 9002 section 6.1.2: the loss time threshold cannot undercut the
timer's granularity, independently of the measured RTT. -/
theorem loss_delay_granularity (rtt : Rtt) : 1000000 ≤ LossDelay rtt :=
  Nat.le_max_right _ _

/-- RFC 9002 section 5.3: Initial and Handshake samples ignore ACK delay. -/
theorem handshake_rtt_ignores_delay (notApplication : space ≠ .application) :
    UpdateRtt rtt space sample delay maxAckDelay confirmed =
      UpdateRtt rtt space sample 0 maxAckDelay confirmed := by
  simp [UpdateRtt, notApplication]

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
