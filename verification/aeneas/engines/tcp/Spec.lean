import Std
import Init.Data.Rat

/-!
TCP requirements, independently of an implementation.

RFC 9293 sections 3.3 through 3.10 define the connection below. Sequence
positions in the TCB are lifted integers; segments carry residues modulo
the sequence space. A connection incarnation is one run, with no reuse of
its name. The environment supplies an ISS satisfying section 3.4.1 and
already demultiplexed, parsed segments, including the result of checksum
verification with the IP pseudoheader (section 3.1).

Pending is application admission before LISTEN processes the retained SYN;
it is not an additional TCP wire state. Request, Accept and Reject name the
engine's realization of passive OPEN (section 3.9.1.1). Credit implements
queued RECEIVE calls (section 3.9.1.3). Output lists are ordered observations;
wire acknowledgments may be coalesced before dispatch (section 3.10.7.4).

The RFC permits different scheduling, buffering and congestion algorithms.
The functions choose immediate ACKs, first retained overlapping text,
bounded reassembly, the recommended SWS rules, and Reno. Auxiliary predicates
state the additional requirements on wire encoding and dispatch schedules.
They are specification obligations, not claims about the Rust engine.
-/
namespace TcpSpec

/-- RFC 9293 section 3.3.2, with application admission before passive OPEN. -/
inductive State
  | closed | pending | listen | synSent | synReceived | established
  | finWaitOne | finWaitTwo | closeWait | closing | lastAck | timeWait
  deriving DecidableEq, Repr

/-- RFC 9293 section 3.4: all wire sequence arithmetic is modulo this size. -/
def modulus : Nat := 2 ^ 32

/-- RFC 9293 section 3.4 and appendix A.2: serial comparisons use half a cycle. -/
def halfSpace : Nat := 2 ^ 31

/-- RFC 9293 section 3.1: sequence fields have exactly thirty two bits. -/
abbrev Seq := Fin (2 ^ 32)

/-- RFC 9293 section 3.4: projection of a lifted position to the wire. -/
def wireSeq (n : Int) : Seq := ⟨(n % (modulus : Int)).toNat, by
  have h := Int.emod_lt_of_pos n (show (0 : Int) < modulus by decide)
  have h' := Int.emod_nonneg n (show (modulus : Int) ≠ 0 by decide)
  change (n % (modulus : Int)).toNat < 2 ^ 32
  simp only [modulus] at *
  omega⟩

/-- RFC 9293 section 3.4: lift the residue nearest a known position.
    Values exactly half a cycle away are ambiguous and cannot be accepted. -/
def liftSeq (base : Int) (s : Seq) : Int :=
  let d := ((s.val : Int) - base) % (modulus : Int)
  base + if d < (halfSpace : Int) then d else d - (modulus : Int)

/-- RFC 9293 section 3.1: semantic segment fields after header parsing.
    Options not specified by this RFC are checked by their own specifications. -/
structure Segment where
  seq : Seq
  ack : Option Seq := none
  syn : Bool := false
  fin : Bool := false
  rst : Bool := false
  bytes : List UInt8 := []
  window : Nat := 0
  checksumValid : Bool := true
  headerValid : Bool := true
  pairMatches : Bool := true
  mss : Option Nat := none
  deriving DecidableEq

/-- RFC 9293 section 3.4: SYN precedes text and FIN follows text in sequence space. -/
def segmentLength (p : Segment) : Nat :=
  p.bytes.length + (if p.syn then 1 else 0) + (if p.fin then 1 else 0)

/-- RFC 6298 sections 2 and 3: exact rational seconds avoid rounding artifacts. -/
structure Rtt where
  measured : Bool := false
  srtt : Rat := 0
  variation : Rat := 0
  rto : Rat := 1
  granularity : Rat := 1 / 1000
  ceiling : Rat := 60

/-- RFC 6298 sections 2.4 and 2.5: one second floor, optional cap at least sixty seconds. -/
def boundRto (r : Rtt) (x : Rat) : Rat := min (max 60 r.ceiling) (max 1 x)

/-- RFC 6298 sections 2.2 and 2.3: variation uses the old smoothed RTT. -/
def sampleRtt (r : Rtt) (sample : Rat) : Rtt :=
  let v := if r.measured then (3 * r.variation + max (r.srtt - sample) (sample - r.srtt)) / 4
    else sample / 2
  let s := if r.measured then (7 * r.srtt + sample) / 8 else sample
  { r with
    measured := true, srtt := s, variation := v,
    rto := boundRto r (s + max r.granularity (4 * v)) }

/-- RFC 6298 sections 3 and 5.4: Karn excludes ambiguous retransmissions. -/
abbrev sampleAllowed (retransmitted timestampDisambiguates : Bool) : Prop :=
  retransmitted = false ∨ timestampDisambiguates = true

/-- RFC 5681 sections 2 and 3: congestion state in octets. -/
structure Congestion where
  cwnd : Nat := 2 * 536
  ssthresh : Nat := 65535
  mss : Nat := 536
  duplicateAcks : Nat := 0
  fastRecovery : Bool := false
  timeoutRecovery : Bool := false

/-- RFC 5681 section 3.1: upper bound for the initial congestion window. -/
def initialWindow (mss : Nat) : Nat :=
  (if mss > 2190 then 2 else if mss > 1095 then 3 else 4) * mss

/-- RFC 5681 section 3.1: threshold on the first timeout of a loss episode. -/
def lossThreshold (flight mss : Nat) : Nat := max (flight / 2) (2 * mss)

/-- RFC 5681 sections 3.1 and 3.2: new data ACK, slow start, avoidance or deflation. -/
def newAck (c : Congestion) (bytes : Nat) : Congestion :=
  if bytes = 0 then c else
  { c with
    duplicateAcks := 0, timeoutRecovery := false, fastRecovery := false,
    cwnd := if c.fastRecovery then c.ssthresh else
      c.cwnd + if c.cwnd < c.ssthresh then min bytes c.mss
        else max 1 (c.mss * c.mss / c.cwnd) }

/-- RFC 5681 section 3.2: third duplicate ACK retransmits and enters recovery. -/
def duplicateAck (c : Congestion) (flight : Nat) : Congestion :=
  let count := c.duplicateAcks + 1
  if c.fastRecovery then { c with duplicateAcks := count, cwnd := c.cwnd + c.mss }
  else if count = 3 then
    { c with
      duplicateAcks := count, fastRecovery := true,
      ssthresh := lossThreshold flight c.mss,
      cwnd := lossThreshold flight c.mss + 3 * c.mss }
  else { c with duplicateAcks := count }

/-- RFC 5681 section 3.1: repeated timeouts of the same loss retain the threshold. -/
def congestionTimeout (c : Congestion) (flight : Nat) : Congestion :=
  { c with
    cwnd := c.mss, fastRecovery := false, duplicateAcks := 0,
    timeoutRecovery := true,
    ssthresh := if c.timeoutRecovery then c.ssthresh else lossThreshold flight c.mss }

/-- RFC 9293 sections 3.3.1, 3.6 and 3.9: connection variables and queues.
    Time is in rational seconds; deadline absence means that timer is off.
    The retransmit queue is the contiguous interval from sndUna to sndNext.
    Unsent text and FIN are separately queued so CLOSE never passes SEND. -/
structure Tcb where
  state : State := .closed
  passive : Bool := false
  iss : Int := 0
  sndUna : Int := 0
  sndNext : Int := 0
  sndWindow : Nat := 0
  sndWl1 : Int := 0
  sndWl2 : Int := 0
  maxWindow : Nat := 0
  rcvNext : Int := 0
  rcvWindow : Nat := 65535
  sendCapacity : Nat := 65535
  receiveCapacity : Nat := 65535
  unsent : List UInt8 := []
  outstanding : List Segment := []
  held : List (Int × UInt8) := []
  ready : List UInt8 := []
  delivered : List UInt8 := []
  readCredit : Nat := 0
  finSeq : Option Int := none
  peerFin : Bool := false
  endSent : Bool := false
  closeQueued : Bool := false
  retainedSyn : Option Segment := none
  now : Rat := 0
  userDeadline : Option Rat := none
  userTimeout : Rat := 60
  retransmitAt : Option Rat := none
  timeWaitUntil : Option Rat := none
  pendingUntil : Option Rat := none
  probeAt : Option Rat := none
  probeInterval : Rat := 1
  rtt : Rtt := {}
  congestion : Congestion := {}

/-- RFC 9293 sections 3.9.1 and 3.10: responses to application calls. -/
inductive Error
  | nonexistent | exists | closing | resources | refused | reset | timeout | invalid
  deriving DecidableEq

/-- RFC 9293 sections 3.9 and 3.10: wire output and engine application events.
    A reset or error applies to every outstanding call; flush clears all queues. -/
inductive Effect
  | segment (p : Segment)
  | request
  | established
  | writable (more : Nat)
  | data (bytes : List UInt8)
  | endOfStream
  | reset
  | closed
  | error (reason : Error)
  | queued
  | ok
  deriving DecidableEq

/-- RFC 9293 sections 3.9 and 3.10: application, wire and clock events.
    Dispatch selects at most MSS bytes; read grants credit, delivery consumes it.
    Request carries the retained SYN and an application admission deadline. -/
inductive Event
  | activeOpen (iss : Int)
  | passiveOpen
  | request (syn : Segment) (deadline : Rat)
  | accept (iss : Int)
  | reject
  | write (bytes : List UInt8)
  | read (more : Nat)
  | deliver
  | close
  | reset
  | segment (p : Segment) (iss : Int)
  | dispatch (count : Nat) (swsOverride : Bool)
  | poll (now : Rat)
  | rttSample (sample : Rat) (retransmitted timestamps : Bool)
  deriving DecidableEq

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

/-- RFC 9293 section 3.10.7.4, table six: all four segment acceptability cases. -/
abbrev acceptable (t : Tcb) (p : Segment) : Prop :=
  let pos := liftSeq t.rcvNext p.seq
  if segmentLength p = 0 then
    if t.rcvWindow = 0 then pos = t.rcvNext else inWindow t.rcvNext t.rcvWindow pos
  else t.rcvWindow > 0 ∧
    (inWindow t.rcvNext t.rcvWindow pos ∨
     inWindow t.rcvNext t.rcvWindow (pos + segmentLength p - 1))

/-- RFC 9293 sections 3.1 and 3.7.1: bad checksum/header/tuple is silently discarded. -/
def validEnvelope (p : Segment) : Bool :=
  p.checksumValid && p.headerValid && p.pairMatches && decide (p.window ≤ 65535)

/-- RFC 9293 sections 3.5.2 and 3.10.7.1: never answer RST with RST. -/
def resetReply (p : Segment) : List Effect :=
  if p.rst then [] else
  match p.ack with
  | some ack => [.segment { seq := ack, rst := true }]
  | none => [.segment {
      seq := wireSeq 0, ack := some (wireSeq (p.seq.val + segmentLength p)),
      rst := true }]

/-- RFC 9293 section 3.10.7.4: every ordinary ACK names SND.NXT and RCV.NXT. -/
def acknowledgment (t : Tcb) : Effect :=
  .segment { seq := wireSeq t.sndNext, ack := some (wireSeq t.rcvNext), window := t.rcvWindow }

/-- RFC 9293 sections 3.5.3, 3.10.5 and 3.10.8: termination flushes all pending work. -/
def flush (t : Tcb) (state : State := .closed) : Tcb :=
  { t with
    state, unsent := [], outstanding := [], held := [], ready := [],
    readCredit := 0, retainedSyn := none, closeQueued := false,
    userDeadline := none, retransmitAt := none, timeWaitUntil := none,
    pendingUntil := none, probeAt := none }

/-- RFC 9293 sections 3.6 and 3.10.8: TIME-WAIT holds the incarnation for twice MSL. -/
def enterTimeWait (t : Tcb) : Tcb :=
  { t with
    state := .timeWait, timeWaitUntil := some (t.now + 240),
    retransmitAt := none, userDeadline := none, probeAt := none }

/-- RFC 6298 sections 5.1 through 5.3: arm only when there is unacknowledged sequence space. -/
def armRetransmit (t : Tcb) : Tcb :=
  if t.sndUna < t.sndNext then
    { t with
      retransmitAt := some (t.now + t.rtt.rto),
      userDeadline := t.userDeadline.or (some (t.now + t.userTimeout)) }
  else { t with retransmitAt := none, userDeadline := none }

/-- RFC 9293 sections 3.10.1 and 3.10.7.2: initial SYN or SYN-ACK consumes one position. -/
def startSyn (t : Tcb) (iss : Int) (ack : Option Seq) : Tcb × List Effect :=
  let p : Segment := {
    seq := wireSeq iss, ack, syn := true, window := t.rcvWindow,
    mss := some t.congestion.mss }
  let u := { t with
    state := if ack.isSome then .synReceived else .synSent,
    iss, sndUna := iss, sndNext := iss + 1, outstanding := [p] }
  (armRetransmit u, [.segment p])

/-- RFC 9293 section 3.7.1: default peer MSS is family dependent and excludes headers. -/
def effectiveMss (peer : Option Nat) (ipv6 : Bool) (pathMtu ipOptions tcpOptions : Nat) : Nat :=
  min (peer.getD (if ipv6 then 1220 else 536))
    (pathMtu - (if ipv6 then 60 else 40)) - ipOptions - tcpOptions

/-- RFC 9293 section 3.10.7.4: discard duplicate overlap and retain old bytes on conflict. -/
def retainByte (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) : List (Int × UInt8) :=
  if inWindow next window position ∧ held.length < capacity ∧
      ¬held.any (fun e => e.1 == position) then held ++ [(position, byte)] else held

/-- RFC 9293 sections 3.8 and 3.10.7.4: bounded reassembly accepts only in-window text. -/
def retainText (t : Tcb) (p : Segment) : List (Int × UInt8) :=
  p.bytes.zipIdx.foldl (fun held entry =>
    retainByte t.rcvNext t.rcvWindow (t.receiveCapacity - t.ready.length) held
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

/-- RFC 9293 section 3.10.7.4: ACK text only after taking responsibility for it. -/
def receiveText (t : Tcb) (p : Segment) : Tcb × List Effect :=
  if !readable t.state || p.bytes.isEmpty then (t, []) else
  let held := retainText t p
  let (bytes, next, rest) := drain held.length t.rcvNext held
  let u := { t with
    held := rest, ready := t.ready ++ bytes, rcvNext := next,
    rcvWindow := t.rcvWindow - bytes.length }
  (u, [acknowledgment u])

/-- RFC 9293 section 3.10.7.4: FIN is processed after ACK and text, never across a gap. -/
def receiveFin (t : Tcb) (p : Segment) : Tcb × List Effect :=
  let position := liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + p.bytes.length
  if p.fin && !t.peerFin && decide (position = t.rcvNext) &&
      decide (t.rcvWindow > 0) && readable t.state then
    let u := { t with
      peerFin := true, rcvNext := t.rcvNext + 1,
      rcvWindow := t.rcvWindow - 1,
      state := match t.state with
        | .established => .closeWait
        | .finWaitOne => .closing
        | .finWaitTwo => .timeWait
        | state => state }
    let v := if u.state = .timeWait then enterTimeWait u else u
    (v, [acknowledgment v])
  else if p.fin && t.state == .timeWait then
    let u := enterTimeWait t
    (u, [acknowledgment u])
  else (t, [])

/-- RFC 9293 section 3.10.7.4: window updates must not use stale sequence/ACK pairs. -/
abbrev freshWindow (t : Tcb) (seq ack : Int) : Prop :=
  t.sndWl1 < seq ∨ (t.sndWl1 = seq ∧ t.sndWl2 ≤ ack)

/-- RFC 5681 section 2: duplicate ACK excludes data, SYN, FIN and window changes. -/
def isDuplicateAck (t : Tcb) (p : Segment) (ack : Int) : Bool :=
  decide (t.sndUna < t.sndNext) && p.bytes.isEmpty && !p.syn && !p.fin &&
    decide (ack = t.sndUna) && decide (p.window = t.sndWindow)

/-- RFC 9293 section 3.10.7.4: advance ACK before testing FIN, updating queues and windows. -/
def receiveAck (t : Tcb) (p : Segment) (ack : Int) : Tcb × List Effect :=
  let advanced := t.sndUna < ack ∧ ack ≤ t.sndNext
  let c := if advanced then newAck t.congestion (ack - t.sndUna).toNat
    else if isDuplicateAck t p ack then duplicateAck t.congestion (t.sndNext - t.sndUna).toNat
    else t.congestion
  let u := if advanced then
    { t with
      sndUna := ack, congestion := c,
      outstanding := t.outstanding.filter (fun s =>
        decide (ack < liftSeq t.sndUna s.seq + segmentLength s)) }
    else { t with congestion := c }
  let u := if t.sndUna ≤ ack ∧ ack ≤ t.sndNext ∧ freshWindow t (liftSeq t.rcvNext p.seq) ack then
    { u with
      sndWindow := p.window, maxWindow := max t.maxWindow p.window,
      sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack } else u
  let u := if advanced then armRetransmit u else u
  let u := if t.sndUna ≤ ack ∧ ack ≤ t.sndNext ∧
      (u.sndUna < u.sndNext ∨ (u.sndWindow = 0 ∧ ¬u.unsent.isEmpty)) then
    { u with userDeadline := some (u.now + u.userTimeout) } else u
  let finAcked := t.finSeq.any (fun f => decide (f < ack))
  let u := if finAcked then
    match t.state with
    | .finWaitOne => { u with state := .finWaitTwo }
    | .closing => enterTimeWait u
    | .lastAck => flush u
    | _ => u
    else u
  let effects := if u.state = .closed then [.closed]
    else if advanced then [.writable (ack - t.sndUna).toNat] else []
  let fast := if c.duplicateAcks = 3 ∧ ¬t.congestion.fastRecovery then
    t.outstanding.take 1 |>.map Effect.segment else []
  (u, effects ++ fast)

/-- RFC 9293 sections 3.5.3 and 3.10.7.4: passive SYN-RECEIVED resets return to LISTEN. -/
def receiveReset (t : Tcb) : Tcb × List Effect :=
  if t.state = .synReceived ∧ t.passive then (flush t .listen, [])
  else if t.state = .synReceived then (flush t, [.error .refused, .reset])
  else if t.state = .closing ∨ t.state = .lastAck ∨ t.state = .timeWait then (flush t, [.closed])
  else (flush t, [.error .reset, .reset])

/-- RFC 9293 section 3.10.7.4: ACK, text, then FIN, in that order.
    A future ACK stops all processing. A stale ACK cannot change the send window. -/
def receiveSynchronized (t : Tcb) (p : Segment) : Tcb × List Effect :=
  let position := liftSeq t.rcvNext p.seq
  if p.rst then
    if position = t.rcvNext then receiveReset t
    else if inWindow t.rcvNext t.rcvWindow position then (t, [acknowledgment t]) else (t, [])
  else if p.syn then (t, [acknowledgment t])
  else if t.state = .timeWait ∧ p.fin ∧
      position + segmentLength p = t.rcvNext then
    let u := enterTimeWait t
    (u, [acknowledgment u])
  else if ¬acceptable t p then (t, [acknowledgment t])
  else match p.ack with
  | none => (t, [])
  | some a =>
    let ack := liftSeq t.sndUna a
    if t.state = .synReceived ∧ ¬(t.sndUna < ack ∧ ack ≤ t.sndNext) then (t, resetReply p)
    else if ack > t.sndNext then (t, [acknowledgment t])
    else
      let established := t.state = .synReceived
      let initial := if established then { t with state := .established } else t
      let (u, ackEffects) := receiveAck initial p ack
      let (u, retainedEffects) := if established then
        match t.retainedSyn with
        | none => (u, [])
        | some syn => receiveText { u with retainedSyn := none } syn
        else (u, [])
      let (v, textEffects) := receiveText u p
      let (w, finEffects) := receiveFin v p
      (w, (if established then [.established] else []) ++ ackEffects ++ retainedEffects ++
        textEffects ++ finEffects)

/-- RFC 9293 sections 3.10.7.1 through 3.10.7.4: complete segment dispatch.
    SYN text is queued until the handshake completes. Simultaneous OPEN sends SYN-ACK. -/
def receiveSegment (t : Tcb) (p : Segment) (iss : Int) : Tcb × List Effect :=
  if !validEnvelope p then (t, []) else
  match t.state with
  | .closed => (t, resetReply p)
  | .pending => (t, [])
  | .listen =>
    if p.rst then (t, [])
    else if p.ack.isSome then (t, resetReply p)
    else if p.syn then
      let u := { t with
        passive := true, rcvNext := (p.seq.val : Int) + 1,
        sndWindow := p.window, maxWindow := p.window, sndWl1 := p.seq.val,
        retainedSyn := some p }
      startSyn u iss (some (wireSeq u.rcvNext))
    else (t, [])
  | .synSent =>
    let ack := p.ack.map (liftSeq t.sndUna)
    if ack.any (fun a => decide (a ≤ t.iss ∨ t.sndNext < a)) then (t, resetReply p)
    else if p.rst then
      if ack.isSome then (flush t, [.error .refused, .reset]) else (t, [])
    else if p.syn then
      let u := { t with
        rcvNext := (p.seq.val : Int) + 1, sndWindow := p.window,
        maxWindow := p.window, sndWl1 := p.seq.val, retainedSyn := some p }
      match ack with
      | none =>
        let synAck : Segment := {
          seq := wireSeq t.iss, ack := some (wireSeq u.rcvNext),
          syn := true, window := u.rcvWindow, mss := some u.congestion.mss }
        ({ u with state := .synReceived, outstanding := [synAck] }, [.segment synAck])
      | some a =>
        let v := armRetransmit { u with state := .established, sndUna := a, outstanding := [] }
        let (w, textEffects) := receiveText v p
        let (z, finEffects) := receiveFin w p
        (z, [.established, acknowledgment v] ++ textEffects ++ finEffects)
    else (t, [])
  | _ => receiveSynchronized t p

/-- RFC 9293 sections 3.7.4 and 3.8.6.2.1: sender SWS and Nagle admission. -/
abbrev mayDispatch (t : Tcb) (count : Nat) (override : Bool) : Prop :=
  count > 0 ∧ count ≤ t.unsent.length ∧ count ≤ t.congestion.mss ∧
  t.sndNext + count ≤ t.sndUna + (min t.sndWindow t.congestion.cwnd : Nat) ∧
  (count = t.congestion.mss ∨
    (t.sndNext = t.sndUna ∧
      (count = t.unsent.length ∨ 2 * count ≥ t.maxWindow)) ∨ override = true)

/-- RFC 9293 sections 3.6 and 3.10.4: FIN follows all queued text and is emitted once. -/
def sendFin (t : Tcb) : Tcb × List Effect :=
  if t.closeQueued && t.unsent.isEmpty && t.finSeq.isNone &&
      (t.state == .established || t.state == .closeWait || t.state == .synReceived ||
        t.state == .finWaitOne || t.state == .lastAck) then
    let p : Segment := {
      seq := wireSeq t.sndNext, ack := some (wireSeq t.rcvNext),
      fin := true, window := t.rcvWindow }
    let u := { t with
      finSeq := some t.sndNext, sndNext := t.sndNext + 1,
      state := if t.state = .closeWait ∨ t.state = .lastAck then .lastAck else .finWaitOne,
      outstanding := t.outstanding ++ [p] }
    (if t.retransmitAt.isSome then u else armRetransmit u, [.segment p])
  else (t, [])

/-- RFC 6298 section 5.1 and RFC 5681 section 3.1: dispatch respects both windows. -/
def dispatch (t : Tcb) (count : Nat) (override : Bool) : Tcb × List Effect :=
  if (t.state = .established ∨ t.state = .closeWait ∨
      (t.state = .finWaitOne ∧ t.finSeq = none) ∨ (t.state = .lastAck ∧ t.finSeq = none)) ∧
      mayDispatch t count override then
    let p : Segment := {
      seq := wireSeq t.sndNext, ack := some (wireSeq t.rcvNext),
      bytes := t.unsent.take count, window := t.rcvWindow }
    let u := { t with
      sndNext := t.sndNext + count, unsent := t.unsent.drop count,
      outstanding := t.outstanding ++ [p] }
    let u := if t.retransmitAt.isSome then u else armRetransmit u
    let (v, finEffects) := sendFin u
    (v, .segment p :: finEffects)
  else sendFin t

/-- RFC 9293 sections 3.8.6.2.2 and 3.10.3: credited delivery is ordered and consumes once. -/
def deliver (t : Tcb) : Tcb × List Effect :=
  let count := min t.readCredit t.ready.length
  if count = 0 then
    if t.peerFin && t.ready.isEmpty && !t.endSent then
      ({ t with endSent := true }, [.endOfStream]) else (t, [])
  else
    let bytes := t.ready.take count
    let rest := t.ready.drop count
    let free := t.receiveCapacity - rest.length - t.held.length
    let window := if free - t.rcvWindow ≥ min (t.receiveCapacity / 2) t.congestion.mss
      then free else t.rcvWindow
    let u := { t with
      ready := rest, delivered := t.delivered ++ bytes,
      readCredit := t.readCredit - count, rcvWindow := window }
    (u, [.data bytes] ++ if window > t.rcvWindow then [acknowledgment u] else [])

/-- RFC 9293 section 3.10.8 and RFC 6298 section 5: due timer predicate. -/
def due (now : Rat) (deadline : Option Rat) : Bool := deadline.any (fun time => decide (time ≤ now))

/-- RFC 9293 section 3.8.6.1: probes carry one octet even when the window is zero. -/
def zeroWindowProbe (t : Tcb) : Tcb × List Effect :=
  let bytes := match t.outstanding.find? (fun p => !p.bytes.isEmpty) with
    | some p => p.bytes.take 1
    | none => t.unsent.take 1
  let p : Segment := {
    seq := wireSeq t.sndUna, ack := some (wireSeq t.rcvNext),
    bytes, window := t.rcvWindow }
  ({ t with
      probeInterval := 2 * t.probeInterval,
      probeAt := some (t.now + 2 * t.probeInterval) }, [.segment p])

/-- RFC 9293 section 3.10.8: poll gives user timeout precedence, then TIME-WAIT,
    retransmission and persist timers. Persist alone never aborts a connection.
    Resource-policy abort is the explicit Reset event. -/
def poll (t : Tcb) (now : Rat) : Tcb × List Effect :=
  let u := { t with now := max t.now now }
  if t.state = .pending ∧ due u.now t.pendingUntil then (flush u, [.error .timeout, .reset])
  else if due u.now t.userDeadline then (flush u, [.error .timeout, .reset])
  else if t.state = .timeWait ∧ due u.now t.timeWaitUntil then (flush u, [.closed])
  else if due u.now t.retransmitAt ∧ t.sndUna < t.sndNext then
    let r := { t.rtt with rto := boundRto t.rtt (2 * t.rtt.rto) }
    let v := { u with
      rtt := r, retransmitAt := some (u.now + r.rto),
      congestion := congestionTimeout t.congestion (t.sndNext - t.sndUna).toNat }
    (v, t.outstanding.take 1 |>.map Effect.segment)
  else if t.sndWindow = 0 ∧ (!t.unsent.isEmpty ∨ t.sndUna < t.sndNext) then
    if due u.now t.probeAt then zeroWindowProbe u
    else if t.probeAt.isNone then
      ({ u with probeAt := some (u.now + t.rtt.rto), probeInterval := t.rtt.rto }, [])
    else (u, [])
  else (u, [])

/-- RFC 9293 section 3.9.1.1: refusal of application admission returns RST. -/
def reject (t : Tcb) : Tcb × List Effect :=
  (flush t, (t.retainedSyn.toList.flatMap resetReply) ++ [.error .refused, .reset])

/-- RFC 9293 sections 3.10.1 through 3.10.8: total application and wire state machine. -/
def step (t : Tcb) : Event → Tcb × List Effect
  | .activeOpen iss =>
    if t.state = .closed ∨ t.state = .listen then startSyn { t with passive := false } iss none
    else (t, [.error .exists])
  | .passiveOpen =>
    if t.state = .closed then ({ t with state := .listen, passive := true }, [.ok])
    else (t, [.error .exists])
  | .request syn deadline =>
    if t.state = .closed ∧ validEnvelope syn ∧ syn.syn ∧ ¬syn.rst ∧
        syn.ack = none ∧ ¬syn.fin then
      ({ t with state := .pending, retainedSyn := some syn, pendingUntil := some deadline }, [.request])
    else (t, [.error .invalid])
  | .accept iss =>
    if t.state = .pending then
      match t.retainedSyn with
      | some syn => receiveSegment { t with
          state := .listen, passive := true,
          pendingUntil := none } syn iss
      | none => (flush t, [.error .invalid, .reset])
    else (t, [.error .invalid])
  | .reject =>
    if t.state = .pending then
      (flush t, (t.retainedSyn.toList.flatMap resetReply) ++ [.error .refused, .reset])
    else (t, [.error .invalid])
  | .write bytes =>
    if writable t.state then
      if t.unsent.length + (t.sndNext - t.sndUna).toNat + bytes.length ≤ t.sendCapacity ∧
          ¬t.closeQueued then
        ({ t with unsent := t.unsent ++ bytes }, [.queued])
      else (t, [.error .resources])
    else (t, [.error (if t.state = .closed then .nonexistent else .closing)])
  | .read more =>
    if t.state = .closed then (t, [.error .nonexistent])
    else ({ t with readCredit := t.readCredit + more }, [.queued])
  | .deliver => deliver t
  | .close =>
    match t.state with
    | .closed => (t, [.error .nonexistent])
    | .pending => reject t
    | .listen | .synSent => (flush t, [.error .closing, .closed])
    | .synReceived => sendFin { t with closeQueued := true }
    | .established => sendFin { t with closeQueued := true, state := .finWaitOne }
    | .closeWait => sendFin { t with closeQueued := true, state := .lastAck }
    | _ => (t, [.error .closing])
  | .reset =>
    match t.state with
    | .closed => (t, [.error .nonexistent])
    | .pending => reject t
    | .listen | .synSent => (flush t, [.error .reset, .reset])
    | .closing | .lastAck | .timeWait => (flush t, [.closed])
    | _ => (flush t, [.segment { seq := wireSeq t.sndNext, rst := true }, .error .reset, .reset])
  | .segment p iss => receiveSegment t p iss
  | .dispatch count override => dispatch t count override
  | .poll now => poll t now
  | .rttSample sample retransmitted timestamps =>
    if sample ≥ 0 ∧ sampleAllowed retransmitted timestamps then
      ({ t with rtt := sampleRtt t.rtt sample }, []) else (t, [])

/-- RFC 9293 section 3.10: a run labels every actual state change with its event and outputs. -/
def Step (before : Tcb) (event : Event) (effects : List Effect) (after : Tcb) : Prop :=
  step before event = (after, effects)

/-- RFC 9293 section 3.10: infinite executions include idle polls, never an implicit transition. -/
structure Run where
  tcb : Nat → Tcb
  event : Nat → Event
  effects : Nat → List Effect
  follows : ∀ n, Step (tcb n) (event n) (effects n) (tcb (n + 1))

/-- RFC 9293 sections 3.4 and 3.8: limits needed to disambiguate wire residues. -/
def WellFormed (t : Tcb) : Prop :=
  t.sndUna ≤ t.sndNext ∧ t.sndNext - t.sndUna < (halfSpace : Int) ∧
  t.sndWindow < halfSpace ∧ t.rcvWindow < halfSpace ∧
  t.ready.length + t.held.length ≤ t.receiveCapacity ∧
  t.congestion.mss > 0 ∧ t.congestion.cwnd > 0 ∧
  (t.state = .pending → t.pendingUntil.isSome ∧ t.retainedSyn.isSome)

/-- RFC 9293 sections 3.1, 3.2 and 3.7.1: requirements on encoding an emitted segment.
    Unknown options must be ignored; known malformed options must not be acted on.
    MSS is legal only in SYN, nonzero and within the effective path size. -/
def WireRequirements (p : Segment) (headerBytes optionBytes pathMtu ipHeaderBytes : Nat)
    (checksumComputed unknownOptionsIgnored malformedOptionsDiscarded : Prop) : Prop :=
  20 ≤ headerBytes ∧ headerBytes ≤ 60 ∧ headerBytes % 4 = 0 ∧
  optionBytes ≤ headerBytes - 20 ∧ p.window ≤ 65535 ∧
  headerBytes + ipHeaderBytes + p.bytes.length ≤ pathMtu ∧
  checksumComputed ∧ unknownOptionsIgnored ∧ malformedOptionsDiscarded ∧
  (∀ m, p.mss = some m → p.syn ∧ 0 < m ∧ m ≤ pathMtu - ipHeaderBytes - 20)

/-- RFC 9293 section 3.4.1: ISS is unpredictable, changes with the socket pair,
    and cannot reuse live sequence space; these are obligations on the ISS source. -/
def InitialSequenceRequirements (clock secretFunction : Nat → Int)
    (live : Nat → Seq → Prop) (unpredictable : (Nat → Nat → Seq) → Prop) : Prop :=
  unpredictable (fun pair n => wireSeq (clock n + secretFunction pair)) ∧
  (∀ n, clock n ≤ clock (n + 1)) ∧
  (∀ pair n, ¬live pair (wireSeq (clock n + secretFunction pair)))

/-- RFC 9293 section 3.8.6.3 and RFC 5681 section 4.2: dispatch deadlines for ACKs.
    A batch is drained before its cumulative ACK, with a strict half second bound. -/
def AckSchedule (received acknowledged : Nat → Rat) (batchDrained : Nat → Prop) : Prop :=
  ∀ n, received n ≤ acknowledged n ∧ acknowledged n - received n < 1 / 2 ∧ batchDrained n

/-- RFC 6298 sections 2 through 5: samples, retransmission spacing and handshake fallback.
    Conservative extra delay is allowed, earlier retransmission is forbidden. -/
def RetransmissionRequirements (before after : Rtt) (sample : Rat)
    (retransmitted timestamps : Bool) (sentAt retriedAt : Rat)
    (synTimedOut noSample dataPhase : Bool) : Prop :=
  (sampleAllowed retransmitted timestamps → after = sampleRtt before sample) ∧
  (¬sampleAllowed retransmitted timestamps → after = before) ∧
  sentAt + before.rto ≤ retriedAt ∧
  (synTimedOut ∧ noSample ∧ dataPhase → after.rto ≥ 3)

/-- RFC 5681 sections 3.1 and 4.1: handshake loss and idle restart constrain cwnd. -/
def CongestionRequirements (c : Congestion) (synLost : Bool) (idleFor rto : Rat)
    (restartWindow : Nat) : Prop :=
  c.mss > 0 ∧ c.cwnd ≤ initialWindow c.mss ∧
  (synLost → c.cwnd ≤ c.mss) ∧
  (idleFor > rto → restartWindow ≤ min (initialWindow c.mss) c.cwnd)

/-- RFC 9293 section 3.9.1.1: admission limits count retained inbound records,
    including half-open handshakes, without changing an existing connection. -/
def AdmissionRequirements (halfOpen inbound halfOpenLimit connectionLimit : Nat)
    (freshName pairUnused : Prop) : Prop :=
  halfOpen < halfOpenLimit ∧ inbound < connectionLimit ∧ freshName ∧ pairUnused

/-- RFC 9293 sections 3.9 and 3.10.8: eventuality includes the starting observation. -/
def Eventually (r : Run) (start : Nat) (property : Tcb → Prop) : Prop :=
  ∃ later, start ≤ later ∧ property (r.tcb later)

/-- RFC 9293 section 3.10.8: time diverges and due work is polled, without a bound
    on polling latency. Merely advancing a clock without calling the machine is insufficient. -/
def PollFair (r : Run) : Prop :=
  ∀ start deadline, ∃ later now, start ≤ later ∧ r.event later = .poll now ∧ deadline ≤ now

/-- RFC 9293 sections 3.5.3 and 3.10.8: CLOSED or return to LISTEN ends an incarnation. -/
def Terminated (t : Tcb) : Prop := t.state = .closed ∨ t.state = .listen

/-- RFC 9293 section 3.9.1.2: an outstanding position is cumulatively acknowledged
    or its incarnation terminates. This includes SYN and FIN as well as text. -/
def ByteProgress (r : Run) : Prop :=
  ∀ start position, (r.tcb start).sndUna ≤ position → position < (r.tcb start).sndNext →
    Eventually r start (fun t => position < t.sndUna ∨ Terminated t)

/-- RFC 9293 sections 3.9.1.2 and 3.10.8: finite timeout policy while a position
    remains unanswered. Progress can refresh a timeout, but the policy here bounds
    those refreshes for this position. This assumption is deliberately absent for
    an indefinitely responsive zero-window peer (section 3.8.6.1 permits that run). -/
def BoundedUserTimeout (r : Run) : Prop :=
  ∀ start position, ∃ bound, ∀ later, start ≤ later →
    position ≥ (r.tcb later).sndUna → ¬Terminated (r.tcb later) →
    ∃ deadline, (r.tcb later).userDeadline = some deadline ∧ deadline ≤ bound

/-- RFC 9293 section 3.9.1.1: admission eventually accepts the SYN or reports an error. -/
def RequestProgress (r : Run) : Prop :=
  ∀ start, (r.tcb start).state = .pending →
    Eventually r start (fun t => t.state ≠ .pending)

/-- RFC 9293 sections 3.9.1.1 and 3.10.8: admission deadlines cannot be postponed
    indefinitely by the application. Acceptance, refusal or timeout discharges this assumption. -/
def BoundedAdmission (r : Run) : Prop :=
  ∀ start, ∃ bound, ∀ later, start ≤ later → (r.tcb later).state = .pending →
    ∃ deadline, (r.tcb later).pendingUntil = some deadline ∧ deadline ≤ bound

/-- RFC 9293 section 3.6: duplicate FIN can restart TIME-WAIT, so expiry progress
    needs a finite upper bound on such restarts as well as fair polling. -/
def BoundedTimeWait (r : Run) (start : Nat) : Prop :=
  ∃ bound, ∀ later, start ≤ later → (r.tcb later).state = .timeWait →
    ∃ deadline, (r.tcb later).timeWaitUntil = some deadline ∧ deadline ≤ bound

/-- RFC 9293 section 3.10.3: continuously enabled application delivery must be serviced. -/
def DeliveryFair (r : Run) : Prop :=
  ∀ start, (∀ later, start ≤ later →
    (r.tcb later).ready ≠ [] ∧ (r.tcb later).readCredit > 0) →
    ∃ later, start ≤ later ∧ r.event later = .deliver

/-- RFC 9293 section 3.9.1.3: a pending receive can complete with text, EOF or error. -/
def ReceiveResponse (effects : List Effect) : Prop :=
  (∃ bytes, .data bytes ∈ effects ∧ bytes ≠ []) ∨ .endOfStream ∈ effects ∨
    .reset ∈ effects ∨ (∃ reason, .error reason ∈ effects)

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: absent a response, the peer eventually
    supplies text and the application supplies credit, which remain available
    until serviced. No promise is made for an indefinitely idle peer. -/
def ReceiveAvailability (r : Run) (start : Nat) : Prop :=
  ∃ enabledFrom, start ≤ enabledFrom ∧ ∀ later, enabledFrom ≤ later →
    (¬∃ k, start ≤ k ∧ k < later ∧ ReceiveResponse (r.effects k)) →
      (r.tcb later).ready ≠ [] ∧ (r.tcb later).readCredit > 0

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: a request gets a response or an error,
    under peer availability, application credit and fair delivery scheduling. -/
def ReceiveProgress (r : Run) : Prop :=
  ∀ start, ReceiveAvailability r start →
    ∃ later, start ≤ later ∧ ReceiveResponse (r.effects later)

/-- RFC 9293 section 3.10: every state/event pair has an outcome, including explicit errors. -/
theorem step_total (t : Tcb) (event : Event) : ∃ after effects, Step t event effects after := by
  exact ⟨(step t event).1, (step t event).2, rfl⟩

/-- RFC 9293 section 3.10: a specified event cannot produce contradictory outcomes. -/
theorem step_deterministic (t a b : Tcb) (event : Event) (x y : List Effect)
    (first : Step t event x a) (second : Step t event y b) : a = b ∧ x = y := by
  have h : (a, x) = (b, y) := first.symm.trans second
  exact Prod.mk.inj h

/-- RFC 9293 sections 3.3 and 3.8: the initial CLOSED configuration satisfies the limits. -/
theorem initial_well_formed : WellFormed ({} : Tcb) := by
  unfold WellFormed
  decide

/-- RFC 9293 section 3.4: projecting and lifting a nearby position is lossless. -/
theorem lift_wire (base position : Int)
    (near : -(halfSpace : Int) < position - base ∧ position - base < (halfSpace : Int)) :
    liftSeq base (wireSeq position) = position := by
  simp only [liftSeq, wireSeq]
  have modnonneg := Int.emod_nonneg position (show (modulus : Int) ≠ 0 by decide)
  simp only [Int.toNat_of_nonneg modnonneg]
  have eqmod : (position % (modulus : Int) - base) % (modulus : Int) =
      (position - base) % (modulus : Int) := by simp [Int.sub_emod]
  simp only [eqmod]
  have positive := Int.emod_nonneg (position - base) (show (modulus : Int) ≠ 0 by decide)
  have bound := Int.emod_lt_of_pos (position - base) (show (0 : Int) < modulus by decide)
  by_cases small : (position - base) % (modulus : Int) < (halfSpace : Int)
  · simp only [ite_eq_left small]
    change -2147483648 < position - base ∧ position - base < 2147483648 at near
    change (position - base) % 4294967296 < 2147483648 at small
    change 0 ≤ (position - base) % 4294967296 at positive
    change (position - base) % 4294967296 < 4294967296 at bound
    change base + (position - base) % 4294967296 = position
    omega
  · simp only [ite_eq_right small]
    change -2147483648 < position - base ∧ position - base < 2147483648 at near
    change ¬(position - base) % 4294967296 < 2147483648 at small
    change 0 ≤ (position - base) % 4294967296 at positive
    change (position - base) % 4294967296 < 4294967296 at bound
    change base + ((position - base) % 4294967296 - 4294967296) = position
    omega

/-- RFC 9293 section 3.10.7.4: consuming a prefix preserves the receive window's right edge. -/
theorem window_prefix (next position : Int) (window consumed : Nat)
    (inside : inWindow next window position) (bounded : consumed ≤ window)
    (unconsumed : next + consumed ≤ position) :
    inWindow (next + consumed) (window - consumed) position := by
  unfold inWindow at *
  omega

/-- RFC 9293 section 3.10.7.4: a zero receive window accepts only the next empty segment. -/
theorem empty_window (t : Tcb) (p : Segment) (zero : t.rcvWindow = 0) :
    acceptable t p ↔ segmentLength p = 0 ∧ liftSeq t.rcvNext p.seq = t.rcvNext := by
  by_cases length : segmentLength p = 0 <;> simp [acceptable, zero, length]

/-- RFC 9293 section 3.10.7.4: retained text cannot exceed available reassembly capacity. -/
theorem retain_bounded (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8) (bound : held.length ≤ capacity) :
    (retainByte next window capacity held position byte).length ≤ capacity := by
  unfold retainByte
  split
  · simp only [List.length_append, List.length_singleton]
    omega
  · exact bound

/-- RFC 9293 section 3.10.7.4: retransmission cannot replace a byte already retained. -/
theorem retain_existing (next position : Int) (window capacity : Nat)
    (held : List (Int × UInt8)) (byte : UInt8)
    (existsAlready : held.any (fun e => e.1 == position) = true) :
    retainByte next window capacity held position byte = held := by
  simp [retainByte, existsAlready]

/-- RFC 9293 section 3.10.7.4: contiguous delivery advances exactly once per octet. -/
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

/-- RFC 9293 section 3.10.3: a read moves a prefix without losing or reordering bytes. -/
theorem delivery_conserves (t : Tcb) :
    (deliver t).1.delivered ++ (deliver t).1.ready = t.delivered ++ t.ready := by
  by_cases count : min t.readCredit t.ready.length = 0
  · simp only [deliver, count, ↓reduceIte]
    split <;> rfl
  · simp [deliver, count, List.append_assoc]

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: nonempty credited text produces nonempty Data. -/
theorem credited_delivery (t : Tcb) (text : t.ready ≠ []) (credit : t.readCredit > 0) :
    ∃ bytes, .data bytes ∈ (deliver t).2 ∧ bytes ≠ [] := by
  have length : t.ready.length > 0 := List.length_pos_iff.mpr text
  have count : min t.readCredit t.ready.length ≠ 0 := by omega
  simp only [deliver, count, ↓reduceIte]
  refine ⟨t.ready.take (min t.readCredit t.ready.length), by simp, ?_⟩
  intro empty
  have h := congrArg List.length empty
  simp only [List.length_take, List.length_nil] at h
  omega

/-- RFC 9293 section 3.10.4: a second CLOSE cannot consume another FIN sequence position. -/
theorem fin_once (t : Tcb) (sent : t.finSeq.isSome = true) : sendFin t = (t, []) := by
  simp [sendFin, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp sent]

/-- RFC 9293 sections 3.5.2 and 3.10.7.1: RST is never answered by RST. -/
theorem no_reset_loop (p : Segment) (reset : p.rst = true) : resetReply p = [] := by
  simp [resetReply, reset]

/-- RFC 9293 section 3.1: checksum failure cannot change state or cause a response. -/
theorem bad_checksum_discarded (t : Tcb) (p : Segment) (iss : Int)
    (bad : p.checksumValid = false) : receiveSegment t p iss = (t, []) := by
  simp [receiveSegment, validEnvelope, bad]

/-- RFC 9293 section 3.10.7.4: an in-window inexact RST challenges without accepting text. -/
theorem inexact_reset_challenged (t : Tcb) (p : Segment) (reset : p.rst = true)
    (inexact : liftSeq t.rcvNext p.seq ≠ t.rcvNext)
    (inside : inWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq)) :
    receiveSynchronized t p = (t, [acknowledgment t]) := by
  simp [receiveSynchronized, reset, inexact, inside]

/-- RFC 9293 section 3.10.7.4: a passive handshake reset forgets all old peer queues. -/
theorem passive_reset_listens (t : Tcb) (state : t.state = .synReceived)
    (passive : t.passive = true) :
    (receiveReset t).1.state = .listen ∧ (receiveReset t).1.outstanding = [] ∧
    (receiveReset t).1.ready = [] := by
  simp [receiveReset, state, passive, flush]

/-- RFC 5681 section 3.1: timeout collapses cwnd and preserves an existing loss threshold. -/
theorem timeout_congestion (c : Congestion) (flight : Nat) :
    (congestionTimeout c flight).cwnd = c.mss ∧
    (c.timeoutRecovery = true → (congestionTimeout c flight).ssthresh = c.ssthresh) := by
  constructor
  · rfl
  · intro recovering
    simp [congestionTimeout, recovering]

/-- RFC 5681 section 3.1: slow start adds at most one MSS per new cumulative ACK. -/
theorem slow_start_bound (c : Congestion) (bytes : Nat)
    (slow : c.cwnd < c.ssthresh) (ordinary : c.fastRecovery = false) :
    (newAck c bytes).cwnd ≤ c.cwnd + c.mss := by
  unfold newAck
  by_cases zero : bytes = 0
  · simp [zero]
  · simp [zero, ordinary, slow]
    omega

/-- RFC 5681 section 3.2: the third duplicate ACK enters fast recovery. -/
theorem third_duplicate_recovers (c : Congestion) (flight : Nat)
    (count : c.duplicateAcks = 2) (ordinary : c.fastRecovery = false) :
    (duplicateAck c flight).fastRecovery = true ∧
    (duplicateAck c flight).cwnd = lossThreshold flight c.mss + 3 * c.mss := by
  simp [duplicateAck, count, ordinary]

/-- RFC 6298 section 3: ambiguous RTT samples cannot change the estimator. -/
theorem karn_excludes_sample (t : Tcb) (sample : Rat) :
    step t (.rttSample sample true false) = (t, []) := by
  simp [step, sampleAllowed]

/-- RFC 9293 section 3.10.8: servicing an expired user timer terminates the incarnation. -/
theorem user_timeout_closes (t : Tcb) (now deadline : Rat)
    (armed : t.userDeadline = some deadline) (expired : deadline ≤ now) :
    (poll t now).1.state = .closed := by
  have elapsed : deadline ≤ max t.now now := by grind
  unfold poll
  dsimp
  split
  · rfl
  · simp [due, armed, elapsed, flush]

/-- RFC 9293 sections 3.9.1.1 and 3.10.8: expired application admission reports timeout. -/
theorem admission_timeout_closes (t : Tcb) (now deadline : Rat)
    (pending : t.state = .pending) (armed : t.pendingUntil = some deadline)
    (expired : deadline ≤ now) : (poll t now).1.state = .closed := by
  have elapsed : deadline ≤ max t.now now := by grind
  simp [poll, pending, due, armed, elapsed, flush]

/-- RFC 9293 sections 3.9.1.2 and 3.10.8: fair polling and a bounded timeout
    policy imply acknowledgment or termination, even if the network loses every packet. -/
theorem bytes_progress (r : Run) (polling : PollFair r) (budget : BoundedUserTimeout r) :
    ByteProgress r := by
  intro start position _ _
  obtain ⟨bound, bounded⟩ := budget start position
  obtain ⟨later, now, after, event, elapsed⟩ := polling start bound
  by_cases ack : position < (r.tcb later).sndUna
  · exact ⟨later, after, Or.inl ack⟩
  by_cases ended : Terminated (r.tcb later)
  · exact ⟨later, after, Or.inr ended⟩
  obtain ⟨deadline, armed, limited⟩ := bounded later after (by omega) ended
  have closed := user_timeout_closes (r.tcb later) now deadline armed (by grind)
  have transition := r.follows later
  simp only [Step, event, step] at transition
  rw [transition] at closed
  exact ⟨later + 1, by omega, Or.inr (Or.inl closed)⟩

/-- RFC 9293 sections 3.9.1.1 and 3.10.8: bounded admission and fair polling
    prevent a request from remaining pending forever, even without an application decision. -/
theorem requests_progress (r : Run) (polling : PollFair r) (budget : BoundedAdmission r) :
    RequestProgress r := by
  intro start _
  obtain ⟨bound, bounded⟩ := budget start
  obtain ⟨later, now, after, event, elapsed⟩ := polling start bound
  by_cases pending : (r.tcb later).state = .pending
  · obtain ⟨deadline, armed, limited⟩ := bounded later after pending
    have closed := admission_timeout_closes (r.tcb later) now deadline pending armed (by grind)
    have transition := r.follows later
    simp only [Step, event, step] at transition
    rw [transition] at closed
    change (r.tcb (later + 1)).state = .closed at closed
    exact ⟨later + 1, by omega, by simp [closed]⟩
  · exact ⟨later, after, pending⟩

/-- RFC 9293 section 3.10.3: eventual peer text and application credit, retained
    until a response, suffice under weak fairness of delivery. -/
theorem receives_progress (r : Run) (fair : DeliveryFair r) : ReceiveProgress r := by
  classical
  intro start available
  obtain ⟨enabledFrom, afterStart, enabled⟩ := available
  apply Classical.byContradiction
  intro never
  have availableForever : ∀ later, enabledFrom ≤ later →
      (r.tcb later).ready ≠ [] ∧ (r.tcb later).readCredit > 0 := by
    intro later after
    apply enabled later after
    rintro ⟨k, startBefore, _, response⟩
    exact never ⟨k, startBefore, response⟩
  obtain ⟨later, after, event⟩ := fair enabledFrom availableForever
  obtain ⟨text, credit⟩ := availableForever later after
  obtain ⟨bytes, member, nonempty⟩ := credited_delivery (r.tcb later) text credit
  have transition := r.follows later
  simp only [Step, event, step] at transition
  have outputs := congrArg Prod.snd transition
  rw [outputs] at member
  exact never ⟨later, by omega, Or.inl ⟨bytes, member, nonempty⟩⟩

#print axioms step_total
#print axioms step_deterministic
#print axioms initial_well_formed
#print axioms lift_wire
#print axioms window_prefix
#print axioms empty_window
#print axioms retain_bounded
#print axioms retain_existing
#print axioms drain_advances
#print axioms delivery_conserves
#print axioms credited_delivery
#print axioms fin_once
#print axioms no_reset_loop
#print axioms bad_checksum_discarded
#print axioms inexact_reset_challenged
#print axioms passive_reset_listens
#print axioms timeout_congestion
#print axioms slow_start_bound
#print axioms third_duplicate_recovers
#print axioms karn_excludes_sample
#print axioms user_timeout_closes
#print axioms admission_timeout_closes
#print axioms bytes_progress
#print axioms requests_progress
#print axioms receives_progress

end TcpSpec
