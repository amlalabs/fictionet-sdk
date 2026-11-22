import TcpModel.Wire

/-! # One TCP connection

The transmission control block of RFC 9293 §3.3.1 and what each event does
to it: a segment arriving (§3.10.7), the application's calls (§§3.10.1 to
3.10.6), and the timeouts (§3.10.8), with the retransmission timer of
RFC 6298 and the congestion control of RFC 5681. Segments are `rfc/tcp`'s
own decoded `Segment`s; the host (`TcpModel.Host`) reads and writes their
octets.

The model is a minimal conforming TCP: it sends the MSS option in its SYN
(MUST-14) and takes the peer's (MUST-15), and offers no other option
(window scale, timestamps, SACK and ECN are optional: RFC 7323 §2.2 and
§3.2, RFC 2018 §2, RFC 3168 §6.1.1). It keeps only octets that arrive in
order: a segment past RCV.NXT is acknowledged and dropped, which RFC 9293
§3.10.7.4 allows ("segments with higher beginning sequence numbers SHOULD
be held for later processing") and RFC 2018 §8 permits. It acknowledges
every segment that needs it at once, within the 500 ms of §3.8.6.3 and
with at most one ACK for each arrival (RFC 5681 §4.2). It implements the
RST and SYN mitigations of RFC 5961 (§3.10.7.4 second and fourth checks).

Each record carries its RFC log (`Tcb.log`): `rfc/tcp`'s endpoint log
(`Entry`), with every segment received and the decision taken on it
(`RxDecision`), every segment sent, every application call, every report,
every RTT sample, timer expiry and congestion record, and the deletion,
each timed at the step's time. The log is what the proofs state the RFC's
rules over; it is written in the order the events happen.

Everything is written for clarity: one function per event, in the RFC's
order, over the RFC's own variables. -/

namespace TcpModel

open TcpProtoSpec

/-- The connection states of RFC 9293 §3.3.2. CLOSED is the absence of a
record. -/
inductive Phase where
  | listen
  | synSent
  | synReceived
  | established
  | finWait1
  | finWait2
  | closeWait
  | closing
  | lastAck
  | timeWait
deriving DecidableEq, Repr

/-- The synchronized states (§3.5.2: "ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT, CLOSING, LAST-ACK, TIME-WAIT"). -/
def Phase.synchronized : Phase → Bool
  | .listen | .synSent | .synReceived => false
  | _ => true

/-- The state the host reports above (the Rust's `types::State`). -/
def Phase.state : Phase → State
  | .listen => .Listen
  | .synSent => .SynSent
  | .synReceived => .SynReceived
  | .established => .Established
  | .finWait1 => .FinWaitOne
  | .finWait2 => .FinWaitTwo
  | .closeWait => .CloseWait
  | .closing => .Closing
  | .lastAck => .LastAck
  | .timeWait => .TimeWait

/-- The host's own values for every connection. -/
structure Config where
  /-- The RTO computation of RFC 6298 §§2, 4, 5 (`rfc/tcp`'s profile). -/
  rto : RtoProfile
  /-- The ISN clock (MUST-8): its value at time `t` (ms). -/
  isnClock : Nat → Nat
  /-- F() of RFC 6528 §3, per network and port pair (MUST-9). -/
  isnOffset : Network → UInt16 → UInt16 → Nat
  /-- MMS_R and MMS_S (RFC 9293 §3.7.1): the largest TCP segment this host
  receives and sends, header included. -/
  mmsR : Nat
  mmsS : Nat
  /-- R1 and R2 (§3.8.3), as counts of transmissions of the same segment;
  R2 for a SYN apart (MUST-23). -/
  r1 : Nat
  r2 : Nat
  r2Syn : Nat
  /-- The Maximum Segment Lifetime (§3.4.2: "arbitrarily defined to be 2
  minutes"). -/
  mslMs : Nat := 120000
  /-- The default Diffserv field and TTL (MUST-48, MUST-49). -/
  diffserv : Nat := 0
  ttl : Nat := 64

/-- What the connection tells the application, before the host names the
slot (`TcpModel.Host`). -/
inductive Tell where
  | opened
  | readable (ready : Nat)
  | writable (room : Nat)
  | report (r : TcpModel.Report)
  | refused (e : TcpModel.CallError)

/-- Why the record went away (`rfc/tcp`'s `CloseCause`, and a reset). -/
inductive Gone where
  /-- Deleted by this side (`CloseCause`). -/
  | closed (cause : CloseCause)
  /-- Reset by the peer's RST (§3.10.7.3, §3.10.7.4 second check). -/
  | reset
deriving DecidableEq, Repr

/-- The RFC's report for the Rust's, where the RFC has one (§§3.6, 3.8.3,
3.8.5, 3.9.1.8, 3.10.4). The Rust's `ConnectionClosing` (the peer's FIN
arrived) has no RFC report. -/
def rfcReport : TcpModel.Report → Option TcpProtoSpec.Report
  | .ClosedNormally => some .closedNormally
  | .Aborted => some .aborted
  | .Closing => some .closing
  | .Icmp e => some (.icmp e.ipv6 e.kind.val e.code.val)
  | .ExcessiveRetransmission => some .excessiveRetransmission
  | .Urgent n => some (.urgent n.val)
  | .ConnectionClosing => none

/-- The RFC's error for the Rust's (§3.10, MUST-46). -/
def rfcError : TcpModel.CallError → TcpProtoSpec.CallError
  | .InsufficientResources => .insufficientResources
  | .ConnectionClosing => .connectionClosing
  | .ConnectionDoesNotExist => .connectionDoesNotExist
  | .ConnectionAlreadyExists => .connectionAlreadyExists
  | .RemoteSocketUnspecified => .remoteSocketUnspecified
  | .InvalidRemote => .invalidRemote

/-- The transmission control block (§3.3.1), over the RFC's variables.

The send buffer holds the octets SENT and not yet acknowledged, from the
first one not acknowledged: its first octet is at SND.UNA once our SYN is
acknowledged, at ISS+1 before. `sndOff` of them have been sent at least
once. The receive buffer holds the octets that arrived in order and that
the application has not yet taken with RECEIVE. -/
structure Tcb where
  phase : Phase
  /-- The connection came from a passive OPEN (§3.10.7.4 "initiated with a
  passive OPEN (i.e., came from the LISTEN state)"). -/
  passive : Bool
  local' : Socket
  remote : Socket
  iss : UInt32
  irs : UInt32
  sndUna : UInt32
  sndNxt : UInt32
  sndWnd : Nat
  sndWl1 : UInt32
  sndWl2 : UInt32
  rcvNxt : UInt32
  /-- SendMSS (§3.7.1): the peer's MSS option, else 536 or 1220 (MUST-15). -/
  sendMss : Nat
  /-- Our SYN is due to go out (cleared once it has, set again by crossing
  SYNs to send the <SYN,ACK>). -/
  synSent : Bool
  /-- Our SYN is acknowledged (SND.UNA > ISS). -/
  synAcked : Bool
  sndBuf : Octets
  sndOff : Nat
  /-- The octets the application has written in place and not yet SENT. -/
  written : Octets
  /-- The send buffer's size. -/
  sndCap : Nat
  rcvBuf : Octets
  /-- The receive buffer's size, RCV.BUFF. -/
  rcvCap : Nat
  /-- The buffers the opener gave, given back when the record goes away. -/
  bufRecv : Buffer
  bufSend : Buffer
  /-- CLOSE was called: a FIN follows the octets SENT. -/
  closeCalled : Bool
  finSent : Bool
  finAcked : Bool
  /-- An ACK is owed (§3.10.7.4). -/
  ackOwed : Bool
  /-- RFC 6298 state: SRTT and RTTVAR once measured, and RTO (ms). -/
  estimate : Option (Rat × Rat)
  rto : Rat
  /-- The retransmission timer: when it expires (ms). -/
  rtxAt : Option Nat
  /-- Transmissions of the segment at the front (§3.8.3). -/
  sends : Nat
  /-- The octet being timed for an RTT measurement and when it was sent
  (RFC 6298 §3, Karn: only octets sent once). -/
  timed : Option (UInt32 × Nat)
  /-- RFC 5681 cwnd and ssthresh (octets). -/
  cwnd : Nat
  ssthresh : Nat
  /-- The time-wait timer (§3.10.8). -/
  twAt : Option Nat
  /-- The peer's FIN was taken. -/
  peerFin : Bool
  /-- RCV.UP once urgent data was signalled (§3.8.5). -/
  rcvUp : Option UInt32
  /-- The window last offered, RCV.WND when it was sent. -/
  rcvAdv : Nat
  diffserv : Nat
  ttl : Nat
  /-- The connection's RFC log (`rfc/tcp`'s endpoint log), oldest first. -/
  log : Log

namespace Tcb

variable (cfg : Config)

/-- The network a segment from this connection is computed over. -/
def net (t : Tcb) : Network := network t.local'.address t.remote.address

def version (t : Tcb) : IpVersion := if (addrV6 t.remote.address) then .v6 else .v4

/-- Eff.snd.MSS (§3.7.1, MUST-16), with no TCP or IP options on data:
min(SendMSS+20, MMS_S) - 20. -/
def effMss (t : Tcb) : Nat := min (t.sendMss + 20) cfg.mmsS - 20

/-- RCV.WND: the room left in the receive buffer, at most what the 16-bit
window field carries (no window scaling). -/
def rcvWnd (t : Tcb) : Nat := min (t.rcvCap - t.rcvBuf.length) 65535

/-- The sequence number of the first octet of the send buffer. -/
def dataSeq (t : Tcb) : UInt32 := if t.synAcked then t.sndUna else t.iss + 1

/-- Octets in flight: sent and not acknowledged (SND.NXT - SND.UNA). -/
def flight (t : Tcb) : Nat := (t.sndNxt - t.sndUna).toNat

/-- The room left in the send buffer for the application to write. -/
def room (t : Tcb) : Nat := t.sndCap - (t.sndBuf.length + t.written.length)

/-- RFC 5681 §3.1: IW = min(4*SMSS, max(2*SMSS, 4380)) (equation (1);
`rfc/tcp`'s `initialWindow`). -/
def initialWindow (mss : Nat) : Nat := min (4 * mss) (max (2 * mss) 4380)

/-! ## The log -/

/-- Enter `e` in the log. -/
def note (e : Entry Message) (t : Tcb) : Tcb := { t with log := t.log ++ [e] }

/-- Tell the application `r`: its RFC report, where it has one, goes in the
log. -/
def say (now : Nat) (r : TcpModel.Report) (t : Tcb) : Tcb :=
  match rfcReport r with
  | some x => t.note (.report now x)
  | none => t

/-- The congestion state from here on (RFC 5681), as the log records it. -/
def congest (now : Nat) (t : Tcb) : Tcb :=
  t.note (.congestion now { cwnd := t.cwnd, ssthresh := t.ssthresh, smss := effMss cfg t })

/-- The log entry of segment `s` sent from `src` to `dst` at `now`: its
octets as IP is handed them (`sendOf`), and the values beside it. -/
def sentEntry (now : Nat) (t : Tcb) (src dst : Address) (s : Segment) : Entry Message :=
  .sent
    { t := now, bytes := WireRoundTrip.encode (network src dst) s, seg := s, ect := false,
      loc := { rcvWnd := t.rcvWnd, mmsS := cfg.mmsS, ipOptionSize := 0, sndUp := none,
               held := fun _ => false } }
    { diffserv := t.diffserv, ttl := t.ttl, sourceRoute := none, rcvBuff := t.rcvCap,
      rcvUser := t.rcvBuf.length, localAddress := addrNat src }

/-- Send segment `s` on this connection: it goes in the log. -/
def emit (now : Nat) (s : Segment) (t : Tcb) : Tcb :=
  t.note (sentEntry cfg now t t.local'.address t.remote.address s)

/-- The decision on an arriving segment as the log records it: RCV.NXT and
RCV.WND it was tested against, the acceptability verdict (Table 6), and the
action taken. Without timestamps there is no PAWS test (RFC 7323 §5.3):
the verdict is the window test of §3.10.7.4, which SYN-SENT and LISTEN do
not make (§3.10.7.2, §3.10.7.3). Nothing is kept out of order. -/
def rxOf (now : Nat) (t : Tcb) (e : Arrival) (bytes : Octets) (act : RxAction) : Rx :=
  let ok := acceptable t.rcvNxt t.rcvWnd e.segment
  { t := now, bytes, arrival := e,
    d := { rcvNxt := t.rcvNxt, rcvWnd := t.rcvWnd, inWindow := ok, tsVal := none, invalidate := false,
           verdict := if t.phase = .synSent || t.phase = .listen || ok then .accept else .outsideWindow,
           action := act, ceHonored := false, queued := [] } }

/-! ## Segments this side forms -/

def flags (ack syn fin rst psh : Bool) : Flags :=
  { cwr := false, ece := false, urg := false, ack, psh, rst, syn, fin }

/-- A segment of this connection. -/
def segment (t : Tcb) (seq ackNo : UInt32) (fl : Flags) (opts : List TcpOption) (data : Octets) :
    Segment :=
  { header :=
      { srcPort := UInt16.ofNat t.local'.port.val, dstPort := UInt16.ofNat t.remote.port.val,
        seq, ack := ackNo, dataOffset := 5, reserved := 0, flags := fl,
        window := UInt16.ofNat t.rcvWnd, checksum := 0, urgent := 0 }
    options := opts
    data }

/-- The MSS option this side sends: MMS_R - 20 (§3.7.1, MUST-67). -/
def mssOption : TcpOption := .mss (UInt16.ofNat (min (cfg.mmsR - 20) 65535))

/-- `<SEQ=ISS><CTL=SYN>`, or `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>` once the
peer's SYN is in (§3.10.1, §3.10.7.2). -/
def synSegment (t : Tcb) : Segment :=
  if t.phase = .synSent then t.segment t.iss 0 (flags false true false false false) [mssOption cfg] []
  else t.segment t.iss t.rcvNxt (flags true true false false false) [mssOption cfg] []

/-- `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` (§3.10.7.4). -/
def ackSegment (t : Tcb) : Segment := t.segment t.sndNxt t.rcvNxt (flags true false false false false) [] []

/-- The reset for an offending segment `s` (§3.5.2, `RstFormOk`): from its
ACK field when it has one, else `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`. -/
def resetFor (srcPort dstPort : UInt16) (s : Segment) : Segment :=
  { header :=
      { srcPort, dstPort,
        seq := if s.header.flags.ack then s.header.ack else 0,
        ack := if s.header.flags.ack then 0 else s.header.seq + UInt32.ofNat s.segLen,
        dataOffset := 5, reserved := 0,
        flags := flags (!s.header.flags.ack) false false true false,
        window := 0, checksum := 0, urgent := 0 }
    options := []
    data := [] }

/-- The reset this connection sends for an offending segment. -/
def resetOf (t : Tcb) (s : Segment) : Segment :=
  resetFor (UInt16.ofNat t.local'.port.val) (UInt16.ofNat t.remote.port.val) s

/-! ## The retransmission timer (RFC 6298) -/

/-- §5.1, §5.3: start the timer, if it is not running, to expire after RTO. -/
def arm (now : Nat) (t : Tcb) : Tcb :=
  match t.rtxAt with
  | some _ => t
  | none => { t with rtxAt := some (now + t.rto.ceil.toNat) }

/-- RTO from SRTT and RTTVAR (§2.2, §2.3, §4: `rfc/tcp`'s `rtoStep`). -/
def measure (r : Nat) (t : Tcb) : Tcb :=
  let v : Rat := r
  let (s, var) := match t.estimate with
    | none => (v, v / 2)
    | some (s0, v0) =>
      ((1 - cfg.rto.alpha) * s0 + cfg.rto.alpha * v,
        (1 - cfg.rto.beta) * v0 + cfg.rto.beta * max (s0 - v) (v - s0))
  { t with estimate := some (s, var), rto := cfg.rto.bound (s + max cfg.rto.granularity (4 * var)) }

/-! ## Sending (§3.10.2, §3.8.6, RFC 5681 §2) -/

/-- What one send pass gives out. -/
structure Out where
  tcb : Tcb
  segs : List Segment

/-- Send what the windows allow: data within min(cwnd, SND.WND) (RFC 5681
§2) in segments of at most Eff.snd.MSS. Each segment carries ACK = RCV.NXT
and goes in the log. -/
def sendData (now fuel : Nat) (t : Tcb) (acc : List Segment) : Out :=
  match fuel with
  | 0 => ⟨t, acc⟩
  | fuel + 1 =>
    let wnd := min t.sndWnd t.cwnd
    let usable := wnd - t.flight
    let rest := t.sndBuf.length - t.sndOff
    if rest = 0 || usable = 0 then ⟨t, acc⟩
    else
      let len := min (min (effMss cfg t) rest) usable
      let data := (t.sndBuf.drop t.sndOff).take len
      let seq := t.dataSeq + UInt32.ofNat t.sndOff
      let s := t.segment seq t.rcvNxt (flags true false false false (len = rest)) [] data
      let first := !(lt32 seq t.sndNxt)
      let t' := { t.emit cfg now s with
                  sndOff := t.sndOff + len,
                  sndNxt := if lt32 t.sndNxt (seq + UInt32.ofNat len) then seq + UInt32.ofNat len
                            else t.sndNxt,
                  ackOwed := false,
                  timed := match t.timed with
                    | none => if first then some (seq, now) else none
                    | some x => some x }
      sendData now fuel (arm now t') (acc ++ [s])

/-- The FIN (§3.10.4: after all preceding SENDs are segmentized), in
FIN-WAIT-1, LAST-ACK or CLOSING, once every octet SENT went out. -/
def finOut (now : Nat) (o : Out) : Out :=
  let t := o.tcb
  if t.closeCalled && !t.finSent && t.sndOff = t.sndBuf.length &&
      (t.phase = .finWait1 || t.phase = .lastAck || t.phase = .closing) then
    let seq := t.dataSeq + UInt32.ofNat t.sndOff
    let s := t.segment seq t.rcvNxt (flags true false true false false) [] []
    ⟨arm now { t.emit cfg now s with finSent := true, sndNxt := seq + 1, ackOwed := false }, o.segs ++ [s]⟩
  else o

/-- A zero window with octets waiting and nothing in flight: the timer runs
for a probe (§3.8.6.1, MUST-35). Then a bare ACK if one is still owed. -/
def ackOut (now : Nat) (o : Out) : Out :=
  let t := if o.tcb.sndOff < o.tcb.sndBuf.length && o.tcb.flight = 0 then arm now o.tcb else o.tcb
  if t.ackOwed then
    let s := t.ackSegment
    ⟨{ t.emit cfg now s with ackOwed := false, rcvAdv := t.rcvWnd }, o.segs ++ [s]⟩
  else ⟨{ t with rcvAdv := if o.segs.isEmpty then t.rcvAdv else t.rcvWnd }, o.segs⟩

/-- Send our SYN while it is due, then data, then the FIN once every octet
SENT went out (§3.10.4), then a bare ACK if one is still owed. -/
def output (now : Nat) (t : Tcb) : Out :=
  -- Our SYN (§3.10.1, §3.10.7.2).
  if (t.phase = .synSent || t.phase = .synReceived) && !t.synSent then
    let s := synSegment cfg t
    ⟨arm now { t.emit cfg now s with synSent := true, sndNxt := t.iss + 1, ackOwed := false,
                                     timed := some (t.iss, now), sends := 1 }, [s]⟩
  else if !t.phase.synchronized then
    ⟨t, []⟩
  else ackOut cfg now (finOut cfg now (sendData cfg now t.sndBuf.length t []))

/-! ## A segment arrives (§3.10.7) -/

/-- What an event did to the record: it stays (with what to tell), it goes
back to LISTEN, or it is gone. -/
inductive Fate where
  | stays (t : Tcb)
  | toListen (t : Tcb)
  | gone (t : Tcb) (why : Gone)

/-- The result of an event: the record's fate, the segments it sends (each
already in the record's log), and what it tells the application (each
report already in the log). -/
structure Step where
  fate : Fate
  segs : List Segment
  tells : List Tell

def Step.keep (t : Tcb) (segs : List Segment := []) (tells : List Tell := []) : Step :=
  ⟨.stays t, segs, tells⟩

/-- SND.UNA < SEG.ACK =< SND.NXT (§3.10.7.3, §3.10.7.4 fifth check). -/
def ackAcceptable (t : Tcb) (a : UInt32) : Bool := lt32 t.sndUna a && le32 a t.sndNxt

/-- A <SYN,ACK> in SYN-SENT whose text, and FIN, fit in the receive buffer.
One that does not is dropped as for want of buffer space, as the network
may drop it; the peer sends it again. -/
def synTextFits (t : Tcb) (s : Segment) : Bool :=
  decide (s.data.length + (if s.header.flags.fin then 1 else 0) ≤ t.rcvWnd)

/-- What the receiver does with an arriving segment: the checks of RFC 9293
§3.10.7.3 (SYN-SENT) and §3.10.7.4 (the other states), in their order, as
`rfc/tcp`'s `RxAction`. -/
def action (t : Tcb) (s : Segment) : RxAction :=
  let fl := s.header.flags
  match t.phase with
  | .synSent =>
    -- First, check the ACK bit.
    if fl.ack && (le32 s.header.ack t.iss || lt32 t.sndNxt s.header.ack) then
      if fl.rst then .dropSilent else .replyRst
    -- Second, check the RST bit.
    else if fl.rst then (if fl.ack then .reset else .dropSilent)
    -- Fourth, check the SYN bit.
    else if fl.syn then
      if fl.ack && !synTextFits t s then .dropSilent else .process
    else .dropSilent
  | _ =>
    -- First, check the sequence number.
    if !acceptable t.rcvNxt t.rcvWnd s then (if fl.rst then .dropSilent else .replyAck)
    -- Second, check the RST bit (RFC 5961 §3.2).
    else if fl.rst then
      if s.header.seq == t.rcvNxt then
        (if t.phase = .synReceived && t.passive then .toListen else .reset)
      else .replyAck
    -- Fourth, check the SYN bit (RFC 5961 §4.2: a challenge ACK).
    else if fl.syn then (if t.phase = .synReceived && t.passive then .toListen else .replyAck)
    -- Fifth, check the ACK field.
    else if !fl.ack then .dropSilent
    else if t.phase = .synReceived && !ackAcceptable t s.header.ack then .replyRst
    else if lt32 t.sndNxt s.header.ack then .replyAck
    else .process

/-- SND.UNA moves to the ACK `a` (§3.10.7.4 fifth check): the octets it
acknowledges leave the send buffer, and our FIN is acknowledged when the
ACK covers it. -/
def ackedBy (a : UInt32) (t : Tcb) : Tcb :=
  let n := if t.synAcked then (a - t.sndUna).toNat else (a - t.sndUna).toNat - 1
  let m := min n t.sndOff
  { t with sndUna := a, synAcked := true, sndBuf := t.sndBuf.drop m, sndOff := t.sndOff - m,
           finAcked := t.finAcked || (t.finSent && n > m), sends := 0 }

/-- RFC 6298 §3: an RTT measurement when the ACK `a` covers the timed octet
(Karn: only an octet sent once is timed). The sample goes in the log. -/
def sampleRtt (now : Nat) (a : UInt32) (t : Tcb) : Tcb :=
  match t.timed with
  | some (y, at') =>
    if lt32 y a then (measure cfg (now - at') { t with timed := none }).note (.rtt now (now - at'))
    else t
  | none => t

/-- RFC 5681 §3.1: cwnd grows for `acked` octets of new data, by at most
SMSS in slow start and SMSS*SMSS/cwnd in congestion avoidance. The new
congestion state goes in the log. -/
def growCwnd (now acked : Nat) (t : Tcb) : Tcb :=
  let smss := effMss cfg t
  if t.cwnd < t.ssthresh then congest cfg now { t with cwnd := t.cwnd + min acked smss }
  else congest cfg now { t with cwnd := t.cwnd + max 1 (smss * smss / max 1 t.cwnd) }

/-- RFC 6298 §5.2, §5.3: the retransmission timer stops when nothing is in
flight, else restarts. -/
def restartTimer (now : Nat) (t : Tcb) : Tcb :=
  let t := { t with rtxAt := none }
  if flight t == 0 then t else arm now t

/-- Take an acceptable ACK: SND.UNA moves, an RTT measurement may be taken,
cwnd grows once our SYN was acknowledged before, and the timer restarts
or stops. -/
def takeAck (now : Nat) (a : UInt32) (t : Tcb) : Tcb :=
  let t2 := sampleRtt cfg now a (ackedBy a t)
  restartTimer now (if t.synAcked then growCwnd cfg now (a - t.sndUna).toNat t2 else t2)

/-- Update the send window from a segment (§3.10.7.4 fifth check: "If
SND.UNA =< SEG.ACK =< SND.NXT, the send window should be updated. If
(SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)), set
SND.WND <- SEG.WND, set SND.WL1 <- SEG.SEQ, and set SND.WL2 <- SEG.ACK"). -/
def takeWindow (s : Segment) (t : Tcb) : Tcb :=
  if le32 t.sndUna s.header.ack && le32 s.header.ack t.sndNxt &&
      (lt32 t.sndWl1 s.header.seq || (t.sndWl1 == s.header.seq && le32 t.sndWl2 s.header.ack)) then
    { t with sndWnd := s.header.window.toNat, sndWl1 := s.header.seq, sndWl2 := s.header.ack }
  else t

/-- The peer's MSS option, else the default (§3.7.1, MUST-15). -/
def peerMss (t : Tcb) (s : Segment) : Nat :=
  match s.mssValues with
  | v :: _ => v
  | [] => defaultSendMss t.version

/-- How much of a segment's text a receiver at RCV.NXT `rcvNxt` with RCV.WND
`rcvWnd` takes (§3.10.7.4 first and seventh steps): the octets from
RCV.NXT on, as many as the window holds, when the segment starts at or
before RCV.NXT (a segment that starts later is dropped and acknowledged);
and whether its FIN, which follows them, is in order and in the window. -/
def textCount (rcvNxt : UInt32) (rcvWnd : Nat) (s : Segment) : Nat × Bool :=
  if lt32 rcvNxt s.firstDataSeq then (0, false)
  else
    let skip := (rcvNxt - s.firstDataSeq).toNat
    (min (s.data.length - skip) rcvWnd,
      s.header.flags.fin && decide (skip ≤ s.data.length) && decide (s.data.length - skip < rcvWnd))

/-- The text of an acceptable segment, in the states that take it
(§3.10.7.4 seventh check): the octets `textCount` says, from RCV.NXT on,
join the receive buffer and RCV.NXT moves over them. Returns them and
whether the segment's FIN is now in order and in the window. -/
def takeText (t : Tcb) (s : Segment) : Tcb × Nat × Bool :=
  let c := textCount t.rcvNxt t.rcvWnd s
  let fresh := s.data.drop (t.rcvNxt - s.firstDataSeq).toNat
  ({ t with rcvBuf := t.rcvBuf ++ fresh.take c.1, rcvNxt := t.rcvNxt + UInt32.ofNat c.1 }, c.1, c.2)

/-- Sixth, the URG bit (§3.8.5, MUST-30..32): RCV.UP moves to the segment's
urgent pointer when it is further, and the application is told. -/
def urgent (now : Nat) (t : Tcb) (s : Segment) : Tcb × List Tell :=
  if s.header.flags.urg && t.phase.synchronized then
    let up := s.header.seq + UInt32.ofNat s.header.urgent.toNat
    let r : TcpModel.Report := .Urgent (u64 (up - t.rcvNxt).toNat)
    let further := match t.rcvUp with
      | some u => lt32 u up
      | none => true
    if further then ({ t with rcvUp := some up }.say now r, [Tell.report r]) else (t, [])
  else (t, [])

/-- Eighth, the FIN bit, once in order (§3.10.7.4 eighth check): RCV.NXT
moves over it, the application is told, and the state moves on. -/
def takeFin (now : Nat) (t : Tcb) (tells : List Tell) : Step :=
  let t := Tcb.say now .ConnectionClosing { t with rcvNxt := t.rcvNxt + 1, peerFin := true, ackOwed := true }
  let tells := tells ++ [Tell.report .ConnectionClosing]
  match t.phase with
  | .established => Step.keep { t with phase := .closeWait } [] tells
  | .finWait1 =>
    if t.finAcked then
      Step.keep { t with phase := .timeWait, twAt := some (now + 2 * cfg.mslMs), rtxAt := none } [] tells
    else Step.keep { t with phase := .closing } [] tells
  | .finWait2 =>
    Step.keep { t with phase := .timeWait, twAt := some (now + 2 * cfg.mslMs), rtxAt := none } [] tells
  | _ => Step.keep t [] tells

/-- The sixth to eighth steps of §3.10.7.4 (URG, text, FIN), once the ACK
is taken. -/
def textAndFin (now : Nat) (t : Tcb) (s : Segment) (tells : List Tell) : Step :=
  let fl := s.header.flags
  let u := urgent now t s
  -- Seventh, the segment text (in ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2).
  let takes := u.1.phase = .established || u.1.phase = .finWait1 || u.1.phase = .finWait2
  let x := if takes then takeText u.1 s else (u.1, 0, false)
  let t := { x.1 with ackOwed := x.1.ackOwed || decide (s.data.length > 0) || fl.fin }
  let tells := tells ++ u.2 ++ (if x.2.1 > 0 then [Tell.readable t.rcvBuf.length] else [])
  -- Eighth, the FIN bit.
  if x.2.2 && !t.peerFin then takeFin cfg now t tells
  else if fl.fin && t.phase = .timeWait then
    Step.keep { t with twAt := some (now + 2 * cfg.mslMs), ackOwed := true } [] tells
  else Step.keep t [] tells

/-- The peer's SYN taken in SYN-SENT (§3.10.7.3 fourth check): "RCV.NXT is
set to SEG.SEQ+1, IRS is set to SEG.SEQ"; SendMSS and the send window come
from it. -/
def synTaken (t : Tcb) (s : Segment) : Tcb :=
  { t with irs := s.header.seq, rcvNxt := s.header.seq + 1, sendMss := peerMss t s,
           sndWnd := s.header.window.toNat, sndWl1 := s.header.seq, sndWl2 := s.header.ack,
           ackOwed := true }

/-- SYN-SENT, a SYN to process (§3.10.7.3 fourth check): with an ACK the
connection is established and the segment's text and FIN are taken; without
one, crossing SYNs: SYN-RECEIVED, and our <SYN,ACK> goes out. -/
def synSentProcess (now : Nat) (t : Tcb) (s : Segment) : Step :=
  let t1 := synTaken t s
  if s.header.flags.ack then
    let t2 := takeAck cfg now s.header.ack t1
    let t3 := congest cfg now { t2 with phase := .established, cwnd := initialWindow (effMss cfg t2) }
    textAndFin cfg now t3 s [.opened]
  else
    Step.keep { t1 with phase := .synReceived, synSent := false, ackOwed := false }

/-- SYN-RECEIVED, the ACK of our SYN (§3.10.7.4 fifth check): the
connection is established, or FIN-WAIT-1 when a CLOSE made in SYN-RECEIVED
was queued until ESTABLISHED (§3.10.4); cwnd starts at IW (RFC 5681 §3.1). -/
def establish (now : Nat) (t : Tcb) (s : Segment) : Tcb :=
  let t1 := takeWindow s (takeAck cfg now s.header.ack t)
  congest cfg now { t1 with phase := if t1.closeCalled then .finWait1 else .established,
                            cwnd := initialWindow (effMss cfg t1) }

/-- Our FIN acknowledged (§3.10.7.4 fifth check): FIN-WAIT-1 moves to
FIN-WAIT-2, CLOSING to TIME-WAIT. -/
def finAckedStep (now : Nat) (t : Tcb) : Tcb :=
  let finDone := t.finSent && t.finAcked
  if t.phase = .finWait1 && finDone then { t with phase := .finWait2 }
  else if t.phase = .closing && finDone then
    { t with phase := .timeWait, twAt := some (now + 2 * cfg.mslMs), rtxAt := none }
  else t

/-- SYN-RECEIVED and the synchronized states, a segment that passed the
first five checks (§3.10.7.4 fifth to eighth checks). -/
def otherProcess (now : Nat) (t : Tcb) (s : Segment) : Step :=
  let a := s.header.ack
  let opened := t.phase = .synReceived
  let t := if opened then establish cfg now t s else t
  let before := t.room
  let t := takeWindow s (if ackAcceptable t a then takeAck cfg now a t else t)
  let tells : List Tell := (if opened then [.opened] else []) ++
    (if t.room > before then [.writable t.room] else [])
  -- LAST-ACK: our FIN acknowledged, the connection is deleted.
  if t.phase = .lastAck && (t.finSent && t.finAcked) then ⟨.gone t (.closed .finished), [], tells⟩
  else textAndFin cfg now (finAckedStep cfg now t) s tells

/-- A segment for this record (§3.10.7.3, §3.10.7.4): the decision on it
goes in the log, then it is carried out. `e` is the segment with IP's
verdicts, `bytes` its octets and `m` what IP passed up beside it. -/
def arrive (now : Nat) (t : Tcb) (e : Arrival) (bytes : Octets) (m : RecvMore) : Step :=
  let s := e.segment
  let act := action t s
  let t0 := t
  let t := t.note (.received (rxOf now t0 e bytes act) m)
  match act with
  | .dropSilent => Step.keep t
  | .replyAck =>
    -- A FIN repeated into TIME-WAIT restarts the 2 MSL timeout (§3.10.7.4
    -- eighth check).
    let t := if t.phase = .timeWait && s.header.flags.fin then { t with twAt := some (now + 2 * cfg.mslMs) }
             else t
    Step.keep { t with ackOwed := true }
  | .replyRst => let r := t.resetOf s; Step.keep (t.emit cfg now r) [r]
  | .reset => ⟨.gone (t.say now .Aborted) .reset, [], [.report .Aborted]⟩
  | .toListen => ⟨.toListen t, [], []⟩
  | .process =>
    match t.phase with
    | .synSent => synSentProcess cfg now t s
    | _ => otherProcess cfg now t s
  | .rstClose | .reopen => Step.keep t

/-! ## The application's calls (§§3.10.2 to 3.10.6) -/

/-- SEND of the `count` octets written in place (§3.10.2). -/
def send (now count : Nat) (urgent push : Bool) (t : Tcb) : Step :=
  let data := t.written.take count
  let c : UserCall := .send data urgent push
  let refuse (e : TcpModel.CallError) : Step :=
    Step.keep (t.note (.refused now c (rfcError e))) [] [.refused e]
  match t.phase with
  | .listen => refuse .RemoteSocketUnspecified
  | .synSent | .synReceived | .established | .closeWait =>
    if t.closeCalled then refuse .ConnectionClosing
    else if count > t.written.length then refuse .InsufficientResources
    else Step.keep { t.note (.user now c) with sndBuf := t.sndBuf ++ data, written := t.written.drop count }
  | _ => refuse .ConnectionClosing

/-- RECEIVE of `count` octets read in place (§3.10.3): they leave the
receive buffer, which opens the window. -/
def receive (now count : Nat) (t : Tcb) : Step :=
  if count > t.rcvBuf.length then
    Step.keep (t.note (.refused now (.receive []) .insufficientResources)) [] [.refused .InsufficientResources]
  else
    let t' := { t.note (.user now (.receive (t.rcvBuf.take count))) with rcvBuf := t.rcvBuf.drop count }
    -- A window that was closed and opens is announced (§3.8.6.2.2).
    Step.keep (if t.rcvAdv = 0 && t'.rcvWnd > 0 && t.phase.synchronized then { t' with ackOwed := true } else t')

/-- CLOSE (§3.10.4). In SYN-RECEIVED the FIN waits for ESTABLISHED. -/
def close (now : Nat) (t : Tcb) : Step :=
  let refused := Step.keep (t.note (.refused now .close .connectionClosing)) [] [.refused .ConnectionClosing]
  if t.closeCalled then refused
  else
    let t' := t.note (.user now .close)
    match t.phase with
    | .listen | .synSent => ⟨.gone t' (.closed .userClose), [], []⟩
    | .synReceived => Step.keep { t' with closeCalled := true }
    | .established => Step.keep { t' with closeCalled := true, phase := .finWait1 }
    | .closeWait => Step.keep { t' with closeCalled := true, phase := .lastAck }
    | _ => refused

/-- ABORT (§3.10.5): a reset in the synchronized states and SYN-RECEIVED,
`<SEQ=SND.NXT><CTL=RST>`, then the record is deleted. -/
def abort (now : Nat) (t : Tcb) : Step :=
  let t := t.note (.user now .abort)
  let rst := t.segment t.sndNxt 0 (flags false false false true false) [] []
  match t.phase with
  | .listen | .synSent => ⟨.gone t (.closed .abort), [], []⟩
  | .closing | .lastAck | .timeWait => ⟨.gone t (.closed .abort), [], []⟩
  | _ => ⟨.gone (t.emit cfg now rst) (.closed .abort), [rst], []⟩

/-- The Diffserv field set (MUST-48); the call goes in the log. -/
def setDiffserv (now v : Nat) (t : Tcb) : Tcb := { t.note (.user now (.setDiffserv v)) with diffserv := v }

/-- The TTL set (MUST-49); the call goes in the log. -/
def setTtl (now v : Nat) (t : Tcb) : Tcb := { t.note (.user now (.setTtl v)) with ttl := v }

/-! ## Timeouts (§3.10.8) -/

/-- The segment at the front of the retransmission queue (§3.10.8): our
SYN, else the first unacknowledged octets, with the FIN when it is all that
is left. -/
def front (t : Tcb) : Option Segment :=
  if !t.synAcked then
    if t.synSent then some (synSegment cfg t) else none
  else if t.sndOff > 0 then
    let len := min (effMss cfg t) t.sndOff
    some (t.segment t.sndUna t.rcvNxt (flags true false false false true) [] (t.sndBuf.take len))
  else if t.finSent && !t.finAcked then
    some (t.segment t.sndUna t.rcvNxt (flags true false true false false) [] [])
  else none

/-- RTO doubled (RFC 6298 §5.5), at most the maximum (§2.5). -/
def backedOff (t : Tcb) : Rat :=
  match cfg.rto.cap with | none => 2 * t.rto | some c => min c (2 * t.rto)

/-- R2 for the segment at the front: for a SYN apart (§3.8.3, MUST-23). -/
def r2Of (t : Tcb) : Nat := if t.synAcked then cfg.r2 else cfg.r2Syn

/-- The retransmission timer backs off (RFC 6298 §5.5, §5.6) and, once
our SYN is acknowledged, ssthresh becomes half the flight and cwnd one
segment (RFC 5681 §3.1 equation (4)); the new congestion state goes in the
log. -/
def backoff (now : Nat) (t : Tcb) : Tcb :=
  let smss := effMss cfg t
  let t' := { t with sends := t.sends + 1, timed := none, rtxAt := none, rto := backedOff cfg t,
                     ssthresh := if t.synAcked then max (t.flight / 2) (2 * smss) else t.ssthresh,
                     cwnd := if t.synAcked then smss else t.cwnd }
  if t.synAcked then congest cfg now t' else t'

/-- R1 reached (§3.8.3 (a), (b)): negative advice to IP, and the
application is told; both go in the log. -/
def adviseR1 (now : Nat) (t : Tcb) : Tcb :=
  (t.note (.negativeAdvice now)).say now .ExcessiveRetransmission

/-- The retransmission timer expires (RFC 6298 §5.4 to §5.6, RFC 9293
§3.10.8 and §3.8.3, RFC 5681 §3.1 equation (4)): send the front segment
again, back off the timer, and close the connection once R2 is reached;
with a zero window and nothing in flight, send one octet as a probe
(§3.8.6.1). The expiry, the new congestion state, negative advice to IP
and the reports go in the log. -/
def retransmit (now : Nat) (t : Tcb) : Step × Bool :=
  match front cfg t with
  | some s =>
    let t := t.note (.timerExpired now)
    if t.sends + 1 ≥ r2Of cfg t then
      (⟨.gone (t.say now .ExcessiveRetransmission) (.closed .timeout), [], [.report .ExcessiveRetransmission]⟩,
        false)
    else
      let advise := t.sends + 1 = cfg.r1
      let t' := if advise then adviseR1 now (backoff cfg now t) else backoff cfg now t
      (Step.keep (arm now (t'.emit cfg now s)) [s] (if advise then [.report .ExcessiveRetransmission] else []),
        advise)
  | none =>
    if t.sndOff < t.sndBuf.length && t.phase.synchronized then
      -- A zero-window probe: the next octet, beyond the window.
      let seq := t.dataSeq + UInt32.ofNat t.sndOff
      let s := t.segment seq t.rcvNxt (flags true false false false true) [] ((t.sndBuf.drop t.sndOff).take 1)
      let t' := { t.emit cfg now s with sndOff := t.sndOff + 1, sndNxt := seq + 1, rtxAt := none,
                                        rto := backedOff cfg t }
      (Step.keep (arm now t') [s], false)
    else (Step.keep { t with rtxAt := none }, false)

/-- The record's next deadline. -/
def wake (t : Tcb) : Option Nat :=
  match t.rtxAt, t.twAt with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The timers due at `now` (§3.10.8): the time-wait timeout deletes the
record; the retransmission timer resends. Also says whether negative
advice is owed to IP (R1, §3.8.3 (b)). -/
def tick (now : Nat) (t : Tcb) : Step × Bool :=
  match t.twAt with
  | some w => if w ≤ now then (⟨.gone t (.closed .timeWaitDone), [], []⟩, false) else
      match t.rtxAt with
      | some r => if r ≤ now then retransmit cfg now t else (Step.keep t, false)
      | none => (Step.keep t, false)
  | none =>
    match t.rtxAt with
    | some r => if r ≤ now then retransmit cfg now t else (Step.keep t, false)
    | none => (Step.keep t, false)

/-! ## Opening (§3.10.1, §3.10.7.2) -/

/-- The ISS for a connection at `now` (§3.4.1, RFC 6528 §3:
ISN = M + F(localip, localport, remoteip, remoteport, secretkey)). -/
def isn (now : Nat) (l r : Socket) : UInt32 :=
  UInt32.ofNat (cfg.isnClock now + cfg.isnOffset (network l.address r.address)
    (UInt16.ofNat l.port.val) (UInt16.ofNat r.port.val))

/-- A fresh record, its log starting with `log`. -/
def fresh (phase : Phase) (passive : Bool) (l r : Socket) (iss : UInt32) (recv send : Buffer)
    (log : Log) : Tcb :=
  { phase, passive, local' := l, remote := r, iss, irs := 0, sndUna := iss, sndNxt := iss,
    sndWnd := 0, sndWl1 := 0, sndWl2 := 0, rcvNxt := 0,
    sendMss := defaultSendMss (if (addrV6 r.address) then .v6 else .v4),
    synSent := false, synAcked := false, sndBuf := [], sndOff := 0, written := [],
    sndCap := send.length, rcvBuf := [], rcvCap := recv.length, bufRecv := recv, bufSend := send,
    closeCalled := false, finSent := false, finAcked := false, ackOwed := false,
    estimate := none, rto := cfg.rto.initial, rtxAt := none, sends := 0, timed := none,
    cwnd := 0, ssthresh := 65535, twAt := none, peerFin := false, rcvUp := none, rcvAdv := 0,
    diffserv := cfg.diffserv, ttl := cfg.ttl, log }

/-- A SYN reaches a record in LISTEN (§3.10.7.2 third check): RCV.NXT
<- SEG.SEQ+1, IRS <- SEG.SEQ, select an ISS, SYN-RECEIVED; the unspecified
fields of the listen are filled in from the segment. -/
def listenSyn (now : Nat) (t : Tcb) (l r : Socket) (s : Segment) : Tcb :=
  let iss := isn cfg now l r
  { t with phase := .synReceived, passive := true, local' := l, remote := r, iss, sndUna := iss,
           sndNxt := iss, irs := s.header.seq, rcvNxt := s.header.seq + 1, sendMss := peerMss t s,
           sndWnd := s.header.window.toNat, sndWl1 := s.header.seq, sndWl2 := 0,
           synSent := false, synAcked := false }

end Tcb

end TcpModel
