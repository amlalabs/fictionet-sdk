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
  | report (r : Report)
  | refused (e : CallError)

/-- Why the record went away (`rfc/tcp`'s `CloseCause`, and a reset). -/
inductive Gone where
  /-- Deleted by this side (`CloseCause`). -/
  | closed (cause : CloseCause)
  /-- Reset by the peer's RST (§3.10.7.3, §3.10.7.4 second check). -/
  | reset
deriving DecidableEq, Repr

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
  /-- Our SYN went out at least once. -/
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

/-- Send what the windows allow: our SYN while it has not gone out, then
data within min(cwnd, SND.WND) (RFC 5681 §2) in segments of at most
Eff.snd.MSS, then the FIN once every octet SENT went out (§3.10.4), then a
bare ACK if one is still owed. Each segment carries ACK = RCV.NXT, except
an initial SYN. -/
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
      let t' := { t with sndOff := t.sndOff + len,
                         sndNxt := if lt32 t.sndNxt (seq + UInt32.ofNat len) then seq + UInt32.ofNat len
                                   else t.sndNxt,
                         ackOwed := false,
                         timed := match t.timed with
                           | none => if first then some (seq, now) else none
                           | some x => some x }
      sendData now fuel (arm now t') (acc ++ [s])

def output (now : Nat) (t : Tcb) : Out :=
  -- Our SYN (§3.10.1, §3.10.7.2).
  if (t.phase = .synSent || t.phase = .synReceived) && !t.synSent then
    let s := synSegment cfg t
    ⟨arm now { t with synSent := true, sndNxt := t.iss + 1, ackOwed := false,
                      timed := some (t.iss, now), sends := 1 }, [s]⟩
  else if !t.phase.synchronized then
    ⟨t, []⟩
  else
    let ⟨t, segs⟩ := sendData cfg now t.sndBuf.length t []
    -- The FIN (§3.10.4: after all preceding SENDs are segmentized).
    let ⟨t, segs⟩ :=
      if t.closeCalled && !t.finSent && t.sndOff = t.sndBuf.length &&
          (t.phase = .finWait1 || t.phase = .lastAck || t.phase = .closing) then
        let seq := t.dataSeq + UInt32.ofNat t.sndOff
        let s := t.segment seq t.rcvNxt (flags true false true false false) [] []
        (⟨arm now { t with finSent := true, sndNxt := seq + 1, ackOwed := false }, segs ++ [s]⟩ : Out)
      else ⟨t, segs⟩
    -- A zero window with octets waiting and nothing in flight: the timer
    -- runs for a probe (§3.8.6.1, MUST-35).
    let t := if t.sndOff < t.sndBuf.length && t.flight = 0 then arm now t else t
    if t.ackOwed then ⟨{ t with ackOwed := false, rcvAdv := t.rcvWnd }, segs ++ [t.ackSegment]⟩
    else ⟨{ t with rcvAdv := if segs.isEmpty then t.rcvAdv else t.rcvWnd }, segs⟩

/-! ## A segment arrives (§3.10.7) -/

/-- What an event did to the record: it stays (with what to tell), it goes
back to LISTEN, or it is gone. -/
inductive Fate where
  | stays (t : Tcb)
  | toListen (t : Tcb)
  | gone (t : Tcb) (why : Gone)

/-- The result of an event: the record's fate, the segments it sends, and
what it tells the application. -/
structure Step where
  fate : Fate
  segs : List Segment
  tells : List Tell

def Step.keep (t : Tcb) (segs : List Segment := []) (tells : List Tell := []) : Step :=
  ⟨.stays t, segs, tells⟩

/-- SND.UNA < SEG.ACK =< SND.NXT (§3.10.7.3, §3.10.7.4 fifth check). -/
def ackAcceptable (t : Tcb) (a : UInt32) : Bool := lt32 t.sndUna a && le32 a t.sndNxt

/-- Take an acceptable ACK: drop what it acknowledges from the send buffer,
move SND.UNA, take an RTT measurement if the timed octet is covered
(RFC 6298 §3), grow cwnd (RFC 5681 §3.1), and restart or stop the timer
(RFC 6298 §5.2, §5.3). -/
def takeAck (now : Nat) (a : UInt32) (t : Tcb) : Tcb :=
  let n := (a - t.sndUna).toNat
  let synNow := !t.synAcked
  let n := if t.synAcked then n else n - 1
  let m := min n t.sndOff
  let finNow := t.finSent && n > m
  let acked := n
  let t1 := { t with sndUna := a, synAcked := true, sndBuf := t.sndBuf.drop m, sndOff := t.sndOff - m,
                     finAcked := t.finAcked || finNow, sends := 0 }
  let t2 := match t.timed with
    | some (y, at') => if lt32 y a then measure cfg (now - at') { t1 with timed := none } else t1
    | none => t1
  let smss := effMss cfg t2
  let t3 := if synNow then t2
    else if t2.cwnd < t2.ssthresh then { t2 with cwnd := t2.cwnd + min acked smss }
    else { t2 with cwnd := t2.cwnd + max 1 (smss * smss / max 1 t2.cwnd) }
  let t4 := { t3 with rtxAt := none }
  if flight t4 == 0 then t4 else arm now t4

/-- Update the send window from a segment (§3.10.7.4 fifth check: "If
SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK), set SND.WND
<- SEG.WND, set SND.WL1 <- SEG.SEQ, and set SND.WL2 <- SEG.ACK"). -/
def takeWindow (s : Segment) (t : Tcb) : Tcb :=
  if lt32 t.sndWl1 s.header.seq || (t.sndWl1 == s.header.seq && le32 t.sndWl2 s.header.ack) then
    { t with sndWnd := s.header.window.toNat, sndWl1 := s.header.seq, sndWl2 := s.header.ack }
  else t

/-- The peer's MSS option, else the default (§3.7.1, MUST-15). -/
def peerMss (t : Tcb) (s : Segment) : Nat :=
  match s.mssValues with
  | v :: _ => v
  | [] => defaultSendMss t.version

/-- SYN-SENT (§3.10.7.3). -/
def synSentArrive (now : Nat) (t : Tcb) (s : Segment) : Step :=
  let fl := s.header.flags
  -- First, check the ACK bit.
  if fl.ack && (le32 s.header.ack t.iss || lt32 t.sndNxt s.header.ack) then
    if fl.rst then Step.keep t
    else Step.keep t [resetFor (UInt16.ofNat t.local'.port.val) (UInt16.ofNat t.remote.port.val) s]
  -- Second, check the RST bit.
  else if fl.rst then
    if fl.ack then ⟨.gone t .reset, [], [.report .Aborted]⟩ else Step.keep t
  -- Fourth, check the SYN bit.
  else if fl.syn then
    let t1 := { t with irs := s.header.seq, rcvNxt := s.header.seq + 1, sendMss := peerMss t s,
                       sndWnd := s.header.window.toNat, sndWl1 := s.header.seq, sndWl2 := s.header.ack,
                       ackOwed := true }
    if fl.ack then
      let t2 := takeAck cfg now s.header.ack t1
      Step.keep { t2 with phase := .established, cwnd := initialWindow (effMss cfg t2) } [] [.opened]
    else
      -- Crossing SYNs: enter SYN-RECEIVED and send <SYN,ACK>.
      Step.keep { t1 with phase := .synReceived, synSent := false, ackOwed := false }
  else Step.keep t

/-- The text of an acceptable segment, in the states that take it
(§3.10.7.4 seventh check): the octets from RCV.NXT on, as many as the window
holds, when the segment starts at or before RCV.NXT; a segment that starts
later is dropped and acknowledged. Returns the octets taken and whether the
segment's FIN is now in order. -/
def takeText (t : Tcb) (s : Segment) : Tcb × Nat × Bool :=
  let first := s.firstDataSeq
  if lt32 t.rcvNxt first then (t, 0, false)
  else
    let skip := (t.rcvNxt - first).toNat
    let fresh := s.data.drop skip
    let n := min fresh.length t.rcvWnd
    let t' := { t with rcvBuf := t.rcvBuf ++ fresh.take n, rcvNxt := t.rcvNxt + UInt32.ofNat n }
    (t', n, s.header.flags.fin && n = fresh.length && skip ≤ s.data.length)

/-- The synchronized states and SYN-RECEIVED (§3.10.7.4). -/
def otherArrive (now : Nat) (t : Tcb) (s : Segment) : Step :=
  let fl := s.header.flags
  -- First, check the sequence number.
  if !acceptable t.rcvNxt t.rcvWnd s then
    if fl.rst then Step.keep t
    else
      let t := if t.phase = .timeWait && fl.fin then { t with twAt := some (now + 2 * cfg.mslMs) } else t
      Step.keep { t with ackOwed := true }
  -- Second, check the RST bit (RFC 5961 §3.2).
  else if fl.rst then
    if s.header.seq == t.rcvNxt then
      if t.phase = .synReceived && t.passive then ⟨.toListen t, [], []⟩
      else if t.phase = .synReceived then ⟨.gone t .reset, [], [.report .Aborted]⟩
      else if t.phase = .closing || t.phase = .lastAck || t.phase = .timeWait then ⟨.gone t .reset, [], []⟩
      else ⟨.gone t .reset, [], [.report .Aborted]⟩
    else Step.keep { t with ackOwed := true }
  -- Fourth, check the SYN bit (RFC 5961 §4.2: a challenge ACK).
  else if fl.syn then
    if t.phase = .synReceived && t.passive then ⟨.toListen t, [], []⟩
    else Step.keep { t with ackOwed := true }
  -- Fifth, check the ACK field.
  else if !fl.ack then Step.keep t
  else
    let a := s.header.ack
    let synRcvd := t.phase = .synReceived
    if synRcvd && !ackAcceptable t a then
      Step.keep t [resetFor (UInt16.ofNat t.local'.port.val) (UInt16.ofNat t.remote.port.val) s]
    else
      let (t, opened) :=
        if synRcvd then
          let t1 := takeWindow s (takeAck cfg now a t)
          ({ t1 with phase := .established, cwnd := initialWindow (effMss cfg t1) }, true)
        else (t, false)
      if lt32 t.sndNxt a then Step.keep { t with ackOwed := true }
      else
        let before := t.room
        let t := if ackAcceptable t a then takeAck cfg now a t else t
        let t := takeWindow s t
        let tells : List Tell := (if opened then [.opened] else []) ++
          (if t.room > before then [.writable t.room] else [])
        -- Our FIN acknowledged.
        let finDone := t.finSent && t.finAcked
        if t.phase = .lastAck && finDone then ⟨.gone t (.closed .finished), [], tells⟩
        else
          let t :=
            if t.phase = .finWait1 && finDone then { t with phase := .finWait2 }
            else if t.phase = .closing && finDone then
              { t with phase := .timeWait, twAt := some (now + 2 * cfg.mslMs), rtxAt := none }
            else t
          -- Sixth, the URG bit (§3.8.5, MUST-30..32).
          let (t, tells) :=
            if fl.urg && t.phase.synchronized then
              let up := s.header.seq + UInt32.ofNat s.header.urgent.toNat
              match t.rcvUp with
              | some u => if lt32 u up then ({ t with rcvUp := some up }, tells ++ [Tell.report (.Urgent (u64 (up - t.rcvNxt).toNat))]) else (t, tells)
              | none => ({ t with rcvUp := some up }, tells ++ [Tell.report (.Urgent (u64 (up - t.rcvNxt).toNat))])
            else (t, tells)
          -- Seventh, the segment text; eighth, the FIN bit.
          let takes := t.phase = .established || t.phase = .finWait1 || t.phase = .finWait2
          let (t, n, fin) := if takes then takeText t s else (t, 0, false)
          let t := if s.data.length > 0 || fl.fin then { t with ackOwed := true } else t
          let tells := tells ++ (if n > 0 then [Tell.readable t.rcvBuf.length] else [])
          if fin && !t.peerFin then
            let t := { t with rcvNxt := t.rcvNxt + 1, peerFin := true, ackOwed := true }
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
          else if fl.fin && t.phase = .timeWait then
            Step.keep { t with twAt := some (now + 2 * cfg.mslMs), ackOwed := true } [] tells
          else Step.keep t [] tells

/-- A segment for this record (§3.10.7.3, §3.10.7.4). -/
def arrive (now : Nat) (t : Tcb) (s : Segment) : Step :=
  match t.phase with
  | .synSent => synSentArrive cfg now t s
  | _ => otherArrive cfg now t s

/-! ## The application's calls (§§3.10.2 to 3.10.6) -/

/-- SEND of the `count` octets written in place (§3.10.2). -/
def send (count : Nat) (t : Tcb) : Step :=
  match t.phase with
  | .listen => Step.keep t [] [.refused .RemoteSocketUnspecified]
  | .synSent | .synReceived | .established | .closeWait =>
    if t.closeCalled then Step.keep t [] [.refused .ConnectionClosing]
    else if count > t.written.length then Step.keep t [] [.refused .InsufficientResources]
    else Step.keep { t with sndBuf := t.sndBuf ++ t.written.take count, written := t.written.drop count }
  | _ => Step.keep t [] [.refused .ConnectionClosing]

/-- RECEIVE of `count` octets read in place (§3.10.3): they leave the
receive buffer, which opens the window. -/
def receive (count : Nat) (t : Tcb) : Step :=
  if count > t.rcvBuf.length then Step.keep t [] [.refused .InsufficientResources]
  else
    let t' := { t with rcvBuf := t.rcvBuf.drop count }
    -- A window that was closed and opens is announced (§3.8.6.2.2).
    Step.keep (if t.rcvAdv = 0 && t'.rcvWnd > 0 && t.phase.synchronized then { t' with ackOwed := true } else t')

/-- CLOSE (§3.10.4). -/
def close (t : Tcb) : Step :=
  match t.phase with
  | .listen | .synSent => ⟨.gone t (.closed .userClose), [], []⟩
  | .synReceived | .established => Step.keep { t with closeCalled := true, phase := .finWait1 }
  | .closeWait => Step.keep { t with closeCalled := true, phase := .lastAck }
  | _ => Step.keep t [] [.refused .ConnectionClosing]

/-- ABORT (§3.10.5): a reset in the synchronized states and SYN-RECEIVED,
`<SEQ=SND.NXT><CTL=RST>`, then the record is deleted. -/
def abort (t : Tcb) : Step :=
  let rst := t.segment t.sndNxt 0 (flags false false false true false) [] []
  match t.phase with
  | .listen | .synSent => ⟨.gone t (.closed .abort), [], []⟩
  | .closing | .lastAck | .timeWait => ⟨.gone t (.closed .abort), [], []⟩
  | _ => ⟨.gone t (.closed .abort), [rst], []⟩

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

/-- The retransmission timer expires (RFC 6298 §5.4 to §5.6, RFC 9293
§3.10.8 and §3.8.3, RFC 5681 §3.1 equation (4)): send the front segment
again, back off the timer, and close the connection once R2 is reached;
with a zero window and nothing in flight, send one octet as a probe
(§3.8.6.1). -/
def retransmit (now : Nat) (t : Tcb) : Step × Bool :=
  match front cfg t with
  | some s =>
    let r2 := if t.synAcked then cfg.r2 else cfg.r2Syn
    if t.sends + 1 ≥ r2 then (⟨.gone t (.closed .timeout), [], [.report .ExcessiveRetransmission]⟩, false)
    else
      let smss := effMss cfg t
      let t' := { t with sends := t.sends + 1, timed := none, rtxAt := none,
                         rto := match cfg.rto.cap with | none => 2 * t.rto | some c => min c (2 * t.rto),
                         ssthresh := if t.synAcked then max (t.flight / 2) (2 * smss) else t.ssthresh,
                         cwnd := if t.synAcked then smss else t.cwnd }
      (Step.keep (arm now t') [s] (if t.sends + 1 = cfg.r1 then [.report .ExcessiveRetransmission] else []),
        t.sends + 1 = cfg.r1)
  | none =>
    if t.sndOff < t.sndBuf.length && t.phase.synchronized then
      -- A zero-window probe: the next octet, beyond the window.
      let seq := t.dataSeq + UInt32.ofNat t.sndOff
      let s := t.segment seq t.rcvNxt (flags true false false false true) [] ((t.sndBuf.drop t.sndOff).take 1)
      let t' := { t with sndOff := t.sndOff + 1, sndNxt := seq + 1, rtxAt := none,
                         rto := match cfg.rto.cap with | none => 2 * t.rto | some c => min c (2 * t.rto) }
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

/-- A fresh record. -/
def fresh (phase : Phase) (passive : Bool) (l r : Socket) (iss : UInt32) (recv send : Buffer) : Tcb :=
  { phase, passive, local' := l, remote := r, iss, irs := 0, sndUna := iss, sndNxt := iss,
    sndWnd := 0, sndWl1 := 0, sndWl2 := 0, rcvNxt := 0,
    sendMss := defaultSendMss (if (addrV6 r.address) then .v6 else .v4),
    synSent := false, synAcked := false, sndBuf := [], sndOff := 0, written := [],
    sndCap := send.length, rcvBuf := [], rcvCap := recv.length, bufRecv := recv, bufSend := send,
    closeCalled := false, finSent := false, finAcked := false, ackOwed := false,
    estimate := none, rto := cfg.rto.initial, rtxAt := none, sends := 0, timed := none,
    cwnd := 0, ssthresh := 65535, twAt := none, peerFin := false, rcvUp := none, rcvAdv := 0,
    diffserv := cfg.diffserv, ttl := cfg.ttl }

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
