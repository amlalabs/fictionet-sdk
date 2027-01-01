import StackProofs.Acceptance.HeldBack.Chosen

/-! # Logs of one connection, written by hand as steps

The host 10.0.0.1 opens a connection to 10.0.0.2. Its initial sequence number is 1000, and that of the peer is 5000. A `Move` says
what happened, and leaves out what is always so here: the ports, a window of 65,535 octets, an MSS of 1460 on a SYN, no other
option, and nothing held back. `logOf` is the log in the form that TCP's rules read.

These logs are examples for the specification. They are no runs of our code. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses
open TcpProtoSpec.Satisfiable (wire tx rx lp rp mss1460)

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (Msg)

/-- The flags of a segment are given as the octet on the wire: 2 is SYN, 16 ACK, 18 both, 24 ACK and PSH, 64 ECE, 128 CWR. -/
def isSyn (flags : Nat) : Bool := (Flags.ofNat flags).syn

/-- A segment of the host. It has `room` octets free in its receive buffer. -/
def goesTx (t : Nat) (seq ack : UInt32) (flags : Nat) (data : Bytes) (ect : Bool) (room : Nat) : Tx :=
  let opts := if isSyn flags then (mss1460, [TcpOption.mss 1460]) else ([], [])
  let base := tx t (wire lp rp seq ack flags room opts.1 data) opts.2
  { base with ect, loc := { base.loc with rcvWnd := room } }

/-- A segment of the peer, which comes when the host awaits `rcvNxt`. -/
def comesRx (t : Nat) (seq ack : UInt32) (flags window : Nat) (data : Bytes) (rcvNxt : UInt32) (room : Nat) : Rx :=
  let opts := if isSyn flags then (mss1460, [TcpOption.mss 1460]) else ([], [])
  let base := rx t (wire rp lp seq ack flags window opts.1 data) opts.2 rcvNxt
  { base with d := { base.d with rcvWnd := room, activeOpen := isSyn flags } }

inductive Move where
  /-- The program opens the connection. -/
  | opens (t : Nat)
  /-- A segment goes. -/
  | goes (t : Nat) (seq ack : UInt32) (flags : Nat) (data : Bytes := []) (ect : Bool := false) (room : Nat := 65535)
  /-- A segment comes. -/
  | comes (t : Nat) (seq ack : UInt32) (flags : Nat) (window : Nat := 65535) (data : Bytes := []) (rcvNxt : UInt32 := 5001)
      (room : Nat := 65535)
  /-- The program gives data to send. -/
  | gives (t : Nat) (data : Bytes)
  /-- The program sets R2, the time without an answer after which the connection ends. -/
  | endsAfter (t ms : Nat)
  /-- A round trip was measured. -/
  | rtt (t ms : Nat)
  /-- The congestion window is set. -/
  | window (t : Nat) (c : CongestionVars)
  /-- The congestion window was reduced, and the next new segment says so with CWR. -/
  | reduced (t : Nat)
  /-- The retransmission timer runs out. -/
  | expired (t : Nat)
  /-- The timer of the window probes runs out. -/
  | probeDue (t : Nat)
  /-- The layer below puts a segment off. -/
  | putOff (t : Nat) (seq : UInt32) (syn : Bool)
  /-- IP is told that the way may be dead. -/
  | advice (t : Nat)
  /-- The program is told that R1 was reached. -/
  | reported (t : Nat)

def Move.entry : Move → Entry Msg
  | opens t => .user t (.openActive (some addr1) false none)
  | goes t seq ack flags data ect room => .sent (goesTx t seq ack flags data ect room) sendMore1
  | comes t seq ack flags w data nxt room => .received (comesRx t seq ack flags w data nxt room) recvMore1
  | gives t data => .user t (.send data false true)
  | endsAfter t ms => .user t (.setR2 (some (.elapsed ms)))
  | rtt t ms => .rtt t ms
  | window t c => .congestion t c
  | reduced t => .wire (.cwndReduced t)
  | expired t => .timerExpired t
  | probeDue t => .probeExpired t
  | putOff t seq syn => .lowerDeferred t seq syn
  | advice t => .negativeAdvice t
  | reported t => .report t .excessiveRetransmission

def logOf (steps : List Move) : List (Entry Msg) := steps.map Move.entry

/-- The program opens the connection, and the handshake is done at 11. The peer offers `window` octets. -/
def opening (window : Nat := 65535) : List Move :=
  [.opens 1, .goes 1 1000 0 2, .comes 10 5000 1001 18 window, .rtt 10 9,
    .window 10 { cwnd := 4380, ssthresh := 65535, smss := 1460 }, .goes 11 1001 5001 16]

/-- Its first two segments. -/
def syn : Tx := goesTx 1 1000 0 2 [] false 65535
def synAck : Rx := comesRx 10 5000 1001 18 65535 [] 5001 65535

section
variable {t : Nat} {seq ack : UInt32} {flags w room : Nat} {data : Bytes} {ect : Bool} {nxt : UInt32}

/-! ## Each segment is of the one connection -/

theorem wire_ports {opts : Bytes} : (parseHeader (wire lp rp seq ack flags w opts data)).srcPort = lp ∧
    (parseHeader (wire lp rp seq ack flags w opts data)).dstPort = rp := by
  simp [parseHeader, wire, be16At, byteAt, beBytes, List.range_succ, lp, rp]

theorem wire_ports' {opts : Bytes} : (parseHeader (wire rp lp seq ack flags w opts data)).srcPort = rp ∧
    (parseHeader (wire rp lp seq ack flags w opts data)).dstPort = lp := by
  simp [parseHeader, wire, be16At, byteAt, beBytes, List.range_succ, lp, rp]

theorem goes_ports : (goesTx t seq ack flags data ect room).seg.header.srcPort = lp ∧
    (goesTx t seq ack flags data ect room).seg.header.dstPort = rp := by
  unfold goesTx; cases isSyn flags <;> exact wire_ports

theorem comes_ports : (comesRx t seq ack flags w data nxt room).seg.header.srcPort = rp ∧
    (comesRx t seq ack flags w data nxt room).seg.header.dstPort = lp := by
  unfold comesRx; cases isSyn flags <;> exact wire_ports'
end

end StackAccept.Written
