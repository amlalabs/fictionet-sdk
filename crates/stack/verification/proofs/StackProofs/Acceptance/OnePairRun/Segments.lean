import TcpProtoSpec.PeerLog

/-! # The segments of one run of two hosts of this stack

Two hosts on bare IP, 10.0.0.1 and 10.0.0.2, each with 2048 octets of room to receive. The first dials port 80 of the second and sends
"a" before its first poll. The segment with "a" is lost. After a second the first host sends it again, the second reads "a" and sends
"b", and the first reads "b". The octets here are those that the hosts gave their devices, each written down once: what came is what was
sent. `decoded` reads each by the rules of RFC 9293. -/

open TcpProtoSpec TcpProtoSpec.Satisfiable TcpProtoSpec.HandshakeRun

set_option autoImplicit false

namespace StackAccept.OnePair

def synOctets : Bytes :=
  [230, 223, 0, 80, 39, 226, 104, 15, 0, 0, 0, 0, 128, 2, 8, 0, 223, 243, 0, 0, 2, 4, 5, 180, 3, 3, 0, 4, 2, 0, 0, 0]

def synAckOctets : Bytes :=
  [0, 80, 230, 223, 62, 124, 134, 222, 39, 226, 104, 16, 128, 18, 8, 0, 26, 136, 0, 0, 2, 4, 5, 180, 3, 3, 0, 4, 2, 0, 0, 0]

/-- "a", lost the first time. The second time the host gave its device the same octets. -/
def aOctets : Bytes := [230, 223, 0, 80, 39, 226, 104, 16, 62, 124, 134, 223, 80, 24, 8, 0, 246, 74, 0, 0, 97]

/-- "b", with the ACK of "a". -/
def bOctets : Bytes := [0, 80, 230, 223, 62, 124, 134, 223, 39, 226, 104, 17, 80, 24, 7, 255, 245, 74, 0, 0, 98]

/-- The ACK of "b". -/
def ackOctets : Bytes := [230, 223, 0, 80, 39, 226, 104, 17, 62, 124, 134, 224, 80, 16, 7, 255, 87, 83, 0, 0]

def synOptions : List TcpOption := [.mss 1460, .windowScale 0, .sackPermitted]

theorem decoded : decode exNet synOctets = .ok (segOf synOctets synOptions) ∧ decode peerNet synAckOctets = .ok (segOf synAckOctets synOptions) ∧
    decode exNet aOctets = .ok (segOf aOctets []) ∧ decode peerNet bOctets = .ok (segOf bOctets []) ∧
    decode exNet ackOctets = .ok (segOf ackOctets []) := by decide +kernel

/-- Sent at `t` ms with room for `room` octets. -/
def sent (t room : Nat) (octets : Bytes) (options : List TcpOption) : Tx :=
  { t, bytes := octets, seg := segOf octets options, ect := false, loc := { loc with rcvWnd := room } }

/-- Taken at `t` ms, when `next` was the number expected next and there was room for `room` octets. -/
def came (t room : Nat) (octets : Bytes) (options : List TcpOption) (next : UInt32) (dials : Bool := false) : Rx :=
  { t, bytes := octets, arrival := { segment := segOf octets options }
    d := { rcvNxt := next, rcvWnd := room, inWindow := true, tsVal := none, invalidate := false, verdict := .accept, action := .process,
           ceHonored := false, activeOpen := dials } }

/-- What the two agreed: an MSS of 1460, shifts of zero and no timestamps. -/
def agreed : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

/-- A host whose SYN at time 0 has the number `iss`. The run shows only that number; the clock and the keyed function behind it
(RFC 6528) are chosen here to give it. -/
def config (iss secret : Nat) : LocalConfig :=
  { initialPathLimit := 1500, mmsR := 1500, rcvBuff := 2048, rcvShiftWanted := 0, clock := { ticks := fun t => t, offset := 0 }
    isnClock := fun t => t / 4 + iss, isnOffset := exWireOffset secret, rfc5961Rst := true, rfc5961Syn := true, rfc5961Ack := true
    maxSndWndCap := none }

theorem config_keyed (iss : Nat) : IsnKeyedOk (config iss) := isnKeyedOk_exWireOffset (config iss 0)

end StackAccept.OnePair
