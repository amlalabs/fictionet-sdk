import TcpProtoSpec.HandshakeRun
import TcpProtoSpec.OfferedWindowSteps

/-! # The receive window of a Linux host

The numbers are those `TCP_INFO` gives for a Linux host with a receive buffer of 524288 octets. Linux 7.0 accepts a
connection: its SYN,ACK can offer at most 65535 octets, its RCV.WND is 261932 then, and its first ACK after three octets
offers 261936, scaled by 2^3. Linux 7.3 opens one to a peer that does no window scaling: its RCV.WND is 261340 when its
first ACK has gone, which offers 65535, and each octet it takes makes it one less. -/

namespace TcpProtoSpec.OfferedWindowWitnesses

open TcpProtoSpec TcpProtoSpec.Satisfiable

def scaled : Agreed := { agreed with rcvShift := 3, sndShift := 3 }

def syn : Rx := rx 1 (wire rp lp 5000 0 2 65535 [3, 3, 3, 0] []) [.windowScale 3] 0

def synAck : Tx := tx 2 (wire lp rp 1000 5001 18 65535 [3, 3, 3, 0] []) [.windowScale 3]

def text : Rx := rx 3 (wire rp lp 5001 1001 24 8192 [] [97, 98, 99]) [] 5001

def ack : Tx := tx 4 (wire lp rp 1001 5004 16 32742 [] []) []

/-- Its window is accepted before its first ACK and after it. -/
theorem linux_accepted : RcvWndOffered 524288 scaled [.received syn, .sent synAck] 5001 261932 ∧
    RcvWndOffered 524288 scaled [.received syn, .sent synAck, .received text, .sent ack] 5004 261936 := by decide +kernel

/-- Once its ACK has gone, one octet more than that ACK offered is refused, and so is the widest window of the scale. -/
theorem wider_refused :
    ¬ RcvWndOffered 524288 scaled [.received syn, .sent synAck, .received text, .sent ack] 5004 261937 ∧
    ¬ RcvWndOffered 524288 scaled [.received syn, .sent synAck, .received text, .sent ack] 5004 (65535 * 2 ^ 3) := by
  decide +kernel

def openSyn : Tx := tx 1 (wire lp rp 1000 0 2 64240 [3, 3, 3, 0] []) [.windowScale 3]

/-- The peer's SYN,ACK has no Window Scale. -/
def plainSynAck : Rx := rx 2 (wire rp lp 5000 1001 18 64240 [] []) [] 0

def openAck : Tx := tx 3 (wire lp rp 1001 5001 16 65535 [] []) []

/-- The log when the peer's three octets have come and gone to the program. -/
def unscaled : List Event := [.sent openSyn, .received plainSynAck, .sent openAck, .received text, .sent { ack with t := 5 }]

theorem linux_unscaled_accepted : RcvWndUnscaled 524288 agreed (unscaled.take 3) 261340 ∧
    RcvWndUnscaled 524288 agreed unscaled 261337 := by decide +kernel

/-- Without the clause on the scale it would not be: no segment offered it. -/
theorem linux_unscaled_not_offered : ¬ RcvWndOffered 524288 agreed (unscaled.take 3) 5001 261340 := by decide +kernel

/-- The edge does not move past the buffer, and a connection with a scale has no such window. -/
theorem past_the_buffer_refused : ¬ RcvWndUnscaled 524288 agreed unscaled (524288 - 2) ∧
    ¬ RcvWndUnscaled 524288 scaled [.received syn, .sent synAck, .received text, .sent ack] 1 := by decide +kernel

/-- A stack that opens its window again later, as after 2^32 octets, when RCV.NXT is back at the peer's first octet: once
the first 524288 octets have come the clause refuses it, whatever comes after them. -/
theorem opened_again_refused (p q : List Event) (passed : 524288 ≤ (peerOctets agreed p).length) :
    ¬ RcvWndUnscaled 524288 agreed (p ++ q) 261340 := fun held => absurd (held.used_up passed) (by decide)

end TcpProtoSpec.OfferedWindowWitnesses
