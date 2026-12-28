import TcpProtoSpec.TcpAuditR3Witnesses.Helpers
import TcpProtoSpec.Core.Checks

/-! # An old ACK after a CLOSE in SYN-RECEIVED: witnesses

RFC 9293 §3.10.4 sends the FIN of a CLOSE in SYN-RECEIVED before our SYN is acknowledged. With
`boundAckByAcknowledged` an ACK that does not cover our SYN is then not acceptable, so its text is
not taken: the peer's end of this connection has had our SYN. -/

namespace TcpProtoSpec.OldAckAfterCloseWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

/-- Our SYN crosses the peer's and is not acknowledged; the application closes. -/
def closed : List Event :=
  [.sent (mkTx 0 1000 0 fSyn), .received (mkRx 5 5000 0 fSyn 0), .sent (mkTx 5 1000 5001 fSynAck),
    .sent (mkTx 6 1001 5001 fAckFin)]

/-- What the ACK check does with SEG.ACK = `ack` after the first `n` events. -/
def answer (bound : Bool) (n : Nat) (ack : UInt32) : RxAction :=
  let p := closed.take n
  let cfg := { exWireConfig with boundAckByAcknowledged := bound }
  ackAction true (phase agreed p == .synReceived) (ackCheckUna cfg agreed p) (sndState agreed p).nxt
    (ackReach cfg agreed p) ack

/-- In FIN-WAIT-1 the ACK of an earlier connection is answered with an ACK, and its text dropped.
So is the ACK of our SYN's own number, 1000, which does not cover the SYN. Without the bound both are
processed. ACKs of the SYN and of the FIN are processed. -/
theorem after_the_fin : answer true 4 999 = .replyAck ∧ answer false 4 999 = .process ∧
    answer true 4 1000 = .replyAck ∧ answer false 4 1000 = .process ∧
    answer true 4 1001 = .process ∧ answer true 4 1002 = .process := by
  decide +kernel

/-- In SYN-RECEIVED nothing changes: an ACK that does not cover our SYN gets a reset. -/
theorem before_the_fin : answer true 3 999 = .replyRst ∧ answer true 3 1000 = .replyRst ∧
    answer true 3 1001 = .process := by decide +kernel

end TcpProtoSpec.OldAckAfterCloseWitnesses
