import TcpEngineSpec.Invariant

/-!
Two spec invariants a receive core reads (the Fable audit of 2026-11-18,
decision D9), each kept by every event.

`Tcb.Opened`: once the peer's FIN is taken the connection is in CLOSE-WAIT,
CLOSING, LAST-ACK or TIME-WAIT until a flush clears it (RFC 9293 section
3.10.7.4, eighth step: `takeFin` is the only place `peerFin` is set, and it
leaves every readable state). So a readable state has not taken the FIN.

`Tcb.Unacked`: the octets received since the last ACK are at most RCV.NXT,
and none are counted outside the synchronized states. RCV.NXT moves with
every octet `receiveText` counts; every ACK sent and every flush resets the
count (RFC 9293 section 3.8.6.3). With the machine's margin it bounds
`unackedBytes` inside a word.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- RFC 9293 section 3.10.7.4, eighth step: the states a connection is in
once it has taken the peer's FIN. -/
def finTaken : State → Bool
  | .closeWait | .closing | .lastAck | .timeWait => true
  | _ => false

/-- The peer's FIN, once taken, leaves the connection in a state that reads
no more text, until a flush clears it. -/
def Tcb.Opened (t : Tcb) : Prop := t.peerFin = true → finTaken t.state = true

/-- A readable state has not taken the peer's FIN. -/
theorem Tcb.Opened.readable {t : Tcb} (h : t.Opened) : readable t.state = true → t.peerFin = false := by
  intro rd
  cases fin : t.peerFin
  · rfl
  · have taken := h fin
    generalize t.state = s at rd taken
    cases s <;> simp [TcpSpec.readable, finTaken] at rd taken

/-- The octets received since the last ACK are at most RCV.NXT, and none
are counted while the connection holds no sequence space. -/
def Tcb.Unacked (t : Tcb) : Prop :=
  (t.unackedBytes : Int) ≤ t.rcvNext ∧ (holdsSequence t.state = false → t.unackedBytes = 0)

#print axioms Tcb.Opened.readable

end TcpSpec
