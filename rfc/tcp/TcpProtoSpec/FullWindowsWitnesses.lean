import TcpProtoSpec.Satisfiable
import TcpProtoSpec.TcpAuditR3Witnesses.Core

/-! # Witnesses for two full windows

Both receive windows are closed and each side has sent one octet as a window
probe, which the other refused. The peer's next empty ACK therefore has
SEG.SEQ = RCV.NXT + 1: its ACK field is used (RFC 9293 §3.10.7.4, the
zero-window allowance), the segment is not acceptable, and a reply is owed.
The peer is in the same state and answers that reply, so two endpoints that
always reply go on without end.

Before, each such ACK was answered: `ActionOk` refuses the log that calls the
reply owed within 500 ms of the last, and `AckCountOk` the one that sends it
though it was withheld. Now the first is answered, and the next only 500 ms
after it. -/

namespace TcpProtoSpec.FullWindowsWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

/-- The TCP layer's pacing of 500 ms. -/
private def paced : LocalConfig := { exWireConfig with invalidAckPaceMs := some 500 }

/-- Our probe of one octet is out. -/
private def probed : List Event :=
  [.sent openSyn, .received peerSynAck, .sent synAckAck, .sent (mkTx 50 1001 5001 fAck (data := [7]))]

/-- A segment at RCV.NXT + `past` taken into a closed window, its ACK field
used; `withheld` when it gets no reply. -/
private def arrival (t : Nat) (past : UInt32) (withheld : Bool) (data : Bytes := []) : Rx :=
  let x := mkRx t (5001 + past) 1001 fAck 5001 (data := data) (window := 0)
    (verdict := .outsideWindow) (inWindow := false)
  { x with d := { x.d with rcvWnd := 0, throttled := withheld } }

/-- Our empty ACK, offering a closed window. -/
private def emptyAck (t : Nat) : Tx := mkTx t 1002 5001 fAck (window := 0)

/-- The first of the peer's ACKs, answered. -/
private def answeredOnce : List Event :=
  probed ++ [.received (arrival 100 1 false), .sent (emptyAck 101)]

/-- The first is answered, and must be. -/
theorem first_reply_owed :
    ActionOk net paced agreed probed (arrival 100 1 false) ∧
    demandedReply agreed probed (arrival 100 1 false) = some (.ack 5001) ∧
    ¬ ActionOk net paced agreed probed (arrival 100 1 true) := by
  decide +kernel

/-- The next one within 500 ms gets none. -/
theorem next_reply_withheld :
    ActionOk net paced agreed answeredOnce (arrival 102 1 true) ∧
    demandedReply agreed answeredOnce (arrival 102 1 true) = none ∧
    AckCountOk agreed (answeredOnce ++ [.received (arrival 102 1 true)]) :=
  ⟨by decide +kernel, by decide +kernel, Satisfiable.ackCountOk_of_bounded _ _ (by decide +kernel)⟩

/-- The old behavior: a reply to each. Called owed, or sent though it was
withheld, the log is refused. -/
theorem reply_to_each_rejected :
    ¬ ActionOk net paced agreed answeredOnce (arrival 102 1 false) ∧
    ¬ AckCountOk agreed
      (answeredOnce ++ [.received (arrival 102 1 true), .sent (emptyAck 103)]) := by
  refine ⟨by decide +kernel, fun ok => ?_⟩
  have last := ok.2 (answeredOnce ++ [.received (arrival 102 1 true)], .sent (emptyAck 103)) (by
    rw [show answeredOnce ++ [.received (arrival 102 1 true), .sent (emptyAck 103)] =
      (answeredOnce ++ [.received (arrival 102 1 true)]) ++ [.sent (emptyAck 103)] from rfl,
      Progress.withPrefix_append]
    simp)
  revert last
  decide +kernel

/-- 500 ms after the first reply the next is owed again. -/
theorem reply_owed_again_after_500_ms :
    ActionOk net paced agreed answeredOnce (arrival 600 1 false) ∧
    ¬ ActionOk net paced agreed answeredOnce (arrival 600 1 true) := by
  decide +kernel

/-- A segment with text, a window probe, is answered every time, whatever
the pacing withholds from others. -/
theorem probe_always_answered (withheld : Bool) :
    demandedReply agreed answeredOnce (arrival 102 0 withheld [9]) = some (.ack 5001) := by
  cases withheld <;> decide +kernel

/-- Without the pacing every reply is owed, as the RFC has it. -/
theorem unpaced_reply_owed :
    ActionOk net exWireConfig agreed answeredOnce (arrival 102 1 false) ∧
    ¬ ActionOk net exWireConfig agreed answeredOnce (arrival 102 1 true) := by
  decide +kernel

end TcpProtoSpec.FullWindowsWitnesses
