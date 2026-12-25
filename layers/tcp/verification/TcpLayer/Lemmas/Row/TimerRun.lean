import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Lemmas.Scoreboard.LostEdge

/-! # What the retransmission timer sent again, and where it goes on -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The position `pos` lies in the run. -/
def InRun (run : assemble.Run) (pos : Nat) : Prop :=
  run.start.val ≤ pos ∧ pos < run.end.val

instance (run : assemble.Run) (pos : Nat) : Decidable (InRun run pos) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem not_inRun_empty (pos : Nat) : ¬ InRun assemble.Run.EMPTY pos :=
  fun h => Nat.not_lt_zero pos (by simpa [InRun, assemble.Run.EMPTY] using h.2)

end TcpLayerTopInv

/-- In timeout recovery nothing is owed again, or the first octet is, which goes into a closed window from
SND.UNA; past the SYN the segments sent again end at or below SND.NXT; and SND.NXT, while below SND.MAX, is at
most one octet past SND.UNA or the end of what the timer sent again. -/
def TcpLayerTopTimersTickRtoOk.TimerResendCursor {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.congestion.recovery = .Timeout →
    (row.resend = .No ∨ (row.resend = .First ∧ row.send.next = row.send.una ∧ row.send.una ≠ row.send.iss)) ∧
    (row.send.una ≠ row.send.iss → row.send_cold.rxt.val ≤ row.send.next.val) ∧
    (row.send.next.val < row.send.max.val →
      row.send.next.val ≤ max (row.send.una.val + 1) row.send_cold.timer_resent.end.val)
