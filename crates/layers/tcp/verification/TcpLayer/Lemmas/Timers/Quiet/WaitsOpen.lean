import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Timers.Waits

/-! # What waits past SND.NXT waits on an open connection (`WaitsOpen`)

A pull starts the persist timer of a row whose text or FIN waits (`resume_wait`). Its planner then finds
something to do, since the connection is open: before that the SYN is not acknowledged, a listener and TIME-WAIT
have nothing left to send, and a closed row that owes no reset is not planned. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersWaits (Waits)

set_option autoImplicit false

namespace TcpLayerTopTimersQuiet

variable {B E : Type}

/-- See the file's head. -/
structure WaitsOpen (row : conn.Conn B E) : Prop where
  closed : row.incarnation.state = .Closed → RowReadyOrDeferred row → row.reset ≠ .None
  opened : row.incarnation.state ≠ .Closed → row.incarnation.send.iss.val < row.incarnation.send.una.val →
    Waits row →
    row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .CloseWait ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck

/-- An empty send buffer and no FIN to send: nothing waits. -/
theorem not_waits {row : conn.Conn B E} (empty : row.send_buffer.len = 0#usize)
    (fin : TcpEffect.finUnsent row = false) : ¬ Waits row := by
  rintro (text | unsent)
  · rw [empty] at text
    exact absurd text (by simp)
  · exact Bool.noConfusion (fin.symm.trans unsent)

theorem WaitsOpen.of_idle {row : conn.Conn B E} (live : row.incarnation.state ≠ .Closed) (idle : ¬ Waits row) :
    WaitsOpen row :=
  ⟨fun closed => absurd closed live, fun _ _ waits => absurd waits idle⟩

/-- A row `close_row` closed owes only its reset, and the layer below put nothing of it off. -/
theorem waitsOpen_closedRow (row : conn.Conn B E) (reopen : conn.ReopenState) :
    WaitsOpen { TcpLayerTopCloseSpec.closedRow row with reopen := reopen } where
  closed _ ready none := by
    rcases ready with owes | put_off
    · change TcpLayerTopCloseSpec.resetOwes row.reset = true at owes
      change row.reset = .None at none
      rw [none] at owes
      cases owes
    · exact put_off (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw row.cold_mask).1
  opened live := absurd rfl live

theorem WaitsOpen.of_four {row : conn.Conn B E} (four : HasFourTuple row.incarnation.state)
    (syn : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived →
      row.incarnation.send.una = row.incarnation.send.iss)
    (timeWait : row.incarnation.state = .TimeWait → ¬ Waits row) : WaitsOpen row where
  closed closed := by rw [closed] at four; exact four.elim
  opened _ past waits := by
    cases state : row.incarnation.state with
    | Closed | Listen => rw [state] at four; exact four.elim
    | SynSent => rw [syn (.inl state)] at past; exact absurd past (Nat.lt_irrefl _)
    | SynReceived => rw [syn (.inr state)] at past; exact absurd past (Nat.lt_irrefl _)
    | TimeWait => exact absurd waits (timeWait state)
    | _ => simp

end TcpLayerTopTimersQuiet
