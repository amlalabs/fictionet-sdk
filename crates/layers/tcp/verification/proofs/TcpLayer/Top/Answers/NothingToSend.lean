import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Tcp.ArriveRowWithMtu

/-! # A row with nothing to send starts no timer

The persist timer starts only for octets or a FIN that must wait. A row whose send buffer is empty and whose FIN,
if it has one, has gone out stays as it is. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerAnswers

variable {B E : Type}

/-- No FIN of the row waits to go out: there is none, or it was sent below SND.NXT. -/
def FinSent (row : conn.Conn B E) : Prop :=
  row.incarnation.send.fin ≠ .Queued ∧
    ∀ at_, row.incarnation.send.fin = .Sent at_ → at_ < row.incarnation.send.next

theorem FinSent.of_none {row : conn.Conn B E} (none_ : row.incarnation.send.fin = .None) : FinSent row := by
  unfold FinSent
  rw [none_]
  exact ⟨nofun, nofun⟩

theorem FinSent.of_sent {row : conn.Conn B E} {at_ : U64} (sent : row.incarnation.send.fin = .Sent at_)
    (past : at_ < row.incarnation.send.next) : FinSent row := by
  unfold FinSent
  rw [sent]
  exact ⟨nofun, fun _ same => by cases same; exact past⟩

private theorem FinSent.unsent {row : conn.Conn B E} (sent : FinSent row) : TcpEffect.finUnsent row = false := by
  unfold TcpEffect.finUnsent
  split
  · rfl
  · rename_i queued; exact absurd queued sent.1
  · rename_i at_ here; exact decide_eq_false (not_le_of_gt (sent.2 at_ here))

/-- As the row the arrivals leave. -/
theorem no_wait_row {row : conn.Conn B E} (text : row.send_buffer.len = 0#usize) (fin : FinSent row) :
    TcpEffect.waitedRow row = row :=
  TcpEffect.waitedRow_idle text fin.unsent

/-- As the answer to a segment that leaves such a row. -/
theorem no_wait_answer {A : Type} {handled : Result (A × conn.Conn B E)} {answer : A} {row : conn.Conn B E}
    (run : handled = ok (answer, row)) (text : row.send_buffer.len = 0#usize) (fin : FinSent row) :
    TcpEffect.thenWaits handled = ok (answer, row) := by
  rw [run, TcpEffect.thenWaits_ok, no_wait_row text fin]

/-- As the row an ACK leaves that starts no wait in a closed window. -/
theorem no_wait_taken {una ack : U64} {row taken : conn.Conn B E}
    (still : ¬ TcpEffect.WindowClosed una ack row taken)
    (text : taken.send_buffer.len = 0#usize) (fin : FinSent taken) :
    TcpEffect.waitedRow (TcpEffect.closedSince una ack row taken) = taken := by
  rw [TcpEffect.closedSince_of_not still, no_wait_row text fin]

#print axioms no_wait_row
#print axioms no_wait_answer
#print axioms no_wait_taken

end TcpLayerAnswers
