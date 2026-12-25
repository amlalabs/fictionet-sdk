import TcpLayer.Effect.Output.FinUnsent
import TcpLayer.Inv.TopInv.OfFrame

/-! # A row with SND.NXT back at SND.UNA has something to send -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

/-- With SND.NXT back at SND.UNA and octets outstanding the row has something to send: the SYN, text or the FIN. -/
theorem unsent_at_una {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (buffered : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (back : row.send.next = row.send.una) (flight : row.send.una.val < row.send.max.val) :
    TcpEffect.finUnsent row = true ∨ row.send.next = row.send.iss ∨
      (0 < row.send_buffer.len.val - (row.send.next.val - row.send.una.val) ∧ row.send.next = row.send.una) := by
  by_cases syn : row.send.una = row.send.iss
  · exact .inr (.inl (back.trans syn))
  have past : row.send.una.val ≠ row.send.iss.val := fun same => syn (UScalar.eq_of_val_eq same)
  by_cases text : 0 < row.send_buffer.len.val
  · exact .inr (.inr ⟨by rw [back]; omega, back⟩)
  refine .inl ?_
  unfold textStart at buffered
  unfold TcpEffect.finUnsent
  dsimp only [conn.Conn.send, conn.Conn.send_buffer] at *
  split at buffered
  · rename_i place fin
    rw [fin]
    split at buffered
    · exact decide_eq_true (by rw [back]; assumption)
    · omega
  · omega

end TcpLayerLetGo
