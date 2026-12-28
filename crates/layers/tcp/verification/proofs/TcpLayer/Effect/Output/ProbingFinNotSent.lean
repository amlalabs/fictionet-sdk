import TcpLayer.Effect.Output.Probing
import TcpLayer.Lemmas.Timers.Waits

/-! # A row that probes its closed window has not sent its FIN

`probing` holds only while text or the FIN waits and nothing is outstanding (SND.MAX = SND.UNA). A FIN
that went lies below SND.MAX, so with nothing outstanding it is acknowledged; then the send buffer is
empty and nothing waits. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- `probing_iff` with the text and the FIN that wait said as `Waits`. -/
theorem probing_iff_waits {row : conn.Conn B E} :
    probing row = true ↔
      row.incarnation.send.window = 0#u64 ∧ row.incarnation.send.max = row.incarnation.send.una ∧
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∧
      TcpLayerTopTimersWaits.Waits row := by
  rw [probing_iff, TcpLayerTopTimersWaits.waitsWith_iff (unsent_val row)]

/-- A row that probes has no FIN sent, given that a sent FIN lies below SND.MAX and that the send
buffer is empty once the FIN is acknowledged. -/
theorem fin_not_sent_of_probing {row : conn.Conn B E} (on : probing row = true)
    (past : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.max.val)
    (acked : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.una.val → row.send_buffer.len.val = 0)
    (next : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) :
    ∀ at' : U64, row.incarnation.send.fin ≠ conn.Fin.Sent at' := by
  intro at' sent
  obtain ⟨-, flat, -, waits⟩ := probing_iff_waits.mp on
  have below : at'.val < row.incarnation.send.una.val := flat ▸ past at' sent
  have empty := acked at' sent below
  simp only [TcpLayerTopTimersWaits.Waits, TcpEffect.finUnsent, sent, empty, decide_eq_true_eq, UScalar.le_equiv] at waits
  omega

end TcpEffect
