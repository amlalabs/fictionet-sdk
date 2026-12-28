import TcpLayer.Effect.User.SendWrittenUrgent

/-! # A SEND into an open window leaves the idle timer alone

Only a row that probes a closed window arms its idle timer again when text is held (`takesOver`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem plainRow_open {B E : Type} {row : conn.Conn B E} (opened : row.incarnation.send.window ≠ 0#u64)
    (count : Usize) (held : ring.Ring B) :
    plainRow row count held = { row with owes := sendOwes row count, send_buffer := held } := by
  simp [plainRow, takesOver, probing, opened]

end TcpEffect
