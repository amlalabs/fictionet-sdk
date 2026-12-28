import TcpLayer.Effect.Tcp.TakeOwed

/-! # `Tcp::take_owed` keeps the row table -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Taking an owed reply off the queue keeps the row table. -/
theorem take_owed_rows (s : Tcp M Bf Rn Rw Ow) {owed : Owed} {s2 : Tcp M Bf Rn Rw Ow}
    (htake : Tcp.take_owed mem s = ok (owed, s2)) : s2.rows = s.rows := by
  obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape htake
  rfl

end TcpLayerTopTimersBurst
