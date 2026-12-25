import FictionetLayerTcp.Groups.Tcp_prepared_is_row

/-! # `Tcp::prepared_is_row`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::prepared_is_row` is true exactly when `prepare` chose a row's segment. -/
theorem Tcp.prepared_is_row_spec {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) :
    ∃ row, fictionet_layer_tcp.Tcp.prepared_is_row mem s = ok row ∧
      (row = true ↔ ∃ i, s.prepared = .Row i) := by
  unfold fictionet_layer_tcp.Tcp.prepared_is_row
  cases s.prepared <;> simp

end TcpEffect
