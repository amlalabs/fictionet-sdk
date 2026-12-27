import FictionetLayerTcp.Groups.Tcp_set_micros

/-! # `Tcp::set_micros`, the one place TCP's proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::set_micros` writes the microseconds and nothing else. -/
theorem Tcp.set_micros_eq {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (micros : Std.U64) :
    fictionet_layer_tcp.Tcp.set_micros mem s micros = ok { s with micros } := by
  unfold fictionet_layer_tcp.Tcp.set_micros; rfl

end TcpEffect
