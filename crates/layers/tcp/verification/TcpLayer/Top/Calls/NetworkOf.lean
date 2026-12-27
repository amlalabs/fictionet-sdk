import TcpLayer.Effect.Tcp.NetworkOf

/-! # The ends of a connection between two addresses of one family -/

open Aeneas Aeneas.Std Result fictionet_core

set_option autoImplicit false

namespace TcpTop

theorem network_of_v4 (source destination : Std.Array U8 4#usize) :
    fictionet_layer_tcp.network_of (.V4 source) (.V4 destination) =
      ok (some (.V4 (core.num.U32.from_be_bytes source) (core.num.U32.from_be_bytes destination))) := by
  simp only [TcpEffect.network_of_eq, lift, bind_ok]

theorem network_of_v6 (source destination : Std.Array U8 16#usize) :
    fictionet_layer_tcp.network_of (.V6 source) (.V6 destination) =
      ok (some (.V6 (core.num.U128.from_be_bytes source) (core.num.U128.from_be_bytes destination))) := by
  simp only [TcpEffect.network_of_eq, lift, bind_ok]

end TcpTop
