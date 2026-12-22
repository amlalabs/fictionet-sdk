import FictionetLayerTcp

/-! # The configuration `net` gives TCP by default -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopStart

/-- `net`'s default TCP configuration: 1 connection, receive and send buffers of 8192 octets,
8 runs in each table, 4 places for owed resets. -/
def defaultConfig : memory.Config :=
  { connections := 1#usize
    receive_bytes := 8192#usize
    send_bytes := 8192#usize
    runs := 8#usize
    early_runs := 8#usize
    resets := 4#usize }

end TcpLayerTopStart
