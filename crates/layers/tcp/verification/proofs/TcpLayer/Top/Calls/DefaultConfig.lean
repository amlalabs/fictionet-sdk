import FictionetLayerTcp

/-! # The limits `net` gives TCP by default -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopStart

/-- `net`'s default TCP limits: 1 connection, 4 places for owed resets. -/
def defaultConfig : memory.Config :=
  { connections := 1#usize
    resets := 4#usize }

end TcpLayerTopStart
