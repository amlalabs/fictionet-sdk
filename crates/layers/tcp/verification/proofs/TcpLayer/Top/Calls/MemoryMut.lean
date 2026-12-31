import FictionetLayerTcp.Groups.Tcp_memory_mut

/-! # What `Tcp::memory_mut` lends

The rows, for the storage to make or to give memory. The host goes on with the rows it gets back, and nothing else in it
changes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

theorem memory_mut_eq {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) :
    Tcp.memory_mut mem s = ok (s.rows, fun rows => { s with rows }) := rfl

end TcpTop
