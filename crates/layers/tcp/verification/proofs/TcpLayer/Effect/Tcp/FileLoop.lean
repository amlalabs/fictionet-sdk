import FictionetLayerTcp.Groups.Tcp_flow_holds
import FictionetLayerTcp.Groups.Tcp_file_loop

/-! One unfolding of the filing loop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.file_loop_eq {M B E R O : Type}
    (mem : memory.Memory M B E R O) (s : Tcp M B E R O)
    (at_ bucket free way : Usize) :
    fictionet_layer_tcp.Tcp.file_loop mem s at_ bucket free way = (do
      if way < FLOW_WAYS then
        let a ← Array.index_usize s.flows bucket
        let i ← Array.index_usize a way
        let named ← lift (UScalar.cast .Usize i)
        if named = at_ then ok s
        else
          let free1 ← if free = FLOW_WAYS then do
            let b ← fictionet_layer_tcp.Tcp.flow_holds mem s named bucket
            if b then ok free else ok way
          else ok free
          let way1 ← way + 1#usize
          fictionet_layer_tcp.Tcp.file_loop mem s at_ bucket free1 way1
      else if free < FLOW_WAYS then
        let (a, back) ← Array.index_mut_usize s.flows bucket
        let i ← lift (UScalar.cast .U16 at_)
        let a1 ← Array.update a free i
        ok { s with flows := back a1 }
      else ok s) := by
  rw [fictionet_layer_tcp.Tcp.file_loop.eq_def]

end TcpEffect
