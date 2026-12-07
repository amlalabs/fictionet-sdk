import FictionetLayerTcp.Groups.Tcp_connect_conflicts_loop

/-! Read one iteration of `Tcp.connect_conflicts_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.connect_conflicts_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (skip : Std.Usize) (ends : conn.Ends) (count : Std.Usize) (i : Std.Usize) :
    fictionet_layer_tcp.Tcp.connect_conflicts_loop memoryMemoryInst t skip ends count i =
      ((do
      if i < count
      then
        if i != skip
        then
          let o ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              t i
          match o with
          | none =>
            let i1 ← i + 1#usize
            Tcp.connect_conflicts_loop memoryMemoryInst t skip ends count i1
          | some row =>
            let b ←
              match row.incarnation.state with
              | conn.State.Closed => ok true
              | conn.State.Listen => ok true
              | conn.State.SynSent => ok false
              | conn.State.SynReceived => ok false
              | conn.State.Established => ok false
              | conn.State.FinWait1 => ok false
              | conn.State.FinWait2 => ok false
              | conn.State.CloseWait => ok false
              | conn.State.Closing => ok false
              | conn.State.LastAck => ok false
              | conn.State.TimeWait => ok false
            let b1 ← same_ends row.incarnation.ends ends
            if (¬ b) && b1
            then ok true
            else
              let i1 ← i + 1#usize
              Tcp.connect_conflicts_loop memoryMemoryInst t skip ends count i1
        else
          let i1 ← i + 1#usize
          Tcp.connect_conflicts_loop memoryMemoryInst t skip ends count i1
      else ok false
      ) : Result Bool) := fictionet_layer_tcp.Tcp.connect_conflicts_loop.eq_def memoryMemoryInst t skip ends count i

end TcpEffect
