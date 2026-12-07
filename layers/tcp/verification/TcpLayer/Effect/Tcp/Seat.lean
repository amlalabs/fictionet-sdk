import FictionetLayerTcp.Groups.Tcp_seat

/-! # `Tcp::seat`, the one place proofs read it

`Tcp.seat_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.Tcp.seat`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::seat` as the translation writes it. -/
theorem Tcp.seat_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) (row : conn.Conn Clause0_Buffer Clause0_Runs) :
    fictionet_layer_tcp.Tcp.seat memoryMemoryInst self «at» row =
      ((do
      let i ←
        ring.Ring.capacity memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst row.recv_buffer
      let i1 ← memory.MAX_HALF
      let i2 ←
        ring.Ring.capacity memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer
      if (i > i1) || (i2 > i1)
      then ok (core.result.Result.Err row, self)
      else
        let row1 ←
          conn.Conn.reset_closed_in_place
            memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
            memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
        let (r, t) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.place
            self.rows «at» row1
        ok (r, { self with rows := t })
      ) : Result ((core.result.Result Unit (conn.Conn Clause0_Buffer Clause0_Runs)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
