import FictionetLayerTcpCounted.memory_Layout
import TcpWork.Loops.MemoryBuffersFitLoop
import TcpWork.Calls.OutputShiftFor
import FictionetLayerTcpCounted.memory_buffers_fit_loop

/-! # The work of `memory.buffers_fit`

The row count read and one scan of the `n` rows, each checked against the
layout (`memory.row_fits`, two `output.shift_for`s). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem memory.buffers_fit.work {B : Type _} {E : Type _} {R : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (fictionet_corelayerRowsRConnInst : fictionet_core.layer.Rows R (conn.Conn B E)) (rows : R)
    (layout : memory.Layout) {n : Std.Usize}
    (hc : fictionet_corelayerRowsRConnInst.count rows = ok n) :
    Bounded (memory.buffers_fit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst fictionet_corelayerRowsRConnInst
      rows layout)
      (2 + n.val * (3 + 2 * ring.Ring.capacity.cost + memory.MAX_HALF.cost + 2 * 15 +
        2 * assemble.Runs.capacity.cost)) := by
  have hS := output.shift_for.work
  unfold memory.buffers_fit
  bound_done

end fictionet_layer_tcp.Counted
