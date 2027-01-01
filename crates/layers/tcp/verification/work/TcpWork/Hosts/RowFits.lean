import FictionetLayerTcpCounted.memory_row_fits

/-! # Work of `memory.row_fits`

One step, the storage of two rings and the check of both lengths (`memory.lengths_fit`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B : Type _} {E : Type _}

theorem memory.row_fits.work (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    Bounded (memory.row_fits coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row)
      (3 + memory.lengths_fit.cost) := by
  unfold memory.row_fits
  bound_done

end fictionet_layer_tcp.Counted
