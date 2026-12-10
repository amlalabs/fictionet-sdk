import FictionetLayerTcpCounted.memory_Layout

/-! # Work of `memory.row_fits`

One step, two ring capacities, `MAX_HALF`, two `output.shift_for`s and two run
capacities. `output.shift_for`'s work enters as a bound `S` for every
capacity. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B : Type _} {E : Type _}

theorem memory.row_fits.work (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (layout : memory.Layout) (S : Nat)
    (shiftWork : ∀ capacity, Bounded (output.shift_for capacity) S) :
    Bounded (memory.row_fits coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row layout)
      (1 + 2 * ring.Ring.capacity.cost + memory.MAX_HALF.cost + 2 * S +
        2 * assemble.Runs.capacity.cost) := by
  unfold memory.row_fits
  bound_done

end fictionet_layer_tcp.Counted
