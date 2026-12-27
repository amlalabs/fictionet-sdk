import FictionetLayerTcpCounted.output_shift_for_loop
import TcpWork.Loops.OutputShiftForLoop

/-! # The work of `output.shift_for`

One step and at most 14 shifts tried. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.shift_for.work (capacity : Std.Usize) :
    Bounded (output.shift_for capacity) 15 := by
  unfold output.shift_for
  bound_done

end fictionet_layer_tcp.Counted
