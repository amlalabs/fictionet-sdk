import TcpWork.Loops.TcpFileLoop
import TcpLayer.Effect.Tcp.Constants

/-! # The work of `Tcp.file`

The `FLOW_WAYS` ways of one bucket. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.file.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» bucket : Std.Usize) :
    Bounded (Tcp.file memoryMemoryInst self «at» bucket) (1 + 4 * (1 + Tcp.flow_holds.cost)) := by
  have hW : (FLOW_WAYS).val = 4 := by simp [FLOW_WAYS_eq]
  unfold Tcp.file
  bound_done

end fictionet_layer_tcp.Counted
