import TcpWork.Loops.OutputFindRunCoveringLoop

/-! # Work of `output.find_run_covering`

One step, then the binary search over `[0, len)`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.find_run_covering.work (rows : Slice assemble.Run) (len : Std.Usize)
    (pos : Std.U64) :
    Bounded (output.find_run_covering rows len pos) (2 + Nat.log2 len.val) := by
  have search : Bounded (output.find_run_covering_loop rows pos 0#usize len)
      (Nat.log2 len.val + 1) := by
    have h := output.find_run_covering_loop_rounds_le rows pos 0#usize len
    simpa using h
  unfold output.find_run_covering
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub search
    · intro x c h
      bound_done
    · omega
  · omega

end fictionet_layer_tcp.Counted
