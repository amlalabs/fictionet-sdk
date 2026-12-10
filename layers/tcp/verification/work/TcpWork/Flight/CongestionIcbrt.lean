import TcpWork.Loops.CongestionIcbrtLoop

/-! # Work of `congestion.icbrt`

The bisection starts on `[0, 2642246)`, below `2 ^ 22`: at most `22`
rounds, and the entry's step. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem congestion.icbrt.work (n : Std.U64) : Bounded (congestion.icbrt n) 23 := by
  unfold congestion.icbrt
  refine Bounded.mono (K := 1 + 22) ?_ (by omega)
  exact Bounded.bind_tick (congestion.icbrt_loop_rounds_pow n 22 0#u64 2642246#u64 (by simp))

end fictionet_layer_tcp.Counted
