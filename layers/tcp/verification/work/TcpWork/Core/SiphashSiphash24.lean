import TcpWork.Core.SiphashSiphash24Loop0
import TcpWork.Core.SiphashSiphash24Loop1

/-! # Work of `siphash.siphash24`

A fixed number of steps and two walks over the message: its eight-octet
blocks, then its last octets. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_core.Counted

theorem siphash.siphash24.work (k0 k1 : Std.U64) (message : Slice Std.U8) :
    Bounded (siphash.siphash24 k0 k1 message)
      (siphash.init.cost + siphash.compress.cost + siphash.finalize.cost + 1 +
        (message.length + 1) * siphash.siphash24_loop0.body.cost +
        (message.length + 1) * siphash.siphash24_loop1.body.cost) := by
  unfold siphash.siphash24
  bound_walk
  bound_prep
  all_goals keep_arith
  all_goals scalar_tac

end fictionet_core.Counted
