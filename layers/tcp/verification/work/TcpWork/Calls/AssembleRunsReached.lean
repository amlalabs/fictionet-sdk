import TcpWork.Calls.AssembleReached
import TcpWork.Explore.Tactic

/-! # Work of `assemble.Runs.reached`, and what it keeps

The table's rows (one callback) and `assemble.reached` on its `len` runs;
the table holds no more runs after. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.reached.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (next : Std.U64) :
    Bounded (assemble.Runs.reached i1 i2 self next) (4 + self.len.val * 2) := by
  unfold assemble.Runs.reached
  bound_done

theorem assemble.Runs.reached.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (next : Std.U64)
    (out : Std.U64 × assemble.Runs E) (c : Nat)
    (h : (assemble.Runs.reached i1 i2 self next).run = ok (out, c)) :
    RunsGrows self out.2 0 := by
  unfold assemble.Runs.reached at h
  explore_keep h

end fictionet_layer_tcp.Counted
