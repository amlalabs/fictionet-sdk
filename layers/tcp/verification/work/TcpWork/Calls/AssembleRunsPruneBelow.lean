import TcpWork.Calls.AssemblePruneBelow
import TcpWork.Explore.Basic

/-! # Work of `assemble.Runs.prune_below`, and what it keeps

The table's rows (one callback) and `assemble.prune_below` on its `len`
runs; the table holds no more runs after. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.prune_below.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (ack : Std.U64) :
    Bounded (assemble.Runs.prune_below i1 i2 self ack) (4 + self.len.val * 2) := by
  unfold assemble.Runs.prune_below
  bound_done

theorem assemble.Runs.prune_below.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (ack : Std.U64)
    (out : assemble.Runs E) (c : Nat)
    (h : (assemble.Runs.prune_below i1 i2 self ack).run = ok (out, c)) :
    RunsGrows self out 0 := by
  have pruned := assemble.prune_below_len
  unfold RunsGrows
  unfold assemble.Runs.prune_below at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

end fictionet_layer_tcp.Counted
