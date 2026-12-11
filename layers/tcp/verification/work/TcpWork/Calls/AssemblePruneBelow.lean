import TcpWork.Loops.AssemblePruneBelowLoop
import TcpWork.Runs.Add
import TcpWork.Runs.AddLen

/-! # Work of `assemble.prune_below`

The runs below the ACK counted (one round a run) and removed (one step a
run); the table keeps at most its `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.prune_below.work (rows : Slice assemble.Run) (len : Std.Usize) (ack : Std.U64) :
    Bounded (assemble.prune_below rows len ack) (2 + len.val * 2) := by
  unfold assemble.prune_below
  bound_done

theorem assemble.prune_below.keeps (rows : Slice assemble.Run) (len : Std.Usize) (ack : Std.U64)
    (out : (Std.Usize × Std.U64) × (Slice assemble.Run)) (c : Nat)
    (h : (assemble.prune_below rows len ack).run = ok (out, c)) :
    out.1.1.val ≤ len.val := by
  have removed := assemble.remove_len
  unfold assemble.prune_below at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

end fictionet_layer_tcp.Counted
