import TcpWork.Loops.AssemblePruneBelowLoop
import TcpWork.Runs.Add
import TcpWork.Runs.AddLen

/-! # What `assemble.prune_below` keeps of the table

The runs below the ACK removed: the table keeps at most its `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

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
