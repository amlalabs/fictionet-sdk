import TcpWork.Loops.AssembleReachedLoop
import TcpWork.Runs.Add
import TcpWork.Runs.AddLen

/-! # What `assemble.reached` keeps of the table

The runs the receive edge reaches removed: the table keeps at most its `len`
runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.reached.keeps (rows : Slice assemble.Run) (len : Std.Usize) (next : Std.U64)
    (out : (Std.U64 × Std.Usize) × (Slice assemble.Run)) (c : Nat)
    (h : (assemble.reached rows len next).run = ok (out, c)) :
    out.1.2.val ≤ len.val := by
  have removed := assemble.remove_len
  unfold assemble.reached at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

end fictionet_layer_tcp.Counted
