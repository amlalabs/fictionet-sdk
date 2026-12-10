import FictionetLayerTcpCounted.Tcp_owed_matches_ends_loop
import TcpWork.Loops.TcpOwedMatchesEndsLoop

/-! # The work of `Tcp.owed_matches_ends`

The owed ring read and one scan of its entries, at most its `O` places. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.owed_matches_ends.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends)
    {O : Nat}
    (hO : ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok p →
      p.length ≤ O) :
    Bounded (Tcp.owed_matches_ends memoryMemoryInst self ends)
      (2 + O * (1 + same_ends.cost + after.cost)) := by
  unfold Tcp.owed_matches_ends
  bound_walk_split
  bound_prep
  all_goals (try simp only [Slice.len_val] at *)
  all_goals (try (have := hO _ ‹_›; scalar_tac))
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
