import TcpWork.Loops.TcpOwedGoFirstLoop

/-! # The work of `Tcp.owed_go_first`

One scan of the replies owed, on a ring of `O` places. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem Tcp.owed_go_first.work (self : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) {O : Nat}
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O) :
    Bounded (Tcp.owed_go_first mem self ends) (2 + 8 * O) := by
  have rounds : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      Bounded (Tcp.owed_go_first_loop self.owed_start self.owed_len ends places (Slice.len places) 0#usize) (8 * O) := by
    intro places back lent
    refine (Tcp.owed_go_first_loop_rounds_le _ _ _ places _ _ (Slice.len_val _)).mono ?_
    have inside := hO places back lent
    rw [Slice.len_val, show 1 + place_after.cost + same_ends.cost = 4 from rfl]
    omega
  unfold Tcp.owed_go_first
  generalize Tcp.owed_go_first_loop = loopF at rounds ⊢
  bound_done

end fictionet_layer_tcp.Counted
