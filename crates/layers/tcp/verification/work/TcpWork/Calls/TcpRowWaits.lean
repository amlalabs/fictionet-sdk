import TcpWork.Loops.TcpRowWaitsLoop

/-! # The work of `Tcp.row_waits`

The row read and one scan of the replies owed, on a ring of `O` places. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Tcp.row_waits` on a ring of `O` places. -/
def rowWaitsWorkOf (O : Nat) : Nat := 3 + 12 * O

theorem Tcp.row_waits.work (self : Tcp M Bf Rn Rw Ow) («at» : Std.Usize) {O : Nat}
    (hO : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok places → places.length ≤ O) :
    Bounded (Tcp.row_waits mem self «at») (rowWaitsWorkOf O) := by
  have rounds : ∀ row nth, Bounded _ (12 * O) := fun row nth => (Tcp.row_waits_loop_rounds_le mem self row nth hO).mono
    ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (by rw [Nat.mul_right_comm]; rfl))
  unfold Tcp.row_waits rowWaitsWorkOf
  generalize Tcp.row_waits_loop mem = loopF at rounds ⊢
  bound_done

end fictionet_layer_tcp.Counted
