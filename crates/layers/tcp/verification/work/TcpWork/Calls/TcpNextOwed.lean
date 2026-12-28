import TcpWork.Loops.TcpNextOwedLoop

/-! # Work of `Tcp.next_owed`

At most one round for each place a run can choose, twice the ring's `O` places. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Tcp.next_owed` on a ring of `O` places. -/
def nextOwedWorkOf (O : Nat) : Nat := 2 + 2 * O * (11 + 10 * O)

theorem Tcp.next_owed.work (self : Tcp M Bf Rn Rw Ow) {O : Nat}
    (hO : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok places → places.length ≤ O) :
    Bounded (Tcp.next_owed mem self) (nextOwedWorkOf O) := by
  have rounds := (Tcp.next_owed_loop_rounds_le mem self hO).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right (11 + 10 * O) (Nat.sub_le (2 * O) _)) 1)
  unfold Tcp.next_owed nextOwedWorkOf
  generalize Tcp.next_owed_loop mem self = loopF at rounds ⊢
  bound_done

end fictionet_layer_tcp.Counted
