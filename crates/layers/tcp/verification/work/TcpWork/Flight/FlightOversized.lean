import TcpWork.Loops.FlightFlightFirstAfterLoop
import TcpWork.Loops.FlightFlightOversizedLoop

/-! # Work of `flight.Flight.first_after` and `flight.Flight.oversized`

`first_after` searches the flight's `len` groups (at most
`log2 len + 1` rounds); `oversized` then walks the groups from the one found
(at most `len` rounds). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.first_after.work {E : Type _}
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (position : Std.U64) :
    Bounded (flight.Flight.first_after coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
      self position) (1 + (Nat.log2 self.len.val + 1) * 5) := by
  unfold flight.Flight.first_after
  have h := flight.Flight.first_after_loop_rounds_le coreconvertAsRefESliceRunInst
    coreconvertAsMutESliceRunInst self.arena self.capacity self.head self.len self.tail
    self.retry_at self.retry_end self.pending_packet_end self.fin_packet_len self.fin_resent
    self.retry_fin position 0#usize self.len
  have h0 : (0#usize).val = 0 := by simp
  rw [h0, Nat.sub_zero] at h
  refine Bounded.mono (K := 1 + (Nat.log2 self.len.val + 1) * 5) ?_ (by omega)
  exact Bounded.bind_tick h

theorem flight.Flight.oversized.work {E : Type _}
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) («from» : Std.U64) (una : Std.U64) (mss : Std.U64) :
    Bounded (flight.Flight.oversized coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
      self «from» una mss) (3 + (Nat.log2 self.len.val + 1) * 5 + self.len.val * 10) := by
  unfold flight.Flight.oversized
  bound_done

/-- A search takes few rounds next to a walk of the groups. -/
theorem flight.search_le_walk (n : Nat) : 5 * Nat.log2 n ≤ n + 8 := by
  have power : ∀ k, 5 * (k + 3) ≤ 2 ^ (k + 3) + 8 := fun k => by
    induction k with
    | zero => decide
    | succ k known => rw [show k + 1 + 3 = k + 3 + 1 from rfl, Nat.pow_succ]; omega
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · decide
  · have reached := Nat.log2_self_le (Nat.ne_of_gt positive)
    generalize Nat.log2 n = k at reached ⊢
    match k, reached with
    | 0, reached | 1, reached | 2, reached => omega
    | k + 3, reached => exact (power k).trans (Nat.add_le_add_right reached 8)

end fictionet_layer_tcp.Counted
