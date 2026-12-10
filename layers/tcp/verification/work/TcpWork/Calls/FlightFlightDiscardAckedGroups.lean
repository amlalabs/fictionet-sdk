import TcpWork.Loops.FlightFlightDiscardAckedGroupsLoop
import FictionetLayerTcpCounted.flight_PacketRun_unpack

/-! # The work of `flight.Flight.discard_acked_groups`

The acknowledged groups at the head dropped: at most the flight's `len`
rounds. The flight it leaves has no more groups than it had. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.discard_acked_groups.work {E : Type _}
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) :
    Bounded (flight.Flight.discard_acked_groups coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self una)
      (3 + flight.Flight.clear_groups.cost + self.len.val * 3) := by
  have loop := flight.Flight.discard_acked_groups_loop_rounds_le
  unfold flight.Flight.discard_acked_groups
  bound_done

/-- The loop leaves at most the groups it was given. -/
theorem flight.Flight.discard_acked_groups_loop_len (i : Std.Usize) (una : Std.U64)
    (groups : Slice assemble.Run) (i1 i2 : Std.Usize) :
    ∀ r c, (flight.Flight.discard_acked_groups_loop i i1 i2 una groups).run = ok (r, c) →
      r.2.val ≤ i2.val := by
  generalize hk : i2.val = k
  induction k using Nat.strong_induction_on generalizing i1 i2 with
  | _ k ih =>
  intro r c h
  rw [flight.Flight.discard_acked_groups_loop] at h
  run_walk h
  all_goals first
    | (obtain ⟨rfl, -⟩ := Counted.run_pure_ok h; (try simp only); omega)
    | ((try bound_saturate); have := ih _ (by scalar_tac) _ _ rfl _ _ h; scalar_tac)

/-- `discard_acked_groups` leaves at most the groups it was given. -/
theorem flight.Flight.discard_acked_groups_len {E : Type _}
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) :
    ∀ f c, (flight.Flight.discard_acked_groups coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self una).run = ok (f, c) → f.len.val ≤ self.len.val := by
  intro f c h
  unfold flight.Flight.discard_acked_groups at h
  run_walk h
  all_goals first
    | (obtain ⟨rfl, -⟩ := Counted.run_pure_ok h; (try simp only); omega)
    | (unfold flight.Flight.clear_groups at h; run_walk h
       all_goals (obtain ⟨rfl, -⟩ := Counted.run_pure_ok h; simp))
    | (obtain ⟨rfl, -⟩ := Counted.run_pure_ok h
       have := flight.Flight.discard_acked_groups_loop_len _ _ _ _ _ _ _
         ‹(flight.Flight.discard_acked_groups_loop _ _ _ _ _).run = ok _›
       simp only at this ⊢; omega)

end fictionet_layer_tcp.Counted
