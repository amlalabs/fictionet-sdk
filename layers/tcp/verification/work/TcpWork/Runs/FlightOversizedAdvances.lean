import FictionetLayerTcpCounted.flight_Flight_group
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.flight_Flight_oversized_loop

/-! # `flight.Flight.oversized` answers a packet ending past where it starts

Every packet `Flight.oversized` answers ends past `from`: past the cursor
`max from una`, by the guard `end <= cursor` that stops the walk before it,
or by the next packet's end, which lies past that packet's end. This is what
moves `output.next_path_retry_hole_loop` forward. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem seq.min64_le (a b r : Std.U64) (c : Nat) (h : (seq.min64 a b).run = ok (r, c)) :
    r.val ≤ a.val := by
  unfold seq.min64 at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    scalar_tac

theorem seq.max64_ge (a b r : Std.U64) (c : Nat) (h : (seq.max64 a b).run = ok (r, c)) :
    a.val ≤ r.val := by
  unfold seq.max64 at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    scalar_tac

theorem saturating_sub_val (a b x : Std.U64)
    (h : Std.lift (core.num.U64.saturating_sub a b) = ok x) :
    x.val = a.val - b.val := by
  simp only [Std.lift, ok.injEq] at h
  subst h
  have hb : a.val - b.val < 2 ^ 64 := by scalar_tac
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt hb

section
variable {E : Type _} (i1 : core.convert.AsRef E (Slice assemble.Run))
  (i2 : core.convert.AsMut E (Slice assemble.Run)) (self : flight.Flight E)

theorem flight.Flight.oversized_loop_advances (una mss cursor : Std.U64) :
    ∀ (offset : Std.Usize) (p : assemble.Run) (c : Nat),
      (flight.Flight.oversized_loop i1 i2 self una mss cursor offset).run = ok (some p, c) →
      cursor.val < p.end.val := by
  intro offset
  generalize hk : self.len.val - offset.val = k
  induction k using Nat.strong_induction_on generalizing offset with
  | _ k ih =>
  intro p c h
  have mins := seq.min64_le
  have sat := saturating_sub_val
  rw [flight.Flight.oversized_loop] at h
  run_walk h
  all_goals
    first
    | (obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
       simp at he
       done)
    | (bound_sat
       exact ih _ (by scalar_tac) _ rfl _ _ h)
    | (obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
       simp only [Option.some.injEq] at he
       subst he
       bound_sat
       dsimp only
       scalar_tac)

theorem flight.Flight.oversized_advances («from» una mss : Std.U64) (p : assemble.Run) (c : Nat)
    (h : (flight.Flight.oversized i1 i2 self «from» una mss).run = ok (some p, c)) :
    «from».val < p.end.val := by
  have maxes := seq.max64_ge
  have walk := flight.Flight.oversized_loop_advances i1 i2 self una mss
  unfold flight.Flight.oversized at h
  run_walk h
  bound_sat
  scalar_tac

end

end fictionet_layer_tcp.Counted
