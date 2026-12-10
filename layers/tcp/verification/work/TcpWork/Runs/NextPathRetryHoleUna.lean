import TcpWork.Loops.OutputNextPathRetryHoleLoop
import TcpWork.Runs.MinMaxRight

/-! # Rounds of `output.next_path_retry_hole_loop` from SND.UNA

`Flight.oversized` asks from `max from una`, and the packet it answers ends
past that (`flight.Flight.oversized_loop_advances`): past SND.UNA too. So
after a round that scans on, the cursor lies past SND.UNA and past the
cursor before, and the walk runs at most `edge - una + 1` rounds whatever
cursor it starts from. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {E : Type _} (i1 : core.convert.AsRef E (Slice assemble.Run))
  (i2 : core.convert.AsMut E (Slice assemble.Run)) (flights : flight.Flight E)
  (sacked : assemble.Runs E) (una edge mss : Std.U64)

theorem flight.Flight.oversized_advances_una («from» : Std.U64) (p : assemble.Run) (c : Nat)
    (h : (flight.Flight.oversized i1 i2 flights «from» una mss).run = ok (some p, c)) :
    una.val < p.end.val := by
  have maxes := seq.max64_ge_right
  have walk := flight.Flight.oversized_loop_advances i1 i2 flights una mss
  unfold flight.Flight.oversized at h
  run_walk h
  bound_sat
  scalar_tac

theorem output.next_path_retry_hole_loop_rounds_le_una (R : Nat)
    (oversizedWork : ∀ cursor, Bounded (flight.Flight.oversized i1 i2 flights cursor una mss) R)
    (cursor : Std.U64) (scanning : Bool) (found : Option (Std.U64 × Std.U64)) :
    Bounded (output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss cursor scanning
        found)
      ((edge.val - una.val + 1) * (4 + R + seq.min64.cost + 2 * sacked.len.val)) := by
  suffices h : ∀ k (m : Nat) (cursor : Std.U64) (scanning : Bool)
      (found : Option (Std.U64 × Std.U64)), edge.val - m = k → (m ≤ cursor.val ∨ m ≤ una.val) →
      Bounded (output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss cursor scanning
        found) ((k + 1) * (4 + R + seq.min64.cost + 2 * sacked.len.val)) from
    h _ una.val cursor scanning found rfl (Or.inr (Nat.le_refl _))
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m cursor scanning found hk hm
  have advances := fun cursor => flight.Flight.oversized_advances i1 i2 flights cursor una mss
  have advancesUna := fun cursor =>
    flight.Flight.oversized_advances_una i1 i2 flights una mss cursor
  have stop := output.next_path_retry_hole_loop_stopped i1 i2 flights sacked una edge mss
  have next : ∀ (c : Std.U64) f, cursor.val < c.val → una.val < c.val →
      Bounded (output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss c
        (decide (c < edge)) f) (k * (4 + R + seq.min64.cost + 2 * sacked.len.val)) := by
    intro c f past pastUna
    by_cases below : c < edge
    · simp only [below, decide_true]
      exact (ih (edge.val - c.val) (by scalar_tac) c.val c true f rfl
        (Or.inl (Nat.le_refl _))).mono (Nat.mul_le_mul_right _ (by scalar_tac))
    · simp only [below, decide_false]
      exact (stop c f).mono (Nat.zero_le _)
  clear ih
  rw [Nat.add_mul, Nat.one_mul, output.next_path_retry_hole_loop]
  -- The calls the round makes go by `next` and `stop`, not by the loop's
  -- bound from the cursor (`next_path_retry_hole_loop_rounds_le`).
  revert next stop
  generalize output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss = L
  intro next stop
  bound_done

end

end fictionet_layer_tcp.Counted
