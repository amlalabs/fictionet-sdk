import FictionetLayerTcp.Groups.flight_Flight_is_short
import FictionetLayerTcp.Groups.flight_Flight_more_runs
import Library

/-! # `Flight::is_short` and `Flight::more_runs`, the one place proofs read them -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {E : Type _}

/-- Whether fewer than five places are free. -/
theorem flight_is_short_eq {f : flight.Flight E} (fits : f.len.val ≤ f.capacity.val) :
    flight.Flight.is_short f = ok (decide (f.capacity.val - f.len.val < 5)) := by
  obtain ⟨free, hfree, vfree⟩ := Library.sub_ok f.capacity f.len fits
  simp only [flight.Flight.is_short, hfree, bind_ok, flight.MOST_ADDED, ← vfree]
  rfl

/-- The size of the next table is one answer: `None` when the table has the places of `most` runs, or else the
runs of twice as many places, and `most` where that is more. -/
theorem flight_more_runs_total (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (f : flight.Flight E) (most : Usize) :
    ∃ runs, flight.Flight.more_runs eR eM f most = ok runs ∧
      (runs = none ∧ most.val / 2 ≤ f.capacity.val ∨ f.capacity.val < most.val / 2 ∧
        ∃ size, runs = some size ∧ size.val = if most.val / 4 < f.capacity.val then most.val else 4 * f.capacity.val) := by
  obtain ⟨half, hhalf, vhalf⟩ := UScalar.div_spec (x := most) (y := 2#usize) (by decide)
  obtain ⟨quarter, hquarter, vquarter⟩ := UScalar.div_spec (x := most) (y := 4#usize) (by decide)
  have vhalf : half.val = most.val / 2 := by simpa using vhalf
  have vquarter : quarter.val = most.val / 4 := by simpa using vquarter
  simp only [flight.Flight.more_runs, hhalf, hquarter, bind_ok, ← vhalf, ← vquarter]
  split
  · next large => exact ⟨_, rfl, .inl ⟨rfl, large⟩⟩
  · next small =>
    have small : f.capacity.val < half.val := Nat.lt_of_not_le small
    split
    · next near => exact ⟨_, rfl, .inr ⟨small, _, rfl, (ite_eq_left near).symm⟩⟩
    · next far =>
      have : f.capacity.val ≤ quarter.val := Nat.le_of_not_lt far
      obtain ⟨runs, hruns, vruns⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := 4#usize) (y := f.capacity) (by scalar_tac))
      exact ⟨_, by rw [hruns, bind_ok], .inr ⟨small, _, rfl, by
        rw [ite_eq_right (Nat.not_lt.mpr this)]; simpa using vruns⟩⟩

end TcpEffect
