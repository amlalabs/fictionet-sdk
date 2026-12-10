import FictionetLayerTcpCounted.assemble_Runs_clear
import FictionetLayerTcpCounted.flight_Flight_cancel_retry
import FictionetLayerTcpCounted.flight_Flight_clear_groups
import TcpWork.Keep.Shrinks

/-! # A run table cleared, a flight cleared or its retry cancelled

`assemble.Runs.clear` empties the table; `flight.Flight.clear_groups` and
`flight.Flight.clear` empty the flight; `flight.Flight.cancel_retry` keeps its
length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.clear.keep {E : Type _} {i3 : core.convert.AsRef E (Slice assemble.Run)}
    {i4 : core.convert.AsMut E (Slice assemble.Run)} {self out : assemble.Runs E} {c : Nat}
    (h : (assemble.Runs.clear i3 i4 self).run = ok (out, c)) : out.len.val = 0 := by
  unfold assemble.Runs.clear at h
  run_walk h
  obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  first | simp | scalar_tac

theorem flight.Flight.cancel_retry.keep {E : Type _} {self out : flight.Flight E} {c : Nat}
    (h : (flight.Flight.cancel_retry self).run = ok (out, c)) : out.len.val ≤ self.len.val := by
  unfold flight.Flight.cancel_retry at h
  run_walk h
  obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  exact Nat.le_refl _

theorem flight.Flight.clear_groups.keep {E : Type _} {self out : flight.Flight E} {c : Nat}
    (h : (flight.Flight.clear_groups self).run = ok (out, c)) : out.len.val ≤ self.len.val := by
  unfold flight.Flight.clear_groups at h
  run_walk h
  obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  first | simp | scalar_tac

theorem flight.Flight.clear.keep {E : Type _} {self out : flight.Flight E} {c : Nat}
    (h : (flight.Flight.clear self).run = ok (out, c)) : out.len.val ≤ self.len.val := by
  unfold flight.Flight.clear at h
  run_walk h
  all_goals obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  all_goals keep_saturate
  all_goals simp only at *
  all_goals omega

end fictionet_layer_tcp.Counted
