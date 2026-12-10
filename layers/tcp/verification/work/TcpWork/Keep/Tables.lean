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
  keep_walk
  subst_vars
  rfl

theorem flight.Flight.cancel_retry.keep {E : Type _} {self out : flight.Flight E} {c : Nat}
    (h : (flight.Flight.cancel_retry self).run = ok (out, c)) : out.len.val ≤ self.len.val := by
  unfold flight.Flight.cancel_retry at h
  keep_walk
  subst_vars
  exact Nat.le_refl _

theorem flight.Flight.clear_groups.keep {E : Type _} {self out : flight.Flight E} {c : Nat}
    (h : (flight.Flight.clear_groups self).run = ok (out, c)) : out.len.val ≤ self.len.val := by
  unfold flight.Flight.clear_groups at h
  keep_walk
  subst_vars
  exact Nat.zero_le _

theorem flight.Flight.clear.keep {E : Type _} {self out : flight.Flight E} {c : Nat}
    (h : (flight.Flight.clear self).run = ok (out, c)) : out.len.val ≤ self.len.val := by
  unfold flight.Flight.clear at h
  keep_walk
  all_goals keep_saturate
  all_goals subst_vars
  all_goals simp_all only
  all_goals omega

end fictionet_layer_tcp.Counted
