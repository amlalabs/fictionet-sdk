import TcpWork.Loops.FlightShiftGroupsLoop0
import TcpWork.Loops.FlightShiftGroupsLoop1

/-! # Work of `flight.shift_groups`

One of its two loops, one round a group from `after1` to `len` (`3` steps a
round). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.shift_groups.work (groups : Slice assemble.Run)
    (head capacity len after1 count removed : Std.Usize) :
    Bounded (flight.shift_groups groups head capacity len after1 count removed)
      (1 + 3 * len.val) := by
  unfold flight.shift_groups
  bound_done

end fictionet_layer_tcp.Counted
