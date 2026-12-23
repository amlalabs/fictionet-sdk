import StackProofs.Top.Glue.ClockedSockets

/-! # A socket set already at the clock

Moving the TCP table's clock to the time it already shows leaves the socket set as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE B G C O UE U P Rows Addr : Type}

/-- A set whose TCP clock already reads `now` is its own clocked set. -/
theorem clockedSockets_self (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) {now : U64}
    (at_ : ss.tcp.now = now) : clockedSockets ss now = ss := by
  subst at_
  rfl

#print axioms clockedSockets_self

end StackGlue.Poll
