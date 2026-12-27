import StackProofs.Top.Glue.ClockedSockets

/-! # A socket set already at the clock

Moving the TCP table's clock to the time it already shows leaves the socket set as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE B G C O UE U P Rows Addr : Type}

/-- The socket set with only its TCP table's clock moved, to `now`. -/
abbrev tableClocked (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now : U64) :
    sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
  { ss with tcp := { ss.tcp with now } }

/-- When TCP already has these microseconds, a clock move changes the table's clock alone. -/
theorem clockedSockets_fine (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) {now micros : U64}
    (fine : ss.tcp.host.micros = micros) : clockedSockets ss now micros = tableClocked ss now := by
  subst fine
  rfl

/-- A set whose TCP clocks already read `now` and `micros` is its own clocked set. -/
theorem clockedSockets_self (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) {now micros : U64}
    (at_ : ss.tcp.now = now)
    (fine : ss.tcp.host.micros = micros) : clockedSockets ss now micros = ss := by
  subst at_ fine
  rfl

#print axioms clockedSockets_fine
#print axioms clockedSockets_self

end StackGlue.Poll
