import StackProofs.Top.Glue.LoopQuietRow
import StackProofs.Top.Glue.PollUdpRefusalTold

/-! # UDP owes no refusal where the egress loop first has nothing more to send

The rounds before it pull each refusal for its socket before they stop with nothing more to send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem LoopQuiet.told {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : time.Instant} {start mid : p.State}
    (run : LoopQuiet p isIp now udpEmpty tcpIdle start mid) (told : start.sockets.udp.udp.send_error = none) :
    mid.sockets.udp.udp.send_error = none := by
  induction run with
  | here _ turns _ => exact (rounds_told turns.ran told).resolve_right nofun
  | later _ _ _ pulled _ ih => exact ih (pull_phase_told pulled)

#print axioms LoopQuiet.told

end StackGlue.Poll
