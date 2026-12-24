import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceReached

/-! # Which arm of `Tells` a refused UDP send took

One place of `Tells` in the text is an "or": after a refused `udpSend` or `udpRoom` the ledger keeps the
datagram placed before, or gives it up. `DraftAsPlaced` names the arm by the state after the call: the
ledger holds a placed datagram exactly when the entry of the socket does. The native run
(stack/tests/accept_ledger.rs, `refused_after_a_place`): a refused `send_slice` gives the place up, a
refused `send_room` keeps it. With it `told` is one (`Tells.one`, TellsOne.lean).

Nothing here is proved of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- After a refused `udpSend` or `udpRoom`, the ledger holds a placed datagram exactly when the entry
of the socket holds one. -/
def DraftAsPlaced (set : p.Sockets) (told : Program) : ProgramCall → Prop
  | .udpSend h _ _ (.Err _) | .udpRoom h _ _ (.Err _) =>
    ((told.draft h).isSome ↔ ∃ e, UdpNamed set h e ∧ e.pending.len ≠ core.num.Usize.MAX)
  | _ => True

end StackAccept
