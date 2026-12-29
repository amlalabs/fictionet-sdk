import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollTurnTrace

/-! Compose the two transport traces in the order chosen by the concrete turn. -/
open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Point" => EgressPoint lm R MB D TM UM TE UE B G C O U P Rows Addr

def EgressPoint.related (p : Point) : Prop :=
  Related p.concrete.ifaceState p.concrete.sockets p.control p.joined

end StackGlue.Poll
