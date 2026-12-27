import LayerRfc.Items
import RfcFormTcpCalls

/-! # What became of each unit that a layer handed down -/

open Machines.Calls TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- Every unit handed down has one answer of its own. It went down with its octets, or it is a request, and
the refusal of the layer below stands right behind it. A refusal stands nowhere else. -/
def Answered {Bl Ab Rq Ur Rd Rf Q A N : Type} : List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop
  | .down (.request _) :: .unsent _ :: later => Answered later
  | .down (.request _) :: _ | .unsent _ :: _ => False
  | _ :: later => Answered later
  | [] => True

def isRequest {R F : Type} : Item R F → Bool
  | .request _ => true
  | _ => false

/-- IP's answer to a segment that it does not send. -/
def isRefusal {Message : Type} : CallsBelow Message → Bool
  | .sendError _ | .sizeRefusal _ => true
  | _ => false

end StackAccept
