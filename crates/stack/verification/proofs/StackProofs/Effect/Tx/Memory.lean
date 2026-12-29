import RfcFormIpCalls.Memory
import FictionetLayerIp.Groups.routes_ROUTES

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackEffect.Tx

/-- IP's memory instance as the stack holds it. -/
abbrev ipMem (im : IpMemory) :=
  im.mem

end StackEffect.Tx
