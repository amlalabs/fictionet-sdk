import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import TcpLayer.Top.Wake.PutOff

/-! # OPEN: what TCP put off is held, in a stack at rest

NOT PROVED. Maintenance that takes a Link notice and setters that change the socket configuration tell TCP to try again.
A lookup the stack puts off gets a turn before a quiet poll ends, or is made ready for the next poll if the device refused
a frame. A full cache can still make a hop wait without a request on the log, as allowed by `NoRequestYet` when its
conditions hold.

Two known cases remain outside the statement:
* A frame delivered to a transport can advance IP's clock past a route's end without waking TCP to use the new next hop.
* A listed IPv6 router with no cache entry can be denied a lookup when all resolution credits are in use. `Full6` excludes
  listed routers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}
  {c : Inc fictionet_interface_datagrams.IcmpMessage}

/-- In a stack at rest at `t`, the path of a connection that TCP put off is held at `t`. -/
theorem put_off_held (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm)) :
    Held s r False t (connectionPath r nm c) := sorry

end StackAccept
