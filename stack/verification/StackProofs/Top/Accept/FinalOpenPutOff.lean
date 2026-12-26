import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.PutOffAtRest
import TcpLayer.Top.Wake.PutOff

/-! # OPEN: what TCP put off is held, in a stack at rest

NOT PROVED. A connection over IPv4 that is put off waits for its next hop at the time of the rest, or its source or its
next hop is missing in IP's record (`Stood.connection_held4`). What is left: the paths over IPv6, a destination in 0/8 or
127/8, and that a path with no next hop in one run of IP's record has none in any other. -/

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
