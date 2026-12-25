import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import TcpLayer.Top.Wake.PutOff

/-! # OPEN: what TCP put off is held, in a stack at rest

NOT PROVED. `put_off_held` is also false of the code in cases that are known, each a bug in the code or a gap in the text.
None is a premise here:

* IPv4 to a peer has no Identification left. IP answers "later", and the next hop has its link address.
* `poll_maintenance`, or a setter, takes in the answer for the hop and does not tell TCP.
* Link had no room to ask for the hop, so nothing on its record waits for it; or Link dropped the hop's link address while
  the record keeps it.
* IP forgot a Redirect that its record still follows, so TCP's segment waits for another hop.
* A neighbor of IPv6 with a link address in the cache waits for room. -/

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
