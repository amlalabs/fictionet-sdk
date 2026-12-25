import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import TcpLayer.Top.Wake.PutOff

/-! # OPEN: what TCP put off is held, in a stack at rest

NOT PROVED: `put_off_held` is a `sorry`. It is also false of the code of this commit in cases that are known, each a
bug in the code or a gap in the text, with its number. None is a premise here:

* #583: IPv4 to a peer has no Identification left. IP answers "later", and the next hop has its link address.
* #1502, #1449: `poll_maintenance`, or a setter, takes in the answer for the hop and does not tell TCP.
* #1351, #1483: Link had no room to ask for the hop, so nothing on its record waits for it. #1351 adds that case to
  `Held`; #1483 is the hop whose link address Link dropped while the record keeps it.
* #590: IP forgot a Redirect that its record still follows, so TCP's segment waits for another hop.
* #901, and the rest of IPv6: a neighbor with a link address in the cache waits for room. -/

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
