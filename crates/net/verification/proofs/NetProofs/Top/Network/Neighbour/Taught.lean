import NetProofs.Top.Network.Settings
import StackProofs.Effect.InterfaceSettings
import StackProofs.Effect.Stack.LearnNeighbour4

/-! # `Net::learn_neighbor` is one call of the interface, and that one of the stack -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p} {address : fictionet_net.core.net.ip_addr.Ipv4Addr}
  {link : fictionet_net.address.EthernetAddress}

theorem neighbour_call (ran : nativeNetwork.learnNeighbor p n address link = ok next) :
    iface.settings.InterfaceOf.learn_neighbour4 p.link.mem p.ip.mem p.tcp p.udp n.iface.core n.sockets
      (number4 address.octets) link = ok (next.iface.core, next.sockets) := by
  rw [settings_meet.learnNeighbor] at ran
  obtain ⟨⟨core, sockets⟩, call, rest⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  exact call

theorem neighbour_taught (ran : nativeNetwork.learnNeighbor p n address link = ok next) :
    ∃ stack, Stack.learn_neighbour4 p.link.mem p.ip.mem (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
        n.iface.core.stack n.sockets (number4 address.octets) link = ok (stack, next.sockets) ∧
      next.iface.core = { n.iface.core with stack } :=
  StackEffect.interface_learn_neighbour4_iff.mp (neighbour_call ran)

#print axioms neighbour_call
#print axioms neighbour_taught

end NetAccept
