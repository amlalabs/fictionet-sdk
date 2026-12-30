import StackProofs.Top.Accept.UdpAddressListed
import StackProofs.Top.Glue.PollPublicPollJoinSocketsCopy
import StackProofs.Top.Glue.PollPublicUdpCheckedBindQueue
import UdpLayer.Top.BindAnswers

/-! # A bind that is taken names an address IP has

While `any_ip` is off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

theorem bound_ipHas (reached : PublicReached p before m) (off : before.ifaceState.stack.ip.host.config.any_ip = false)
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint} {now : p.Sockets}
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint =
      ok (.Ok (), now)) {a : addresses.Address} (named : endpoint.address = some a) :
    IpHas before.ifaceState.stack.ip a := by
  obtain ⟨_, _, _, table, bind, -⟩ := public_bind_of_run ran
  obtain ⟨_, _, _, _, _, _, bound⟩ := (udpSockets_checked_bind_of_run bind).bound_at
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, after, -⟩ := PublicPollAt.copyToUdp reached table.1 table.2
  obtain ⟨_, _, ⟨_, _, body, _, _, _⟩, _⟩ := after.udp.aligned
  have taken := bind_at_answers body.config body.count body.ports (udpRowsOkOfLawful p.storage.udpLayer.rows)
    body.config.cfg_ok bound
  exact ipHas_of_listed reached table off body.config (taken.suits.held a named)

#print axioms bound_ipHas

end StackAccept
