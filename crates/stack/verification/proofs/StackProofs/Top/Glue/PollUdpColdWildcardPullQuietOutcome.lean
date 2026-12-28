import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # What `Udp.pull` answers of an ordinary packet it drops -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPullQuietOutcome

/-- The ordinary send `packet` refused with `why`, as the run records it. -/
def coldWildcardOrdinaryRefusal (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend)
    (why : Udp.Host.SendRefusal) : RetainedUdpEvent :=
  .retainedRefuse (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
    packet.request) packet.request packet.taken.source packet.ended why

end ColdWildcardPullQuietOutcome

end StackGlue.Poll
