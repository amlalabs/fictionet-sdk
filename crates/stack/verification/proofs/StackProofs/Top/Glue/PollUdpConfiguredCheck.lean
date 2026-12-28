import StackProofs.Top.Glue.PollUdpConfiguredSizeStep
import UdpLayer.Lemmas.Sim.HostAddress

/-! `StrictRechecked`: a queued datagram after its source was checked again, for the sends with a named source and for
the ones from 0.0.0.0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section CheckSourcesLoop

abbrev StrictRechecked := UdpQueue.QueueRechecked

end CheckSourcesLoop

end StackGlue.Poll
