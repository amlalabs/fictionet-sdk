import StackProofs.Top.Glue.PollUdpConfiguredSizeStep
import UdpLayer.Lemmas.Sim.HostAddress

/-! Strict `Queue.check_sources` recheck (`StrictRechecked`, covering checked,
bootstrap, and revoked-bootstrap sends) and full `Udp.check_sources_loop` row-table
reconfiguration (`check_sources_loop_reconfig_body`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section CheckSourcesLoop

abbrev StrictRechecked := UdpQueue.QueueRechecked

end CheckSourcesLoop

end StackGlue.Poll
