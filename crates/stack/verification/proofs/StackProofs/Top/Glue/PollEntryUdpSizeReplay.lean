import UdpLayer.Top.Join.ReportPullResolution
import StackProofs.Top.Glue.PollEntryUdpSizeNative
import StackProofs.Top.Glue.PollEntrySocketSyncReplay

/-! One sync with new UDP sizes, at fixed addresses and an unchanged link MTU, whatever is queued:
its events, its boundary history and its replay on the joined layers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Boundary history items appended by a sequence of addressed `UdpPullCall.inr ()` reports. -/
def pullHistoryOfReports (reports : List Ab) : List UdpPullHistoryItem :=
  reports.flatMap (fun r => [.above (.call (.inr ())), .up (.answer (.inr (.Up r)))])

end StackGlue.Poll
