import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static

/-! The owed messages a check leaves (the check itself is IP's, `IpLayer.Top.Form.AdmissionView`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The owed occurrences a check leaves, each with its original name, its
octets and its place in the order. -/
def _root_.IpLayerTop.IpAdmissionView.survivors {Id : Type}
    (check : StackBoundary.Frame → Option StackBoundary.Frame)
    (pending : List (Id × StackBoundary.Frame)) : List (Id × StackBoundary.Frame) :=
  pending.filterMap fun entry => (check entry.2).map fun frame => (entry.1, frame)

end StackGlue.Poll
