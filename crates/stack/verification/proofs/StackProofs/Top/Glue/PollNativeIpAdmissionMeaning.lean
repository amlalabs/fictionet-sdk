import IpLayer.Top.Runs.Owed
import StackProofs.Top.Glue.PollNativeIpAdmissionPass

/-! An owed message that a check keeps has the octets and the Type of Service it had. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- A kept message has the octets and the Type of Service it had. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheckBoth_keeps {view : IpAdmissionView} {clock : U64} {begun : Bool}
    {frame kept : StackBoundary.Frame} (run : view.recheckBoth clock begun frame = some kept) :
    kept.bytes = frame.bytes ∧ kept.tos = frame.tos :=
  Prod.mk.inj (recheckBoth_owedWire run)

#print axioms IpAdmissionView.recheckBoth_keeps

end StackGlue.Poll
