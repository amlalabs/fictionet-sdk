import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRuns
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Lemmas.Age
import IpLayer.Top.Runs.Finish
import IpLayer.Top.SameWay

/-! Whether the IPv6 next hop that IP remembers is still good at its clock. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedInvariant

variable {im : IpMemory}

/-- Freshness of `last6` at the current host clock when `r6 ≠ []` (established by
`Host.set_now`, `Ip.prepare`, IPv6 `Ip.wrap`, and `Stack.configure`). -/
def Last6Fresh (r6 : List routes.Route6) (s : StackDriven.IpState im) : Prop :=
  r6 ≠ [] → s.host.last6.2.2 ≠ none → s.host.now.val < s.host.last6_until.val

end EvolvedInvariant

end StackGlue.Poll
