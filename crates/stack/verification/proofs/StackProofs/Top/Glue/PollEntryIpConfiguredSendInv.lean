import StackProofs.Top.Glue.PollEntryIpConfiguredInv
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollLowerStepReplay
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Top.SetNow

/-! The static IPv4 routes of the rules and the IPv6 next hop IP remembers (`IpSendLast6Fresh`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section ConfiguredSendInv

variable {im : IpMemory}

/-- Convert live IPv4 route rows to the RFC static-route representation used by
`LongestPrefixRoute4`. -/
def staticRoutes4Of (r4 : List routes.Route4) : List StaticRoute4 :=
  r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Boundary freshness predicate for reading `s.host.last6` during IPv6 header
selection: vacuously true when `r6 = []` or `last6` is empty, and established
automatically by `Host.set_now` whenever `r6 ≠ []`. -/
def IpSendLast6Fresh (r6 : List routes.Route6) (s : StackDriven.IpState im) : Prop :=
  r6 ≠ [] → s.host.last6.2.2 = none ∨ s.host.now.val < s.host.last6_until.val

end ConfiguredSendInv

end StackGlue.Poll
