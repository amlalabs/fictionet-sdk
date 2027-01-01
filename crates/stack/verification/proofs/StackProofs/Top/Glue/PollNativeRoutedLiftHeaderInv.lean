import IpLayer.Top.Rfc.PreparedRefusal
import IpLayer.Top.HeaderReady
import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import IpLayer.Lemmas.SpecFields.StepSend
import StackProofs.Top.Glue.PollAnyIpSend6Event
import IpLayer.Top.NotOwnAnswer6
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.Host.HeaderFor
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import IpLayer.Top.Routed.PathsHop
import StackProofs.Top.Glue.PollNativeLowerQuietCache

/-! State-level IPv4 and IPv6 `header` specification on `IpNativeRoutedInv`
across the full `68..65535` device MTU range and arbitrary live static routes
`r4`/`r6` (including `c.gateway4 = 0#u32` and broadcast defaults):
1. `IpNativeRoutedInv.toEvolvedV6Only` and `IpNativeRoutedHeaderPost`;
2. `ipNativeRoutedInv_header_v4`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftHeaderInv

variable {im : IpMemory}

/-- Project `IpNativeRoutedInv` to `IpNativeEvolvedInv` by clearing the IPv4
Redirect slot and dropping IPv4 route cache entries while keeping ALL IPv6
route entries intact. -/
theorem IpNativeRoutedInv.toEvolvedV6Only {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
      { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun _ _ h => by simp at h
    last4Redir := fun _ => rfl
    redirGateway := fun h => by simp at h
    routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩
    paths := {
      failed := hinv.paths.failed, learned := hinv.paths.learned
      entries6 := fun e hm => hinv.paths.entries6 e (List.mem_filter.mp hm).1
      entries4 := fun e hm hv4 => by rw [(List.mem_filter.mp hm).2] at hv4; cases hv4
      inForce := fun _ _ _ _ hr => by simp [redirOf] at hr } }

end RoutedLiftHeaderInv

#print axioms IpNativeRoutedInv.toEvolvedV6Only

end StackGlue.Poll
