import StackProofs.Top.Glue.PollAnyIpSendEvent
import StackProofs.Top.Glue.PollAnyIpSender4First
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux
import StackProofs.Top.Glue.PollStaticRouteUnsentReplay
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- When a native IPv4 static table is installed and the path invariant
holds, its provisional IPv4 projection keeps every cached row. -/
theorem IpNativeStaticRoutes4Clean.pathView_eq
    {e4 : List Cidr4} {r4 : List routes.Route4} {s : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s paths) (installed : r4 ≠ []) :
    staticRoutePathView paths (redirOf s.host) false = paths := by
  unfold staticRoutePathView
  rw [List.filter_eq_self.mpr]
  intro entry member
  apply decide_eq_true
  by_cases is4 : entry.key.ipv6 = false
  · obtain ⟨rs, rd, rt, rg, redirect, key, gateway⟩ := clean.noStaleDefault installed entry member is4
    right
    rw [redirect]
    change some (⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩,
      natBytes 4 rg.val⟩ : RouteEntry) = some entry
    cases entry
    simp only [Option.some.injEq, RouteEntry.mk.injEq]
    exact ⟨key.symm, gateway.symm⟩
  · exact Or.inl is4

#print axioms IpNativeStaticRoutes4Clean.pathView_eq

end StackGlue.Poll
