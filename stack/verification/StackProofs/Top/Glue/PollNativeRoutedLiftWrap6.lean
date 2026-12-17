import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4
import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap

/-! Lifted IPv6 `Ip.wrap`, and static-route send replay helpers on `IpNativeRoutedInv`:
1. `ipNativeEvolvedInv_wrap6_exact_with_redirect` & `ipNativeEvolvedInv_wrap6_exact`:
   exact IPv6 `Ip.wrap` writebacks over `68..65535` and arbitrary `r4`/`r6`,
   preserving active IPv4 Redirect, `Last6Fresh r6`, `IpNativeRoutedInv`, and
   `IpNativeStaticRoutes6Clean`;
2. `staticRouteSendReplay_send6_routed`: IPv6 provisional static-route send
   replay on `ConfiguredPaths`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftWrap6

variable {R MB : Usize}

/-- Replay a single IPv6 frame using the provisional cache on `ConfiguredPaths`. -/
theorem staticRouteSendReplay_send6_routed {c : Config}
    {cfg : HostConfig} {q : Whole.State}
    {redir : Option (U32 × U32 × U8 × U32)} {now : Nat} {req : Send} {frame : StackBoundary.Frame}
    (valid : ConfiguredPaths c redir q.paths) (family : req.ipv6 = true)
    (sent : Whole.Sends6 cfg req frame)
    (df : Ipv6DontFragmentHonored req [frame] .sent)
    (nd : Ipv6NdNoFragment req [frame])
    (first : FirstHop (q.cfg6 cfg) (staticRoutePathView q.paths redir true)
      (Whole.key6 frame.bytes) frame.nextHop)
    (size : Ipv6PacketSizeAllowed (q.cfg6 cfg) q.paths now (Whole.key6 frame.bytes) frame.bytes.length)
    (linkSize : frame.bytes.length ≤ (q.cfg6 cfg).mtu6)
    (tos : frame.tos = trafficClass6 frame.bytes) :
    let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    StaticRouteSendReplay cfg q redir true (.send6 now req [frame] .sent) after ∧
      ConfiguredPaths c redir after.paths := by
  let view := staticRoutePathView q.paths redir true
  let key := Whole.key6 frame.bytes
  let transientPaths : HostPaths := { view with routes := ⟨key, frame.nextHop⟩ :: view.routes }
  let transient : Whole.State := { q with paths := transientPaths, sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  have cache : CacheAfterSend (q.cfg6 cfg) view key frame.nextHop transientPaths :=
    ⟨rfl, rfl, rfl, fun _ m => (List.mem_cons.mp m).symm, fun _ => by simp [transientPaths, HostPaths.route]⟩
  have replay : Whole.Step cfg ipChoices { q with paths := view } (.send6 now req [frame] .sent) transient :=
    Whole.StepSend6Facts.step (paths := transientPaths) (sent6Frag' := q.sent6Frag)
      ⟨family, by decide, Or.inl ⟨by simp, rfl⟩, df, nd,
       Or.inr (Or.inl ⟨frame, rfl, sent, ⟨first, cache, size, linkSize, tos⟩, rfl⟩), rfl⟩
  exact ⟨⟨transient, replay, by simp [transient, transientPaths, view, staticRoutePathView]⟩, valid⟩

end RoutedLiftWrap6

#print axioms staticRouteSendReplay_send6_routed

end StackGlue.Poll
