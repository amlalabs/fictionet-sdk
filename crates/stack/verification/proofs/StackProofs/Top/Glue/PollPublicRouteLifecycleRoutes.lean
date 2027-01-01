import StackProofs.Top.Glue.PollInstalledRoutes
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollDeviceGrantTrace

/-! # The installed routes and the addressing asked for

A new interface has the routes it was asked for: none (`installedContextRoutes_of_iface_new`). `PublicRouteAction` is a call
that can change them: `configure` or `poll`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section RouteLifecycleActions

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type}

/-- `InterfaceOf.new` starts with empty context routes and empty installed
static routes. -/
theorem installedContextRoutes_of_iface_new
    {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time}
    {s : ifaceOn! lm im}
    (ifaceNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    InstalledRoutesFrom s s.cx.asked := by
  have hEmptyCtx := emptyContextRoutes_of_iface_new ifaceNew
  have hEmptyIp := ipNativeEmptyRoutes_iff_lens_zero.1 (ipNativeEmptyRoutes_of_iface_new ifaceNew)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [effectiveRouteCount, hEmptyCtx.1, hEmptyIp.1]
  · simp [effectiveRouteCount, hEmptyCtx.2, hEmptyIp.2]
  · simp [hEmptyIp.1]
  · simp [hEmptyIp.2]

/-- One public call recorded in a route-capable lifecycle trace, preserving
the addressing/routing input and accepted/refused outcome of every
`InterfaceOf.configure` and the timestamp and `PollResult` of every
`InterfaceOf.poll`. -/
inductive PublicRouteAction where
  | configure (addressing : iface.Addressing) (applied : Bool)
  | poll (timestamp : fictionet_core.Time) (answer : iface.PollResult)

end RouteLifecycleActions

#print axioms installedContextRoutes_of_iface_new
end StackGlue.Poll
