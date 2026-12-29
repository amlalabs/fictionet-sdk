import StackProofs.Top.Glue.PollInstalledRoutes
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollDeviceGrantTrace

/-! # The installed routes and the addressing asked for

`InstalledContextRoutes`: the static routes of `s.stack.ip` are the routing of `s.cx.addressing`, each list cut to
what its table holds. A new interface has it (`installedContextRoutes_of_iface_new`). `PublicRouteAction` is a call
that can change them: `configure` or `poll`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section RouteLifecycleActions

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type}

/-- `InterfaceOf.new` starts with empty context routes and empty installed
static routes, establishing `InstalledContextRoutes` unconditionally. -/
theorem installedContextRoutes_of_iface_new
    {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : ifaceOn! lm im}
    (ifaceNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    InstalledContextRoutes s := by
  have hEmptyCtx := emptyContextRoutes_of_iface_new ifaceNew
  have hEmptyIp := ipNativeEmptyRoutes_iff_lens_zero.1 (ipNativeEmptyRoutes_of_iface_new ifaceNew)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [effectiveRouteCount, hEmptyCtx.1, hEmptyIp.1]
  · simp [effectiveRouteCount, hEmptyCtx.2, hEmptyIp.2]
  · simp [hEmptyIp.1]
  · simp [hEmptyIp.2]

/-- Any operation preserving `SameSettled` and `cx` preserves
`InstalledContextRoutes`. -/
theorem InstalledContextRoutes.of_same
    {s s' : ifaceOn! lm im}
    (h : InstalledContextRoutes s)
    (hSame : SameSettled s.stack.ip s'.stack.ip)
    (hCx : s'.cx = s.cx) :
    InstalledContextRoutes s' := by
  obtain ⟨count4, count6⟩ := hSame.routeLens
  have limits := hSame.routeLimits
  have rows4 := hSame.liveRoutes4_eq
  have rows6 := hSame.liveRoutes6_eq
  unfold liveRoutes4 at rows4
  unfold liveRoutes6 at rows6
  unfold InstalledContextRoutes
  rw [rows4, rows6, count4, count6, hCx, limits]
  exact h

/-- One public call recorded in a route-capable lifecycle trace, preserving
the addressing/routing input and accepted/refused outcome of every
`InterfaceOf.configure` and the timestamp and `PollResult` of every
`InterfaceOf.poll`. -/
inductive PublicRouteAction where
  | configure (addressing : iface.Addressing) (applied : Bool)
  | poll (timestamp : time.Instant) (answer : iface.PollResult)

end RouteLifecycleActions

#print axioms installedContextRoutes_of_iface_new
#print axioms InstalledContextRoutes.of_same
end StackGlue.Poll
