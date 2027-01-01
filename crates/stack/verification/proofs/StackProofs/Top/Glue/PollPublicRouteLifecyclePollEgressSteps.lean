import StackProofs.Top.Glue.PollPublicReachedSettingsIpSend
import StackProofs.Top.Glue.PollPublicReachedSettingsProgramSetKeep
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes

/-! # Installed static-route preservation across egress steps

`lower_step`, `LowerDrain`, `tcp_step` and `udp_step` make no configuration, so each keeps IP's settings (`SameSettled`):
the routes of both families and how many there may be. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Every IP call outside a configuration leaves the settings as they were at `start`. -/
theorem settledKeeper (start : StackEffect.StackIp im) : IpKeeper (SameSettled start) :=
  .of_settled fun same kept => kept.trans same

theorem lower_step_keeps_installed_routes {driver : device.Device D} {now : fictionet_core.Time}
    {s next : stackOn! lm im} {dev nextDev : D} {ans : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (ans, next, nextDev)) :
    SameSettled s.ip next.ip :=
  native_lower_step_keeps_ip_property (settledKeeper s.ip).toIpLowerKeeper
    (fun _ _ _ _ _ ran kept => kept.trans (SameFitted.of (IpLayerTop.deferred_for_reads StackDriven.ipMem_laws ran)).settled)
    step (.refl _)

theorem lower_drain_keeps_installed_routes {driver : device.Device D} {now : fictionet_core.Time}
    {s out : stackOn! lm im} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) :
    SameSettled s.ip out.ip := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_keeps_installed_routes step
  | sent step _ ih | dropped step _ _ ih => exact (lower_step_keeps_installed_routes step).trans ih

theorem tcp_step_keeps_installed_routes (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    SameSettled s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed :=
  (tcp_step_keeps_ip_property (settledKeeper _).toIpSendKeeper isIp driver tcp udp step).imp_left (· (.refl _))

theorem udp_step_keeps_installed_routes (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    SameSettled s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed :=
  (udp_step_keeps_ip_property (settledKeeper _).toIpSendKeeper isIp driver tcp udp step).imp_left (· (.refl _))

#print axioms lower_step_keeps_installed_routes
#print axioms lower_drain_keeps_installed_routes
#print axioms tcp_step_keeps_installed_routes
#print axioms udp_step_keeps_installed_routes

end StackGlue.Poll
