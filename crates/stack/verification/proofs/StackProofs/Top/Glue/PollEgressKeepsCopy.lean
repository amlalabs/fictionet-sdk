import IpLayer.Top.SendKeepsRouting
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollPublicReachedSettingsIpSend
import StackProofs.Top.Glue.PollReturnsPullLeft
import StackProofs.Top.Glue.PollUdpSourceCacheTransportEgress

/-! # A phase of egress leaves the stack's copy of IP's addresses current

No call of an egress step writes what Link reported of the IPv6 addresses, nor the version of the copy. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem six_kept (six : fictionet_layer_ip.Configured6) :
    IpSendKeeper fun ip : StackEffect.StackIp im => ip.host.six = six where
  lower_progress ran held := (congrArg (·.six) (IpLayerTop.lower_progress_host ran)).trans held
  emit ran held := (IpLayerTop.emit_keeps_routing ran).six.trans held
  unsent {_ _ now why} ran held := (IpLayerTop.unsent_keeps_routing (now := now) (why := why) ran).six.trans held
  prepare ran held := (IpLayerTop.prepare_keeps_routing ran).six.trans held
  path_mtu_clock ran held := (IpLayerTop.path_mtu_clock_keeps_routing ran).six.trans held
  want ran held := (IpLayerTop.want_keeps_routing ran).six.trans held
  wrap ran held := (IpLayerTop.wrap_keeps_routing ran).six.trans held
  inside call held := call.kept.six.trans held

theorem egress_steps_keep_copy :
    EgressLoopKeep (fun (s : ifaceOn! lm im) _ => CopyCurrent s.stack) driver now tcp udp := by
  have current {a b : stackOn! lm im} (six : b.ip.host.six = a.ip.host.six) (cache : UdpSourceCacheEq a b)
      (held : CopyCurrent a) : CopyCurrent b := by
    unfold CopyCurrent at held ⊢
    rw [six, held, cache.2.2.2]
  exact {
    lower_step := fun ran => current
      (native_lower_step_keeps_ip_property (six_kept _).toIpLowerKeeper
        (fun _ {_ _ _ _} off held => (congrArg (·.six) (IpLayerTop.deferred_for_host off)).trans held) ran rfl)
      (lower_step_keeps_udp_source_fields ran)
    tcp_step := fun {isIp} {_ _ _ _ _ _ _} ran => current ((tcp_step_keeps_ip_property (six_kept _) isIp driver tcp udp ran).1 rfl)
      (tcp_step_send_kept ran).1
    udp_step := fun {isIp} {_ _ _ _ _ _ _} ran => current ((udp_step_keeps_ip_property (six_kept _) isIp driver tcp udp ran).1 rfl)
      (udp_step_send_kept ran).1
    clocks := fun clocked => by
      obtain ⟨-, ticks, drops⟩ := clocked
      exact current ((IpLayerTop.LocalCall.drops drops).kept.six.trans (IpLayerTop.LocalCall.ticks ticks).kept.six)
        ⟨rfl, rfl, rfl, rfl⟩
    between := current rfl ⟨rfl, rfl, rfl, rfl⟩
    place := fun taken held => by rw [taken.frame]; exact held
    lookups := fun told => current (congrArg (·.six) told.host)
      (by obtain ⟨_, _, rfl, _⟩ := told; exact ⟨rfl, rfl, rfl, rfl⟩)
    settle := fun settles => current
      (settles.keeps_ip (Kept := (·.host.six = _)) (fun call held => call.kept.six.trans held)
        (fun ran held => (IpLayerTop.expire_keeps_routing ran).six.trans held) rfl)
      (by rw [settles.beside]; exact ⟨rfl, rfl, rfl, rfl⟩) }

end StackGlue.Poll
