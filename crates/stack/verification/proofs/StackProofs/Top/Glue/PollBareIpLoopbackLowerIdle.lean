import StackProofs.Effect.Tx.InsideIdle
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import IpLayer.Effect.PathMtuClock
import LinkLayer.Effect.Advance

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Native link and IP readbacks that allow the egress drain to proceed without
writing a frame or changing the stack. -/
structure BareIpLoopbackLowerIdle {im : IpMemory} (s : stackOn! lm im) : Prop where
  noNotices : s.link.owed_up_len = 0#usize
  linkOwed : s.link.owed_len = 0#usize
  linkLater : s.last_now < s.link_due
  linkClock : Machines.callNow s.last_now ≤ s.link.now
  owesNone : IpEffect.OwesNone s.ip.host
  routes4Empty : s.ip.host.routes4_len = 0#usize
  routes6Empty : s.ip.host.routes6_len = 0#usize
  reassemblyLater : s.last_now < s.ip.reasm.earliest
  resolutionLater : s.last_now < s.ip.host.want_wake
  noPmtu4 : s.ip.host.has_pmtu4 = false
  noPmtu6 : s.ip.host.has_pmtu6 = false
  lookups : s.lookups = .Last
  own : s.own_last = false

theorem BareIpLoopbackLowerIdle.prepare {im : IpMemory} {s : stackOn! lm im}
    (idle : BareIpLoopbackLowerIdle s) : tx.Stack.prepare_lower lm.mem im.mem s = ok (none, s) := by
  have linkRead : tx.Stack.needs_link_drain lm.mem im.mem s = ok false := by
    unfold tx.Stack.needs_link_drain
    simp [idle.linkOwed, not_le_of_gt idle.linkLater]
  have advanced : fictionet_layer_link.Link.advance lm.mem s.link s.last_now = ok s.link := by
    rw [LinkEffect.advance_eq]
    have clock : LinkEffect.advancedNow s.link.now s.last_now = s.link.now := by
      simp [LinkEffect.advancedNow, not_lt_of_ge idle.linkClock]
    have unchanged : LinkEffect.advancedLink s.link s.last_now = s.link := by
      unfold LinkEffect.advancedLink
      rw [clock]
    rw [unchanged]
  have wake : reasm.Reassembly.wake (ipMem im) s.ip.reasm = ok s.ip.reasm.earliest := rfl
  have ipRead : tx.Stack.needs_ip_drain lm.mem im.mem s = ok false := by
    unfold tx.Stack.needs_ip_drain
    have combine : ((0#usize : Usize) ||| 0#usize) = 0#usize := by decide
    simpa [wake, idle.owesNone.1, idle.owesNone.2, idle.routes4Empty, idle.routes6Empty, combine, lift,
      not_le_of_gt idle.resolutionLater] using idle.reassemblyLater
  have mtuClock := IpLayerPmtu.path_mtu_clock_idle (ipMem im) s.ip.host s.last_now idle.noPmtu4 idle.noPmtu6
  unfold tx.Stack.prepare_lower
  simp only [linkRead, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, advanced, ipRead, mtuClock]

theorem BareIpLoopbackLowerIdle.inside {im : IpMemory} {s : stackOn! lm im} (idle : BareIpLoopbackLowerIdle s) :
    tx.Stack.inside_due lm.mem im.mem s = ok false :=
  StackEffect.Tx.inside_due_idle idle.owesNone.2 idle.reassemblyLater

/-- The scheduler's initial link and IP drain leaves the device and interface unchanged. -/
theorem BareIpLoopbackLowerIdle.drain {D TM UM TE UE B G C O U P Rows Addr : Type} {im : IpMemory} {isIp : Bool}
    (driver : device.Device D) {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (s : ifaceOn! lm im) (stamp : fictionet_core.Time) (dev : D) {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (changed : Bool)
    (idle : BareIpLoopbackLowerIdle s.stack) :
    iface.egress.InterfaceOf.lower_drain isIp lm.mem im.mem driver tcp udp s stamp dev set changed =
      ok (.Nothing, s, dev, set, changed) := by
  have step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s.stack stamp dev =
      ok (.Nothing, s.stack, dev) := by
    simp only [iface.egress.InterfaceOf.lower_step, idle.prepare, Std.bind_ok, Std.uncurry_apply_pair]
  exact lower_drain_of_run (s := ⟨s, dev, set⟩) (.none_left idle.own step (.inr (IpEffect.not_ready_empty idle.owesNone)))

end StackGlue.Poll
