import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollPublicReachedSettingsNamed
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicReachedSettingsPolls

/-! # Any sequence of public calls that get the socket set

`SocketSetStep` lists every public call that can change the socket set. A
sequence of them is the transitive closure. Each poll and sync brings its own
interface, time and device, so nothing is asked of those. A fact a
`TcpSettingsFrame` carries holds after any sequence once `set_options` keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- One public call on the TCP sockets, with any handle and any other input. -/
inductive TcpSocketsStep (tcp : sockets.TcpMemory TM TE B G C O) (before : TcpSocks) : TcpSocks → Prop where
  | listen {after handle endpoint answer}
      (ran : sockets.tcp_calls.TcpSockets.listen tcp before handle endpoint = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | connect {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {after handle} {i i' : ifaceOn! lm im}
      {peer endpoint answer}
      (ran : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem before handle i peer endpoint = ok (answer, after, i')) :
      TcpSocketsStep tcp before after
  | set_options {after handle options answer}
      (ran : sockets.tcp.TcpSockets.set_options tcp before handle options = ok (answer, after)) :
      TcpSocketsStep tcp before after
  /-- The borrowed room ends with `ended`, whatever the caller wrote. -/
  | send_room {handle answer back ended}
      (ran : sockets.tcp_data.TcpSockets.send_room tcp before handle = ok (answer, back)) :
      TcpSocketsStep tcp before (back ended)
  | send_written {after handle n answer}
      (ran : sockets.tcp_data.TcpSockets.send_written tcp before handle n = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | send_slice {after handle data answer}
      (ran : sockets.tcp_data.TcpSockets.send_slice tcp before handle data = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | recv_slice {after handle out out' answer}
      (ran : sockets.tcp_data.TcpSockets.recv_slice tcp before handle out = ok (answer, after, out')) :
      TcpSocketsStep tcp before after
  | consume {after handle n answer}
      (ran : sockets.tcp_data.TcpSockets.consume tcp before handle n = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | peek_slice {after handle out written answer}
      (ran : sockets.tcp_data.TcpSockets.peek_slice tcp before handle out = ok (answer, after, written)) :
      TcpSocketsStep tcp before after
  | close {after handle answer}
      (ran : sockets.tcp_calls.TcpSockets.close tcp before handle = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | abort {after handle answer}
      (ran : sockets.tcp_calls.TcpSockets.abort tcp before handle = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | take_icmp_error {after handle answer}
      (ran : sockets.tcp_calls.TcpSockets.take_icmp_error tcp before handle = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | take_abandoned {after handle answer}
      (ran : sockets.tcp_calls.TcpSockets.take_abandoned tcp before handle = ok (answer, after)) :
      TcpSocketsStep tcp before after

/-- One public call that gets the socket set. -/
inductive SocketSetStep (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : Socks) : Socks → Prop where
  | add_tcp {after : Socks} {answer} {buffers} (ran : sockets.SocketSet.add_tcp tcp udp before buffers = ok (answer, after)) :
      SocketSetStep tcp udp before after
  | remove_tcp {after : Socks} {handle answer}
      (ran : sockets.SocketSet.remove_tcp tcp udp before handle = ok (answer, after)) :
      SocketSetStep tcp udp before after
  | release_tcp {after : Socks} {handle answer}
      (ran : sockets.SocketSet.release_tcp tcp udp before handle = ok (answer, after)) :
      SocketSetStep tcp udp before after
  /-- The calls on a listener. -/
  | listener {after : Socks} (steps : ListenerSteps tcp udp (·.tag ≠ 0#u64) before after) :
      SocketSetStep tcp udp before after
  | tcp {after : Socks} (step : TcpSocketsStep tcp before.tcp after.tcp) : SocketSetStep tcp udp before after
  /-- Every UDP call, and every call that gets no socket set. -/
  | untouched {after : Socks} (same : after.tcp = before.tcp) : SocketSetStep tcp udp before after
  /-- The neighbour call: the transports are told that they may send. -/
  | unblocked {after : Socks} (ran : (socketUpper tcp udp).unblocked before = ok after) :
      SocketSetStep tcp udp before after
  | sync_sockets {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {s : ifaceOn! lm im} {after : Socks}
      (ran : iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp s before = ok after) : SocketSetStep tcp udp before after
  | poll {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {D : Type} {driver : device.Device D} {s : ifaceOn! lm im} {dev : D}
      {timestamp : fictionet_core.Time} {answer : iface.PollResult}
      {out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp s timestamp dev before = ok (answer, out.toTuple)) :
      SocketSetStep tcp udp before out.sockets
  | poll_ingress_single {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {D : Type} {driver : device.Device D} {s : ifaceOn! lm im} {dev : D}
      {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
      {out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp s timestamp dev before =
        ok (answer, out.toTuple)) : SocketSetStep tcp udp before out.sockets
  | poll_egress {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {D : Type} {driver : device.Device D} {s : ifaceOn! lm im} {dev : D}
      {timestamp : fictionet_core.Time} {answer : iface.PollResult}
      {out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp s timestamp dev before =
        ok (answer, out.toTuple)) : SocketSetStep tcp udp before out.sockets
  | tell_ip_addrs {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {s next : ifaceOn! lm im} {after : Socks}
      (ran : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp s before = ok (next, after)) :
      SocketSetStep tcp udp before after

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

/-- `set_options`, the one call that writes a live socket's settings, keeps `I`. -/
def TcpSettingsSet (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) : Prop :=
  ∀ {before after : TcpSocks} {handle options answer},
    sockets.tcp.TcpSockets.set_options tcp before handle options = ok (answer, after) → I before → I after

namespace TcpSettingsFrame

theorem tcp_step (frame : TcpSettingsFrame tcp I) (set : TcpSettingsSet tcp I) {before after : TcpSocks}
    (step : TcpSocketsStep tcp before after) (start : I before) : I after := by
  cases step with
  | set_options ran => exact set ran start
  | listen ran => exact frame.listen ran start
  | connect ran => exact frame.connect ran start
  | send_room ran => exact frame.entry.send_room ran _ start
  | send_written ran => exact frame.entry.send_written ran start
  | send_slice ran => exact frame.entry.send_slice ran start
  | recv_slice ran => exact frame.entry.recv_slice ran start
  | consume ran => exact frame.entry.consume ran start
  | peek_slice ran => exact frame.entry.peek_slice ran start
  | close ran => exact frame.entry.close ran start
  | abort ran => exact frame.entry.abort ran start
  | take_icmp_error ran => exact frame.entry.take_icmp_error ran start
  | take_abandoned ran => exact frame.entry.take_abandoned ran start

/-- A step of a call on a listener keeps `I`. -/
theorem listener_step (frame : TcpSettingsFrame tcp I) (set : TcpSettingsSet tcp I)
    (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : StackEffect.StorageSliceVec.TcpMemoryLaws tcp) {before after : Socks}
    (step : ListenerStep tcp udp (·.tag ≠ 0#u64) before after) (start : I before.tcp) : I after.tcp := by
  cases step with
  | next names ran => exact frame.entry.set_next names ran start
  | add ran => exact frame.add_tcp laws memory ran start
  | setOptions _ ran => exact set ran start
  | listen _ ran => exact frame.listen ran start
  | release _ ran => exact frame.entry.release_tcp ran start
  | remove _ ran => exact frame.entry.remove_tcp ran start

theorem step (frame : TcpSettingsFrame tcp I) (set : TcpSettingsSet tcp I)
    (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : StackEffect.StorageSliceVec.TcpMemoryLaws tcp)
    {before after : Socks}
    (step : SocketSetStep tcp udp before after) (start : I before.tcp) : I after.tcp := by
  cases step with
  | add_tcp ran => exact frame.add_tcp laws memory ran start
  | remove_tcp ran => exact frame.entry.remove_tcp ran start
  | release_tcp ran => exact frame.entry.release_tcp ran start
  | listener steps =>
    induction steps with
    | refl => exact start
    | tail _ step ih => exact frame.listener_step set laws memory step ih
  | tcp step => exact frame.tcp_step set step start
  | untouched same => rw [same]; exact start
  | unblocked ran => exact frame.entry.polled.phase.unblocked ran start
  | sync_sockets ran => exact frame.entry.polled.phase.sync_sockets ran start
  | @poll _ _ _ _ s dev _ _ _ ran => exact frame.entry.polled.poll (start := ⟨s, dev, before⟩) ran start
  | @poll_ingress_single _ _ _ _ s dev _ _ _ ran =>
    exact frame.entry.polled.phase.poll_ingress_single frame.entry.polled.finish_poll (start := ⟨s, dev, before⟩) ran start
  | @poll_egress _ _ _ _ s dev _ _ _ ran =>
    exact frame.entry.polled.poll_egress (start := ⟨s, dev, before⟩) ran start
  | tell_ip_addrs ran => exact frame.entry.polled.phase.tell_ip_addrs ran start

end TcpSettingsFrame

#print axioms TcpSettingsFrame.step
end StackGlue.Poll
