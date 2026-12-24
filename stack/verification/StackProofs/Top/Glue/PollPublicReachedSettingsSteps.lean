import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollPublicReachedSettingsNamed
import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Top.Glue.PollPublicReachedSettingsPolls
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt

/-! # Any sequence of public calls that get the socket set

`SocketSetStep` lists every public call that can change the socket set. A
sequence of them is the transitive closure. Each poll and sync brings its own
interface, time and device, so nothing is asked of those. A fact a
`TcpSettingsFrame` carries holds after any sequence once `set_options` keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- One public call on the TCP sockets, with any handle and any other input. -/
inductive TcpSocketsStep (tcp : sockets.TcpMemory TM TE B G C O) (before : TcpSocks) : TcpSocks → Prop where
  | listen {after handle endpoint answer}
      (ran : sockets.tcp_calls.TcpSockets.listen tcp before handle endpoint = ok (answer, after)) :
      TcpSocketsStep tcp before after
  | connect {after handle} {cx cx' : iface.context.Context} {peer endpoint answer}
      (ran : sockets.tcp_calls.TcpSockets.connect tcp before handle cx peer endpoint = ok (answer, after, cx')) :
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
  | add_tcp {after : Socks} {answer} (ran : sockets.SocketSet.add_tcp tcp udp before = ok (answer, after)) :
      SocketSetStep tcp udp before after
  | remove_tcp {after : Socks} {handle answer}
      (ran : sockets.SocketSet.remove_tcp tcp udp before handle = ok (answer, after)) :
      SocketSetStep tcp udp before after
  | release_tcp {after : Socks} {handle answer}
      (ran : sockets.SocketSet.release_tcp tcp udp before handle = ok (answer, after)) :
      SocketSetStep tcp udp before after
  | accept {after : Socks} {listener answer kept}
      (ran : sockets.listener.SocketSet.accept tcp udp before listener = ok (answer, after, kept)) :
      SocketSetStep tcp udp before after
  | tcp {after : Socks} (step : TcpSocketsStep tcp before.tcp after.tcp) : SocketSetStep tcp udp before after
  /-- Every UDP call, and every call that gets no socket set. -/
  | untouched {after : Socks} (same : after.tcp = before.tcp) : SocketSetStep tcp udp before after
  /-- The neighbour call: the transports are told that they may send. -/
  | unblocked {after : Socks} (ran : (socketUpper tcp udp).unblocked before = ok after) :
      SocketSetStep tcp udp before after
  | sync_sockets {R MB : Usize} {s : iface.InterfaceOf R MB} {after : Socks}
      (ran : iface.InterfaceOf.sync_sockets tcp udp s before = ok after) : SocketSetStep tcp udp before after
  | poll {R MB : Usize} {D : Type} {driver : device.Device D} {s : iface.InterfaceOf R MB} {dev : D}
      {timestamp : time.Instant} {answer : iface.PollResult}
      {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.InterfaceOf.poll driver tcp udp s timestamp dev before = ok (answer, out.toTuple)) :
      SocketSetStep tcp udp before out.sockets
  | poll_ingress_single {R MB : Usize} {D : Type} {driver : device.Device D} {s : iface.InterfaceOf R MB} {dev : D}
      {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
      {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp s timestamp dev before =
        ok (answer, out.toTuple)) : SocketSetStep tcp udp before out.sockets
  | poll_egress {R MB : Usize} {D : Type} {driver : device.Device D} {s : iface.InterfaceOf R MB} {dev : D}
      {timestamp : time.Instant} {answer : iface.PollResult}
      {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp s timestamp dev before =
        ok (answer, out.toTuple)) : SocketSetStep tcp udp before out.sockets
  | poll_maintenance {R MB : Usize} {s next : iface.InterfaceOf R MB} {timestamp : time.Instant} {after : Socks}
      (ran : iface.InterfaceOf.poll_maintenance tcp udp s timestamp before = ok (next, after)) :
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
  | close ran => exact frame.entry.close ran start
  | abort ran => exact frame.entry.abort ran start
  | take_icmp_error ran => exact frame.entry.take_icmp_error ran start
  | take_abandoned ran => exact frame.entry.take_abandoned ran start

/-- `accept` keeps `I`: each of its arms is `add_tcp`, `set_options`, `listen` and `remove_tcp`, or
reads alone. -/
theorem accept (frame : TcpSettingsFrame tcp I) (set : TcpSettingsSet tcp I) {before after : Socks}
    {listener : sockets.listener.Listening} {answer kept}
    (ran : sockets.listener.SocketSet.accept tcp udp before listener = ok (answer, after, kept))
    (start : I before.tcp) : I after.tcp := by
  have fresh : ∀ {a b : Socks} {e o r}, ListenFreshRun tcp udp a e o r b → I a.tcp → I b.tcp := by
    intro a b e o r arm held
    cases arm with
    | full add => exact frame.add_tcp add held
    | listening add s l => exact frame.listen l (set s (frame.add_tcp add held))
    | listenRefused add s l _ remove =>
      exact frame.entry.remove_tcp remove (frame.listen l (set s (frame.add_tcp add held)))
    | optionsRefused add s _ remove => exact frame.entry.remove_tcp remove (set s (frame.add_tcp add held))
  cases accept_run ran with
  | unarmed _ arm => exact fresh arm start
  | unarmedRefused _ arm => exact fresh arm start
  | stale => exact start
  | pending => exact start
  | relisten _ _ _ _ listen => exact frame.listen listen start
  | relistenRefused _ _ _ _ listen _ => exact frame.listen listen start
  | handover _ _ _ _ arm => exact fresh arm start

theorem step (frame : TcpSettingsFrame tcp I) (set : TcpSettingsSet tcp I) {before after : Socks}
    (step : SocketSetStep tcp udp before after) (start : I before.tcp) : I after.tcp := by
  cases step with
  | add_tcp ran => exact frame.add_tcp ran start
  | remove_tcp ran => exact frame.entry.remove_tcp ran start
  | release_tcp ran => exact frame.entry.release_tcp ran start
  | accept ran => exact frame.accept set ran start
  | tcp step => exact frame.tcp_step set step start
  | untouched same => rw [same]; exact start
  | unblocked ran => exact frame.entry.polled.phase.unblocked ran start
  | sync_sockets ran => exact frame.entry.polled.phase.sync_sockets ran start
  | @poll _ _ _ _ s dev _ _ _ ran => exact frame.entry.polled.poll (start := ⟨s, dev, before⟩) ran start
  | @poll_ingress_single _ _ _ _ s dev _ _ _ ran =>
    exact frame.entry.polled.phase.poll_ingress_single frame.entry.polled.finish_egress_poll (start := ⟨s, dev, before⟩) ran start
  | @poll_egress _ _ _ _ s dev _ _ _ ran =>
    exact frame.entry.polled.poll_egress (start := ⟨s, dev, before⟩) ran start
  | poll_maintenance ran =>
    obtain ⟨_, _, _, _, _, _, told⟩ := public_maintenance_iff.1 ran
    exact frame.entry.polled.phase.sync_sockets told (frame.same start ⟨rfl, rfl, rfl⟩)

theorem history (frame : TcpSettingsFrame tcp I) (set : TcpSettingsSet tcp I) {start reached : Socks}
    (steps : Relation.ReflTransGen (SocketSetStep tcp udp) start reached) (held : I start.tcp) : I reached.tcp := by
  induction steps with
  | refl => exact held
  | tail _ last ih => exact frame.step set last ih

end TcpSettingsFrame

#print axioms TcpSettingsFrame.step
#print axioms TcpSettingsFrame.history

end StackGlue.Poll
