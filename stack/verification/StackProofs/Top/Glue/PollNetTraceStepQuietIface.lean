import StackProofs.Top.Glue.PollNetTraceStepQuietLower
import StackProofs.Top.Glue.PollPublicWakeReads
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Effect.Iface.DrawPort

/-! # Interface reads, wake reads, and non-IP setters emit no Link or IP log events -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicCall.pollAt_shows_quiet (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    (PublicCall.pollAt (p := p) (before := before) timestamp answer next ran :
      PublicCall p before (before.withIface next)).ShowsNoLower model := by
  obtain ⟨_, same⟩ := PollAtRead.of_run ran
  exact .quietCall rfl (reached.sameStack (by rw [same]) (by rw [same]) (by rw [same]))

theorem PublicCall.pollDelay_shows_quiet (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    (PublicCall.pollDelay (p := p) (before := before) timestamp answer next ran :
      PublicCall p before (before.withIface next)).ShowsNoLower model := by
  obtain ⟨_, same⟩ := PollDelayRead.of_run ran
  exact .quietCall rfl (reached.sameStack (by rw [same]) (by rw [same]) (by rw [same]))

theorem PublicCall.setRoutes_shows_quiet (reached : PublicReached p before model)
    {routes : Slice fictionet_layer_ip.given.GivenRoute} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)) :
    (PublicCall.setRoutes (p := p) (before := before) routes answer next ran :
      PublicCall p before (before.withIface next)).ShowsNoLower model :=
  have kept := set_routes_frame ran
  .quietCall rfl (reached.sameStack kept.1 kept.2.1 kept.2.2.1)

theorem PublicCall.setReceiveLimit_shows_quiet (reached : PublicReached p before model)
    {limit : Usize} {next : Stack p.R p.MB}
    (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran :
      PublicCall p before (before.withStack next)).ShowsNoLower model := by
  rw [StackEffect.set_receive_limit_eq] at ran
  cases Library.ok_inj ran
  obtain ⟨⟨lower, ready, sources, anyIpCopied, medium, marked, deviceMtu, maxTime, timeRead, installed, owed⟩,
    tcp, udp, crossed, synced⟩ := reached
  exact .quietCall rfl ⟨⟨lower, ⟨ready.1, ready.2, ready.3⟩, ⟨sources.1, sources.2, sources.3, sources.4⟩,
    anyIpCopied, medium, marked, deviceMtu, maxTime, timeRead, installed, owed⟩, tcp,
    ⟨udp.carrier, udp.aligned, udp.ledger, udp.rooms⟩, crossed, synced⟩

theorem PublicCall.drawPort_shows_quiet (reached : PublicReached p before model)
    {answer : U16} {next : iface.context.Context}
    (ran : iface.context.Context.draw_port before.ifaceState.cx = ok (answer, next)) :
    (PublicCall.drawPort (p := p) (before := before) answer next ran :
      PublicCall p before (before.withIface { before.ifaceState with cx := next })).ShowsNoLower model :=
  .quietCall rfl (reached.sameStack rfl rfl (StackEffect.draw_port_keeps_device_mtu ran))

theorem PublicCall.sourceFor_shows_quiet (reached : PublicReached p before model)
    {remote : fictionet_core.addresses.Address} {answer : Option fictionet_core.addresses.Address}
    (ran : iface.context.Context.source_for before.ifaceState.cx remote = ok answer) :
    (PublicCall.sourceFor (p := p) (before := before) remote answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.directedBroadcast_shows_quiet (reached : PublicReached p before model)
    {remote : U32} {answer : Bool}
    (ran : iface.context.Context.directed_broadcast before.ifaceState.cx remote = ok answer) :
    (PublicCall.directedBroadcast (p := p) (before := before) remote answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.deviceIpMtu_shows_quiet (reached : PublicReached p before model)
    {answer : U32}
    (ran : iface.context.Context.impl.device_ip_mtu before.ifaceState.cx = ok answer) :
    (PublicCall.deviceIpMtu (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readNow_shows_quiet (reached : PublicReached p before model)
    {answer : time.Instant}
    (ran : iface.InterfaceOf.impl.now before.ifaceState = ok answer) :
    (PublicCall.readNow (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readAddressing_shows_quiet (reached : PublicReached p before model)
    {answer : iface.Addressing}
    (ran : iface.InterfaceOf.addressing before.ifaceState = ok answer) :
    (PublicCall.readAddressing (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readIpAddrs_shows_quiet (reached : PublicReached p before model)
    {answer : Slice fictionet_layer_ip.given.GivenCidr}
    (ran : iface.InterfaceOf.ip_addrs before.ifaceState = ok answer) :
    (PublicCall.readIpAddrs (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readRoutes_shows_quiet (reached : PublicReached p before model)
    {answer : Slice fictionet_layer_ip.given.GivenRoute}
    (ran : iface.InterfaceOf.routes before.ifaceState = ok answer) :
    (PublicCall.readRoutes (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readHardwareAddr_shows_quiet (reached : PublicReached p before model)
    {answer : Option (Std.Array U8 6#usize)}
    (ran : Stack.hardware_addr before.ifaceState.stack = ok answer) :
    (PublicCall.readHardwareAddr (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readMedium_shows_quiet (reached : PublicReached p before model)
    {answer : fictionet_layer_link.Medium}
    (ran : Stack.medium before.ifaceState.stack = ok answer) :
    (PublicCall.readMedium (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readReceiveLimit_shows_quiet (reached : PublicReached p before model)
    {answer : Usize}
    (ran : Stack.receive_limit before.ifaceState.stack = ok answer) :
    (PublicCall.readReceiveLimit (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readReassemblyTimeout_shows_quiet (reached : PublicReached p before model)
    {answer : time.Duration}
    (ran : Stack.reassembly_timeout before.ifaceState.stack = ok answer) :
    (PublicCall.readReassemblyTimeout (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.readAnyIp_shows_quiet (reached : PublicReached p before model)
    {answer : Bool}
    (ran : Stack.any_ip before.ifaceState.stack = ok answer) :
    (PublicCall.readAnyIp (p := p) (before := before) answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.hasGroup4_shows_quiet (reached : PublicReached p before model)
    {group : U32} {answer : Bool}
    (ran : Stack.has_group4 before.ifaceState.stack group = ok answer) :
    (PublicCall.hasGroup4 (p := p) (before := before) group answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.hasGroup6_shows_quiet (reached : PublicReached p before model)
    {group : U128} {answer : Bool}
    (ran : Stack.has_group6 before.ifaceState.stack group = ok answer) :
    (PublicCall.hasGroup6 (p := p) (before := before) group answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.udpMaxSizes_shows_quiet (reached : PublicReached p before model)
    {source remote : fictionet_core.addresses.Address} {tos : U8} {answer : Usize × Usize}
    (ran : Stack.udp_max_sizes before.ifaceState.stack source remote tos = ok answer) :
    (PublicCall.udpMaxSizes (p := p) (before := before) source remote tos answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

end StackGlue.Poll
