import StackProofs.Top.Glue.PollNetTraceAddressesGiven
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.PollReturnsFailedLookup
import StackProofs.Top.Glue.PollReturnsLive
import StackProofs.Top.Glue.PollReturnsSyncSockets
import StackProofs.Top.Glue.PollReturnsUdpPull

/-! # `set_ip_addrs` returns

The interface answers, and where it takes the list each layer hands up what it owes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

/-- The interface tells its sockets of its addresses. -/
private theorem PublicReached.tell_ip_addrs_returns (reached : PublicReached p before m) (set : AddressesSet p) :
    ∃ next told, iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, told) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, clocked, _⟩ :=
    (public_poll_step_laws p).clock (advance_time_still rfl) m reached
  obtain ⟨synced, (syncs : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp before.ifaceState
      (clockedSockets before.sockets before.ifaceState.stack.last_now before.ifaceState.clockMicros) = _)⟩ := clocked.pollTables.sync_sockets set before.ifaceState
  obtain ⟨_, test, sync⟩ := public_sync_sockets_of_run syncs
  obtain ⟨_, _, _, _, seen, _⟩ := public_sync_ran (state := before.withSockets (clockedSockets before.sockets
    before.ifaceState.stack.last_now before.ifaceState.clockMicros)) (public_poll_step_laws p) test sync clocked
  obtain ⟨_, next, told, (pull : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp before.ifaceState synced = _)⟩ :=
    seen.there.pull_phase_returns (failed_lookup_returns p) (reports_pull_returns p) set
  exact ⟨next, told, by simp [tell_ip_addrs_eq, syncs, pull]⟩

theorem PublicReached.setIpAddrs_returns (reached : PublicReached p before m) (set : AddressesSet p)
    (cidrs : Slice fictionet_core.addresses.Cidr) :
    (PublicAsk.setIpAddrs cidrs : PublicAsk p).Returns before := by
  change ∃ answer next told, iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState cidrs before.sockets =
    ok (answer, next, told)
  obtain ⟨answer, given, gives⟩ := reached.give_ip_addrs_returns cidrs
  unfold iface.InterfaceOf.set_ip_addrs
  cases answer with
  | false => exact ⟨false, given, before.sockets, by simp [gives]⟩
  | true =>
    obtain ⟨_, there⟩ := reached.given gives
    obtain ⟨next, told, (tells : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp given before.sockets = _)⟩ :=
      there.tell_ip_addrs_returns set
    exact ⟨true, next, told, by simp [gives, tells]⟩

#print axioms PublicReached.setIpAddrs_returns

end StackGlue.Poll
