import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.ClockedSockets
import FictionetStack.Groups.iface_InterfaceOf_tell_ip_addrs
import FictionetStack.Groups.iface_egress_InterfaceOf_poll_egress
import FictionetStack.Groups.iface_ingress_InterfaceOf_poll_ingress_single

/-! # What `tell_ip_addrs`, `poll_egress` and `poll_ingress_single` run

`tell_ip_addrs` is what the sockets and IP hear of a list of addresses that was taken. Each of the polls advances the
interface's clock, sets the TCP table's clock to the stack's, applies a configuration that is owed, and goes on with its
own part. `poll_medium_eq` says the same of `poll`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The sockets, at the interface's clock, take its configuration, and every layer hands up what it owes. -/
theorem tell_ip_addrs_eq (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (self : ifaceOn! lm im) (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp self ss = (do
      let synced ← iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp self
          (clockedSockets ss self.stack.last_now self.clockMicros)
      let (_, next, pulled) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp self synced
      ok (next, pulled)) := by
  unfold iface.InterfaceOf.tell_ip_addrs
  rw [advance_clocks_ok ss (advance_time_still rfl)]
  simp only [Std.bind_ok, uncurry_apply_pair]

/-- A run of `tell_ip_addrs`: TCP's clocks and the sync, then the pull. -/
theorem tell_ip_addrs_ran {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {self after : ifaceOn! lm im}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp self ss = ok (after, ss')) :
    ∃ synced quiet, iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp self
        (clockedSockets ss self.stack.last_now self.clockMicros) = ok synced ∧
      iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp self synced = ok (quiet, after, ss') := by
  rw [tell_ip_addrs_eq] at run
  obtain ⟨synced, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨quiet, _, _⟩, pull, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨synced, quiet, told, pull⟩

/-- The lower half and the egress loop, and no frame received. -/
theorem poll_egress_eq (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (self : ifaceOn! lm im) (timestamp : fictionet_core.Time) (dev : D)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp self timestamp dev ss = (do
      let (eff, self1) ← iface.InterfaceOf.advance_time lm.mem im.mem self timestamp
      let self2 ← if self1.changed then iface.InterfaceOf.routes_due lm.mem im.mem self1 else ok self1
      let clocked := clockedSockets ss self1.stack.last_now self1.clockMicros
      if ss.config_gen != self2.stack.config_gen then do
        let bootstrap ← sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp clocked
        if bootstrap then iface.egress.InterfaceOf.acquisition_egress lm.mem im.mem driver tcp udp self2 eff dev clocked
        else do
          let synced ← iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp self2 clocked
          let (_, self3, pulled) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp self2 synced
          iface.egress.InterfaceOf.ready_egress false lm.mem im.mem driver tcp udp self3 eff dev pulled
      else do
        let (_, self3, pulled) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp self2 clocked
        iface.egress.InterfaceOf.ready_egress false lm.mem im.mem driver tcp udp self3 eff dev pulled) := by
  unfold iface.egress.InterfaceOf.poll_egress
  rw [advance_clocks_eq, Std.bind_assoc]
  congr 1
  funext advanced
  obtain ⟨eff, self1⟩ := advanced
  simp only [StackEffect.config_gen_eq, Std.bind_ok, uncurry_apply_pair]

/-- One frame of the device, or none. -/
theorem poll_ingress_single_eq (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (self : ifaceOn! lm im) (timestamp : fictionet_core.Time) (dev : D)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp self timestamp dev ss = (do
      let (eff, self1) ← iface.InterfaceOf.advance_time lm.mem im.mem self timestamp
      let self2 ← if self1.changed then iface.InterfaceOf.routes_due lm.mem im.mem self1 else ok self1
      let clocked := clockedSockets ss self1.stack.last_now self1.clockMicros
      if ss.config_gen != self2.stack.config_gen then do
        let bootstrap ← sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp clocked
        if bootstrap then iface.ingress.InterfaceOf.acquisition_ingress lm.mem im.mem driver tcp udp self2 eff dev clocked
        else do
          let synced ← iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp self2 clocked
          let (_, self3, pulled) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp self2 synced
          iface.ingress.InterfaceOf.socket_ingress false lm.mem im.mem driver tcp udp self3 eff dev pulled
      else do
        let (_, self3, pulled) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp self2 clocked
        iface.ingress.InterfaceOf.socket_ingress false lm.mem im.mem driver tcp udp self3 eff dev pulled) := by
  unfold iface.ingress.InterfaceOf.poll_ingress_single
  rw [advance_clocks_eq, Std.bind_assoc]
  congr 1
  funext advanced
  obtain ⟨eff, self1⟩ := advanced
  simp only [StackEffect.config_gen_eq, Std.bind_ok, uncurry_apply_pair]

#print axioms tell_ip_addrs_eq
#print axioms tell_ip_addrs_ran
#print axioms poll_egress_eq
#print axioms poll_ingress_single_eq

end StackGlue.Poll
