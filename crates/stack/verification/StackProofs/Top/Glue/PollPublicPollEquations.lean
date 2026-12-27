import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.ClockedSockets
import FictionetStack.Groups.iface_InterfaceOf_poll_maintenance
import FictionetStack.Groups.iface_egress_InterfaceOf_poll_egress
import FictionetStack.Groups.iface_ingress_InterfaceOf_poll_ingress_single

/-! # What `poll_maintenance`, `poll_egress` and `poll_ingress_single` run

Each call advances the interface's clock, sets the TCP table's clock to the stack's, applies a
configuration that is owed, and goes on with its own part. `poll_medium_eq` says the same of `poll`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The sockets, at the stack's clock, take its configuration, and every layer hands up what it owes. -/
theorem poll_maintenance_eq (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (self : iface.InterfaceOf R MB) (timestamp : time.Instant)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.InterfaceOf.poll_maintenance tcp udp self timestamp ss = (do
      let (_, self1) ← iface.InterfaceOf.advance_time self timestamp
      let self2 ← if self1.changed then iface.InterfaceOf.routes_due self1 else ok self1
      let synced ← iface.InterfaceOf.sync_sockets tcp udp self2
          (clockedSockets ss self1.stack.last_now self1.clockMicros)
      let (_, self3, pulled) ← iface.InterfaceOf.pull_phase tcp udp self2 synced
      ok (self3, pulled)) := by
  unfold iface.InterfaceOf.poll_maintenance
  rw [advance_clocks_eq, Std.bind_assoc]
  congr 1
  funext advanced
  obtain ⟨_, self1⟩ := advanced
  simp only [Std.bind_ok, uncurry_apply_pair]

/-- The steps of one `poll_maintenance`. -/
theorem poll_maintenance_ran {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {self after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.poll_maintenance tcp udp self timestamp ss = ok (after, ss')) :
    ∃ eff timed ready synced quiet, iface.InterfaceOf.advance_time self timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok ready ∧
      iface.InterfaceOf.sync_sockets tcp udp ready (clockedSockets ss timed.stack.last_now timed.clockMicros) =
          ok synced ∧
      iface.InterfaceOf.pull_phase tcp udp ready synced = ok (quiet, after, ss') := by
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨eff, timed⟩, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨ready, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨synced, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨quiet, _, _⟩, pull, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨eff, timed, ready, synced, quiet, clock, routes, told, pull⟩

/-- The lower half and the egress loop, and no frame received. -/
theorem poll_egress_eq (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (self : iface.InterfaceOf R MB) (timestamp : time.Instant) (dev : D)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.egress.InterfaceOf.poll_egress driver tcp udp self timestamp dev ss = (do
      let (eff, self1) ← iface.InterfaceOf.advance_time self timestamp
      let self2 ← if self1.changed then iface.InterfaceOf.routes_due self1 else ok self1
      let clocked := clockedSockets ss self1.stack.last_now self1.clockMicros
      if ss.config_gen != self2.stack.config_gen then do
        let bootstrap ← sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp clocked
        if bootstrap then iface.egress.InterfaceOf.acquisition_egress driver tcp udp self2 eff dev clocked
        else do
          let synced ← iface.InterfaceOf.sync_sockets_slow tcp udp self2 clocked
          let (_, self3, pulled) ← iface.InterfaceOf.pull_phase tcp udp self2 synced
          iface.egress.InterfaceOf.ready_egress false driver tcp udp self3 eff dev pulled
      else do
        let (_, self3, pulled) ← iface.InterfaceOf.pull_phase tcp udp self2 clocked
        iface.egress.InterfaceOf.ready_egress false driver tcp udp self3 eff dev pulled) := by
  unfold iface.egress.InterfaceOf.poll_egress
  rw [advance_clocks_eq, Std.bind_assoc]
  congr 1
  funext advanced
  obtain ⟨eff, self1⟩ := advanced
  simp only [StackEffect.config_gen_eq, Std.bind_ok, uncurry_apply_pair]

/-- One frame of the device, or none. -/
theorem poll_ingress_single_eq (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (self : iface.InterfaceOf R MB) (timestamp : time.Instant) (dev : D)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp self timestamp dev ss = (do
      let (eff, self1) ← iface.InterfaceOf.advance_time self timestamp
      let self2 ← if self1.changed then iface.InterfaceOf.routes_due self1 else ok self1
      let clocked := clockedSockets ss self1.stack.last_now self1.clockMicros
      if ss.config_gen != self2.stack.config_gen then do
        let bootstrap ← sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp clocked
        if bootstrap then iface.ingress.InterfaceOf.acquisition_ingress driver tcp udp self2 eff dev clocked
        else do
          let synced ← iface.InterfaceOf.sync_sockets_slow tcp udp self2 clocked
          let (_, self3, pulled) ← iface.InterfaceOf.pull_phase tcp udp self2 synced
          iface.ingress.InterfaceOf.socket_ingress false driver tcp udp self3 eff dev pulled
      else do
        let (_, self3, pulled) ← iface.InterfaceOf.pull_phase tcp udp self2 clocked
        iface.ingress.InterfaceOf.socket_ingress false driver tcp udp self3 eff dev pulled) := by
  unfold iface.ingress.InterfaceOf.poll_ingress_single
  rw [advance_clocks_eq, Std.bind_assoc]
  congr 1
  funext advanced
  obtain ⟨eff, self1⟩ := advanced
  simp only [StackEffect.config_gen_eq, Std.bind_ok, uncurry_apply_pair]

#print axioms poll_maintenance_eq
#print axioms poll_maintenance_ran
#print axioms poll_egress_eq
#print axioms poll_ingress_single_eq

end StackGlue.Poll
