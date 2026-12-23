import StackProofs.Top.Glue.PollClosingSweep
import StackProofs.Top.Glue.PollPublicMaintenanceFields
import StackProofs.Top.Glue.PollReturnsTcpTablePolls

/-! # After each of the four polls the TCP table's clock is the stack's

A TCP call on the socket set reads the time from the table's clock (`tcp.now`), and an answer of the
interface reads the stack's (`last_now`). `poll`, `poll_egress`, `poll_ingress_single` and
`poll_maintenance` leave both at one time, whatever the table's clock was before and whether the
device had a frame or not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {timestamp : time.Instant}

theorem PublicReached.poll_sets_tcp_clock (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : after.sockets.tcp.now = after.ifaceState.stack.last_now :=
  public_poll_sets_tcp_clock p.storage.tcpLayer.rows p.storage.tcpEntries reached.lower.maxTime
    reached.lower.timeRead ran

theorem PublicReached.poll_egress_sets_tcp_clock (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    after.sockets.tcp.now = after.ifaceState.stack.last_now := by
  obtain ⟨_, _, polled, sweep⟩ := reached.poll_egress_polled ran
  exact (finish_egress_poll_bookkeeping p.storage.tcpLayer.rows sweep).nowKept.trans (polled.clock rfl)

theorem PublicReached.poll_ingress_single_sets_tcp_clock (reached : PublicReached p before m)
    {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    after.sockets.tcp.now = after.ifaceState.stack.last_now := by
  obtain ⟨_, polled, same | ⟨_, sweep⟩⟩ := reached.poll_ingress_single_polled ran
  · rw [same]; exact polled.clock rfl
  · exact (finish_egress_poll_bookkeeping p.storage.tcpLayer.rows sweep).nowKept.trans (polled.clock rfl)

/-- `poll_maintenance` needs no reached state. -/
theorem poll_maintenance_sets_tcp_clock {next : p.Iface} {nextSockets : p.Sockets}
    (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
      ok (next, nextSockets)) : nextSockets.tcp.now = next.stack.last_now := by
  obtain ⟨_, _, _, _, _, run, rfl⟩ := public_maintenance_iff.1 ran
  exact run.fields.2.2.2.1.symm

#print axioms PublicReached.poll_sets_tcp_clock
#print axioms PublicReached.poll_egress_sets_tcp_clock
#print axioms PublicReached.poll_ingress_single_sets_tcp_clock
#print axioms poll_maintenance_sets_tcp_clock

end StackGlue.Poll
