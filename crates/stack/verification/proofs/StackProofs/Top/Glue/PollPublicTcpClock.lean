import StackProofs.Effect.Sockets.SocketSetKept
import StackProofs.Top.Glue.PollClosingSweep
import StackProofs.Top.Glue.PollReturnsTcpTablePolls

/-! # After each poll and each list of addresses that is taken the TCP table's clock is the stack's

A TCP call on the socket set reads the time from the table's clock (`tcp.now`), and an answer of the
interface reads the stack's (`last_now`). `poll`, `poll_egress`, `poll_ingress_single` and
what the sockets hear of new addresses (`tell_ip_addrs`) leave both at one time, whatever the table's clock was before and whether the
device had a frame or not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {timestamp : fictionet_core.Time}

theorem PublicReached.poll_sets_tcp_clock (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : after.sockets.tcp.now = after.ifaceState.stack.last_now :=
  public_poll_sets_tcp_clock p.storage.tcpLayer.rows p.storage.tcpEntries reached.lower.maxTime
    reached.lower.timeRead ran

theorem PublicReached.poll_egress_sets_tcp_clock (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    after.sockets.tcp.now = after.ifaceState.stack.last_now :=
  let ⟨_, _, _, moved⟩ := reached.poll_egress_polled ran
  moved.clock p.storage.tcpLayer.rows rfl

theorem PublicReached.poll_ingress_single_sets_tcp_clock (reached : PublicReached p before m)
    {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    after.sockets.tcp.now = after.ifaceState.stack.last_now :=
  let ⟨_, _, _, moved⟩ := reached.poll_ingress_single_polled ran
  moved.clock p.storage.tcpLayer.rows rfl

theorem PublicReached.tell_ip_addrs_sets_tcp_clock (reached : PublicReached p before m) {next : p.Iface}
    {nextSockets : p.Sockets}
    (ran : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets =
      ok (next, nextSockets)) : nextSockets.tcp.now = next.stack.last_now :=
  (reached.tell_ip_addrs_polled _ ran).clock p.storage.tcpLayer.rows rfl

#print axioms PublicReached.poll_sets_tcp_clock
#print axioms PublicReached.poll_egress_sets_tcp_clock
#print axioms PublicReached.poll_ingress_single_sets_tcp_clock
#print axioms PublicReached.tell_ip_addrs_sets_tcp_clock

end StackGlue.Poll
