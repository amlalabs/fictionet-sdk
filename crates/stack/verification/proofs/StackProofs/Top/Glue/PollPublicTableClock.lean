import StackProofs.Top.Glue.PollReturnsTcpTablePolls

/-! # The TCP table's clock where a poll sweeps

A sweep of the TCP table runs its calls at the table's clock (`tcp.now`). Where `poll` and
`poll_egress` enter the egress loop that clock is the stack's, and the loop keeps it there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {timestamp : fictionet_core.Time}

/-- Where `poll` enters its egress loop. -/
theorem PublicReached.poll_entry_clock (reached : PublicReached p before m)
    {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    (run : pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input) :
    input.state.sockets.tcp.now = input.state.ifaceState.stack.last_now :=
  let ⟨_, _, _, polled, _⟩ := poll_before_egress_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries
    reached.lower.maxTime reached.lower.timeRead run
  polled.clock rfl

/-- Where `poll_egress` enters its egress loop. -/
theorem PublicReached.standalone_entry_clock (reached : PublicReached p before m) {eff : fictionet_core.Time}
    {timed cfg : p.Iface} {synced : p.Sockets} {isIp changed swept : Bool} {entry mid next : p.State}
    {answer : iface.PollResult}
    (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept
      answer next) : entry.sockets.tcp.now = entry.ifaceState.stack.last_now := by
  obtain ⟨polled, clock, -⟩ := reached.egress_entered_polled run
  rw [clock]
  exact polled.clock rfl

/-- The egress loop keeps the table's clock at the stack's. -/
theorem egress_loop_table_clock {start mid : p.State} {now : fictionet_core.Time} {isIp udpEmpty marked changed : Bool}
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid marked changed)
    (bound : start.ifaceState.stack.last_now.val ≤ U64.max / 1000)
    (clocked : start.sockets.tcp.now = start.ifaceState.stack.last_now) :
    mid.sockets.tcp.now = mid.ifaceState.stack.last_now := by
  have polled := egress_loop_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries loop
  rw [polled.clock]
  exact (polled.tcp bound).clock clocked

#print axioms PublicReached.poll_entry_clock
#print axioms PublicReached.standalone_entry_clock
#print axioms egress_loop_table_clock

end StackGlue.Poll
