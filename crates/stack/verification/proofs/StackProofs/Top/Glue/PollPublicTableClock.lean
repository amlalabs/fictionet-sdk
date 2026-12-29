import StackProofs.Top.Glue.PollReturnsTcpTablePolls

/-! # The TCP table's clock where a poll sweeps

A sweep of the TCP table runs its calls at the table's clock (`tcp.now`). Where `poll` and
`poll_egress` enter the egress loop that clock is the stack's, and the loop keeps it there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {timestamp : time.Instant}

/-- Where `poll` enters its egress loop. -/
theorem PublicReached.poll_entry_clock (reached : PublicReached p before m)
    {input : PollEgressInput p.link p.R p.MB p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    (run : pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input) :
    input.state.sockets.tcp.now = input.state.ifaceState.stack.last_now :=
  (poll_before_egress_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries reached.lower.maxTime
    reached.lower.timeRead run).1.clock rfl

/-- Where `poll_egress` enters its egress loop. -/
theorem PublicReached.standalone_entry_clock (reached : PublicReached p before m) {eff : time.Instant}
    {timed cfg : p.Iface} {synced : p.Sockets} {isIp changed swept : Bool} {entry mid next : p.State}
    {answer : iface.PollResult}
    (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept
      answer next) : entry.sockets.tcp.now = entry.ifaceState.stack.last_now := by
  obtain ⟨same, bound⟩ := reached.poll_clock run.advance run.routes
  have entered := run.entered
  rw [same] at entered
  have rows := p.storage.tcpLayer.rows
  obtain ⟨polled, clock⟩ : TcpSocketsPolled p.tcp cfg.stack.last_now
      (clockedSockets before.sockets cfg.stack.last_now timed.clockMicros).tcp entry.sockets.tcp ∧
      entry.ifaceState.stack.last_now = cfg.stack.last_now := by
    cases entered with
    | matched _ pull => exact pull_phase_tcp_polled rows p.storage.tcpEntries bound pull
    | regular _ _ sync pull =>
      obtain ⟨pulled, clock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) rows p.storage.tcpEntries bound pull
      exact ⟨(sync_sockets_slow_tcp_polled rows sync).trans pulled, clock⟩
    | acquiring _ _ _ sync refresh pull prepare =>
      obtain ⟨pulled, clock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) rows p.storage.tcpEntries bound pull
      refine ⟨TcpSocketsPolled.trans ?_ (((refreshed_polled refresh).trans pulled).trans
        (prepare_sockets_bootstrap_tcp_polled rows prepare)), clock⟩
      split at sync
      · exact sync_sockets_slow_tcp_polled rows sync
      · cases Library.ok_inj sync; exact .refl _
  rw [clock]
  exact polled.clock rfl

/-- The egress loop keeps the table's clock at the stack's. -/
theorem egress_loop_table_clock {start mid : p.State} {now : time.Instant} {isIp udpEmpty marked changed : Bool}
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid marked changed)
    (bound : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clocked : start.sockets.tcp.now = start.ifaceState.stack.last_now) :
    mid.sockets.tcp.now = mid.ifaceState.stack.last_now := by
  have polled := egress_loop_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries loop
  rw [polled.clock]
  exact (polled.tcp bound).clock clocked

#print axioms PublicReached.poll_entry_clock
#print axioms PublicReached.standalone_entry_clock
#print axioms egress_loop_table_clock

end StackGlue.Poll
