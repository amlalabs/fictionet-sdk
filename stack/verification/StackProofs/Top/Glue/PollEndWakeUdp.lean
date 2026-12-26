import StackProofs.Top.Glue.PollEgressSkipped
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollNetTraceIpBeforeRan
import StackProofs.Top.Glue.PollPublicActiveUdpWakeScan
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollUdpRetainedMixedFactor

/-! # UDP's wake is past the clock where the egress loop ends

`egress_loop_udp_later`: when no step of the loop answered Full and no refusal waits for its socket, UDP wakes
after the clock of the stack. The last round asked UDP for a datagram, got none, and saw that UDP wants no poll
now. Or it did not ask UDP: nothing is queued. A poll that leaves UDP out of its whole loop found nothing queued
before it (`poll_before_egress_leaves_udp_out`), and no step of the loop queues a datagram. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

/-- A wake of UDP that is not 0 is at the end of the times. -/
private theorem UdpWakeAnswer.far {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {u : fictionet_layer_udp.Udp UM U P Rows Addr} {wake : U64} (answer : UdpWakeAnswer mem u wake)
    (later : wake ≠ 0#u64) : U64.max - 1 ≤ wake.val := by
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  cases answer with
  | turnFound | ready => exact absurd rfl later
  | turnEmpty | quiet => omega
  | held _ _ value => omega

/-- After a frame the rows can still be counted. -/
private theorem UdpSocketsPollFrame.counted {us us' : sockets.udp.UdpSockets p.UM p.UE p.U p.P p.Rows p.Addr}
    (frame : UdpSocketsPollFrame p.udp us us') :
    (∃ n, (udpRowsOf p.udp).count us.udp.rows = ok n) → ∃ n, (udpRowsOf p.udp).count us'.udp.rows = ok n
  | ⟨n, read⟩ => ⟨n, frame.2.2.2.1.trans read⟩

/-- UDP had nothing to send, and what came after queued nothing: no row has a datagram queued. -/
private theorem none_queued {us us' : sockets.udp.UdpSockets p.UM p.UE p.U p.P p.Rows p.Addr} {n : Usize}
    (table : UdpSocketOccupiedTable p.udp us' n) (quiet : sockets.udp.UdpSockets.waiting p.udp us = ok false)
    (frame : UdpSocketsPollFrame p.udp us us') (i : Usize) (sock : fictionet_layer_udp.Socket p.U p.P) :
    ¬ UdpTxRow p.udp.fictionet_layer_udpmemoryMemoryInst us'.udp.rows i sock := fun tx => by
  have rows := p.storage.udpLayer.rows
  have inside : i.val < n.val := by
    by_contra past
    have empty := rows.2.2.1 us'.udp.rows n i table.rowCount (by omega)
    rw [tx.row] at empty
    cases Library.ok_inj empty
  by_cases zero : us'.count = 0#usize
  · exact tx.queued (table.physically_empty_of_zero_count zero i sock inside tx.row)
  · exact tx.queued (frame.2.2.2.2 i sock tx.row fun old row =>
      (udp_waiting_false_iff p.udp rows us (frame.2.2.2.1.symm.trans table.rowCount)
        fun none_ => absurd (frame.2.1.trans none_) zero).2.mp quiet i old inside row)

/-- A poll that leaves UDP out of its loop found that UDP had nothing to send, and queued nothing since. -/
theorem poll_before_egress_leaves_udp_out {start : p.State} {timestamp : time.Instant}
    {input : PollEgressInput p.R p.MB p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    {m : PublicModel p} (at_ : PublicPollAt p start m)
    (run : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input) (leftOut : input.udpEmpty = true) :
    ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us input.state.sockets.udp := by
  obtain ⟨_, _, _, _, first, _, _, _, entry, receive, _⟩ := poll_before_egress_steps run
  cases receive with
  | acquiring => cases leftOut
  | regular medium firstPull _ frames _ pulled _ =>
    have rows := p.storage.udpLayer.rows
    have entries := p.storage.udpEntries
    have started now : ∃ n, (udpRowsOf p.udp).count (clockedSockets start.sockets now).udp.udp.rows = ok n :=
      ⟨_, at_.udp.carrier.table.rowCount⟩
    have synced : ∃ n, (udpRowsOf p.udp).count first.udp.udp.rows = ok n := by
      cases entry with
      | matched => exact started _
      | regular _ _ sync => exact (sync_sockets_slow_pollFrame rows (started _) sync).counted (started _)
    have ready := (pull_phase_pollFrame rows entries synced firstPull).counted synced
    have received := (receive_frames_pollFrame rows entries ready (fun _ => by
      rw [pull_phase_keeps_medium p.tcp p.udp firstPull]; exact is_ip_medium_spec medium) frames).counted ready
    obtain ⟨_, _, _, _, _, calls⟩ := pull_phase_calls pulled
    refine ⟨_, ((pull_transports_facts p.tcp p.udp calls.reports).2.2.2 (calls.answer ▸ leftOut)).2, ?_⟩
    cases calls.sync with
    | same | current => exact .refl _
    | synced _ sync =>
      exact sync_sockets_slow_pollFrame rows
        ((poll_maintenance_now_pollFrame rows entries received calls.maintenance).counted received) sync

/-- A round that does not ask UDP, with no refusal to tell, belongs to a loop without UDP or saw nothing queued. -/
private theorem reads_no_datagram {s : p.State} {set : p.Sockets} {due : Bool}
    (reads : egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, false, set)) :
    set.udp = s.sockets.udp ∧ (s.sockets.udp.udp.send_error = none →
      udpEmpty = true ∨ sockets.udp.UdpSockets.waiting p.udp s.sockets.udp = ok false) := by
  unfold egressRoundReads at reads
  obtain ⟨_, _, reads⟩ := Library.bind_ok_inv reads
  obtain ⟨_, _, reads⟩ := Library.bind_ok_inv reads
  obtain ⟨⟨_, _⟩, asked, reads⟩ := Library.bind_ok_inv reads
  cases Library.ok_inj reads
  cases udpEmpty with
  | true => cases Library.ok_inj asked; exact ⟨rfl, fun _ => .inl rfl⟩
  | false =>
    obtain ⟨_, waiting, asked⟩ := Library.bind_ok_inv asked
    cases Library.ok_inj asked
    exact ⟨rfl, fun told => .inr (by simpa [told, core.option.Option.is_none] using waiting)⟩

/-- **UDP wakes after the clock where the loop ends**, when no step of the loop answered Full. -/
theorem egress_loop_udp_later (laws : PublicPollStepLaws p) {start out : p.State} {before changed : Bool}
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start out before changed)
    (answered : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed true)
    (here : PublicLoopState p isIp start)
    (leftOut : udpEmpty = true → ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us start.sockets.udp)
    (told : out.sockets.udp.udp.send_error = none) {wake : U64} (read : udpLayerWake p.udp out.sockets = ok wake) :
    out.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨⟨_, at_, _⟩, _, _, started, ended⟩ := answered.last_round laws rfl here .nothing fun _ _ => trivial
  have table := at_.udp.carrier.table
  obtain ⟨_, again, answer⟩ := udp_wake_answer _ p.storage.udpLayer.rows table.rowCount
  obtain rfl := Library.ok_inj (again.symm.trans read)
  suffices later : _ ≠ 0#u64 by
    have := answer.far later
    have := at_.clock_early
    omega
  obtain ⟨_, s, mid, set, due, waits, _, _, reads, asked, rfl, turned⟩ := ended.cases
  cases waits with
  | true => exact fun zero => asked rfl (zero ▸ read)
  | false =>
    obtain ⟨same, none_⟩ := reads_no_datagram reads
    have kept : mid.sockets.udp = s.sockets.udp := by
      obtain ⟨_, rfl⟩ | ⟨before, _, turn⟩ := turned
      · exact same
      · rw [turn_udp_skipped_eq { s with sockets := set } due before] at turn
        split at turn
        · exact (tcp_turn_keeps_udp _ _ _ _ turn).1.trans same
        · cases mid; cases Library.ok_inj turn; exact same
    rw [answer.max_iff.mpr ?_]
    · decide
    obtain empty | quiet := none_ (kept ▸ told)
    · obtain ⟨_, quiet, frame⟩ := leftOut (started empty)
      obtain ⟨_, start_, _⟩ := here
      exact none_queued table quiet (frame.trans (egressLoopRun_pollFrame p.storage.udpLayer.rows p.storage.udpEntries
        ⟨_, start_.udp.carrier.table.rowCount⟩ run))
    · exact none_queued table (kept ▸ quiet) (.refl _)

end StackGlue.Poll
