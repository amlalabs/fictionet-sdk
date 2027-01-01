import StackProofs.Effect.Sockets.UdpTableReused
import StackProofs.Top.Glue.LoopQuiet
import StackProofs.Top.Glue.PollEgressSkipped
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollNetTraceIpBeforeRan
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollUdpRefusalToldPulls
import StackProofs.Top.Glue.PollUdpRetainedMixedFactor
import UdpLayer.Top.Returns
import UdpLayer.Top.Wake

/-! # UDP's wake is past the clock where the egress loop ends

`egress_loop_udp_later`: when no step of the loop answered Full and no refusal waits for its socket, UDP wakes
after the clock of the stack, and still does after the sweep of the closed sockets. So it is where the rounds first had
nothing more to send (`QuietRound.udp_later`). The last round asked UDP for a datagram, got none, and saw that UDP wants
no poll now. Or it did not ask UDP: nothing is queued. A poll that leaves UDP out of its whole loop found nothing queued
before it (`poll_before_egress_leaves_udp_out`), and no step of the loop queues a datagram. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty tcpIdle : Bool}

/-- UDP had nothing to send, and what came after queued nothing: no row has a datagram queued. -/
private theorem none_queued {us us' : sockets.udp.UdpSockets p.UM p.UE p.U p.P p.Rows p.Addr} {n : Usize}
    (table : UdpSocketOccupiedTable p.udp us' n) (quiet : sockets.udp.UdpSockets.waiting p.udp us = ok false)
    (frame : UdpSocketsPollFrame p.udp us us') :
    UdpLayerSim.NoneQueued p.udp.fictionet_layer_udpmemoryMemoryInst us'.udp.rows n := fun i sock inside read => by
  by_cases zero : us'.count = 0#usize
  · exact table.physically_empty_of_zero_count zero i sock inside read
  · by_contra queued
    exact queued (frame.2.2.2.2 i sock read fun old row =>
      (udp_waiting_false_iff p.udp p.storage.udpLayer.rows us (frame.2.2.2.1.symm.trans table.rowCount)
        fun none_ => absurd (frame.2.1.trans none_) zero).2.mp quiet i old inside row)

/-- A poll that leaves UDP out of its loop found that UDP had nothing to send, and queued nothing since. -/
theorem poll_before_egress_leaves_udp_out {start : p.State} {timestamp : fictionet_core.Time}
    {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    (run : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input) (leftOut : input.udpEmpty = true) :
    ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us input.state.sockets.udp := by
  obtain ⟨_, _, _, _, _, _, _, _, _, receive, _⟩ := poll_before_egress_steps run
  cases receive with
  | acquiring => cases leftOut
  | regular _ _ _ _ _ pulled _ =>
    obtain ⟨_, _, _, _, _, calls⟩ := pull_phase_calls pulled
    refine ⟨_, ((pull_transports_facts p.tcp p.udp calls.reports).2.2.2 (calls.answer ▸ leftOut)).2, ?_⟩
    cases calls.sync with
    | same | current => exact .refl _
    | synced _ sync => exact sync_sockets_slow_pollFrame p.storage.udpLayer.rows sync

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

/-- **UDP wakes after the clock where the rounds had nothing more to send.** -/
theorem QuietRound.udp_later {Turn : p.State → Prop} {mid : p.State} (ended : QuietRound p isIp udpEmpty tcpIdle now Turn mid)
    {n : Usize} (table : UdpSocketOccupiedTable p.udp mid.sockets.udp n)
    (early : mid.ifaceState.stack.last_now.val < U64.max / 2)
    (leftOut : udpEmpty = true → ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us mid.sockets.udp)
    (told : mid.sockets.udp.udp.send_error = none) {wake : U64} (read : udpLayerWake p.udp mid.sockets = ok wake) :
    mid.ifaceState.stack.last_now.val < wake.val := by
  have rows := p.storage.udpLayer.rows
  suffices later : wake ≠ 0#u64 by
    have := UdpLayerTop.wake_far _ rows table.rowCount read later
    omega
  obtain ⟨_, s, set, due, waits, ⟨_, at_, _⟩, _, reads, asked, turned⟩ := ended.cases
  cases waits with
  | true => exact fun zero => asked rfl (zero ▸ read)
  | false =>
    obtain ⟨same, none_⟩ := reads_no_datagram reads
    have counted := at_.udp.carrier.table.rowCount
    rw [← same] at none_ counted
    have start : UdpSocketsPollFrame p.udp set.udp set.udp ∧ set.udp.udp.send_error = set.udp.udp.send_error := ⟨.refl _, rfl⟩
    have ⟨frame, error⟩ : UdpSocketsPollFrame p.udp set.udp mid.sockets.udp ∧
        mid.sockets.udp.udp.send_error = set.udp.udp.send_error := by
      obtain ⟨_, rfl⟩ | ⟨before, _, turn⟩ := turned
      · exact start
      · rw [turn_udp_skipped_eq { s with sockets := set } due before] at turn
        split at turn
        · exact tcp_turn_keeps_udp
            (Kept := fun us => UdpSocketsPollFrame p.udp set.udp us ∧ us.udp.send_error = set.udp.udp.send_error)
            (fun heard kept => ⟨kept.1.trans (heard_pollFrame p.storage.udpLayer.rows
              p.storage.udpEntries heard), (heard_told heard).trans kept.2⟩) turn start
        · cases mid; cases Library.ok_inj turn; exact start
    suffices idle : UdpLayerSim.NoneQueued _ mid.sockets.udp.udp.rows n by
      rw [Library.ok_inj (read.symm.trans (UdpLayerTop.wake_idle _ rows table.rowCount idle))]
      decide
    obtain empty | quiet := none_ (error ▸ told)
    · obtain ⟨_, quiet, frame⟩ := leftOut empty
      exact none_queued table quiet frame
    · exact none_queued table quiet frame

/-- No part of the loop queues a datagram. -/
theorem udp_since_carries (us : sockets.udp.UdpSockets p.UM p.UE p.U p.P p.Rows p.Addr) :
    QuietCarries p isIp now (fun _ s => UdpSocketsPollFrame p.udp us s.sockets.udp)
      (fun _ s => UdpSocketsPollFrame p.udp us s.sockets.udp) := by
  have rows := p.storage.udpLayer.rows
  have entries := p.storage.udpEntries
  have pull {s : p.State} {set : p.Sockets} (since : UdpSocketsPollFrame p.udp us s.sockets.udp)
      (run : udpPulled p.udp s = ok set) : UdpSocketsPollFrame p.udp us set.udp := by
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact since.trans (udp_pull_all_pollFrame rows entries pulled)
  exact {
    whole := fun _ => id
    again := fun _ since pulled => since.trans (pull_phase_pollFrame rows entries pulled)
    phase := fun _ _ => {
      lower := fun _ since _ => since
      drained := fun _ since _ => since
      pull, pullTurn := pull
      quiet := fun since reads => egress_round_reads_sockets reads ▸ since
      inside := fun _ since ⟨call⟩ =>
        since.trans (heard_pollFrame rows entries (StackEffect.Tx.SettlesInside.of_due call).heard)
      turn := fun {s _ _ _ _ _ _ _} _ since reads turn => by
        obtain rfl := egress_round_reads_sockets reads
        have after := since.trans (turn_pollFrame
          (set := { s.sockets with tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } }) rows entries turn)
        exact ⟨after, fun _ => after⟩ } }

/-- Rows that were reused have nothing to send: they give UDP no reason to be asked at once. -/
private theorem reused_not_now {us us' : sockets.udp.UdpSockets p.UM p.UE p.U p.P p.Rows p.Addr} {n n' : Usize}
    (reused : StackEffect.UdpTableReused p.udp us us') (table : UdpSocketOccupiedTable p.udp us n)
    (count : p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count us'.udp.rows = ok n')
    (later : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      p.udp.fictionet_layer_udpmemoryMemoryInst us.udp ≠ ok 0#u64) :
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      p.udp.fictionet_layer_udpmemoryMemoryInst us'.udp ≠ ok 0#u64 := fun now_ => by
  have rows := p.storage.udpLayer.rows
  obtain ⟨i, next, busy, free⟩ := UdpLayerTop.wake_now _ rows count now_
  rcases reused.back rows busy.row with ⟨row, was, one⟩ | ⟨-, _, _, bare⟩
  · cases one with
    | same => exact later (UdpLayerTop.wake_ready _ rows table.rowCount
        ⟨(udpRowsOkOfLawful rows).inside table.rowCount was, was, busy.nonempty⟩ free)
    | settled idle => exact busy.nonempty idle
    | refit _ _ refit => exact busy.nonempty refit.off.2
  · exact busy.nonempty (by rw [bare.unbound]; rfl)

/-- **UDP wakes after the clock where the poll ends**, when the device refused nothing and turns inside the host
are left. -/
theorem egress_loop_udp_later (laws : PublicPollStepLaws p) {start out : p.State} {before changed : Bool}
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start out before changed)
    (answered : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed true)
    (left : out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT) (here : PublicLoopState p isIp start)
    (leftOut : udpEmpty = true → ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us start.sockets.udp)
    {last : p.Sockets} (swept : StackEffect.UdpSwept p.udp out.sockets.udp last.udp)
    (told : last.udp.udp.send_error = none) {wake : U64} (read : udpLayerWake p.udp last = ok wake) :
    out.ifaceState.stack.last_now.val < wake.val := by
  have rows := p.storage.udpLayer.rows
  have reused := swept.reused p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory
  have since := egressLoopRun_pollFrame p.storage.udpLayer.rows p.storage.udpEntries run
  obtain ⟨⟨_, at_, _⟩, _, _, started, _, ended, rfl⟩ := answered.last_round laws rfl left here .nothing fun _ _ => trivial
  have table := at_.udp.carrier.table
  have early := at_.clock_early
  obtain ⟨_, before_⟩ := UdpLayerTop.udp_wake_returns rows table.rowCount
  have later := ended.udp_later table early
    (fun empty => (leftOut (started empty)).imp fun _ => And.imp_right (·.trans since))
    (by rw [reused.layer] at told; exact told) before_
  obtain ⟨_, count, -⟩ := reused.made _ table.rowCount
  have := UdpLayerTop.wake_far _ rows count read fun zero => reused_not_now reused table count
    (fun now_ => by cases Library.ok_inj (before_.symm.trans now_); exact absurd later (Nat.not_lt_zero _)) (zero ▸ read)
  omega

end StackGlue.Poll
