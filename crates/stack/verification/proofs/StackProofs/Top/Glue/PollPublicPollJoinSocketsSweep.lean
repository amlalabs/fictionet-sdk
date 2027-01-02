import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpSwept
import StackProofs.Top.Glue.PollPublicPollJoinReportsTcp
import StackProofs.Top.Glue.PollPublicPollJoinArrivalMark

/-! # The law of the sweep -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What host calls put on TCP's history stays above TCP. -/
theorem tcpHostEvents_above {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)} :
    ∀ e ∈ tcpHostEvents calls, EvAboveOnly e := by
  intro e here
  obtain ⟨⟨_, _⟩, _, here⟩ := List.mem_flatMap.mp here
  rcases List.mem_cons.mp here with rfl | here
  · trivial
  · rcases List.mem_singleton.mp here with rfl; trivial

/-- A report on TCP's history is the answer of a host call. -/
private theorem tcpHostEvents_tells {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)} :
    (∃ e ∈ tcpHostEvents calls, TellsReport e) → ∃ call ∈ calls, TellsReport (.up (.answer call.2)) := by
  rintro ⟨e, here, report⟩
  obtain ⟨call, made, here⟩ := List.mem_flatMap.mp here
  rcases List.mem_cons.mp here with rfl | here
  · cases report
  · obtain rfl := List.mem_singleton.mp here
    exact ⟨call, made, report⟩

/-- TCP's relation at a state where it has the device MTU. -/
theorem PublicPollAt.tcpLive {before : p.State} {model : PublicModel p} (at_ : PublicPollAt p before model)
    (synced : PublicSynced p before model) :
    TcpLeftRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
      model.base.tcpCfg model.base.tcpKey model.base.cookieKey model.base.mtu before.sockets.tcp.host model.tcpLog
      model.tcpEvents := by
  have live := at_.tcp
  unfold PublicTcpReached at live
  rw [synced.tcp_at_mtu] at live
  exact live

/-- Host calls on the TCP table in a poll, once TCP has the device MTU, at the stack's clock: what they add
to TCP's log is on that clock. -/
theorem PublicPollAt.tcpRan {before : p.State} {model : PublicModel p} {next : p.TcpTable}
    (at_ : PublicPollAt p before model) (synced : PublicSynced p before model) {opens : Usize → Prop} {calls}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu opens
      before.ifaceState.stack.last_now before.sockets.tcp.host calls next.host)
    (quiet : ∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e)
    {told : Prop} (heard : SocketsMarked before.sockets ∨ (∃ call ∈ calls, TellsReport (.up (.answer call.2))) → told)
    (reports : TcpReportsKept before.sockets.tcp next (tcpHostEvents calls)) :
    PublicPollRan (told := told) p before (before.withTcp next) model (PublicNoDevice before (before.withTcp next))
      (fun last => PublicSynced p (before.withTcp next) last ∧ PublicBookStill model last ∧ last.linkLog = model.linkLog) := by
  obtain ⟨steps, after, _, _, texts, listeners, stamped⟩ := ran.stepped_left (at_.tcpLive synced)
  obtain ⟨⟨_, _, top, _⟩, _⟩ := id after
  exact (at_.tcpStep top.clock_inv.device_mtu_eq tcpHostEvents_above quiet after (stamped _ (.refl _ _))
    (heard ∘ Or.imp_right tcpHostEvents_tells) reports
      (.since top.clock_inv.device_mtu_eq (by rwa [synced.tcp_at_mtu]) (by rwa [synced.tcp_at_mtu]))
    listeners.micros).weaken
    (fun _ h => h)
    fun _ base _ h => ⟨by unfold PublicSynced; rw [base]; exact top.clock_inv.device_mtu_eq, h.2.1, h.2.2.link⟩

/-- The state after host calls on the TCP table at any times is reached, and TCP still has the device MTU. -/
theorem PublicPollAt.tcpRanReached {before : p.State} {model : PublicModel p} {next : p.TcpTable}
    (at_ : PublicPollAt p before model) (synced : PublicSynced p before model) {opens : Usize → Prop}
      {now : U64} {calls}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu opens now
      before.sockets.tcp.host calls next.host) :
    ∃ last : PublicModel p, last.base = model.base ∧ PublicPollAt p (before.withTcp next) last ∧
      PublicSynced p (before.withTcp next) last := by
  obtain ⟨steps, after, _⟩ := ran.stepped_left (at_.tcpLive synced)
  obtain ⟨⟨_, _, top, _⟩, _⟩ := id after
  exact ⟨{ model with tcpLog := model.tcpLog ++ steps, tcpEvents := model.tcpEvents ++ tcpHostEvents calls }, rfl,
    at_.tcpStepped top.clock_inv.device_mtu_eq tcpHostEvents_above after, top.clock_inv.device_mtu_eq⟩

/-- TCP's reports. Link is not called. -/
theorem public_tcp_reports_ran {p : PublicProfile} {before : p.State} {told : p.Sockets}
    (run : sockets.upper.SocketSet.pull_tcp p.tcp p.udp before.sockets before.ifaceState.stack.last_now = ok told) :
    PublicSyncedStep p (fun m last => PublicBookStill m last ∧ last.linkLog = m.linkLog) before
      (before.withSockets told) := by
  obtain ⟨more, read, reports, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp run
  intro m at_ synced
  obtain ⟨_, kept, some_, steps⟩ := tcp_pull_report_reads p.tcp reports
  have same := StackEffect.reports_taken_frame (StackEffect.tcpSockets_pull_reports_taken reports)
  refine at_.tcpRan (next := { read with touched := read.touched || more, reported := read.reported || more })
    synced (steps.hostRan (opens := fun _ => False)) (pullCalls_no_user _) ?_ ?_
  swap
  · exact List.append_nil (tcpHostEvents _) ▸ kept.reported.trans (.of_entries rfl)
  rintro (mark | tells)
  · refine SocketMarksKept.marked ?_ mark
    cases more <;> exact ⟨id, by rw [same]; simp, by rw [same]; simp⟩
  · obtain rfl : more = true := by simp [some_, pullCalls_tell tells]
    exact .inr ⟨Bool.or_true _, Bool.or_true _⟩

theorem public_sweep_law (p : PublicProfile) : PublicSweepLaw p := by
  intro before swept next run clocked
  have sweep {mid : p.State} (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp mid.sockets = ok (swept, next))
      (clocked : mid.sockets.tcp.now = mid.ifaceState.stack.last_now) :
      PublicSyncedStep p (fun m last => PublicBookStill m last ∧ last.linkLog = m.linkLog) mid (mid.withSockets next)
        (swept = true) :=
    .then (fun a b => ⟨a.1.trans b.1, b.2.trans a.2⟩) (public_udp_swept (finish_egress_poll_ran 0#u32 run).2.1)
      fun m at_ synced => by
        obtain ⟨frame, _, _, ran, quiet, told, reports⟩ := finish_egress_poll_ran m.base.mtu run
        rw [frame]
        rw [clocked] at ran
        exact (at_.tcpRan (next := next.tcp) synced ran quiet told reports).arrivalMark false
  obtain ⟨mid, (⟨_, tell⟩ | ⟨_, rfl⟩), run⟩ := StackEffect.socketSet_end_egress_poll_iff.mp run
  · refine PublicSyncedStep.then (fun a b => ⟨a.1.trans b.1, b.2.trans a.2⟩) (public_tcp_reports_ran tell)
      (sweep (mid := before.withSockets mid) run ?_)
    obtain ⟨_, _, reports, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp tell
    exact (congrArg (·.now) (StackEffect.reports_taken_frame (StackEffect.tcpSockets_pull_reports_taken reports))).trans clocked
  · exact sweep run clocked

/-- The sweep with the TCP table set to the clock of the stack. That clock is no part of the layer. -/
theorem public_clocked_sweep_ran {before : p.State} {swept : Bool} {next : p.Sockets}
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp { before.sockets with
      tcp := { before.sockets.tcp with now := before.ifaceState.stack.last_now } } = ok (swept, next)) :
    PublicSyncedStep p PublicBookStill before (before.withSockets next) (swept = true) := by
  refine .then .trans (fun m at_ synced => (public_udp_swept (finish_egress_poll_ran 0#u32 run).2.1 m at_ synced).weaken
    (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.1⟩) fun m at_ synced => ?_
  obtain ⟨frame, _, _, ran, quiet, told, reports⟩ := finish_egress_poll_ran m.base.mtu run
  rw [frame]
  exact ((at_.tcpRan (next := next.tcp) synced ran quiet told reports).weaken (fun _ h => h)
    fun _ _ _ h => ⟨h.1, h.2.1⟩).arrivalMark false

/-- The sweep leaves a reached state where TCP has the device MTU, whatever the clock of the TCP table. -/
theorem public_swept_reached {p : PublicProfile} {before : p.State} {swept : Bool} {next : p.Sockets}
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp before.sockets = ok (swept, next))
    {m : PublicModel p} (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) :
    ∃ last : PublicModel p, last.base = m.base ∧ PublicPollAt p (before.withSockets next) last ∧
      PublicSynced p (before.withSockets next) last := by
  obtain ⟨frame, left, _, ran, -⟩ := finish_egress_poll_ran m.base.mtu run
  obtain ⟨mid, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ := public_udp_swept left m at_ synced
  rw [← follows.base] at ran
  obtain ⟨last, base, there, mtu⟩ := there.tcpRanReached (next := next.tcp) synced ran
  rw [frame]
  exact ⟨last, base.trans follows.base, PublicPollAt.arrivalMark there false, mtu⟩

#print axioms public_sweep_law
#print axioms public_clocked_sweep_ran
#print axioms public_swept_reached

end StackGlue.Poll
