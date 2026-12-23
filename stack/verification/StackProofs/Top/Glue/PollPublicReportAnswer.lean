import StackProofs.Top.Glue.PollReportMarksEgress
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressAnswer
import StackProofs.Top.Glue.PollReceiveLoop

/-! # A poll that hands a socket a report does not answer `None`

A poll pulls in three places: before its egress loop (`poll` twice, once before its frames
and once after them), inside the loop after a turn that must be tried again, and in the
sweep of closed sockets at its end. A report handed up before the loop marks the sockets,
and the marks last to the end of the poll, which reads them. The loop and the sweep say it
themselves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {timestamp : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What a poll that answers `None` did from its egress loop on: the loop pulled nothing,
and the sweep at the end found no report. -/
structure EndsSilent (driver : device.Device D) (now : time.Instant) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (isIp : Bool) (start : Socks) (mid : State) : Prop where
  loop : EgressLoopNoPull driver now tcp udp isIp start mid
  sweep : ¬ (mid.sockets.tcp.touched = true ∧ mid.sockets.tcp.pending = true ∧
    StackEffect.SweepHasReport tcp mid.sockets.tcp)

private theorem ends_silent {now : time.Instant} {isIp udpEmpty : Bool} {start mid : State} {before changed swept : Bool}
    {after : Socks} (loop : EgressLoopRun driver now tcp udp isIp udpEmpty start mid before changed)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, after))
    (none_ : iface.poll_result_of (changed || swept) = ok .None) :
    before = false ∧ changed = false ∧ ¬ SocketsMarked start.sockets ∧
      EndsSilent driver now tcp udp isIp start.sockets mid := by
  obtain ⟨kept, bit⟩ := egress_loop_keeps_marks loop
  obtain ⟨⟨told, swept_, told_⟩, _⟩ := finish_egress_poll_answer sweep
  have quiet : (changed || swept) = false := by
    rw [StackEffect.poll_result_of_eq] at none_
    cases h : (changed || swept) with
    | false => rfl
    | true => rw [h] at none_; cases Library.ok_inj none_
  obtain ⟨rfl, rfl⟩ : changed = false ∧ swept = false := by simpa using quiet
  obtain rfl : before = false := Bool.eq_false_iff.mpr fun was => nomatch bit was
  refine ⟨rfl, rfl, fun mark => ?_, egress_loop_no_pull loop, fun had => ?_⟩
  · rcases kept.marked mark with arrived | ⟨touched, reported⟩
    · simp [arrived] at swept_
    · simp [touched, reported] at swept_
  · simp [told_.mpr had, had.1] at swept_

/-- The sockets the one pull of a `poll_egress` before its loop starts from, by the calls from
the synced sockets to the loop's own start. -/
inductive EgressPullFrom (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (cfg : iface.InterfaceOf R MB) (synced : Socks) (entry : State) : Socks → Prop where
  | regular {quiet : Bool}
      (pull : iface.InterfaceOf.pull_phase tcp udp cfg synced = ok (quiet, entry.ifaceState, entry.sockets)) :
      EgressPullFrom tcp udp cfg synced entry synced
  /-- A socket acquires its IPv4 address: that mark is read before the pull and after it. -/
  | acquiring {firstActive quiet active : Bool} {first pulled : Socks}
      (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (firstActive, first))
      (pull : iface.InterfaceOf.pull_phase tcp udp cfg first = ok (quiet, entry.ifaceState, pulled))
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp entry.ifaceState pulled =
        ok (active, entry.sockets)) :
      EgressPullFrom tcp udp cfg synced entry first

/-- A `poll_egress` that answers `None` handed no socket a report: not in the pull before its
loop, not in the loop, not in the sweep. -/
theorem poll_egress_none_no_report {before after : State}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (.None, after.toTuple)) :
    ∃ eff timed cfg synced isIp entry mid changed swept pullFrom,
      StandaloneEgressRun driver tcp udp timestamp before eff timed cfg synced isIp entry mid changed swept .None after ∧
      EgressPullFrom tcp udp cfg synced entry pullFrom ∧ ¬ PullPhaseHandsUp tcp udp cfg pullFrom ∧
      EndsSilent driver eff tcp udp isIp entry.sockets mid := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, calls⟩ :=
    (standalone_egress_run_iff driver tcp udp).mp run
  obtain ⟨_, _, silent, ends⟩ := ends_silent calls.loop calls.sweep calls.answer
  suffices ∃ pullFrom, EgressPullFrom tcp udp cfg synced entry pullFrom ∧ ¬ PullPhaseHandsUp tcp udp cfg pullFrom from
    let ⟨pullFrom, chain, none_⟩ := this
    ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, pullFrom, calls, chain, none_, ends⟩
  have regular : ∀ {quiet}, iface.InterfaceOf.pull_phase tcp udp cfg synced = ok (quiet, entry.ifaceState, entry.sockets) →
      ∃ pullFrom, EgressPullFrom tcp udp cfg synced entry pullFrom ∧ ¬ PullPhaseHandsUp tcp udp cfg pullFrom :=
    fun pull => ⟨synced, .regular pull, fun hands => silent ((pull_phase_marks pull).2 hands)⟩
  have acquiring : ∀ {firstActive quiet active first pulled},
      sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (firstActive, first) →
      iface.InterfaceOf.pull_phase tcp udp cfg first = ok (quiet, entry.ifaceState, pulled) →
      iface.InterfaceOf.prepare_sockets_bootstrap tcp udp entry.ifaceState pulled = ok (active, entry.sockets) →
      ∃ pullFrom, EgressPullFrom tcp udp cfg synced entry pullFrom ∧ ¬ PullPhaseHandsUp tcp udp cfg pullFrom :=
    fun refresh pull prepare => ⟨_, .acquiring refresh pull prepare, fun hands =>
      silent ((prepare_sockets_bootstrap_marks prepare).marked ((pull_phase_marks pull).2 hands))⟩
  have entered := calls.entered
  clear silent ends calls run
  generalize entry.sockets = last, entry.ifaceState = final at regular acquiring entered
  cases entered with
  | matched _ pull => exact regular pull
  | regular _ _ _ pull => exact regular pull
  | acquiring _ _ _ _ refresh pull prepare => exact acquiring refresh pull prepare

/-- Where the two pulls of a `poll` before its egress loop start, by the calls from the synced
sockets to the loop's own start: `first` at the poll's settings before the device is asked for
frames, `last` at `held` after it. -/
inductive PollPullsFrom (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (cfg : iface.InterfaceOf R MB) (tick : time.Instant) (dev : D)
    (synced : Socks) (input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr) :
    Socks → iface.InterfaceOf R MB → Socks → Prop where
  | regular {isIp beforeRx quiet : Bool} {beforeRxIface held : iface.InterfaceOf R MB} {beforeRxSockets last : Socks}
      (firstPull : iface.InterfaceOf.pull_phase tcp udp cfg synced = ok (beforeRx, beforeRxIface, beforeRxSockets))
      (rx : iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp beforeRxIface tick dev beforeRxSockets =
        ok (input.received, held, input.state.dev, last))
      (lastPull : iface.InterfaceOf.pull_phase tcp udp held last =
        ok (quiet, input.state.ifaceState, input.state.sockets)) :
      PollPullsFrom driver tcp udp cfg tick dev synced input synced held last
  | acquiring {firstActive beforeRx active afterRx : Bool} {first beforeRxSockets waiting last : Socks}
      {beforeRxIface rxIface : iface.InterfaceOf R MB} {acquiring cleared : Stack R MB}
      (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (firstActive, first))
      (firstPull : iface.InterfaceOf.pull_phase tcp udp cfg first = ok (beforeRx, beforeRxIface, beforeRxSockets))
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp beforeRxIface beforeRxSockets = ok (active, waiting))
      (acquire : Stack.set_acquiring4 beforeRxIface.stack active = ok acquiring)
      (rx : iface.ingress.InterfaceOf.receive_frames false true driver tcp udp { beforeRxIface with stack := acquiring }
        tick dev waiting = ok (input.received, rxIface, input.state.dev, last))
      (clear : Stack.set_acquiring4 rxIface.stack false = ok cleared)
      (lastPull : iface.InterfaceOf.pull_phase tcp udp { rxIface with stack := cleared } last =
        ok (afterRx, input.state.ifaceState, input.state.sockets)) :
      PollPullsFrom driver tcp udp cfg tick dev synced input first { rxIface with stack := cleared } last

/-- With no frame the sockets come back from the device as they went. -/
private theorem receive_none_kept {isIp acquiring : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Socks}
    {tick : time.Instant}
    (rx : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick dev ss =
      ok (false, s', dev', ss')) : ss' = ss := by
  have stays : ∀ {s : iface.InterfaceOf R MB} {d : D} {ss : Socks} {was : Bool} {out},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s d ss was out → was = true → out.1 = true := by
    intro _ _ _ _ _ walk
    induction walk with
    | stop _ => exact id
    | step _ _ _ _ ih => exact fun _ => ih rfl
  cases (receive_frames_loop_iff isIp acquiring driver tcp udp tick s dev ss false _).mp rx with
  | stop _ => rfl
  | step _ _ _ tail => cases stays tail rfl

/-- A `poll` that answers `None` took no frame and handed no socket a report: not in the pull
before the device was asked, not in the one after it, not in the loop, not in the sweep. -/
theorem poll_none_no_report {before after : State}
    (run : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (.None, after.toTuple)) :
    ∃ tick timed cfg synced input mid first held last,
      iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (tick, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      FirstSocketSync tcp udp cfg (clockedSockets before.sockets timed.stack.last_now) synced ∧
      pollBeforeEgress driver tcp udp before timestamp = ok input ∧ input.received = false ∧
      PollPullsFrom driver tcp udp cfg tick before.dev synced input first held last ∧
      ¬ PullPhaseHandsUp tcp udp cfg first ∧ ¬ PullPhaseHandsUp tcp udp held last ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid false false ∧
      EndsSilent driver input.now tcp udp input.isIp input.state.sockets mid := by
  obtain ⟨input, mid, changed, swept, prepared, loop, sweep, answer, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp .None).mp run
  obtain ⟨received, rfl, silent, ends⟩ := ends_silent loop sweep answer
  obtain ⟨tick, timed, cfg, synced, advanced, routes, sync, rest⟩ :=
    pollBeforeEgress_first_socket_phase driver tcp udp prepared
  rw [received] at loop
  suffices ∃ first held last, PollPullsFrom driver tcp udp cfg tick before.dev synced input first held last ∧
      ¬ PullPhaseHandsUp tcp udp cfg first ∧ ¬ PullPhaseHandsUp tcp udp held last from
    let ⟨first, held, last, chain, one, two⟩ := this
    ⟨tick, timed, cfg, synced, input, mid, first, held, last, advanced, routes, sync, prepared, received, chain, one, two,
      loop, ends⟩
  cases rest with
  | regular one rx two =>
    obtain rfl : _ = false := received
    obtain rfl := receive_none_kept rx
    have second := pull_phase_marks two
    exact ⟨_, _, _, .regular one rx two, fun hands => silent (second.1.marked ((pull_phase_marks one).2 hands)),
      fun hands => silent (second.2 hands)⟩
  | bootstrap refresh one prepare acquire rx clear two _ =>
    obtain rfl : _ = false := received
    obtain rfl := receive_none_kept rx
    have second := pull_phase_marks two
    exact ⟨_, _, _, .acquiring refresh one prepare acquire rx clear two,
      fun hands => silent (second.1.marked ((prepare_sockets_bootstrap_marks prepare).marked
        ((pull_phase_marks one).2 hands))), fun hands => silent (second.2 hands)⟩

#print axioms poll_egress_none_no_report
#print axioms poll_none_no_report

end StackGlue.Poll
