import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Glue.PollAppliedAtReturn
import StackProofs.Top.Glue.PollBareSilent
import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinPrefix
import StackProofs.Top.Glue.PollReturnsTcpTablePolls

/-! # The first frame of a poll

`Unread`: what stands in a poll before it took a frame. The interface shows the addresses that IP holds, and Link took
no frame since the poll began. `poll_first_frame` and `single_first_frame`: a poll that takes a frame takes the first
one there, and moves the TCP table from there on as polls do. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls (arrivals)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {start s s' : p.State} {m m₁ : PublicModel p}

structure Unread (start : p.State) (m : PublicModel p) (s : p.State) (next : PublicModel p) : Prop where
  reached : PublicReached p s next
  follows : ∃ seen, m.Follows seen next ∧ arrivals (PublicObservation.links seen) = []
  limit : s.ifaceState.stack.link.receive_limit = start.ifaceState.stack.link.receive_limit
  context : s.ifaceState.cx = start.ifaceState.cx
  applied : s.ifaceState.changed = false

/-- The acquiring mark leaves the clock. -/
private theorem acquiring_clock {a b : Stack p.R p.MB} {active : Bool} (run : Stack.set_acquiring4 a active = ok b) :
    b.last_now = a.last_now := by
  unfold Stack.set_acquiring4 at run
  split at run <;> (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; rfl)

private theorem left_clock {a b : Stack p.R p.MB} {acquiring : Bool}
    (leave : (if acquiring = true then a.set_acquiring4 false else ok a) = ok b) : b.last_now = a.last_now := by
  split at leave
  · exact acquiring_clock leave
  · cases Library.ok_inj leave; rfl

/-- Link took no frame when the device was not called. -/
private theorem no_arrival {T : U64} {told : Prop} {next : PublicModel p} {seen : List (PublicObservation p)}
    (ran : PublicPollSeen (T := T) (told := told) p s s' m (PublicNoDevice s s') next seen) :
    arrivals (PublicObservation.links seen) = [] := by
  have none_ := ran.frames.trans (deviceLinkFrames_keptAt seen ran.read ran.overLimit)
  rw [ran.device.1, List.filterMap_nil, linkDeviceFrames, List.filterMap_eq_nil_iff] at none_
  refine List.filterMap_eq_nil_iff.mpr fun e inside => ?_
  have := none_ e inside
  cases e <;> first | rfl | cases this

/-- The clock and the settings, with which every poll begins. -/
private theorem Unread.begun (reached : PublicReached p start m) {timestamp eff : time.Instant} {timed cfg : p.Iface}
    (advance : iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    ∃ next, Unread start m ((start.withIface cfg).withSockets
      (clockedSockets start.sockets timed.stack.last_now)) next := by
  obtain ⟨_, next, seen, _, ran, -⟩ := public_poll_clock_ran (public_poll_step_laws p) advance routes reached
  refine ⟨next, ran.there, ⟨seen, ran.follows, no_arrival ran⟩, ran.limit, ?_, routes_clear routes⟩
  refine Eq.trans ?_ (advance_time_keeps_context advance)
  split at routes
  · exact routes_due_keeps_context routes
  · cases Library.ok_inj routes; rfl

/-- A step that does not call the device. -/
private theorem Unread.quiet {made} {extra : PublicModel p → Prop} (at_ : Unread start m s m₁)
    (ran : PublicQuiet p s s' m₁ made extra) (context : s'.ifaceState.cx = s.ifaceState.cx := by rfl)
    (changed : s'.ifaceState.changed = s.ifaceState.changed := by rfl) :
    ∃ next, Unread start m s' next ∧ extra next := by
  obtain ⟨_, next, seen, _, ran, done, _⟩ := ran
  obtain ⟨before, follows, none_⟩ := at_.follows
  refine ⟨next, ⟨ran.there, ⟨before ++ seen, follows.trans ran.follows, ?_⟩, ran.limit.trans at_.limit,
    context.trans at_.context, changed.trans at_.applied⟩, done⟩
  rw [PublicObservation.links_append, Machines.Calls.arrivals_append, none_, no_arrival ran]
  rfl

private theorem Unread.pull {quiet : Bool} {next : p.Iface} {set : p.Sockets} (at_ : Unread start m s m₁)
    (synced : PublicSynced p s m₁)
    (ran : iface.InterfaceOf.pull_phase p.tcp p.udp s.ifaceState s.sockets = ok (quiet, next, set)) :
    ∃ m', Unread start m ⟨next, s.dev, set⟩ m' ∧ PublicSynced p ⟨next, s.dev, set⟩ m' :=
  at_.quiet (public_pull_phase_ran (public_poll_step_laws p) ran at_.reached synced) (pull_phase_keeps_context ran)
    (pull_phase_keeps_installed_routes p.tcp p.udp ran).2.2

private theorem Unread.acquiring {active : Bool} {next : Stack p.R p.MB} (at_ : Unread start m s m₁)
    (synced : PublicSynced p s m₁) (ran : Stack.set_acquiring4 s.ifaceState.stack active = ok next) :
    ∃ m', Unread start m (s.withStack next) m' ∧ PublicSynced p (s.withStack next) m' :=
  at_.quiet (public_acquiring_ran (public_poll_step_laws p) ran at_.reached synced)

private theorem Unread.sync {cfg : p.Iface} {set synced : p.Sockets} {dev : p.D}
    (at_ : Unread start m ⟨cfg, dev, set⟩ m₁)
    (ran : FirstSocketSync p.tcp p.udp cfg set synced) :
    ∃ m', Unread start m ⟨cfg, dev, synced⟩ m' ∧ PublicSynced p ⟨cfg, dev, synced⟩ m' := by
  have laws := public_poll_step_laws p
  cases ran with
  | matched same => exact ⟨_, at_, PublicPollAt.synced_of_settled at_.reached (.inr same)⟩
  | regular _ _ ran => exact at_.quiet (public_slow_sync_ran laws (state := ⟨cfg, dev, set⟩) ran at_.reached)
  | bootstrap _ _ test ran => exact at_.quiet (public_sync_ran laws (state := ⟨cfg, dev, set⟩) test ran at_.reached)

/-- The first frame `frame` of a call from `start` to `after`: the call delivered it in the state `mid`, and it left the
sockets `set`. -/
structure FirstFrame (start : p.State) (m : PublicModel p) (frame : Slice U8) (after mid : p.State)
    (next : PublicModel p)
    (stack : Stack p.R p.MB) (set : p.Sockets) : Prop where
  unread : Unread start m mid next
  synced : PublicSynced p mid next
  delivered : Stack.deliver_frame (socketUpper p.tcp p.udp) mid.ifaceState.stack mid.sockets frame = ok (stack, set)
  moved : ∃ reads, TcpTablePolled p.tcp p.udp reads set.tcp after.sockets

/-- The first frame of a receive loop, and what the rest of the loop moves of the TCP table. -/
private theorem loop_first {isIp acquiring : Bool} {now : time.Instant} {s : p.Iface} {dev : p.D} {set : p.Sockets}
    {frame : Slice U8} {more : List (Slice U8)} {result : Bool × p.Iface × p.D × p.Sockets} (reads : U64)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.driver p.tcp p.udp s now dev set = ok result)
    (medium : acquiring = false → isIp = isIpMediumBool s.stack.link.medium)
    (trace : RxDeviceTrace p.driver now dev (frame :: more) result.2.2.1) :
    ∃ stack set', Stack.deliver_frame (socketUpper p.tcp p.udp) s.stack set frame = ok (stack, set') ∧
      TcpSocketsPolled p.tcp reads set'.tcp result.2.2.2.tcp ∧ result.2.1.stack.last_now = s.stack.last_now := by
  have fits := fun plain => have is := medium_of_isIpMediumBool (medium plain); And.intro is.1 is.2.1
  cases (receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp now s dev set false result).1 run with
  | stop none_ => cases trace with | frame some_ => cases (Library.ok_pair_inj (none_.symm.trans some_)).1
  | @step _ stack _ _ _ _ set' _ _ _ taken delivered _ tail =>
    cases trace with
    | frame some_ =>
      cases (Library.ok_pair_inj (taken.symm.trans some_)).1
      rw [deliver_branch_eq isIp acquiring p.tcp p.udp s.stack set frame fits] at delivered
      obtain ⟨clock, _, same⟩ := deliver_frame_keeps_fields (socketUpper p.tcp p.udp) delivered
      obtain ⟨polled, still⟩ := receive_loop_tcp_polled (reads := reads) p.storage.tcpLayer.rows tail (by
        dsimp only; rw [same]; exact fits)
      exact ⟨stack, set', delivered, polled, still.trans clock⟩

/-- `poll` takes its first frame. -/
theorem poll_first_frame (reached : PublicReached p start m) {timestamp : time.Instant} {answer : iface.PollResult}
    {after : p.State} (run : iface.InterfaceOf.poll p.driver p.tcp p.udp start.ifaceState timestamp
      start.dev start.sockets =
      ok (answer, after.toTuple)) {frame : Slice U8} {more : List (Slice U8)}
    (trace : ∃ input, pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input ∧
      RxDeviceTrace p.driver input.now start.dev (frame :: more) input.state.dev) :
    ∃ mid next stack set, FirstFrame start m frame after mid next stack set := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, -, -, -⟩ := (public_poll_run_iff ..).1 run
  obtain ⟨_, same, trace⟩ := trace
  cases Library.ok_inj (same.symm.trans prepared)
  have rows := p.storage.tcpLayer.rows
  have loop := egress_loop_tcp_polled rows egress
  obtain ⟨tick, timed, cfg, synced, advance, routes, sync, last⟩ := pollBeforeEgress_first_socket_phase _ _ _ prepared
  obtain ⟨_, at0⟩ := Unread.begun reached advance routes
  obtain ⟨_, at1, synced1⟩ := at0.sync sync
  cases last with
  | @regular isIp _ _ _ _ rxIface _ _ _ rxSockets _ pull rx last =>
    obtain ⟨_, at2, synced2⟩ := at1.pull synced1 pull
    obtain ⟨_, follows, _⟩ := at2.follows
    obtain ⟨stack, set, delivered, polled, clock⟩ := loop_first _ rx (fun _ => by
      rw [show isIp = _ from (pollBeforeEgress_medium_and_isIp prepared).2.1, reached.lower.medium, ← follows.base]
      exact congrArg _ at2.reached.lower.medium.symm) trace
    have bound := le_of_eq_of_le clock at2.reached.lower.maxTime
    obtain ⟨pulled, still⟩ := pull_phase_tcp_polled rows p.storage.tcpEntries bound last
    exact ⟨_, _, stack, set, at2, synced2, delivered, _,
      .swept ((polled.trans pulled).trans (loop.tcp (le_of_eq_of_le still bound))) sweep⟩
  | bootstrap refresh pull prepare enter rx leave last =>
    have laws := public_poll_step_laws p
    obtain ⟨_, at2, synced2⟩ := at1.quiet (public_bootstrap_read_ran laws refresh at1.reached synced1)
    obtain ⟨_, at3, synced3⟩ := at2.pull synced2 pull
    obtain ⟨_, at4, synced4⟩ := at3.quiet (public_prepare_ran laws prepare at3.reached)
    obtain ⟨_, at5, synced5⟩ := at4.acquiring synced4 enter
    obtain ⟨stack, set, delivered, polled, clock⟩ := loop_first _ rx nofun trace
    have bound := le_of_eq_of_le ((acquiring_clock leave).trans clock) at5.reached.lower.maxTime
    obtain ⟨pulled, still⟩ := pull_phase_tcp_polled rows p.storage.tcpEntries bound last
    exact ⟨_, _, stack, set, at5, synced5, delivered, _,
      .swept ((polled.trans pulled).trans (loop.tcp (le_of_eq_of_le still bound))) sweep⟩

/-- `poll_ingress_single` takes its frame. -/
theorem single_first_frame (reached : PublicReached p start m) {timestamp eff : time.Instant} {timed cfg : p.Iface}
    {acquiring active : Bool} {ready after : p.State} {frame : Slice U8} {answer : iface.PollIngressSingleResult}
    (run : IngressSingleRun p.driver p.tcp p.udp timestamp start eff timed cfg acquiring active ready
      (some frame) answer after) :
    ∃ mid next stack set, FirstFrame start m frame after mid next stack set := by
  obtain ⟨advance, routes, entry, dev, receive⟩ := run
  obtain ⟨cfg', _, asked⟩ := ready
  cases dev
  obtain ⟨_, at0⟩ := Unread.begun reached advance routes
  have laws := public_poll_step_laws p
  have ready : ∃ next, Unread start m ⟨cfg', start.dev, asked⟩ next ∧ PublicSynced p ⟨cfg', start.dev, asked⟩ next := by
    cases entry with
    | matched same pull =>
      obtain ⟨_, at1, synced1⟩ := at0.sync (.matched same)
      exact at1.pull synced1 pull
    | regular other none_ sync pull =>
      obtain ⟨_, at1, synced1⟩ := at0.sync (.regular other none_ sync)
      exact at1.pull synced1 pull
    | acquiring _ _ prepare pull again =>
      obtain ⟨_, at1, synced1⟩ := at0.quiet (public_prepare_ran laws prepare at0.reached)
      obtain ⟨_, at2, synced2⟩ := at1.pull synced1 pull
      exact at2.quiet (public_prepare_ran laws again at2.reached)
  obtain ⟨_, at1, synced1⟩ := ready
  cases receive with
  | @frame _ _ _ entered _ _ final' _ _ _ _ _ _ _ _ _ enter deliver leave _ pull finish _ =>
    obtain ⟨next, at2, synced2⟩ : ∃ next, Unread start m ⟨{ cfg' with stack := entered }, start.dev, asked⟩ next ∧
        PublicSynced p ⟨{ cfg' with stack := entered }, start.dev, asked⟩ next := by
      split at enter
      · exact at1.acquiring synced1 enter
      · cases Library.ok_inj enter; exact ⟨_, at1, synced1⟩
    have still := (deliver_frame_keeps_fields (socketUpper p.tcp p.udp) deliver).1
    have clock := (left_clock leave).trans still
    obtain ⟨pulled, -⟩ := pull_phase_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries
      (le_of_eq_of_le clock at2.reached.lower.maxTime) pull
    unfold sockets.upper.SocketSet.finish_poll at finish
    refine ⟨_, _, _, _, at2, synced2, deliver, final'.stack.last_now, .swept (pulled.trans ?_) finish⟩
    exact .of_host rfl rfl rfl (fun _ => .refl _) (fun _ => rfl) id fun _ same => ⟨same, .refl _⟩

/-- **A finished poll that read frames** took the first of them there. -/
theorem first_frame_read {after : p.State} {call : PublicCall p start after} (reached : PublicReached p start m)
    {step : Step}
    (ran : RunStepOf call step) (finished : FinishesPoll (shownBy call)) {f : List U8} {more : List (List U8)}
    (read : step.read = f :: more) :
    ∃ frame : Slice U8, frame.val = f ∧ ∃ mid next stack set, FirstFrame start m frame after mid next stack set := by
  obtain ⟨_, _, _, _, ordered, -⟩ :=
    call.ordered reached fun _ => public_call_steps call reached
  cases call with
  | poll timestamp answer _ run =>
    obtain ⟨input, frames, _, prepared, trace, -, events⟩ := ordered.valid.device
    rw [(run_lists ordered ran events).1] at read
    obtain ⟨frame, _, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp read
    exact ⟨frame, rfl, poll_first_frame reached run ⟨input, prepared, trace⟩⟩
  | pollIngressSingle timestamp answer _ run =>
    obtain ⟨_, _, _, _, _, _, frame, single, events⟩ := ordered.valid.device
    rw [(run_lists (tx := []) ordered ran (events.trans (List.append_nil _).symm)).1] at read
    cases frame with
    | none => cases read
    | some frame => exact ⟨frame, (List.cons.inj read).1, single_first_frame reached single⟩
  | pollEgress timestamp answer _ run =>
    obtain ⟨_, _, _, -, -, events⟩ := ordered.valid.device
    cases (run_lists (rx := []) ordered ran events).1.symm.trans read
  | _ => cases finished

#print axioms poll_first_frame
#print axioms single_first_frame
#print axioms first_frame_read

end StackAccept
