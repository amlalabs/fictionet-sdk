import IpLayer.Top.Rfc.IpRelClose
import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.StationStill
import StackProofs.Top.Glue.PollAppliedAtReturn
import StackProofs.Top.Glue.PollBareSilent
import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import TcpLayer.Top.Wake.ByClock

/-! # The frames of a poll, one after the other

`InPoll`: what stands in a poll that took `n` frames so far. The interface shows the addresses that IP holds, and the
model went on from the one before the poll, without a call of TCP's user. `PollFrames`: the poll delivers these frames
from here on, and then ends without another. `frames_read`: a poll that read frames is such a run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls (arrivals)
open TcpLayerTopJoin (RunsKept)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {start s s' after : p.State} {m m₁ : PublicModel p} {n k : Nat}

structure InPoll (start : p.State) (m : PublicModel p) (n : Nat) (s : p.State) (next : PublicModel p) : Prop where
  reached : PublicReached p s next
  follows : ∃ seen, m.Follows seen next ∧ (arrivals (PublicObservation.links seen)).length ≤ n ∧
    ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e
  limit : s.ifaceState.stack.link.receive_limit = start.ifaceState.stack.link.receive_limit
  station : m.base.medium = .Ethernet → s.ifaceState.stack.link.address = start.ifaceState.stack.link.address
  context : s.ifaceState.cx = start.ifaceState.cx
  applied : s.ifaceState.changed = false
  rows : RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst start.sockets.tcp.host s.sockets.tcp.host
  /-- TCP's clock is not past the stack's, if it was not before the poll. -/
  clock : start.sockets.tcp.host.clock.val ≤ start.ifaceState.stack.last_now.val →
    s.sockets.tcp.host.clock.val ≤ s.ifaceState.stack.last_now.val

/-- The poll ends from here without another frame, at the clock it has, and calls TCP for no user. -/
def PollEnds (s after : p.State) : Prop :=
  ∀ next, PublicReached p s next → PublicSynced p s next → ∃ last seen, next.Follows seen last ∧
    arrivals (PublicObservation.links seen) = [] ∧ (∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e) ∧
    PublicReached p after last ∧ after.ifaceState.stack.last_now = s.ifaceState.stack.last_now ∧
    TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets

/-- From a state `s` in a poll of `start` that took `n` frames: the poll delivers these frames and ends in `after`. -/
inductive PollFrames (start : p.State) (m : PublicModel p) (after : p.State) :
    Nat → p.State → PublicModel p → List (Slice U8) → Prop
  | over {n : Nat} {s : p.State} {next : PublicModel p} (here : InPoll start m n s next)
      (synced : PublicSynced p s next) (ends : PollEnds s after) : PollFrames start m after n s next []
  | frame {n : Nat} {s : p.State} {next last : PublicModel p} {frame : Slice U8} {more : List (Slice U8)}
      {stack : stackOn! p.link p.ip} {set : p.Sockets} {dev : p.D} (here : InPoll start m n s next)
      (synced : PublicSynced p s next)
      (delivered : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets frame = ok (stack, set))
      (rest : PollFrames start m after (n + 1) ⟨{ s.ifaceState with stack }, dev, set⟩ last more) :
      PollFrames start m after n s next (frame :: more)

/-- What the rest of the poll moves of the TCP table. -/
theorem PollFrames.moved {next : PublicModel p} {frames : List (Slice U8)}
    (run : PollFrames start m after n s next frames) :
    TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets := by
  induction run with
  | over here synced ends =>
    obtain ⟨_, _, -, -, -, -, -, moved⟩ := ends _ here.reached synced
    exact moved
  | frame _ _ delivered _ ih =>
    have one := deliver_frame_tcp_polled p.storage.tcpLayer.rows le_rfl delivered
    rw [(deliver_frame_keeps_fields _ delivered).1] at ih
    cases ih with
    | polled kept => exact .polled (one.trans kept)
    | swept kept sweep same => exact .swept (one.trans kept) sweep same

/-- The rest of the poll keeps the clock. -/
theorem PollFrames.now {next : PublicModel p} {frames : List (Slice U8)} (run : PollFrames start m after n s next frames) :
    after.ifaceState.stack.last_now = s.ifaceState.stack.last_now := by
  induction run with
  | over here synced ends =>
    obtain ⟨_, _, -, -, -, -, now, -⟩ := ends _ here.reached synced
    exact now
  | frame _ _ delivered _ ih => exact ih.trans (deliver_frame_keeps_fields _ delivered).1

/-- Whether a device event is a frame that came. -/
private def brought {D : Type} : PublicDeviceEvent D → Bool
  | .received _ => true
  | _ => false

/-- Link takes no more frames than the device gave. -/
private theorem arrivals_le {device : List (PublicDeviceEvent p.D) → Prop} {T : PollClock} {told : Prop}
    {next : PublicModel p} {seen : List (PublicObservation p)} (ran : PublicPollSeen (T := T) (told := told) p s s' m device next seen) :
    (arrivals (PublicObservation.links seen)).length ≤ (PublicObservation.device seen).countP brought := by
  have same := ran.frames.trans (deviceLinkFrames_keptAt seen ran.read ran.overLimit)
  let came : LinkDeviceFrame → Bool := fun | .received _ => true | _ => false
  have left (es : List PollLinkEv) : (arrivals es).length = (linkDeviceFrames es).countP came := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | down d | below d | offered d =>
        cases d <;> first | exact ih | exact (congrArg (· + 1) ih).trans (List.countP_cons_of_pos (by rfl)).symm
      | _ => exact ih
  rw [left, same]
  generalize PublicObservation.device seen = es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases e with
    | received f =>
      by_cases short : f.val.length ≤ s.ifaceState.stack.link.receive_limit.val <;>
        simp [List.countP_cons, keptAt, short, came, brought] at ih ⊢ <;> omega
    | _ => simpa [keptAt, came, brought] using ih

/-- No step of a poll sets the station's address. -/
private theorem still {device : List (PublicDeviceEvent p.D) → Prop} {T : PollClock} {told : Prop}
    {next : PublicModel p} {seen : List (PublicObservation p)} (reached : PublicReached p s m₁)
    (ran : PublicPollSeen (T := T) (told := told) p s s' m₁ device next seen) (ethernet : m₁.base.medium = .Ethernet) :
    s'.ifaceState.stack.link.address = s.ifaceState.stack.link.address :=
  station_still reached ran.there ran.follows (fun address here => (ran.quiet.linkNormal _ here).quiet.1 address rfl) ethernet

/-- TCP's log ends at the clock of the step or before it. -/
private theorem clock_step {next : PublicModel p} {seen : List (PublicObservation p)} {T : PollClock}
    (reached : PublicReached p s m₁) (there : PublicReached p s' next) (follows : m₁.Follows seen next)
    (timed : PublicOnClock s' m₁ next T) (early : s.sockets.tcp.host.clock.val ≤ T.now.val) :
    s'.sockets.tcp.host.clock.val ≤ s'.ifaceState.stack.last_now.val := by
  obtain ⟨more, grown, at_, -⟩ := timed.tcp
  have before : m₁.tcpRules.latest m₁.tcpLog = s.sockets.tcp.host.clock.val :=
    (TcpTop.latest_eq_host_clock reached.tcp.1 :)
  have after : next.tcpRules.latest next.tcpLog = s'.sockets.tcp.host.clock.val :=
    (TcpTop.latest_eq_host_clock there.tcp.1 :)
  have added : m₁.tcpRules.latest more ≤ max _ (m₁.tcpRules.latest m₁.tcpLog) :=
    IpLayerTop.latest_le_of_at _ _ _ at_
  rw [show next.tcpRules = m₁.tcpRules by rw [PublicModel.tcpRules, follows.base], grown, IpLayerTop.latest_append] at after
  have now : Machines.callTime T.now ≤ T.now.val := Nat.min_le_left ..
  rw [timed.time]
  omega

/-- One step of the poll, in which the device gave `k` frames at most. -/
private theorem InPoll.step {device : List (PublicDeviceEvent p.D) → Prop} {T : PollClock} {told : Prop}
    {next : PublicModel p} {seen : List (PublicObservation p)} (here : InPoll start m n s m₁)
    (ran : PublicPollSeen (T := T) (told := told) p s s' m₁ device next seen)
    (frames : ∀ es, device es → es.countP brought ≤ k)
    (rows : RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host s'.sockets.tcp.host)
    (context : s'.ifaceState.cx = s.ifaceState.cx) (changed : s'.ifaceState.changed = false)
    (time : T.now = s.ifaceState.stack.last_now := by rfl) : InPoll start m (n + k) s' next := by
  obtain ⟨before, follows, few, uncalled⟩ := here.follows
  refine ⟨ran.there, ⟨before ++ seen, follows.trans ran.follows, ?_, ?_⟩, ran.limit.trans here.limit,
    fun ethernet => (still here.reached ran (follows.base ▸ ethernet)).trans (here.station ethernet), context.trans here.context, changed, here.rows.trans rows,
    fun early => clock_step here.reached ran.there ran.follows ran.timed (time ▸ here.clock early)⟩
  · rw [PublicObservation.links_append, Machines.Calls.arrivals_append, List.length_append]
    exact Nat.add_le_add few ((arrivals_le ran).trans (frames _ ran.device))
  · rw [PublicObservation.tcps_append]
    exact fun e inside => (List.mem_append.mp inside).elim (uncalled e) (ran.quiet.noUserCall e)

private theorem no_frame {now : time.Instant} {es : List (PublicDeviceEvent p.D)}
    (sent : PublicDeviceSent p now s s' es) :
    es.countP brought ≤ 0 := by
  obtain ⟨writes, -, rfl⟩ := sent
  rw [List.countP_map]
  exact (List.countP_eq_zero.mpr fun _ _ => Bool.false_ne_true).le

private theorem no_device : ∀ es, PublicNoDevice s s' es → es.countP brought ≤ 0 := by
  rintro _ ⟨rfl, -⟩; exact Nat.le_refl _

/-- A step that does not call the device. -/
private theorem InPoll.quiet {made} {extra : PublicModel p → Prop} (here : InPoll start m n s m₁)
    (ran : PublicQuiet p s s' m₁ made extra)
    (rows : RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host s'.sockets.tcp.host := by
      exact .refl _)
    (context : s'.ifaceState.cx = s.ifaceState.cx := by rfl)
    (changed : s'.ifaceState.changed = s.ifaceState.changed := by rfl) :
    ∃ next, InPoll start m n s' next ∧ extra next := by
  obtain ⟨_, next, seen, _, ran, done, _⟩ := ran
  exact ⟨next, here.step ran no_device rows context (changed.trans here.applied), done⟩

/-- The clock and the settings, with which every poll begins. -/
private theorem InPoll.begun (reached : PublicReached p start m) {timestamp eff : time.Instant} {timed cfg : p.Iface}
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    ∃ next, InPoll start m 0 ((start.withIface cfg).withSockets
      (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)) next := by
  obtain ⟨_, next, seen, _, ran, -⟩ := public_poll_clock_ran (public_poll_step_laws p) advance routes reached
  refine ⟨next, ran.there, ⟨seen, ran.follows, (arrivals_le ran).trans (no_device _ ran.device), ran.quiet.noUserCall⟩, ran.limit,
    still reached ran, ?_,
    routes_clear routes, .of_rows rfl, fun early => clock_step reached ran.there ran.follows ran.timed
      (early.trans (advance_time_keeps_ready advance reached.lower.ready).2.1)⟩
  refine Eq.trans ?_ (advance_time_keeps_context advance)
  split at routes
  · exact routes_due_keeps_context routes
  · cases Library.ok_inj routes; rfl

private theorem InPoll.pull {quiet : Bool} {next : p.Iface} {set : p.Sockets} (here : InPoll start m n s m₁)
    (synced : PublicSynced p s m₁)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, next, set)) :
    ∃ m', InPoll start m n ⟨next, s.dev, set⟩ m' ∧ PublicSynced p ⟨next, s.dev, set⟩ m' :=
  here.quiet (public_pull_phase_ran (public_poll_step_laws p) ran here.reached synced)
    ((pull_phase_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows p.storage.tcpEntries here.reached.lower.maxTime
      ran).1.numbers p.storage.tcpLayer)
    (pull_phase_keeps_context ran) (pull_phase_keeps_installed_routes p.tcp p.udp ran).2.2

private theorem InPoll.acquiring {active : Bool} {next : stackOn! p.link p.ip} (here : InPoll start m n s m₁)
    (synced : PublicSynced p s m₁) (ran : Stack.set_acquiring4 p.link.mem p.ip.mem s.ifaceState.stack active = ok next) :
    ∃ m', InPoll start m n (s.withStack next) m' ∧ PublicSynced p (s.withStack next) m' :=
  here.quiet (public_acquiring_ran (public_poll_step_laws p) ran here.reached synced)

private theorem InPoll.prepare {active : Bool} {set : p.Sockets} (here : InPoll start m n s m₁)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (active, set)) :
    ∃ m', InPoll start m n (s.withSockets set) m' ∧ PublicSynced p (s.withSockets set) m' :=
  here.quiet (public_prepare_ran (public_poll_step_laws p) ran here.reached)
    ((prepare_sockets_bootstrap_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows ran).numbers p.storage.tcpLayer)

private theorem InPoll.sync {cfg : p.Iface} {set synced : p.Sockets} {dev : p.D}
    (here : InPoll start m n ⟨cfg, dev, set⟩ m₁)
    (ran : FirstSocketSync p.tcp p.udp cfg set synced) :
    ∃ m', InPoll start m n ⟨cfg, dev, synced⟩ m' ∧ PublicSynced p ⟨cfg, dev, synced⟩ m' := by
  have laws := public_poll_step_laws p
  have moved {next : p.Sockets} (ran : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp cfg set = ok next) :=
    (sync_sockets_slow_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows ran).numbers p.storage.tcpLayer
  cases ran with
  | matched same => exact ⟨_, here, PublicPollAt.synced_of_settled here.reached (.inr same)⟩
  | regular _ _ ran =>
    exact here.quiet (public_slow_sync_ran laws (state := ⟨cfg, dev, set⟩) ran here.reached) (moved ran)
  | bootstrap _ _ test ran =>
    refine here.quiet (public_sync_ran laws (state := ⟨cfg, dev, set⟩) test ran here.reached) ?_
    split at ran
    · exact moved ran
    · cases Library.ok_inj ran; exact .refl _

/-- The last steps of the poll read no frame. -/
private theorem PollEnds.last {now : time.Instant} {made} {extra : PublicModel p → Prop} {told : Prop}
    (ran : ∀ next, PublicReached p s next → PublicSynced p s next →
      PublicSent (told := told) p now s after next made extra)
    (moved : s.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS →
      TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets) : PollEnds s after :=
  fun next reached synced => by
  obtain ⟨_, last, seen, -, ran, -⟩ := ran next reached synced
  exact ⟨last, seen, ran.follows,
    List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((arrivals_le ran).trans (no_frame ran.device))),
    ran.quiet.noUserCall, ran.there, ran.timed.time, moved reached.lower.maxTime⟩

/-- Steps that read no frame, and then the end of the poll. -/
private theorem PollEnds.after_step {mid : p.State} {now : time.Instant} {made} {told : Prop}
    (ran : ∀ next, PublicReached p s next → PublicSynced p s next →
      PublicSent (told := told) p now s mid next made (PublicSynced p mid))
    (moved : s.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS →
      TcpSocketsPolled p.tcp s.ifaceState.stack.last_now s.sockets.tcp mid.sockets.tcp) (ends : PollEnds mid after) : PollEnds s after :=
  fun next reached synced => by
  obtain ⟨_, _, seen, -, ran, synced', -⟩ := ran next reached synced
  obtain ⟨last, more, follows, none_, quiet, there, clock, polled⟩ := ends _ ran.there synced'
  have still : arrivals (PublicObservation.links seen) = [] :=
    List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((arrivals_le ran).trans (no_frame ran.device)))
  refine ⟨last, seen ++ more, ran.follows.trans follows, ?_, ?_, there, clock.trans ran.timed.time, ?_⟩
  · rw [PublicObservation.links_append, Machines.Calls.arrivals_append, still, none_]; rfl
  · rw [PublicObservation.tcps_append]
    exact fun e inside => (List.mem_append.mp inside).elim (ran.quiet.noUserCall e) (quiet e)
  · have one := moved reached.lower.maxTime
    rw [ran.timed.time] at polled
    cases polled with
    | polled kept => exact .polled (one.trans kept)
    | swept kept sweep same => exact .swept (one.trans kept) sweep same

private theorem PollEnds.pull {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, next, set))
    (ends : PollEnds ⟨next, s.dev, set⟩ after) : PollEnds s after :=
  .after_step (now := s.ifaceState.now)
    (fun _ reached synced => .quiet (public_pull_phase_ran (public_poll_step_laws p) ran reached synced))
    (fun bound => (pull_phase_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries bound ran).1) ends

private theorem PollEnds.acquiring {acquiring active : Bool} {next : stackOn! p.link p.ip}
    (ran : (if acquiring then Stack.set_acquiring4 p.link.mem p.ip.mem s.ifaceState.stack active else ok s.ifaceState.stack) = ok next)
    (ends : PollEnds (s.withStack next) after) : PollEnds s after :=
  .after_step (now := s.ifaceState.now)
    (fun _ reached synced => .quiet (public_acquiring_if_ran (public_poll_step_laws p) ran reached synced))
    (fun _ => .refl _) ends

/-- A frame that the poll delivers. -/
private theorem InPoll.frame {now : time.Instant} {frame : Slice U8} {lent released : p.D} {stack : stackOn! p.link p.ip}
    {set : p.Sockets} (here : InPoll start m n s m₁) (synced : PublicSynced p s m₁)
    (taken : p.driver.receive s.dev now = ok (some frame, lent))
    (delivered : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets frame = ok (stack, set))
    (given : p.driver.release lent = ok released) :
    ∃ next, InPoll start m (n + 1) ⟨{ s.ifaceState with stack }, released, set⟩ next ∧
      PublicSynced p ⟨{ s.ifaceState with stack }, released, set⟩ next := by
  obtain ⟨next, seen, follows, device, read, bypass, short, over, limit, quiet, timed, there, synced', -⟩ :=
    (public_poll_step_laws p).frame taken delivered given m₁ here.reached synced
  exact ⟨next, here.step (device := (· = [.received frame]))
    ⟨follows, device, read, bypass, short, over, limit, quiet, timed, there⟩
    (by rintro _ rfl; exact Nat.le_refl _)
    ((deliver_frame_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows (Nat.zero_le _) delivered).numbers p.storage.tcpLayer) rfl
    here.applied, synced'⟩

/-- The frames of a receive loop, one after the other, and then what ends the poll after it. -/
private theorem loop_frames {isIp acquiring marked : Bool} {now : time.Instant} {s : p.Iface} {dev : p.D}
    {set : p.Sockets} {frames : List (Slice U8)} {result : Bool × p.Iface × p.D × p.Sockets}
    (run : ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s dev set marked result)
    (fits : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet))
    (trace : RxDeviceTrace p.driver now dev frames result.2.2.1) {next : PublicModel p}
    (here : InPoll start m n ⟨s, dev, set⟩ next) (synced : PublicSynced p ⟨s, dev, set⟩ next)
    (ends : PollEnds ⟨result.2.1, result.2.2.1, result.2.2.2⟩ after) :
    PollFrames start m after n ⟨s, dev, set⟩ next frames := by
  induction run generalizing n next frames with
  | stop none_ =>
    cases trace with
    | frame some_ => cases (Library.ok_pair_inj (none_.symm.trans some_)).1
    | none =>
      exact .over here synced fun next reached synced => ends next (reached.of_same_link rfl rfl rfl reached.lower
        reached.tcp reached.udp reached.crossed reached.synced) synced
  | @step _ stack _ _ _ _ set' _ _ _ taken delivered released _ ih =>
    cases trace with
    | none none_ => cases (Library.ok_pair_inj (none_.symm.trans taken)).1
    | frame some_ rel trace =>
      obtain ⟨is, rfl⟩ := Library.ok_pair_inj (taken.symm.trans some_)
      cases is
      cases Library.ok_inj (released.symm.trans rel)
      rw [deliver_branch_eq isIp acquiring p.tcp p.udp _ _ _ fits] at delivered
      obtain ⟨-, -, same⟩ := deliver_frame_keeps_fields (socketUpper p.tcp p.udp) delivered
      obtain ⟨_, here', synced'⟩ := here.frame synced taken delivered released
      exact .frame here synced delivered (ih (by dsimp only; rw [same]; exact fits) trace here' synced' ends)

/-- `poll` and the frames it takes. -/
private theorem poll_frames (reached : PublicReached p start m) {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, after.toTuple)) {frames : List (Slice U8)}
    (trace : ∃ input, pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input ∧
      RxDeviceTrace p.driver input.now start.dev frames input.state.dev) :
    ∃ mid next, PollFrames start m after 0 mid next frames := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, -, sameIface, sameDev⟩ := (public_poll_run_iff ..).1 run
  obtain ⟨last, rfl⟩ : ∃ last, after = mid.withSockets last := ⟨after.sockets, by
    cases after; cases sameIface; cases sameDev; rfl⟩
  obtain ⟨_, same, trace⟩ := trace
  cases Library.ok_inj (same.symm.trans prepared)
  have laws := public_poll_step_laws p
  have clock := reached.poll_entry_clock prepared
  obtain ⟨kept, medium, -⟩ := pollBeforeEgress_medium_and_isIp prepared
  obtain ⟨_, answered, _⟩ := egress_loop_answered egress
  have ends : PollEnds input.state (mid.withSockets last) :=
    .last (fun _ reached synced =>
        (egress_and_sweep laws (kept ▸ medium) egress answered id sweep clock reached synced).weaken (fun _ h => h)
          fun _ _ _ ends => ends.1)
      fun bound =>
        have loop := egress_loop_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries egress
        .ended p.storage.tcpLayer.rows p.storage.tcpEntries (loop.clock ▸ bound) (loop.tcp bound) sweep
  obtain ⟨tick, timed, cfg, synced, advance, routes, sync, phase⟩ := pollBeforeEgress_first_socket_phase _ _ _ prepared
  obtain ⟨_, at0⟩ := InPoll.begun reached advance routes
  obtain ⟨_, at1, synced1⟩ := at0.sync sync
  cases phase with
  | @regular isIp _ _ _ _ rxIface _ rxDev _ rxSockets _ pull rx last =>
    obtain ⟨_, at2, synced2⟩ := at1.pull synced1 pull
    obtain ⟨_, follows, _⟩ := at2.follows
    have is := medium_of_isIpMediumBool (medium.trans (congrArg isIpMediumBool (reached.lower.medium.trans
      ((congrArg PublicBase.medium follows.base).symm.trans at2.reached.lower.medium.symm))))
    exact ⟨_, _, loop_frames ((receive_frames_loop_iff ..).1 rx) (fun _ => ⟨is.1, is.2.1⟩) trace at2 synced2
      (.pull (s := ⟨rxIface, rxDev, rxSockets⟩) last ends)⟩
  | @bootstrap _ _ _ _ _ _ _ _ _ rxSockets _ _ rxIface _ rxDev _ _ refresh pull prepare enter rx leave last =>
    obtain ⟨_, at2, synced2⟩ := at1.quiet (public_bootstrap_read_ran laws refresh at1.reached synced1)
      ((refreshed_polled (reads := 0#u64) refresh).numbers p.storage.tcpLayer)
    obtain ⟨_, at3, _⟩ := at2.pull synced2 pull
    obtain ⟨_, at4, synced4⟩ := at3.prepare prepare
    obtain ⟨_, at5, synced5⟩ := at4.acquiring synced4 enter
    exact ⟨_, _, loop_frames ((receive_frames_loop_iff ..).1 rx) nofun trace at5 synced5
      (.acquiring (s := ⟨rxIface, rxDev, rxSockets⟩) (acquiring := true) leave
        (.pull (s := ⟨{ rxIface with stack := _ }, rxDev, rxSockets⟩) last ends))⟩

/-- `poll_ingress_single` and the frame it takes. -/
private theorem single_frames (reached : PublicReached p start m) {timestamp eff : time.Instant} {timed cfg : p.Iface}
    {acquiring active : Bool} {ready : p.State} {frame : Slice U8} {answer : iface.PollIngressSingleResult}
    (run : IngressSingleRun p.driver p.tcp p.udp timestamp start eff timed cfg acquiring active ready
      (some frame) answer after) : ∃ mid next, PollFrames start m after 0 mid next [frame] := by
  obtain ⟨advance, routes, entry, dev, receive⟩ := run
  obtain ⟨cfg', _, asked⟩ := ready
  cases dev
  obtain ⟨_, at0⟩ := InPoll.begun reached advance routes
  have laws := public_poll_step_laws p
  obtain ⟨_, at1, synced1⟩ : ∃ next, InPoll start m 0 ⟨cfg', start.dev, asked⟩ next ∧
      PublicSynced p ⟨cfg', start.dev, asked⟩ next := by
    cases entry with
    | matched same pull =>
      obtain ⟨_, at1, synced1⟩ := at0.sync (.matched same)
      exact at1.pull synced1 pull
    | regular other none_ sync pull =>
      obtain ⟨_, at1, synced1⟩ := at0.sync (.regular other none_ sync)
      exact at1.pull synced1 pull
    | acquiring _ _ prepare pull again =>
      obtain ⟨_, at1, synced1⟩ := at0.prepare prepare
      obtain ⟨_, at2, _⟩ := at1.pull synced1 pull
      exact at2.prepare again
  cases receive with
  | @frame _ _ released entered delivered cleared final arrived pulled last _ swept _ _ take _ enter deliver leave
      release pull finish _ =>
    obtain ⟨_, at2, synced2⟩ := at1.quiet (public_acquiring_if_ran laws enter at1.reached synced1)
    obtain ⟨_, at3, synced3⟩ := at2.frame synced2 take deliver release
    refine ⟨_, _, .frame at2 synced2 deliver (.over at3 synced3 (.acquiring leave (.pull pull (.last (now := eff)
      (fun _ reached synced => .quiet (PublicPollRan.madeNone reached (laws.finishPoll
        (before := ⟨final, released, pulled⟩) finish rfl _ reached synced))) fun bound =>
        .finished p.storage.tcpLayer.rows bound (.refl _) finish))))⟩

/-- **A finished poll that read frames** delivered them one after the other. -/
theorem frames_read {call : PublicCall p start after} (reached : PublicReached p start m) {step : Step}
    (ran : RunStepOf call step) (finished : FinishesPoll (shownBy call)) (some_ : step.read ≠ []) :
    ∃ (frames : List (Slice U8)) (mid : p.State) (next : PublicModel p), step.read = frames.map (·.val) ∧
      PollFrames start m after 0 mid next frames := by
  obtain ⟨_, _, _, _, ordered, -⟩ :=
    call.ordered reached fun _ => public_call_steps call reached
  cases call with
  | poll timestamp answer _ run =>
    obtain ⟨input, frames, _, prepared, trace, -, events⟩ := ordered.valid.device
    obtain ⟨mid, next, frames_⟩ := poll_frames reached run ⟨input, prepared, trace⟩
    exact ⟨frames, mid, next, (run_lists ordered ran events).1, frames_⟩
  | pollIngressSingle timestamp answer _ run =>
    obtain ⟨_, _, _, _, _, _, frame, single, events⟩ := ordered.valid.device
    have read := (run_lists (tx := []) ordered ran (events.trans (List.append_nil _).symm)).1
    cases frame with
    | none => exact (some_ read).elim
    | some frame =>
      obtain ⟨mid, next, frames_⟩ := single_frames reached single
      exact ⟨[frame], mid, next, read, frames_⟩
  | pollEgress timestamp answer _ run =>
    obtain ⟨_, _, _, -, -, events⟩ := ordered.valid.device
    exact (some_ (run_lists (rx := []) ordered ran events).1).elim
  | _ => cases finished

end StackAccept
