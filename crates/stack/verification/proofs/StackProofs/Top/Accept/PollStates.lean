import StackProofs.Top.Accept.StationStill
import StackProofs.Top.Glue.PollAppliedAtReturn
import StackProofs.Top.Glue.PollBareSilent
import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import StackProofs.Top.Glue.TcpClockKept
import TcpLayer.Top.Wake.ByClock

/-! # The states of a poll

`PollKeeps`: what every state in a poll has of the state before it. `PollThrough`: a state that the poll went through, with a
model that says it is one. `EndsAt`: from here to the end the poll keeps the clock, and what it does to the TCP table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (RunsKept)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {start s s' after : p.State} {m m₁ : PublicModel p}

/-- What a state `s` in a poll has of the state `start` before it. -/
structure PollKeeps (medium : fictionet_layer_link.Medium) (start s : p.State) : Prop where
  limit : s.ifaceState.stack.link.receive_limit = start.ifaceState.stack.link.receive_limit
  station : medium = .Ethernet → s.ifaceState.stack.link.address = start.ifaceState.stack.link.address
  context : s.ifaceState.cx = start.ifaceState.cx
  applied : s.ifaceState.changed = false
  rows : RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst start.sockets.tcp.host s.sockets.tcp.host
  /-- TCP's clock is not past the stack's, if it was not before the poll. -/
  clock : start.sockets.tcp.host.clock.val ≤ start.ifaceState.stack.last_now.val →
    s.sockets.tcp.host.clock.val ≤ s.ifaceState.stack.last_now.val

/-- The poll of `start` went through `s`, of which `next` is a model. -/
structure PollThrough (start : p.State) (m : PublicModel p) (s : p.State) (next : PublicModel p) : Prop where
  reached : PublicReached p s next
  base : next.base = m.base
  keeps : PollKeeps m.base.medium start s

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
  rw [timed.time]
  exact PublicTcpClock.step (TcpTop.latest_eq_host_clock reached.tcp.1 :)
    (TcpTop.latest_eq_host_clock there.tcp.1 :) follows timed early
    (Nat.min_le_left ..)

/-- One step of the poll. -/
private theorem PollThrough.step {device : List (PublicDeviceEvent p.D) → Prop} {T : PollClock} {told : Prop}
    {next : PublicModel p} {seen : List (PublicObservation p)} (here : PollThrough start m s m₁)
    (ran : PublicPollSeen (T := T) (told := told) p s s' m₁ device next seen)
    (rows : RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host s'.sockets.tcp.host)
    (context : s'.ifaceState.cx = s.ifaceState.cx) (changed : s'.ifaceState.changed = false)
    (time : T.now = s.ifaceState.stack.last_now := by rfl) : PollThrough start m s' next where
  reached := ran.there
  base := ran.follows.base.trans here.base
  keeps :=
    { limit := ran.limit.trans here.keeps.limit
      station := fun ethernet => (still here.reached ran (here.base ▸ ethernet)).trans (here.keeps.station ethernet)
      context := context.trans here.keeps.context
      applied := changed
      rows := here.keeps.rows.trans rows
      clock := fun early => clock_step here.reached ran.there ran.follows ran.timed (time ▸ here.keeps.clock early) }

/-- A step that does not call the device. -/
private theorem PollThrough.quiet {made} {extra : PublicModel p → Prop} (here : PollThrough start m s m₁)
    (ran : PublicQuiet p s s' m₁ made extra)
    (rows : RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host s'.sockets.tcp.host := by
      exact .refl _)
    (context : s'.ifaceState.cx = s.ifaceState.cx := by rfl)
    (changed : s'.ifaceState.changed = s.ifaceState.changed := by rfl) :
    ∃ next, PollThrough start m s' next ∧ extra next := by
  obtain ⟨_, next, seen, _, ran, done, _⟩ := ran
  exact ⟨next, here.step ran rows context (changed.trans here.keeps.applied), done⟩

/-- The clock and the settings, with which every poll begins. -/
theorem PollThrough.begun (reached : PublicReached p start m) {timestamp eff : fictionet_core.Time} {timed cfg : p.Iface}
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    ∃ next, PollThrough start m ((start.withIface cfg).withSockets
      (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)) next := by
  obtain ⟨_, next, seen, _, ran, -⟩ := public_poll_clock_ran (public_poll_step_laws p) advance routes reached
  refine ⟨next, ran.there, ran.follows.base, ran.limit, still reached ran, ?_, routes_clear routes, .of_rows rfl,
    fun early => clock_step reached ran.there ran.follows ran.timed
      (early.trans (advance_time_keeps_ready advance reached.lower.ready).2.1)⟩
  refine Eq.trans ?_ (advance_time_keeps_context advance)
  split at routes
  · exact routes_due_keeps_context routes
  · cases Library.ok_inj routes; rfl

theorem PollThrough.pull {quiet : Bool} {next : p.Iface} {set : p.Sockets} (here : PollThrough start m s m₁)
    (synced : PublicSynced p s m₁)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, next, set)) :
    ∃ m', PollThrough start m ⟨next, s.dev, set⟩ m' ∧ PublicSynced p ⟨next, s.dev, set⟩ m' :=
  here.quiet (public_pull_phase_ran (public_poll_step_laws p) ran here.reached synced)
    ((pull_phase_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows p.storage.tcpEntries here.reached.lower.maxTime
      ran).1.numbers p.storage.tcpLayer)
    (pull_phase_keeps_context ran) (pull_phase_keeps_installed_routes p.tcp p.udp ran).2.2

theorem PollThrough.acquiring {acquiring active : Bool} {next : stackOn! p.link p.ip} (here : PollThrough start m s m₁)
    (synced : PublicSynced p s m₁)
    (ran : (if acquiring then Stack.set_acquiring4 p.link.mem p.ip.mem s.ifaceState.stack active else ok s.ifaceState.stack)
      = ok next) :
    ∃ m', PollThrough start m (s.withStack next) m' ∧ PublicSynced p (s.withStack next) m' :=
  here.quiet (public_acquiring_if_ran (public_poll_step_laws p) ran here.reached synced)

theorem PollThrough.prepare {active : Bool} {set : p.Sockets} (here : PollThrough start m s m₁)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (active, set)) :
    ∃ m', PollThrough start m (s.withSockets set) m' ∧ PublicSynced p (s.withSockets set) m' :=
  here.quiet (public_prepare_ran (public_poll_step_laws p) ran here.reached)
    ((prepare_sockets_bootstrap_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows ran).numbers p.storage.tcpLayer)

/-- The sockets as the poll syncs them first. -/
theorem PollThrough.sync {cfg : p.Iface} {set synced : p.Sockets} {dev : p.D} {acquiring : Bool}
    (here : PollThrough start m ⟨cfg, dev, set⟩ m₁) (ran : EntrySockets p cfg set acquiring synced) :
    ∃ m', PollThrough start m ⟨cfg, dev, synced⟩ m' ∧ PublicSynced p ⟨cfg, dev, synced⟩ m' := by
  cases ran with
  | matched same => exact ⟨_, here, PublicPollAt.synced_of_settled here.reached (.inr same)⟩
  | regular _ _ ran =>
    exact here.quiet (public_slow_sync_ran (public_poll_step_laws p) (state := ⟨cfg, dev, set⟩) ran here.reached)
      ((sync_sockets_slow_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows ran).numbers p.storage.tcpLayer)
  | acquiring _ _ ran => exact here.prepare ran

/-- A frame that the poll delivers. -/
theorem PollThrough.frame {now : fictionet_core.Time} {frame : Slice U8} {lent released : p.D} {stack : stackOn! p.link p.ip}
    {set : p.Sockets} (here : PollThrough start m s m₁) (synced : PublicSynced p s m₁)
    (taken : p.driver.receive s.dev now = ok (some frame, lent))
    (delivered : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets frame
      = ok (stack, set))
    (given : p.driver.release lent = ok released) :
    ∃ next, PollThrough start m ⟨{ s.ifaceState with stack }, released, set⟩ next ∧
      PublicSynced p ⟨{ s.ifaceState with stack }, released, set⟩ next := by
  obtain ⟨next, seen, follows, device, read, bypass, short, over, limit, quiet, timed, there, synced', -⟩ :=
    (public_poll_step_laws p).frame taken delivered given m₁ here.reached synced
  exact ⟨next, here.step (device := (· = [.received frame]))
    ⟨follows, device, read, bypass, short, over, limit, quiet, timed, there⟩
    ((deliver_frame_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows (Nat.zero_le _) delivered).numbers p.storage.tcpLayer) rfl
    here.keeps.applied, synced'⟩

/-- From `s` the poll ends in `after` at the clock it has. -/
def EndsAt (s after : p.State) : Prop :=
  ∀ next, PublicReached p s next → PublicSynced p s next → after.ifaceState.stack.last_now = s.ifaceState.stack.last_now ∧
    TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets

theorem EndsAt.last {now : fictionet_core.Time} {made} {extra : PublicModel p → Prop} {told : Prop}
    (ran : ∀ next, PublicReached p s next → PublicSynced p s next →
      PublicSent (told := told) p now s after next made extra)
    (moved : s.ifaceState.stack.last_now.val ≤ U64.max / 1000 →
      TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets) : EndsAt s after :=
  fun next reached synced =>
  have ⟨_, _, _, _, ran, _⟩ := ran next reached synced
  ⟨ran.timed.time, moved reached.lower.maxTime⟩

/-- A step, and then the end of the poll. -/
private theorem EndsAt.after_step {mid : p.State} {made}
    (ran : ∀ next, PublicReached p s next → PublicSynced p s next → PublicQuiet p s mid next made (PublicSynced p mid))
    (moved : s.ifaceState.stack.last_now.val ≤ U64.max / 1000 →
      TcpSocketsPolled p.tcp s.ifaceState.stack.last_now s.sockets.tcp mid.sockets.tcp) (ends : EndsAt mid after) :
        EndsAt s after :=
  fun next reached synced => by
  obtain ⟨_, _, _, -, ran, synced', -⟩ := ran next reached synced
  obtain ⟨clock, polled⟩ := ends _ ran.there synced'
  have one := moved reached.lower.maxTime
  refine ⟨clock.trans ran.timed.time, ?_⟩
  rw [ran.timed.time] at polled
  cases polled with
  | polled kept => exact .polled (one.trans kept)
  | swept kept sweep same => exact .swept (one.trans kept) sweep same

theorem EndsAt.pull {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, next, set))
    (ends : EndsAt ⟨next, s.dev, set⟩ after) : EndsAt s after :=
  .after_step
    (fun _ reached synced => public_pull_phase_ran (public_poll_step_laws p) ran reached synced)
    (fun bound => (pull_phase_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries bound ran).1) ends

theorem EndsAt.acquiring {acquiring active : Bool} {next : stackOn! p.link p.ip}
    (ran : (if acquiring then Stack.set_acquiring4 p.link.mem p.ip.mem s.ifaceState.stack active else ok s.ifaceState.stack)
      = ok next)
    (ends : EndsAt (s.withStack next) after) : EndsAt s after :=
  .after_step
    (fun _ reached synced => public_acquiring_if_ran (public_poll_step_laws p) ran reached synced)
    (fun _ => .refl _) ends

end StackAccept
