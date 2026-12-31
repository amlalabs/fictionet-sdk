import StackProofs.OnePair.Trail
import StackProofs.Top.Accept.DialClockCalls
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.OptionsOnRecord
import StackProofs.Top.Accept.TcpFollows
import StackProofs.Top.Glue.PollNetTraceSawTexts
import StackProofs.Top.Glue.PollSetIpAddrsClock

/-! # The numbers of the connections of a program's listeners

`ListenersHeld`: each SYN on TCP's record under a name that no active OPEN has goes with the number that `TcpTop.SynNumbered`
says of the SYN that the listener took and of the clock in the call that took it. Each call keeps this (`ListenersHeld.step`,
`ListenersHeld.ran`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)
open TcpLayerTopJoin (project project_append)
open TcpProtoSpec.HostForm (HostEv subLog)
open TcpProtoSpec.HostCalls (toHostLog toHostLog_append)
open TcpTop (Heard ListenersNumbered numberClock)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `micros n` is what TCP's clock showed when it logged its event `n`. For a segment that came in a call, the clock of the
numbers shows the time of the call. -/
def ClockShown (steps : List Step) (states : List (Program × Records)) (log : List TcpLayerTopJoin.TcpSettleEv) (micros : Nat → U64) :
    Prop :=
  ∀ i step before after, steps[i]? = some step → states[i]? = some before → states[i + 1]? = some after →
    ∀ n nm x rx more, (toHostLog (project log))[n]? = some (.conn nm x) → (toHostLog (project before.2.tcpLog)).length ≤ n →
      n < (toHostLog (project after.2.tcpLog)).length → x.ev = .entry (.received rx more) →
        numberClock rx.t (micros n) = step.now.toNat

/-- The numbers of the connections of listeners after the calls so far, at a host that sends no cookies. -/
def ListenersHeld (s : Settings) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (steps : List Step)
    (states : List (Program × Records)) (r : Records) : Prop :=
  ∃ micros, ClockShown steps states r.tcpLog micros ∧
    (s.cookieKey = none → ListenersNumbered Mem s.tcp s.tcpKey s.cookieKey s.mtu micros host r.tcpLog)

/-- **The numbers of a program's listeners**, at a host that sends no cookies: `ListenersHeld` without the state of the stack. -/
def ListenerNumbers (s : Settings) (steps : List Step) (states : List (Program × Records)) (r : Records) : Prop :=
  s.cookieKey = none → ∃ micros, ClockShown steps states r.tcpLog micros ∧
    TcpTop.SynsNumbered (s.tcp.after r.tcpLog) s.tcpKey s.cookieKey s.mtu micros (toHostLog (project r.tcpLog))

theorem ListenersHeld.numbers {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {steps : List Step}
    {states : List (Program × Records)} {r : Records} (held : ListenersHeld s host steps states r) : ListenerNumbers s steps states r :=
  fun plain => held.imp fun _ => And.imp_right fun numbered => (numbered plain).sent

/-- **One call more**, in which `more` came. The clock of the numbers shows the time of the call at each segment that it brought. -/
theorem ListenersHeld.step {host host' : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {done : List Step} {step : Step}
    {states : List (Program × Records)} {g after : Program} {r more : Records} (trail : Trail codeOffsets s done states)
    (held : ListenersHeld s host done states r) (last : states[done.length]? = some (g, r))
    (clocked : ∀ {nm x rx also}, x ∈ subLog nm (toHostLog (project more.tcpLog)) → x.ev = .entry (.received rx also) →
      numberClock rx.t host'.micros = step.now.toNat)
    (keeps : ∀ {micros}, s.cookieKey = none → (∀ k, (toHostLog (project r.tcpLog)).length ≤ k → micros k = host'.micros) →
      ListenersNumbered Mem s.tcp s.tcpKey s.cookieKey s.mtu micros host r.tcpLog →
      ListenersNumbered Mem s.tcp s.tcpKey s.cookieKey s.mtu micros host' (r.and more).tcpLog) :
    ListenersHeld s host' (done ++ [step]) (states ++ [(after, r.and more)]) (r.and more) := by
  obtain ⟨micros, shown, numbered⟩ := held
  have long := trail.length
  have grown : toHostLog (project (r.and more).tcpLog) =
      toHostLog (project r.tcpLog) ++ toHostLog (project more.tcpLog) := by
    rw [← toHostLog_append, ← project_append]; rfl
  refine ⟨fun k => if k < (toHostLog (project r.tcpLog)).length then micros k else host'.micros,
    fun i was one two at_ first second k nm x rx also event from_ upTo is => ?_, fun plain => ?_⟩
  · rw [grown] at event
    by_cases old : i < done.length
    · rw [List.getElem?_append_left old] at at_
      rw [List.getElem?_append_left (by omega)] at first second
      have within : k < (toHostLog (project r.tcpLog)).length := by
        obtain ⟨rest, whole⟩ := trail.grows (Nat.succ_le_of_lt old) second last
        rw [← whole, project_append, toHostLog_append, List.length_append]
        omega
      rw [List.getElem?_append_left within] at event
      dsimp only
      rw [ite_eq_left within]
      exact shown i was one two at_ first second k nm x rx also event from_ upTo is
    · obtain rfl : i = done.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        rw [List.length_append, List.length_singleton] at this
        omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_
      rw [List.getElem?_append_left (by omega), last] at first
      cases at_
      cases first
      rw [List.getElem?_append_right from_] at event
      dsimp only
      rw [ite_eq_right (Nat.not_lt.mpr from_)]
      exact clocked (TcpTop.mem_subLog_of_entry (List.mem_of_getElem? event)) is
  · exact keeps plain (fun _ late => ite_eq_right (Nat.not_lt.mpr late))
      ((numbered plain).shown_as fun _ within => ite_eq_left within)

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {device : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {items : List UdpItem} {g told : Program} {r : Records} {done : List Step}

/-- A call in which the layers hand nothing up puts no segment that came on the record. -/
private theorem hands_up_of_received (stood : Stood codeOffsets s n before m g r) (there : PublicReached p after next)
    (follows : m.Follows seen next) (saw : call.Saw m next seen) {nm : Nat} {x} {rx more}
    (inside : x ∈ subLog nm (toHostLog (project (PublicObservation.tcpSteps seen)))) (is : x.ev = .entry (.received rx more)) :
    call.handsUp = true := by
  by_contra still
  have reached := stood.with_.reached
  obtain ⟨made, events, -⟩ := saw.madeCalls (Bool.eq_false_of_not_eq_true still) reached stood.with_.table
  have kept := there.crossed.tcp
  rw [follows.base, follows.tcpLog, follows.tcpEvents, events] at kept
  have none_ : Machines.Calls.belows (tcpHostEvents made) = [] := by
    simp [Machines.Calls.belows, tcpHostEvents, List.filterMap_flatMap, Machines.Calls.Ev.asBelow]
  have few := TcpTop.heard_in_call reached.crossed.tcp.below kept nm
  rw [none_, List.countP_nil, Nat.le_zero, List.countP_eq_zero] at few
  exact few x inside (by simp [is, Heard])

/-- Where the layers hand up what they owe, TCP's clock beside the milliseconds is the interface's. -/
private theorem micros_after (reached : PublicReached p before m) (saw : call.Saw m next seen) (up : call.handsUp = true) :
    after.sockets.tcp.host.micros = after.ifaceState.clockMicros := by
  have no (still : call.handsUp = false) : False := nomatch still.symm.trans up
  cases saw with
  | poll _ polls =>
    have counted := TcpTop.rows_counted reached.tcp.1
    have numbers := (reached.polled_at _ polls).chosen p.storage.tcpLayer p.storage.tcpEntries p.storage.tcpMemory counted
    exact numbers.micros
  | taken _ ran gives _ tells =>
    have now := (give_ip_addrs_now gives).trans (set_ip_addrs_now ran).symm
    exact tells.timed.micros.trans (congrArg (fun now : time.Instant =>
      if now.micros < 0#i64 then 0#u64 else IScalar.hcast .U64 now.micros) now)
  | nothing _ free => exact (no (PublicCall.layerFree_hands_nothing_up free)).elim
  | receiveLimit => cases up
  | tcp _ _ named => exact (no named.hands_nothing_up).elim
  | udp _ _ _ named => exact (no named.hands_nothing_up).elim
  | made _ _ _ _ named => exact (no named.hands_nothing_up).elim
  | setting _ _ _ _ named => exact (no named.hands_nothing_up).elim

/-- When a segment came in a call, the clock of the numbers shows the time of that call. -/
private theorem clock_of_call {step : Step} (c : CallRan codeOffsets s n call m next seen device calls items g r step)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) {nm : Nat} {x} {rx more}
    (inside : x ∈ subLog nm (toHostLog (project (PublicObservation.tcpSteps seen)))) (is : x.ev = .entry (.received rx more)) :
    numberClock rx.t after.sockets.tcp.host.micros = step.now.toNat := by
  have reached := c.stood.with_.reached
  have follows := c.ordered.valid.follows
  have up := hands_up_of_received c.stood c.there follows c.saw inside is
  have micros := micros_after reached c.saw up
  have rel' := rel_follows c.there follows
  obtain ⟨_, same, at_, -⟩ := (c.saw.handed_up up).2
  obtain rfl := List.append_cancel_left (same.symm.trans follows.tcpLog)
  have rx_ := TcpTop.received_in_call rel' at_ inside is
  have last : _ = after.sockets.tcp.host.clock.val := (TcpTop.latest_eq_host_clock rel' :)
  rw [IpLayerTop.latest_append] at last
  rw [micros, c.ran.shown.clock_after]
  refine numberClock_in_call c.there ?_ ?_
  · rw [rx_]; exact Nat.le_max_left _ _
  · rw [rx_]; exact Nat.max_le.mpr ⟨Nat.min_le_left _ _, (Nat.le_max_left _ _).trans (last.le.trans early)⟩

theorem ListenersHeld.start {o : Offsets} {g : Program} (stood : Stood o s n before m g {}) :
    ListenersHeld s before.sockets.tcp.host [] [(g, {})] {} := by
  refine ⟨fun _ => 0#u64, fun _ _ _ _ none_ => (nomatch none_), fun _ => ?_⟩
  have none_ : [] = m.tcpLog := stood.with_.records.tcpLog
  have rel := stood.with_.reached.tcp.1
  rw [← none_] at rel
  have started := ListenersNumbered.start (micros := fun _ => 0#u64) rel
  have holds := stood.with_.holds
  rw [← holds.tcp, ← holds.tcpKey, ← holds.cookieKey, ← holds.mtu] at started
  exact ⟨started.rows, started.sent⟩

theorem ListenersHeld.ran {step : Step} {states : List (Program × Records)} {now : Nat} (trail : Trail codeOffsets s done states)
    (held : ListenersHeld s before.sockets.tcp.host done states r) (last : states[done.length]? = some (g, r))
    (c : CallRan codeOffsets s n call m next seen device calls items g r step)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) :
    ListenersHeld s after.sockets.tcp.host (done ++ [step]) (states ++ [(told.after codeOffsets s step
      (r.and (recordsSeen seen items)) (recordsSeen seen items) now, r.and (recordsSeen seen items))])
        (r.and (recordsSeen seen items)) := by
  refine held.step trail last (clock_of_call c early) fun plain shown numbered => ?_
  have ⟨reached, holds, records⟩ := (⟨c.stood.with_.reached, c.stood.with_.holds, c.stood.with_.records⟩ :
    PublicReached p before m ∧ HoldsSettings s m ∧ RecordsOf n m r)
  have stood := (c.saw.stood reached c.there c.ordered.valid.follows).listeners
  rw [← holds.tcp, ← holds.tcpKey, ← holds.cookieKey, ← holds.mtu, ← records.tcpLog] at stood
  exact stood plain _ shown numbered

end StackAccept.OnePair
