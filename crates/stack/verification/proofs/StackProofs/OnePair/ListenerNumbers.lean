import StackProofs.OnePair.Trail
import StackProofs.Top.Accept.DialClockCalls
import StackProofs.Top.Accept.DialsHeard
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.TcpFollows
import StackProofs.Top.Glue.PollNetTraceSawTexts

/-! # The numbers of the connections of a program's listeners

`ListenersHeld`: each SYN on TCP's record under a name that no active OPEN has goes with the number that `TcpTop.SynNumbered` says of the
SYN that the listener took and of the clock in the call that took it. Each call keeps this (`ListenersHeld.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)
open TcpLayerTopJoin (project project_append)
open TcpProtoSpec.HostForm (HostEv subLog)
open TcpProtoSpec.HostCalls (toHostLog toHostLog_append)
open TcpTop (Heard ListenersNumbered)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `micros n` is what TCP's clock showed when it logged its event `n`. For a segment that came in a call, a number that is chosen at
its time is the one of the time of the call. -/
def ClockShown (steps : List Step) (states : List (Program × Records)) (log : List TcpLayerTopJoin.TcpSettleEv) (micros : Nat → U64) :
    Prop :=
  ∀ i step before after, steps[i]? = some step → states[i]? = some before → states[i + 1]? = some after →
    ∀ n nm x rx more, (toHostLog (project log))[n]? = some (.conn nm x) → (toHostLog (project before.2.tcpLog)).length ≤ n →
      n < (toHostLog (project after.2.tcpLog)).length → x.ev = .entry (.received rx more) →
        ∀ now : U64, now.val = rx.t → (TcpEffect.isnTime now (micros n)).val = step.now.toNat

/-- The numbers of the connections of listeners after the calls so far, at a host that sends no cookies. -/
def ListenersHeld (s : Settings) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (steps : List Step)
    (states : List (Program × Records)) (r : Records) : Prop :=
  ∃ micros, ClockShown steps states r.tcpLog micros ∧
    (s.cookieKey = none → ListenersNumbered Mem s.tcp s.tcpKey s.cookieKey s.mtu micros host r.tcpLog)

/-- **The numbers of a program's listeners**, at a host that sends no cookies: `ListenersHeld` without the state of the stack. -/
def ListenerNumbers (s : Settings) (steps : List Step) (states : List (Program × Records)) (r : Records) : Prop :=
  s.cookieKey = none → ∃ micros, ClockShown steps states r.tcpLog micros ∧
    TcpTop.SynsNumbered s.tcp s.tcpKey s.cookieKey s.mtu micros (toHostLog (project r.tcpLog))

theorem ListenersHeld.numbers {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {steps : List Step}
    {states : List (Program × Records)} {r : Records} (held : ListenersHeld s host steps states r) : ListenerNumbers s steps states r :=
  fun plain => held.imp fun _ => And.imp_right fun numbered => (numbered plain).sent

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {device : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {items : List UdpItem} {g told : Program} {r : Records} {done : List Step}

/-- Only a poll reads. -/
private theorem polls_of_read {step : Step} (shown : StepOf call step) (read : step.read ≠ []) : call.isPoll = true := by
  obtain ⟨_, -, -, device⟩ := shown.device
  cases call <;> first | rfl | exact (read device.1).elim

/-- A segment that is on record in a call came in a poll, and the clock of the numbers shows the time of that call. -/
private theorem clock_of_call {step : Step} (c : CallRan codeOffsets s n call m next seen device calls items g r step)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) {nm : Nat} {x} {rx more}
    (inside : x ∈ subLog nm (toHostLog (project (PublicObservation.tcpSteps seen)))) (is : x.ev = .entry (.received rx more)) {now : U64}
    (time : now.val = rx.t) : (TcpEffect.isnTime now after.sockets.tcp.host.micros).val = step.now.toNat := by
  have reached := c.stood.with_.reached
  have follows := c.ordered.valid.follows
  have polling : call.isPoll = true := polls_of_read c.ran.shown fun none_ => by
    have few := heard_in_call (items := items) reached c.ordered c.there c.stood.with_.settings.limit c.ran nm
    rw [none_, List.length_nil, Nat.le_zero, List.countP_eq_zero] at few
    exact few x inside (by simp [is, Heard])
  have counted := TcpTop.rows_counted reached.tcp.1
  have micros : after.sockets.tcp.host.micros = after.ifaceState.clockMicros :=
    ((reached.polled_at call polling).chosen p.storage.tcpLayer p.storage.tcpEntries counted).choice.micros
  have rel' := rel_follows c.there follows
  obtain ⟨_, same, at_, -⟩ := (c.saw.handed_up (PublicCall.handsUp_of_poll polling)).2
  obtain rfl := List.append_cancel_left (same.symm.trans follows.tcpLog)
  have rx_ := TcpTop.received_in_call rel' at_ inside is
  have last : _ = after.sockets.tcp.host.clock.val := (TcpTop.latest_eq_host_clock rel' :)
  rw [IpLayerTop.latest_append] at last
  rw [micros, c.ran.shown.clock_after]
  refine isnTime_in_call c.there ?_ ?_
  · rw [time, rx_]; exact Nat.le_max_left _ _
  · rw [time, rx_]; exact Nat.max_le.mpr ⟨Nat.min_le_left _ _, (Nat.le_max_left _ _).trans (last.le.trans early)⟩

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

theorem ListenersHeld.step {step : Step} {states : List (Program × Records)} {now : Nat} (trail : Trail codeOffsets s done states)
    (held : ListenersHeld s before.sockets.tcp.host done states r) (last : states[done.length]? = some (g, r))
    (c : CallRan codeOffsets s n call m next seen device calls items g r step)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) :
    ListenersHeld s after.sockets.tcp.host (done ++ [step]) (states ++ [(told.after codeOffsets s step (r.and (recordsSeen seen items))
      (recordsSeen seen items) now, r.and (recordsSeen seen items))]) (r.and (recordsSeen seen items)) := by
  obtain ⟨micros, shown, numbered⟩ := held
  have long := trail.length
  have grown : toHostLog (project (r.and (recordsSeen seen items)).tcpLog) =
      toHostLog (project r.tcpLog) ++ toHostLog (project (PublicObservation.tcpSteps seen)) := by
    rw [← toHostLog_append, ← project_append]; rfl
  refine ⟨fun k => if k < (toHostLog (project r.tcpLog)).length then micros k else after.sockets.tcp.host.micros,
    fun i was one two at_ first second k nm x rx more event from_ upTo is time timed => ?_, fun plain => ?_⟩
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
      exact shown i was one two at_ first second k nm x rx more event from_ upTo is time timed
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
      exact clock_of_call c early (TcpTop.mem_subLog_of_entry (List.mem_of_getElem? event)) is timed
  · have ⟨reached, holds, records⟩ := (⟨c.stood.with_.reached, c.stood.with_.holds, c.stood.with_.records⟩ :
      PublicReached p before m ∧ HoldsSettings s m ∧ RecordsOf n m r)
    have stood := (c.saw.stood reached c.there c.ordered.valid.follows).listeners
    rw [← holds.tcp, ← holds.tcpKey, ← holds.cookieKey, ← holds.mtu, ← records.tcpLog] at stood
    exact stood plain _ (fun _ late => ite_eq_right (Nat.not_lt.mpr late)) ((numbered plain).shown_as fun _ within => ite_eq_left within)

#print axioms ListenersHeld.step

end StackAccept.OnePair
