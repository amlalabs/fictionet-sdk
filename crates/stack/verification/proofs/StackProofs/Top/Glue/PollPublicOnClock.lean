import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollPublicPollJoinTimed

/-! # The events of a step of a poll are on the stack's clock

A poll moves the stack's clock once, at its start, and every call it then makes of Link, IP and TCP is
at that clock `T`. `PublicOnClock` says so of one native step: where the step returned the stack's clock is
`T`, and each of the three logs went on from the model's by events that are at `T`, or, for Link and TCP, at the last
time on its record if that is later, and that miss no deadline that could still be met (`Stamped`, of core). It is
the per-step form of the whole-stack text's `OnClock`. Steps at one clock compose. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- TCP's rules at the settings of the model: the form the TCP layer is proved against. -/
noncomputable abbrev PublicModel.tcpRules (m : PublicModel p) :=
  TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey m.base.cookieKey

/-- IP's, and Link's. -/
abbrev PublicModel.ipRules (m : PublicModel p) := ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix

/-- IP's at the times that move its clock. -/
abbrev PublicModel.ipClockRules (m : PublicModel p) := ipOwnClockRfc m.base.ipCfg [] [] [] publicInitialSix

abbrev PublicModel.linkRules (m : PublicModel p) := m.base.link.r₁

/-- IP's record went on from the model's to `log` by events that have the time `T` and miss no deadline that could still be
met. -/
def PublicIpAt (m : PublicModel p) (T : U64) (log : List IpNativeRoutedEv) : Prop :=
  ∃ es, log = m.ipLog ++ es ∧ m.ipRules.At (callTime T) es ∧ OnTime m.ipRules m.ipLog es (callTime T) (callTime T)

namespace PublicIpAt

variable {m mid : PublicModel p} {T : U64} {l es : List IpNativeRoutedEv}

theorem refl (m : PublicModel p) (T : U64) : PublicIpAt m T m.ipLog :=
  ⟨[], (List.append_nil _).symm, (fun _ no => nomatch no), fun x => by rwa [List.append_nil]⟩

/-- The first call. -/
theorem call (at_ : m.ipRules.At (callTime T) es) (onTime : OnTime m.ipRules m.ipLog es (callTime T) (callTime T)) :
    PublicIpAt m T (m.ipLog ++ es) := ⟨es, rfl, at_, onTime⟩

/-- Another. -/
theorem grow (here : PublicIpAt m T l) (at_ : m.ipRules.At (callTime T) es)
    (onTime : OnTime m.ipRules l es (callTime T) (callTime T)) : PublicIpAt m T (l ++ es) := by
  obtain ⟨first, rfl, before, kept⟩ := here
  exact ⟨first ++ es, List.append_assoc .., at_append before at_, fun x => by rw [← List.append_assoc]; exact onTime (kept x)⟩

theorem trans (first : PublicIpAt m T mid.ipLog) (base : mid.base = m.base) (next : PublicIpAt mid T l) : PublicIpAt m T l := by
  obtain ⟨es, rfl, at_, onTime⟩ := next
  unfold PublicModel.ipRules at at_ onTime
  rw [base] at at_ onTime
  exact first.grow at_ onTime

/-- What moved IP's clock while no datagram was refused inside the host, where the clock is not past `T` at the end. -/
theorem of_clock (stamped : Stamped m.ipClockRules m.ipLog T (m.ipLog ++ es)) {apart : Prop} (quiet : ∀ e ∈ es, IpEvQuiet apart e)
    (clock : m.ipClockRules.clock (m.ipLog ++ es) T = callTime T) : PublicIpAt m T (m.ipLog ++ es) := by
  obtain ⟨_, is, at_, onTime⟩ := stamped
  obtain rfl := List.append_cancel_left is
  have until_ := (Nat.le_max_right _ _).trans clock.le
  rw [IpLayerTop.latest_append] at until_
  rw [show m.ipClockRules.clock m.ipLog T = callTime T from Nat.max_eq_left ((Nat.le_max_left _ _).trans until_)] at at_ onTime
  exact .call (ipOwnClock_at_outside (fun e inside => (quiet e inside).2.1) at_) (ipOwnClock_onTime.1 onTime)

end PublicIpAt

/-- The clocks that the calls of a poll run at: the stack's, in milliseconds, and the microseconds that TCP has beside it. -/
structure PollClock where
  now : U64
  micros : U64

abbrev pollClock (state : p.State) : PollClock := ⟨state.ifaceState.stack.last_now, state.sockets.tcp.host.micros⟩

/-- A step that returned with the state `state` ran at the clock `T`: the clocks are those of `T`, and
what the step added to the logs of Link, IP and TCP is on that clock. -/
structure PublicOnClock (state : p.State) (m next : PublicModel p) (T : PollClock) : Prop where
  time : state.ifaceState.stack.last_now = T.now
  micros : state.sockets.tcp.host.micros = T.micros
  link : Stamped m.linkRules m.linkLog T.now next.linkLog
  ip : PublicIpAt m T.now next.ipLog
  tcp : Stamped m.tcpRules m.tcpLog T.now next.tcpLog

/-- A step that left the three logs as they were. -/
theorem PublicOnClock.same {state : p.State} {m next : PublicModel p} {T : PollClock}
    (time : state.ifaceState.stack.last_now = T.now) (link : next.linkLog = m.linkLog) (ip : next.ipLog = m.ipLog)
    (tcp : next.tcpLog = m.tcpLog)
    (micros : state.sockets.tcp.host.micros = T.micros := by rfl) : PublicOnClock state m next T :=
  ⟨time, micros, by rw [link]; exact .refl _ _, by rw [ip]; exact .refl _ _, by rw [tcp]; exact .refl _ _⟩

/-- Two steps, the second at the clock the first left. -/
theorem PublicOnClock.trans {middle last : p.State} {m mid next : PublicModel p} {T : PollClock}
    (first : PublicOnClock middle m mid T) (second : PublicOnClock last mid next (pollClock middle))
    (base : mid.base = m.base) : PublicOnClock last m next T := by
  obtain ⟨time, micros, link, ip, tcp⟩ := second
  cases mid
  dsimp only at base
  subst base
  rw [pollClock, first.time] at time link ip tcp
  exact ⟨time, micros.trans first.micros, first.link.trans link, first.ip.trans rfl ip, first.tcp.trans tcp⟩

/-- The clock is the one the step left. -/
theorem PublicOnClock.atEnd {state : p.State} {m next : PublicModel p} {T : PollClock}
    (timed : PublicOnClock state m next T) : PublicOnClock state m next (pollClock state) := by
  rw [pollClock, timed.time, timed.micros]; exact timed

/-- The model with another point of IP has the same logs. -/
theorem PublicOnClock.owed {state : p.State} {m next : PublicModel p} {T : PollClock}
    (timed : PublicOnClock state m next T) (owed : IpOwedPoint p.ip) :
    PublicOnClock state m { next with owed := owed } T :=
  ⟨timed.time, timed.micros, timed.link, timed.ip, timed.tcp⟩

#print axioms PublicOnClock.trans

end StackGlue.Poll
