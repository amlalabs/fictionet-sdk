import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollPublicPollJoinTimed

/-! # The events of a step of a poll are on the stack's clock

A poll moves the stack's clock once, at its start, and every call it then makes of Link, IP and TCP is
at that clock `T`. `PublicOnClock` says so of one native step: where the step returned the stack's clock is
`T`, and each of the three logs went on from the model's by events that are at `T`, or at the last time on
its record if that is later, and that miss no deadline that could still be met (`Stamped`, of core). It is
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

abbrev PublicModel.linkRules (m : PublicModel p) := m.base.link.r₁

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
  ip : Stamped m.ipRules m.ipLog T.now next.ipLog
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
  exact ⟨time, micros.trans first.micros, first.link.trans link, first.ip.trans ip, first.tcp.trans tcp⟩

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
