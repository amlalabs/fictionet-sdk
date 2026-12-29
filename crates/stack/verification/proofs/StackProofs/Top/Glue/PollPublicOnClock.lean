import StackProofs.Acceptance.OnMemory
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

/-- A step that returned with the stack `stack` ran at the clock `T`: the stack's clock is `T`, and
what the step added to the logs of Link, IP and TCP is on that clock. -/
structure PublicOnClock (stack : stackOn! p.link p.R p.MB) (m next : PublicModel p) (T : U64) : Prop where
  time : stack.last_now = T
  link : Stamped m.linkRules m.linkLog T next.linkLog
  ip : Stamped m.ipRules m.ipLog T next.ipLog
  tcp : Stamped m.tcpRules m.tcpLog T next.tcpLog

/-- A step that left the three logs as they were. -/
theorem PublicOnClock.same {stack : stackOn! p.link p.R p.MB} {m next : PublicModel p} {T : U64}
    (time : stack.last_now = T) (link : next.linkLog = m.linkLog) (ip : next.ipLog = m.ipLog)
    (tcp : next.tcpLog = m.tcpLog) : PublicOnClock stack m next T :=
  ⟨time, by rw [link]; exact .refl _ _, by rw [ip]; exact .refl _ _, by rw [tcp]; exact .refl _ _⟩

/-- Two steps, the second at the clock the first left. -/
theorem PublicOnClock.trans {middle last : stackOn! p.link p.R p.MB} {m mid next : PublicModel p} {T : U64}
    (first : PublicOnClock middle m mid T) (second : PublicOnClock last mid next middle.last_now)
    (base : mid.base = m.base) : PublicOnClock last m next T := by
  obtain ⟨time, link, ip, tcp⟩ := second
  cases mid
  dsimp only at base
  subst base
  rw [first.time] at time link ip tcp
  exact ⟨time, first.link.trans link, first.ip.trans ip, first.tcp.trans tcp⟩

/-- The clock is the one the step left. -/
theorem PublicOnClock.atEnd {stack : stackOn! p.link p.R p.MB} {m next : PublicModel p} {T : U64}
    (timed : PublicOnClock stack m next T) : PublicOnClock stack m next stack.last_now := by
  rw [timed.time]; exact timed

/-- The model with another point of IP has the same logs. -/
theorem PublicOnClock.owed {stack : stackOn! p.link p.R p.MB} {m next : PublicModel p} {T : U64}
    (timed : PublicOnClock stack m next T) (owed : IpOwedPoint p.R p.MB) :
    PublicOnClock stack m { next with owed := owed } T :=
  ⟨timed.time, timed.link, timed.ip, timed.tcp⟩

#print axioms PublicOnClock.trans

end StackGlue.Poll
