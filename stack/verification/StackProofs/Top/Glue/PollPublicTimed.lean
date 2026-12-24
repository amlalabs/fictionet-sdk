import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollPublicPollJoinTimed

/-! # The events of a step of a poll are on the stack's clock

A poll moves the stack's clock once, at its start, and every call it then makes of Link, IP and TCP is
at that clock `T`. `PublicTimed` says so of one native step: where the step returned the stack's clock is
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
structure PublicTimed (stack : Stack p.R p.MB) (m next : PublicModel p) (T : U64) : Prop where
  time : stack.last_now = T
  link : Stamped m.linkRules m.linkLog T next.linkLog
  ip : Stamped m.ipRules m.ipLog T next.ipLog
  tcp : Stamped m.tcpRules m.tcpLog T next.tcpLog

/-- A step that left the three logs as they were. -/
theorem PublicTimed.same {stack : Stack p.R p.MB} {m next : PublicModel p} {T : U64}
    (time : stack.last_now = T) (link : next.linkLog = m.linkLog) (ip : next.ipLog = m.ipLog)
    (tcp : next.tcpLog = m.tcpLog) : PublicTimed stack m next T :=
  ⟨time, by rw [link]; exact .refl _ _, by rw [ip]; exact .refl _ _, by rw [tcp]; exact .refl _ _⟩

/-- Two steps, the second at the clock the first left. -/
theorem PublicTimed.trans {middle last : Stack p.R p.MB} {m mid next : PublicModel p} {T : U64}
    (first : PublicTimed middle m mid T) (second : PublicTimed last mid next middle.last_now)
    (base : mid.base = m.base) : PublicTimed last m next T := by
  obtain ⟨time, link, ip, tcp⟩ := second
  cases mid
  dsimp only at base
  subst base
  rw [first.time] at time link ip tcp
  exact ⟨time, first.link.trans link, first.ip.trans ip, first.tcp.trans tcp⟩

/-- The clock is the one the step left. -/
theorem PublicTimed.atEnd {stack : Stack p.R p.MB} {m next : PublicModel p} {T : U64}
    (timed : PublicTimed stack m next T) : PublicTimed stack m next stack.last_now := by
  rw [timed.time]; exact timed

/-- The model with another point of IP has the same logs. -/
theorem PublicTimed.owed {stack : Stack p.R p.MB} {m next : PublicModel p} {T : U64}
    (timed : PublicTimed stack m next T) (owed : IpOwedPoint p.R p.MB) :
    PublicTimed stack m { next with owed := owed } T :=
  ⟨timed.time, timed.link, timed.ip, timed.tcp⟩

#print axioms PublicTimed.trans

end StackGlue.Poll
