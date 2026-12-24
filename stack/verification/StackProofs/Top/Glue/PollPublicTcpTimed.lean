import StackProofs.Top.Glue.PollNetTraceModel
import LayerOnTime

/-! # TCP's events of a step of a poll are on the stack's clock

A poll moves the stack's clock once, at its start, and every call it then makes of TCP is at that
clock `T`. `PublicTcpTimed` says so of one native step: where the step returned the stack's clock is
`T`, and TCP's log went on from the model's by events that are at `T`, or at the last time on its
record if that is later, and that miss no deadline that could still be met (`Stamped`, of core). It is
the per-step form of the whole-stack text's `OnClock` for TCP. Steps at one clock compose. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- TCP's rules at the settings of the model: the form the TCP layer is proved against. -/
noncomputable abbrev PublicModel.tcpRules (m : PublicModel p) :=
  TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey m.base.cookieKey

/-- A step that returned with the stack `stack` ran at the clock `T`: the stack's clock is `T`, and
what the step added to TCP's log is on that clock. -/
structure PublicTcpTimed (stack : Stack p.R p.MB) (m next : PublicModel p) (T : U64) : Prop where
  time : stack.last_now = T
  stamped : Stamped m.tcpRules m.tcpLog T next.tcpLog

/-- A step that left TCP's log as it was. -/
theorem PublicTcpTimed.same {stack : Stack p.R p.MB} {m next : PublicModel p} {T : U64}
    (time : stack.last_now = T) (log : next.tcpLog = m.tcpLog) : PublicTcpTimed stack m next T :=
  ⟨time, by rw [log]; exact Stamped.refl _ _⟩

/-- Two steps, the second at the clock the first left. -/
theorem PublicTcpTimed.trans {middle last : Stack p.R p.MB} {m mid next : PublicModel p} {T : U64}
    (first : PublicTcpTimed middle m mid T) (second : PublicTcpTimed last mid next middle.last_now)
    (base : mid.base = m.base) : PublicTcpTimed last m next T := by
  obtain ⟨time₂, more, grown, timed, kept⟩ := second
  have rules : mid.tcpRules = m.tcpRules := by unfold PublicModel.tcpRules; rw [base]
  rw [rules, first.time] at timed kept
  exact ⟨time₂.trans first.time, by rw [grown]; exact first.stamped.grow timed kept⟩

/-- The model with another point of IP has the same log of TCP. -/
theorem PublicTcpTimed.owed {stack : Stack p.R p.MB} {m next : PublicModel p} {T : U64}
    (timed : PublicTcpTimed stack m next T) (owed : IpOwedPoint p.R p.MB) :
    PublicTcpTimed stack m { next with owed := owed } T :=
  ⟨timed.time, timed.stamped⟩

#print axioms PublicTcpTimed.trans

end StackGlue.Poll
