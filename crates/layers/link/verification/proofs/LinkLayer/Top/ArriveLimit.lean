import LinkLayer.Effect.Medium
import LinkLayer.Effect.ReceiveLimit.Discovery
import LinkLayer.Top.ReceiveLimit

/-! # What the receive limit does to an arriving frame

A frame within the limit is taken as with any other limit it is within. A longer one is dropped: on bare IP the link
stays as it was, on Ethernet its clock moves to the call. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {s : lm.State} {own : Usize} {now : U64} {frame : Slice U8}

theorem arrive_any_limit {s' other : lm.State} {limit : Usize} {answer}
    (reads : Link.impl.receive_limit lm.mem s = ok own) (fits : frame.length ≤ own.val) (within : frame.length ≤ limit.val)
    (set : Link.set_receive_limit lm.mem s limit = ok other)
    (ran : lm.takes.arrive s now { bytes := frame } = ok (answer, s')) :
    ∃ other', lm.takes.arrive other now { bytes := frame } = ok (answer, other') ∧
      Link.set_receive_limit lm.mem s' limit = ok other' := by
  cases Library.ok_inj ((receive_limit_eq lm.mem s).symm.trans reads)
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem s limit).symm.trans set)
  exact ⟨_, (LinkReceiveLimit.receive_fitting_of_run limit fits within ran).1, LinkEffect.set_receive_limit_eq lm.mem s' limit⟩

theorem arrive_over_limit_bare (bare : s.medium = .Ip) (reads : Link.impl.receive_limit lm.mem s = ok own)
    (over : own.val < frame.length) : lm.takes.arrive s now { bytes := frame } = ok (.Done, s) := by
  cases Library.ok_inj ((receive_limit_eq lm.mem s).symm.trans reads)
  have ran := (LinkEffect.arrive_effect lm.mem s now { bytes := frame } _).mpr
    (.overLimitIp (Machines.call_time_eq now) bare over)
  rwa [LinkEffect.medium_same bare] at ran

theorem arrive_over_limit_ethernet (ethernet : s.medium = .Ethernet)
    (reads : Link.impl.receive_limit lm.mem s = ok own) (over : own.val < frame.length) :
    ∃ moved, Link.advance lm.mem s now = ok moved ∧ lm.takes.arrive s now { bytes := frame } = ok (.Done, moved) := by
  cases Library.ok_inj ((receive_limit_eq lm.mem s).symm.trans reads)
  refine ⟨_, LinkEffect.advance_eq lm.mem s now, ?_⟩
  rw [← LinkEffect.advancedLink_callNow]
  exact (LinkEffect.arrive_effect lm.mem s now _ _).mpr (.overLimitEth (Machines.call_time_eq now) ethernet
    (LinkEffect.medium_same ethernet ▸ LinkEffect.advance_eq ..) over)

end LinkLayerTop
