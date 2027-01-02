import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # After a step below the transports that sent, the last frame is one of the layers below -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {s next : stackOn! lm im} {now : fictionet_core.Time} {dev dev' : D}

/-- A step that sent takes the turn. -/
theorem lower_step_sent_own (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (.Sent, next, dev')) :
    next.own_last = true := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases plan with
  | none => cases Library.ok_inj run
  | some =>
    simp only [uncurry_apply_pair] at run
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨lent, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases lent with
    | none => cases Library.ok_inj run
    | some =>
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      rfl

/-- Any other leaves the turn. -/
theorem lower_step_unsent_own {went : iface.Went} (ready : LowerStackReady s)
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, dev')) (unsent : went ≠ .Sent) :
    next.own_last = s.own_last := by
  obtain ⟨_, prepared, -⟩ := lower_step_unsent_prepared run unsent
  exact congrArg (·.own_last) (coldWildcardLowerPrepared_of_run ready prepared).2

end StackGlue.Poll
