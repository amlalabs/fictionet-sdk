import StackProofs.Acceptance.OnMemory
import Library
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step

/-! # A step below the transports that sent nothing -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {s next : stackOn! lm im} {now : fictionet_core.Time} {dev dev' : D}

/-- A step that sent nothing only prepared: it had nothing to send, or the device took no frame. -/
theorem lower_step_unsent_prepared {went : iface.Went}
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, dev')) (unsent : went ≠ .Sent) :
    ∃ plan, tx.Stack.prepare_lower lm.mem im.mem s = ok (plan, next) ∧ (plan = none ↔ went = .Nothing) := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, _⟩, prepared, run⟩ := Library.bind_ok_inv run
  cases plan with
  | none => cases Library.ok_inj run; exact ⟨_, prepared, by simp⟩
  | some =>
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨buffer, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases buffer with
    | none => cases Library.ok_inj run; exact ⟨_, prepared, by simp⟩
    | some =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact (unsent rfl).elim

/-- A step that had nothing to send only prepared. -/
theorem lower_step_nothing_prepared
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (.Nothing, next, dev')) :
    tx.Stack.prepare_lower lm.mem im.mem s = ok (none, next) := by
  obtain ⟨_, prepared, idle⟩ := lower_step_unsent_prepared run nofun
  rwa [idle.mpr rfl] at prepared

end StackGlue.Poll
