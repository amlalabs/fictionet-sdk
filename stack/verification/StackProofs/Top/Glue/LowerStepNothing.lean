import Library
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step

/-! # A step below the transports that had nothing to send -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A step that had nothing to send only prepared. -/
theorem lower_step_nothing_prepared {R MB : Usize} {D : Type} {driver : device.Device D} {s next : Stack R MB}
    {now : time.Instant} {dev dev' : D}
    (run : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Nothing, next, dev')) :
    tx.Stack.prepare_lower s = ok (none, next) := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, _⟩, prepared, run⟩ := Library.bind_ok_inv run
  cases plan with
  | none => cases Library.ok_inj run; exact prepared
  | some =>
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨buffer, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases buffer with
    | none => cases Library.ok_inj run
    | some =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run

end StackGlue.Poll
