import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollLowerPrepare
import StackProofs.Top.Driven.EmitLower
import FictionetStack.Groups.tx_LowerStep_frame_len
import FictionetStack.Groups.iface_egress_lent
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_send
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step

/-! Lower-step correspondence (`lent`, `lower_send`, and `lower_step`) against
the four-layer join via `PollRelation`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (ipLayer chainPrepare ifaceEmit)

variable {D : Type}

/-! ## Device buffer lending and `lower_send` -/

/-- When the device declines a transmit buffer, `lent` returns `none` and calls
the transmit writeback with `none`. -/
theorem lent_none (driver : device.Device D) (dev : D) (now : fictionet_core.Time)
    (len : Usize) (back : Option (Slice U8) → D)
    (denied : driver.transmit dev now len = ok (none, back)) :
    iface.egress.lent driver dev now len = ok (none, fun _ => back none) := by
  unfold iface.egress.lent
  simp only [denied, Std.bind_ok, uncurry_apply_pair]

/-- When the device lends a buffer shorter than requested, `lent` treats it as
TX denial and passes the untouched buffer back to the transmit writeback. -/
theorem lent_short (driver : device.Device D) (dev : D) (now : fictionet_core.Time)
    (len : Usize) (buf : Slice U8) (back : Option (Slice U8) → D)
    (short : driver.transmit dev now len = ok (some buf, back))
    (tooShort : buf.len < len) :
    iface.egress.lent driver dev now len = ok (none, fun _ => back (some buf)) := by
  have notEnough : ¬ (buf.len ≥ len) := not_le.mpr tooShort
  unfold iface.egress.lent
  simp only [short, Std.bind_ok, uncurry_apply_pair, notEnough, ↓reduceIte]

/-- When the device lends at least `len` octets, `lent` yields the buffer and
routes the written buffer back into the transmit writeback. -/
theorem lent_granted (driver : device.Device D) (dev : D) (now : fictionet_core.Time)
    (len : Usize) (buf : Slice U8) (back : Option (Slice U8) → D)
    (grant : driver.transmit dev now len = ok (some buf, back))
    (enough : len ≤ buf.len) :
    iface.egress.lent driver dev now len =
      ok (some buf, fun o => back (some (match o with | some s => s | none => buf))) := by
  have hGe : buf.len ≥ len := enough
  unfold iface.egress.lent
  simp only [grant, Std.bind_ok, uncurry_apply_pair, hGe, ↓reduceIte]
  congr 2
  funext o
  cases o <;> rfl

/-! ## `InterfaceOf.lower_step` correspondence -/

#print axioms lent_none
#print axioms lent_short
#print axioms lent_granted
end StackGlue.Poll
