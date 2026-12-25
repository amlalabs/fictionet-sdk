import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # A first segment that the layer below put off leaves nothing in flight (`DeferredFirst`)

`arm_deferred_first` (output.rs) notes a first segment that the layer below put off while SND.UNA is SND.MAX, and the
note goes when an octet is sent. It is the `deferred_first` clause of `RowSlotWfWith`, and `deferred_first_kept` is its
default. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- While a first segment waits for the layer below nothing is in flight. -/
def DeferredFirst (handoff : conn.FirstHandoff) (una max : U64) : Prop := handoff = .Deferred → una = max

/-- Frame: no first segment is put off anew, SND.MAX is kept, and SND.UNA goes no further than it. -/
theorem DeferredFirst.of_frame {handoff handoff' : conn.FirstHandoff} {una max una' max' : U64}
    (kept : DeferredFirst handoff una max) (put : handoff' = .Deferred → handoff = .Deferred)
    (forward : una.val ≤ una'.val) (same : max' = max) (within : una'.val ≤ max'.val) :
    DeferredFirst handoff' una' max' := fun waits =>
  UScalar.eq_of_val_eq (Nat.le_antisymm within
    ((congrArg UScalar.val (same.trans (kept (put waits)).symm)).le.trans forward))

end TcpLayerTopInv

/-- The `deferred_first` clause of a row from a hypothesis that has it, for a row that keeps the note, SND.UNA and
SND.MAX by `rfl`; or a row with no first segment put off. -/
elab "deferred_first_kept_base" : tactic =>
  TcpLayerTopInv.FlightKept.fromHypotheses #[
    fun h => `(tactic| exact $h),
    fun h => `(tactic| exact ($h).deferred_first),
    fun h => `(tactic| exact ($h).slot_wf.deferred_first)]

macro "deferred_first_kept" : tactic =>
  `(tactic|
    first
    | exact fun put => nomatch put
    | exact fun _ => rfl
    | deferred_first_kept_base
    | (subst_vars; deferred_first_kept_base))
