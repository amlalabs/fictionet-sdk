import LinkLayer.Inv.State.NewTick.Step

/-! # Reads of the native ARP table -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkNextHop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem cooling4 {s : lm.State} {address : Std.Array U8 4#usize}
    (cooling : ∃ row ∈ s.neighbours.val,
      row.failed.address = core.num.U32.from_be_bytes address ∧ s.now.val < row.failed.until.val) :
    Link.resolution_failed lm.mem s (.V4 address) = ok true := by
  obtain ⟨result, read, reflects⟩ := LinkLayerState.resolution_failed4_read s address
  rw [reflects.mpr cooling] at read
  exact read

end LinkNextHop

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The event forgets a recorded pair that has no live native row now. -/
def ArpForgetShown (after : lm.State) (event : _root_.Link.Calls.Ev) : Prop :=
  ∃ entry, ¬ LinkLayerState.ArpEntryHasRow after entry ∧ event = .station (.forget entry.1 entry.2)

end LinkLayerForm
