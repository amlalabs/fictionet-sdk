import LinkLayer.Inv.State.NewTick.Step

/-! # Reads of the native ARP table -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkNextHop

theorem cooling4 {s : LinkLayerState.ArrayLink} {address : Std.Array U8 4#usize}
    (cooling : ∃ row ∈ s.neighbours.val,
      row.kept = .Empty ∧ row.address = core.num.U32.from_be_bytes address ∧ s.now.val < row.until.val) :
    Link.resolution_failed LinkLayerState.Mem s (.V4 address) = ok true := by
  obtain ⟨result, read, reflects⟩ := LinkLayerState.resolution_failed4_read s address
  rw [reflects.mpr cooling] at read
  exact read

end LinkNextHop

namespace LinkLayerForm

/-- The event forgets a recorded pair whose live native row disappeared. -/
def ArpForgetShown (before after : LinkLayerState.ArrayLink) (event : _root_.Link.Calls.Ev) : Prop :=
  ∃ entry, LinkLayerState.ArpEntryHasRow before entry ∧ ¬ LinkLayerState.ArpEntryHasRow after entry ∧
    event = .station (.forget entry.1 entry.2)

end LinkLayerForm
