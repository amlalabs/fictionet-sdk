import LinkLayer.Inv.State.Memory

/-! # A live IPv4 cooldown in the neighbour table -/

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
