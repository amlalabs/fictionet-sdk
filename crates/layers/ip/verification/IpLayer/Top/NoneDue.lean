import IpLayer.Lemmas.Expire

/-! # No reassembly is due

RFC 791, 3.2 and RFC 8200, 4.5: a reassembly ends at its deadline. IP keeps the first deadline of
its table; this file says what that one deadline tells of all the reassemblies. -/

open Aeneas Aeneas.Std fictionet_layer_ip IpLayerReassemble

set_option autoImplicit false

namespace IpLayerTop

/-- Every reassembly these slots hold has its deadline after `tick`. -/
def NoneDue (slots : List reasm.Slot) (tick : U64) : Prop :=
  ∀ slot ∈ slots, slot.phase.isActive = true → tick < slot.deadline

/-- Before the first deadline none is due. -/
theorem none_due_of_first_deadline {slots : List reasm.Slot} {tick : U64} (first : tick.val < minWake slots) :
    NoneDue slots tick := fun slot here active => by
  have least := minWake_le_mem _ _ here active
  change tick.val < slot.deadline.val
  unfold slotWake at least
  split at least <;> omega

/-- When some reassemblies end and none begins, the first deadline does not come sooner. -/
theorem first_deadline_of_kept {before after : List reasm.Slot}
    (kept : ∀ slot ∈ after, slot.phase.isActive = true → slot ∈ before) : minWake before ≤ minWake after := by
  by_contra sooner
  have top := minWake_le_init before U64.max (le_refl _)
  obtain ⟨slot, here, active, least⟩ := IpLayerExpire.minWake_exists_le after (minWake after) (by omega) (le_refl _)
  have := minWake_le_mem _ _ (kept slot here active) active
  omega

#print axioms none_due_of_first_deadline
#print axioms first_deadline_of_kept

end IpLayerTop
