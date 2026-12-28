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

#print axioms none_due_of_first_deadline
end IpLayerTop
