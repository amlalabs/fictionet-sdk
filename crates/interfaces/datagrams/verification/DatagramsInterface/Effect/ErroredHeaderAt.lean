import DatagramsInterface.Effect.ErroredHeader

/-! # The carrier error's header prefix -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- A header prefix ends at the carrier's recorded offset when that offset is in bounds. -/
theorem errored_header_at_eq (self : Errored (Slice U8)) :
    ∃ header : Slice U8, ErroredSharedASliceU8.header self = ok header ∧
      header.val = if self.start.val ≤ self.packet.length then
        self.packet.val.take self.start.val
      else [] := by
  refine ⟨_, errored_header_eq self, ?_⟩
  have hcast := U32.cast_Usize_val_eq self.start
  unfold withinSlice
  by_cases h : self.start.val ≤ self.packet.length
  · have hlen : (UScalar.cast .Usize self.start).val ≤ self.packet.length := by
      rwa [hcast]
    rw [ite_eq_left ⟨Nat.zero_le _, hlen⟩, Slice.from_val, hcast, ite_eq_left h]
    simp [List.slice]
  · have hlen : ¬ ((0#usize).val ≤ (UScalar.cast .Usize self.start).val ∧
        (UScalar.cast .Usize self.start).val ≤ self.packet.length) := by
      simpa only [hcast] using fun hm : (0#usize).val ≤ self.start.val ∧
        self.start.val ≤ self.packet.length => h hm.2
    rw [ite_eq_right hlen, Slice.from_val, ite_eq_right h]

end DatagramsEffect
