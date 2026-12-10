import FictionetStack

/-! # `is_complete_short_eth` returns

`short_check_returns`: the check of a short Ethernet frame returns on any
frame (every octet it reads is inside the length it checked). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDriven

theorem short_check_spec (frame : Slice U8) : is_complete_short_eth frame ⦃ _ => True ⦄ := by
  unfold is_complete_short_eth
  unfold fictionet_layer_link.HEADER fictionet_layer_link.MIN_FRAME
  step*

theorem short_check_returns (frame : Slice U8) : ∃ b, is_complete_short_eth frame = ok b := by
  have h := short_check_spec frame
  cases e : is_complete_short_eth frame with
  | ret b => exact ⟨b, rfl⟩
  | vis _ _ => rw [e] at h; simp at h
  | div => rw [e] at h; simp at h

end StackDriven
