import LinkLayer.Effect.Header
import LinkLayer.Top.Deps.Calls

/-! # Why Link refuses a frame for good

Link has two reasons: the frame is over the MTU, or the local network does not take it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

theorem header_never {link headed : ArrayLink} {request : fictionet_interface_packets.Frame U32} {why}
    (ran : linkLayer.header link request = ok (.Never why, headed)) : why = .LocalNetwork ∨ ∃ most, why = .TooLarge most := by
  cases (header_effect Mem link request _).mp (header_answer_of_ok Mem link headed request _ ran) with
  | disabledV6 => exact .inl rfl
  | tooLarge => exact .inr ⟨_, rfl⟩
  | v4 _ _ _ send => cases send <;> exact .inl rfl
  | v6 _ _ _ _ send => cases send <;> exact .inl rfl

#print axioms header_never

end LinkLayerTop
