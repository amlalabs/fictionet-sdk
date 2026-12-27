import Library
import FictionetLayerLink

/-! # `Link::destination`, the one place proofs read it

`destination` answers the link address of a frame to the next hop: the
first part of what `destination_slot` answers, without the IPv4 neighbour
place.

`destination_effect` states it. It is the only proof that unfolds
`Link.destination`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem destination_effect (s : Link M A N O N6 R6 D6 Ow OU) (hop : fictionet_core.addresses.Address)
    (d : Option (Std.Array U8 6#usize)) :
    Link.destination mem s hop = ok d ↔
      ∃ slot, Link.destination_slot mem s hop = ok (d, slot) := by
  unfold Link.destination
  constructor
  · intro h
    obtain ⟨⟨d', slot⟩, slotted, h⟩ := Library.bind_ok_inv h
    cases Result.ok_injective h
    exact ⟨slot, slotted⟩
  · rintro ⟨slot, slotted⟩
    rw [slotted, Std.bind_ok]
    rfl

end LinkEffect
