import FictionetLayerLink.Groups.Link_takes_known
import LinkLayer.Effect.PlaceFor
import LinkLayer.Effect.ReceiveLimit.TimersBase

/-! Whether Link takes a next hop as known is the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

/-- `takes_known` reads no receive limit. -/
theorem takes_known_same {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (link : Link M A N O N6 R6 D6 Ow OU) (limit : Usize) (hop : fictionet_core.addresses.Address) :
    Link.takes_known mem (limited limit link) hop = Link.takes_known mem link hop := by
  cases hop with
  | V4 =>
    simp only [Link.takes_known, LinkEffect.place_for_same mem (s := link) (t := limited limit link) rfl]
    rfl
  | V6 => rfl

end LinkReceiveLimit
