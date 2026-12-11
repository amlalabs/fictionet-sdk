import FictionetLayerLink
import Library

/-! # `Link::cached_link`: the hint read

`cached_link` answers the hint's link address when the hint is for the
address asked and still live at `now`, else nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- **What `cached_link` answers.** -/
theorem cached_link_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (now : U64) :
    Link.cached_link mem s address now =
      ok (if s.neighbour_hint.address = address ∧ now < s.neighbour_hint.until
        then some s.neighbour_hint.link else none) := by
  unfold Link.cached_link
  by_cases ha : s.neighbour_hint.address = address
  · by_cases hn : now < s.neighbour_hint.until
    · simp [ha, hn]
    · simp [ha, hn]
  · simp [ha]

end LinkEffect
