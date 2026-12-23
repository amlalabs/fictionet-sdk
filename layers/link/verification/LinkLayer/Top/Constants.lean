import LinkLayer.Effect.Constants

/-! # The link's constants, for its users

The length of an Ethernet header, and what an unused row of the ARP table holds. -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

namespace LinkConstants

/-- An Ethernet header is 14 octets long. -/
theorem header_val : HEADER.val = 14 := by rw [LinkEffect.header_eq]; rfl

/-- An unused row of the ARP table keeps no address. -/
theorem no_neighbour_kept : NO_NEIGHBOUR.kept = .Empty := by rw [LinkEffect.no_neighbour_eq]

end LinkConstants
