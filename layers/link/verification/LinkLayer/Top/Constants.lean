import LinkLayer.Effect.Constants

/-! # The link's constants, for its users

The length of an Ethernet header, what an unused row of the ARP table holds,
the places of the router list, the least MTU that carries IPv6 and the default
room for directed broadcasts and for notices to IP. -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

namespace LinkConstants

/-- By default a link has room for four directed broadcasts. -/
theorem default_addresses : memory.Config.DEFAULT.addresses = 4#usize := by
  rw [LinkEffect.default_config_eq, LinkEffect.addresses_eq]

/-- By default a link has room for notices to IP. -/
theorem default_notices : 0 < memory.Config.DEFAULT.upward_notices.val := by
  rw [LinkEffect.default_config_eq, LinkEffect.owed_up_eq]; decide

/-- An Ethernet header is 14 octets long. -/
theorem header_val : HEADER.val = 14 := by rw [LinkEffect.header_eq]; rfl

/-- An unused row of the ARP table keeps no address. -/
theorem no_neighbour_kept : NO_NEIGHBOUR.kept = .Empty := by rw [LinkEffect.no_neighbour_eq]

/-- The router list has two places. -/
theorem routers6_val : nd.ROUTERS6.val = 2 := by rw [LinkEffect.routers6_eq]; rfl

/-- IPv6 needs an MTU of 1280 octets (RFC 8200 section 5). -/
theorem min_link_mtu_val : nd.MIN_LINK_MTU.val = 1280 := by rw [LinkEffect.min_link_mtu_eq]; rfl

end LinkConstants
