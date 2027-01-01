import LinkLayer.Top.ReceiveLimit

/-! # Link's own fields, with another receive limit

`Link::set_receive_limit` writes none of them. No public call answers what these fields hold. -/

open Aeneas Aeneas.Std fictionet_layer_link
open LinkLayerTop (limited)

set_option autoImplicit false

namespace LinkReceiveLimit

variable {M A N O N6 R6 D6 Ow OU : Type} (limit : Usize) (s : Link M A N O N6 R6 D6 Ow OU)

theorem limited_device_mtu : (limited limit s).device_mtu = s.device_mtu := by rw [limited]
theorem limited_neighbours : (limited limit s).neighbours = s.neighbours := by rw [limited]
theorem limited_ipv4_broadcasts : (limited limit s).ipv4_broadcasts = s.ipv4_broadcasts := by rw [limited]
theorem limited_broadcasts_len : (limited limit s).broadcasts_len = s.broadcasts_len := by rw [limited]
theorem limited_broadcasts_capacity : (limited limit s).broadcasts_capacity = s.broadcasts_capacity := by rw [limited]
theorem limited_unreachable_ms : (limited limit s).unreachable_ms = s.unreachable_ms := by rw [limited]
theorem limited_now : (limited limit s).now = s.now := by rw [limited]

end LinkReceiveLimit
