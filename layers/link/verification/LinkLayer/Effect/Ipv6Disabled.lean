import LinkLayer.Effect.Constants

/-! # `Link::ipv6_disabled` (RFC 8200 section 5) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- IPv6 is disabled when the device MTU is below the minimum link MTU. -/
theorem ipv6_disabled_eq (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.ipv6_disabled mem s = ok (decide (s.device_mtu < nd.MIN_LINK_MTU)) := by
  unfold Link.ipv6_disabled; rfl

theorem ipv6_disabled_false (s : Link M A N O N6 R6 D6 Ow OU)
    (mtu : 1280 ≤ s.device_mtu.val) : Link.ipv6_disabled mem s = ok false := by
  rw [ipv6_disabled_eq]
  have enough : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
    intro small
    change s.device_mtu.val < nd.MIN_LINK_MTU.val at small
    simp [LinkEffect.min_link_mtu_eq] at small
    omega
  rw [decide_eq_false enough]

end LinkEffect
