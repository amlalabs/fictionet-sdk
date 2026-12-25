import UdpLayer.Effect.Holds

/-! # `holds` returns

`holds` returns whenever the three reads of the address list return. A layer
above that calls `holds` reads this statement. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

/-- `holds` returns on an address list whose IPv4 list, IPv6 list and
`any_ip` reads return. -/
theorem holds_returns {AD : Type} (inst : memory.AddressList AD) (ad : AD)
    (source4 : U32) (source6 : U128)
    (v4 : ∃ s, inst.ipv4 ad = ok s) (v6 : ∃ s, inst.ipv6 ad = ok s)
    (anyIp : ∃ b, inst.any_ip ad = ok b) (x : fictionet_core.addresses.Address) :
    ∃ r, holds inst source4 source6 ad x = ok r := by
  obtain ⟨s4, h4⟩ := v4
  obtain ⟨s6, h6⟩ := v6
  obtain ⟨b, hb⟩ := anyIp
  exact ⟨_, UdpEffect.holds_eq (a := ⟨s4, s6, b⟩) ⟨h4, h6, hb⟩ source4 source6 x⟩

end UdpLayerTop
