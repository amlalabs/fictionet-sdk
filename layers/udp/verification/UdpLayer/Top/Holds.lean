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

/-- With no address of its own `holds` says yes only under `any_ip`. -/
theorem holds_none {AD : Type} {inst : memory.AddressList AD} {ad : AD} {any_ held : Bool}
    {four : Slice U32} {six : Slice U128} (v4 : inst.ipv4 ad = ok four) (v6 : inst.ipv6 ad = ok six)
    (none4 : ∀ a ∈ four.val, a = 0#u32) (none6 : ∀ a ∈ six.val, a = 0#u128) (anyIp : inst.any_ip ad = ok any_)
    {a : fictionet_core.addresses.Address} (run : holds inst 0#u32 0#u128 ad a = ok held) (yes : held = true) :
    any_ = true := by
  rw [UdpEffect.holds_eq (a := ⟨four, six, any_⟩) ⟨v4, v6, anyIp⟩] at run
  obtain rfl := Library.ok_inj run
  cases a <;> simp [UdpEffect.holdsOf, UdpEffect.heldTest4, UdpEffect.heldTest6] at yes <;> grind

end UdpLayerTop
