import UdpLayer.Top.AddressList
import Library

/-! # An address list reads as one list -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

/-- The addresses a list reads as are one. -/
theorem udpReadsAs_unique {AD : Type} {inst : memory.AddressList AD} {ad : AD} {a b : UdpEffect.AddressLists}
    (one : UdpEffect.ReadsAs inst ad a) (two : UdpEffect.ReadsAs inst ad b) : a = b := by
  have v4 := Library.ok_inj (one.ipv4.symm.trans two.ipv4)
  have v6 := Library.ok_inj (one.ipv6.symm.trans two.ipv6)
  have any_ := Library.ok_inj (one.any_ip.symm.trans two.any_ip)
  cases a; cases b; simp_all

end UdpLayerTop
