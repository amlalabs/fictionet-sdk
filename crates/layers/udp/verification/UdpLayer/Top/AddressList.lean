import FictionetLayerUdp

/-! # The host's other addresses, as UDP reads them

`Memory::Addresses` is any `AddressList`: UDP reads the host's IPv4 and IPv6
addresses as two lists of any length (`0` marks an unused place) and whether
IP runs with `any_ip`, each through the trait. `AddressLists` is what those
three reads answered, in the translation's own `Addresses` record at slices,
and `ReadsAs inst ad a` says the three reads of `ad` answer `a`'s fields.
The effect files of the functions that read the addresses (`any_group`,
`source4_of`, `holds`, `check`) state their answers from `a`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- The host's other addresses as UDP reads them: the IPv4 list, the IPv6
list, and whether IP runs with `any_ip`. -/
abbrev AddressLists := memory.Addresses (Slice U32) (Slice U128)

/-- The addresses `ad` read through `inst` answer `a`'s fields. -/
structure ReadsAs {AD : Type} (inst : memory.AddressList AD) (ad : AD) (a : AddressLists) :
    Prop where
  /-- The IPv4 list. -/
  ipv4 : inst.ipv4 ad = ok a.v4
  /-- The IPv6 list. -/
  ipv6 : inst.ipv6 ad = ok a.v6
  /-- Whether IP runs with `any_ip`. -/
  any_ip : inst.any_ip ad = ok a.any_ip

end UdpEffect
