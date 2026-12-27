import FictionetLayerIp
import RfcFormIpHost
import RfcFormIpReading

/-! # IP's prefixes, router and choices, as `rfc/ip` reads them -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSend

/-- A native default router, zero for none, as `rfc/ip` names it. -/
def routerOf (a : U128) : Option (List UInt8) :=
  if a = 0#u128 then none else some (natBytes 16 a.val)

/-- A native IPv6 address and prefix length as `rfc/ip` reads them. -/
def cidr6Of (e : Cidr6) : List UInt8 × Nat := (natBytes 16 e.address.val, e.«prefix».val)

end IpLayerSend

namespace IpLayerHost

/-- The host choices fixed by `crates/layers/ip`. Definitionally equal to
`RfcFormIpReading.ipHostChoices`. -/
abbrev ipChoices : Whole.Choices := RfcFormIpReading.ipHostChoices

end IpLayerHost
