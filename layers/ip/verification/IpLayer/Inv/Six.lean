import FictionetLayerIp
import RfcFormIpHost

/-! # IP's IPv6 address table as `rfc/ip` reads it (`SixRel`)

The native table `Host.six` (`Configured6`: the configured addresses, which of
them the link reported unique, the configured router and the one the link
named) stands for `rfc/ip`'s `Whole.Six`; the addresses IP holds are its IPv6
address table `e6`, and its IPv6 gateway the configured router, else the one
the link named (`Ip::apply6`). -/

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

/-- The configured addresses of the native table, the first `len`, each with
whether the link reported it unique. -/
def configuredOf (six : Configured6) : List ((List UInt8 × Nat) × Bool) :=
  ((six.addresses.val.take six.len.val).zip (six.assigned.val.take six.len.val)).map
    fun e => (cidr6Of e.1, e.2)

/-- The RFC state's IPv6 addresses and router `v` are those of the native table
`six`, with the addresses `e6` IP holds and its IPv6 gateway `gateway6`. -/
structure SixRel (six : Configured6) (e6 : List Cidr6) (gateway6 : U128) (v : Whole.Six) : Prop where
  configured : v.configured = configuredOf six
  held : v.held = e6.map cidr6Of
  gateway : v.gateway = routerOf six.gateway
  router : v.router = routerOf six.router
  default : gateway6 = if six.gateway = 0#u128 then six.router else six.gateway

end IpLayerSend
