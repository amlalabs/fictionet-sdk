import FictionetLayerUdp
import UdpDatagram
import Udp.Facts.HostSpec

/-! # An address, translated and `rfc/udp`'s

`toAddress` is core's address as `rfc/udp`'s host has it, and `SameIp` says that two of core's are
`rfc/udp`'s pair. `octs` writes translated octets as the specification's. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace UdpLayerRfc

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
scoped notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- The host address of a socket's local address. -/
def toAddress : fictionet_core.addresses.Address → Udp.Host.Address
  | .V4 x => .v4 (octs x.val) (by simp)
  | .V6 x => .v6 (octs x.val) (by simp)

/-- Two translated addresses are the spec's IP addresses: one family, the
same octets. -/
def SameIp : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Udp.IpAddrs →
    Prop
  | .V4 s, .V4 d, .v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | .V6 s, .V6 d, .v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | _, _, _ => False

end UdpLayerRfc
