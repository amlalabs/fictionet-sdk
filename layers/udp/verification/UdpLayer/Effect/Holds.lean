import FictionetLayerUdp
import UdpLayer.Effect.AddressList
import UdpLayer.Effect.Group4
import UdpLayer.Effect.Group6
import UdpLayer.Effect.Held4
import UdpLayer.Effect.Held6

/-! # `holds`, the one place proofs read it

`holds source4 source6 addresses a` answers whether `a` is one of the host's
valid local addresses (RFC 1122 3.2.1.3, 3.3.4.2, 4.1.3.6): the interface's
source address of its family when that is set, one of the host's other
addresses of its family (`held4`, `held6`), or, under `any_ip`, any nonzero
address; never a group address.

`holds_eq` states its answer from what the addresses read as (`ReadsAs`).
This is the only file that unfolds `holds`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether `x` is one of the host's valid local addresses, for the
interface's sources `source4`, `source6` and the host's addresses `a`. -/
def holdsOf (source4 : U32) (source6 : U128) (a : AddressLists) :
    fictionet_core.addresses.Address → Bool
  | .V4 o =>
    let n := core.num.U32.from_be_bytes o
    ((((source4 != 0#u32) && (¬ isGroup4 source4)) && (n = source4)) ||
      ((¬ isGroup4 n) && a.v4.val.any (heldTest4 n))) || ((a.any_ip && (n != 0#u32)) && (¬ isGroup4 n))
  | .V6 o =>
    let n := core.num.U128.from_be_bytes o
    ((((source6 != 0#u128) && (¬ isGroup6 source6)) && (n = source6)) ||
      ((¬ isGroup6 n) && a.v6.val.any (heldTest6 n))) || ((a.any_ip && (n != 0#u128)) && (¬ isGroup6 n))

/-- `holds` answers `holdsOf` of what the addresses read as. -/
theorem holds_eq {AD : Type} {inst : memory.AddressList AD} {ad : AD} {a : AddressLists}
    (reads : ReadsAs inst ad a) (source4 : U32) (source6 : U128)
    (x : fictionet_core.addresses.Address) :
    holds inst source4 source6 ad x = ok (holdsOf source4 source6 a x) := by
  unfold holds holdsOf
  cases x <;>
    simp only [lift, bind_ok, group4_eq, group6_eq, reads.ipv4, reads.ipv6, reads.any_ip,
      held4_eq, held6_eq]

end UdpEffect
