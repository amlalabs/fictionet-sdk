import UdpLayer.Effect.Group4
import UdpLayer.Effect.Group6
import FictionetCore.Groups.addresses_Address

/-! # The addresses a host with `any_ip` on takes as its own

Under `any_ip` UDP takes every address that is not zero and not a group
address (`Unicast`). IPv4 and IPv6 have finitely many addresses, so these
are a list, `everyUnicast`, and `rfc/udp`'s finite list of the host's
addresses can hold them. Nothing computes it: proofs read it only through
`mem_everyUnicast`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- `a` is not zero and not a group address: one that a host may have (RFC
1122 3.2.1.3, RFC 4291 2.5.2 and 2.7). -/
def Unicast : fictionet_core.addresses.Address → Prop
  | .V4 o => core.num.U32.from_be_bytes o ≠ 0#u32 ∧
      UdpEffect.isGroup4 (core.num.U32.from_be_bytes o) = false
  | .V6 o => core.num.U128.from_be_bytes o ≠ 0#u128 ∧
      UdpEffect.isGroup6 (core.num.U128.from_be_bytes o) = false

/-- Every `Unicast` address, IPv4's first. A function, so that nothing
builds the list. -/
@[irreducible] def everyUnicast (_ : Unit) : List fictionet_core.addresses.Address :=
  (((List.ofFn fun i : Fin (2 ^ 32) => (⟨BitVec.ofFin i⟩ : U32)).filter
      fun x => x != 0#u32 && !UdpEffect.isGroup4 x).map fun x => .V4 (core.num.U32.to_be_bytes x)) ++
  (((List.ofFn fun i : Fin (2 ^ 128) => (⟨BitVec.ofFin i⟩ : U128)).filter
      fun x => x != 0#u128 && !UdpEffect.isGroup6 x).map fun x => .V6 (core.num.U128.to_be_bytes x))

end UdpLayerSim
