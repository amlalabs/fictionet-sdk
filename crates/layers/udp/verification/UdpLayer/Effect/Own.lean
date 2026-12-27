import FictionetLayerUdp
import UdpLayer.Effect.Holds

/-! # `Udp::own`, the one place proofs read it

`own a` answers whether `a` is one of the host's valid local addresses:
`holds` with the layer's interface sources and the host's addresses.

`own_eq` states its answer from what the addresses read as (`ReadsAs`).
This is the only file that unfolds `Udp.own`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `own` answers `holdsOf` of the layer's sources and what its addresses
read as. -/
theorem own_eq {X M P R AD : Type} (mem : memory.Memory X M P R AD) (s : Udp X M P R AD)
    {a : AddressLists} (reads : ReadsAs mem.AddressListInst s.addresses a)
    (x : fictionet_core.addresses.Address) :
    Udp.own mem s x = ok (holdsOf s.source4 s.source6 a x) := by
  unfold Udp.own
  exact holds_eq reads s.source4 s.source6 x

end UdpEffect
