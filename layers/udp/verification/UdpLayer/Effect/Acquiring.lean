import FictionetLayerUdp.Groups.acquiring

/-! # `acquiring`, the one place proofs read it

`acquiring specific1` returns `true` when `specific1` is `Specific.Acquiring`,
and `false` for all other variants.

`acquiring_acquiring` and `acquiring_ne` state its exact result. This is
the only file that unfolds `acquiring`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `acquiring` returns `true` on `Specific.Acquiring`. -/
theorem acquiring_acquiring :
    acquiring .Acquiring = ok true := rfl

/-- `acquiring` returns `false` on every variant other than `Specific.Acquiring`. -/
theorem acquiring_ne {specific1 : fictionet_interface_datagrams.Specific}
    (h : specific1 ≠ .Acquiring) :
    acquiring specific1 = ok false := by
  cases specific1 <;> first | rfl | exact absurd rfl h

end UdpEffect
