import FictionetLayerUdp.Groups.acquiring

/-! # `acquiring`, the one place proofs read it

`acquiring specific1` returns `true` when `specific1` is `Specific.Acquiring`,
and `false` for all other variants.

`acquiring_eq` states its exact result. This is the only file that unfolds
`acquiring`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether `specific1` marks an acquiring datagram. -/
def isAcquiringSpecific : fictionet_interface_datagrams.Specific → Bool
  | .Acquiring => true
  | _ => false

/-- `acquiring` always returns `isAcquiringSpecific specific1`. -/
theorem acquiring_eq (specific1 : fictionet_interface_datagrams.Specific) :
    acquiring specific1 = ok (isAcquiringSpecific specific1) := by
  unfold acquiring isAcquiringSpecific
  cases specific1 <;> rfl

end UdpEffect
