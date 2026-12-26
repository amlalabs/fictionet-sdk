import UdpLayer.Effect.Resolved
import UdpLayer.Top.Address

/-! # A datagram goes from the source it names

Whatever addresses the interface has, a source that is not `0.0.0.0` or `::` is the one the datagram
is sent from. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

theorem named_source_kept {source : fictionet_core.addresses.Address} (named : (toAddress source).zero = false)
    (source4 : U32) (source6 : U128) : resolved source source4 source6 = ok source := by
  cases source with
  | V4 u => exact UdpEffect.resolved_specified4 _ _ (by simpa [toAddress_v4_zero] using named)
  | V6 u => exact UdpEffect.resolved_specified6 _ _ (by simpa [toAddress_v6_zero] using named)

end UdpLayerTop
