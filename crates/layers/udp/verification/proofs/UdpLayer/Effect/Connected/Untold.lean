import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Effect.ErroredQuoted
import FictionetLayerUdp.Groups.connected_untold

/-! # `connected::untold`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_interface_datagrams DatagramsEffect

set_option autoImplicit false

namespace UdpEffect

theorem untold_effect {error : Errored (Slice U8)} {quoted : Slice U8} {zero : Bool}
    (octets : ErroredSharedASliceU8.quoted error = ok quoted)
    (read : zero_checksum quoted = ok zero) :
    connected.untold error =
      ok (if erroredIsIpv6 error then zero else decide (error.icmp.kind = 4#u8)) := by
  unfold connected.untold
  rw [errored_ipv6_eq, bind_ok, octets, bind_ok, read, errored_message_eq, bind_ok]
  split <;> rfl

end UdpEffect
