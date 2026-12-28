import FictionetLayerTcp.Groups.flight_RESENT

/-! # `PacketRun::EMPTY`, the one place proofs read it -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

/-- The run that covers no octet. -/
theorem flight.PacketRun.EMPTY_eq :
    flight.PacketRun.EMPTY =
      { start := 0#u64, «end» := 0#u64, packet_len := 0#u64, sent_at := flight.RESENT } := by
  unfold flight.PacketRun.EMPTY; rfl

end fictionet_layer_tcp
