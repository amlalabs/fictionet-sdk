import FictionetLayerTcp.Groups.flight_Flight_fin_needs_repair

/-! The FIN packet exceeds the path's TCP room after accounting for the fixed
TCP header. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem flight_fin_needs_repair_eq {E : Type _} (self : flight.Flight E) (pathMss : U64) :
    flight.Flight.fin_needs_repair self pathMss =
      ok (decide (core.num.U64.saturating_sub self.fin_packet_len
        (UScalar.cast .U64 fictionet_proto_tcp.segment.FIXED_LEN) > pathMss)) := by
  unfold flight.Flight.fin_needs_repair
  simp only [lift, bind_ok]

end TcpEffect
