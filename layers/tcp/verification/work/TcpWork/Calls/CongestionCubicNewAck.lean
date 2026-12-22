import TcpWork.Calls.CongestionCubicKMs
import FictionetLayerTcpCounted.congestion_cubic_new_ack

/-! # Work of `congestion.cubic_new_ack`

A fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

counted_cost fictionet_layer_tcp.Counted.congestion.cubic_new_ack

end fictionet_layer_tcp.Counted
