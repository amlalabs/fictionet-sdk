import TcpWork.Flight.CongestionIcbrt
import FictionetLayerTcpCounted.congestion_cubic_k_ms

/-! # Work of `congestion.cubic_k_ms`

The cube root of a fixed-width integer (`congestion.icbrt`, a bisection of
at most `22` rounds): a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

counted_cost fictionet_layer_tcp.Counted.congestion.cubic_k_ms

end fictionet_layer_tcp.Counted
