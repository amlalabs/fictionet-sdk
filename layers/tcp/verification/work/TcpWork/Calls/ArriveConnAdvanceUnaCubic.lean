import TcpWork.Calls.CongestionCubicNewAck

/-! # Work of `arrive.Conn.advance_una_cubic`

A fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

counted_cost fictionet_layer_tcp.Counted.arrive.Conn.advance_una_cubic

end fictionet_layer_tcp.Counted
