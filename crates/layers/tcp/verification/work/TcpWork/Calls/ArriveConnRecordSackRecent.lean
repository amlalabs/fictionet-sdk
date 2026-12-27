import TcpWork.Loops.ArriveConnRecordSackRecentLoop

/-! # Work of `arrive.Conn.record_sack_recent`

The newest SACK block moved to the front of the four kept: a fixed number of
steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

counted_cost fictionet_layer_tcp.Counted.arrive.Conn.record_sack_recent

end fictionet_layer_tcp.Counted
