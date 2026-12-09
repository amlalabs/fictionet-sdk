import FictionetLayerTcp

/-! # A row with its negative advice owed

`advised row`: the row with `negative_advice_owed` set, as `retransmit_timeout` and the passive
SYN retry leave it once R1 is reached (RFC 9293 section 3.8.3 (b)).
-/

open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopAdviceEntry

/-- The row with its negative advice owed. -/
def advised {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation.retrans.negative_advice_owed := true }

end TcpLayerTopAdviceEntry
