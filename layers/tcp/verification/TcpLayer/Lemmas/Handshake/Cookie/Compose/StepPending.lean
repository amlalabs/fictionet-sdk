import TcpLayer.Lemmas.Handshake.Cookie.Compose.Step
import TcpLayer.Lemmas.Handshake.Cookie.Pending.Seat

/-!
# The seated cookie step, with the final record's pending obligations proved

`cookieSeatStep_of_records` with `SeatPendingHyp` discharged by
`TcpLayerCookiePending.seatPendingHyp`: the step from the final row's
records (`SeatRecordsHyp`, `SeatRetryHyp`) and the event rules of the open's
protocol log (`SeatValidHyp`).
-/

open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

/-- **The seated cookie step**, from the records and the event rules. -/
theorem cookieSeatStep_of_records_valid {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    (records : SeatRecordsHyp) (retry : SeatRetryHyp) (valid : SeatValidHyp) :
    TcpLayerCookieListenSplit.CookieSeatStep cookieKey deviceMtu :=
  cookieSeatStep_of_records records retry TcpLayerCookiePending.seatPendingHyp valid

#print axioms cookieSeatStep_of_records_valid

end TcpLayerCookieCompose
