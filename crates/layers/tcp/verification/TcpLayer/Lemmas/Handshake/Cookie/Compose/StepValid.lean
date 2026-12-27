import TcpLayer.Lemmas.Handshake.Cookie.Compose.StepPending
import TcpLayer.Lemmas.Handshake.Cookie.Records.Seat

/-!
# The seated cookie step from the event rules alone

`cookieSeatStep_of_records` with the final record's pending obligations
(`seatPendingHyp`) and the final row's records (`seatRecordsHyp`,
`seatRetryHyp`) proved: the step from the event rules of the open's protocol
log (`SeatValidHyp`).
-/

open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

/-- **The seated cookie step**, from the event rules of the open's protocol log. -/
theorem cookieSeatStep_of_valid {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} (valid : SeatValidHyp) :
    TcpLayerCookieListenSplit.CookieSeatStep cookieKey deviceMtu :=
  cookieSeatStep_of_records_valid TcpLayerCookieRecords.seatRecordsHyp
    TcpLayerCookieRecords.seatRetryHyp valid

#print axioms cookieSeatStep_of_valid

end TcpLayerCookieCompose
