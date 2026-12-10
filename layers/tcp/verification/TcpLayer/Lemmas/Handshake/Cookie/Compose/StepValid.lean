import TcpLayer.Lemmas.Handshake.Cookie.Compose.Step
import TcpLayer.Lemmas.Handshake.Cookie.Valid.Seat

/-!
# The seated cookie step, with the open's event rules proved

`cookieSeatStep_of_records` with `SeatValidHyp` discharged
(`TcpLayerCookieValid.seatValidHyp`): the protocol log of the cookie open
(the rebuilt <SYN>, the rebuilt <SYN,ACK>, the <ACK>) meets the RFC 9293
event rules in every context the step builds. What is left are the final
record's pending obligations (`SeatPendingHyp`) and the final row's records
(`SeatRecordsHyp`, `SeatRetryHyp`).
-/

set_option autoImplicit false

namespace TcpLayerCookieCompose

/-- **The seated cookie step**, from the final record's pending obligations
and the final row's records. -/
theorem cookieSeatStep_of_records_valid {cookieKey : Option TcpCookieKey}
    (records : SeatRecordsHyp) (retry : SeatRetryHyp) (npo : SeatPendingHyp) :
    TcpLayerCookieListenSplit.CookieSeatStep cookieKey :=
  cookieSeatStep_of_records records retry npo TcpLayerCookieValid.seatValidHyp

#print axioms cookieSeatStep_of_records_valid

end TcpLayerCookieCompose
