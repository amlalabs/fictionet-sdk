import TcpLayer.Lemmas.Handshake.Cookie.Compose.StepValid
import TcpLayer.Lemmas.Handshake.Cookie.Valid.Seat

/-!
# The seated cookie step

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: on a LISTEN row the lookup named
(after the tick), a confirming <ACK> seats the connection its cookie stood for
and the same call takes the <ACK>, leaving the row ESTABLISHED; the take keeps
the relation (`CookieSeatStep`). Every named statement of `Compose/Hyps.lean`
is proved: the final record's pending obligations (`seatPendingHyp`), the
final row's records (`seatRecordsHyp`, `seatRetryHyp`) and the event rules of
the open's protocol log (`seatValidHyp`).
-/

open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

/-- **The seated cookie step**, at any cookie key. -/
theorem cookieSeatStep {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} :
    TcpLayerCookieListenSplit.CookieSeatStep cookieKey deviceMtu :=
  cookieSeatStep_of_valid TcpLayerCookieValid.seatValidHyp

#print axioms cookieSeatStep

end TcpLayerCookieCompose
