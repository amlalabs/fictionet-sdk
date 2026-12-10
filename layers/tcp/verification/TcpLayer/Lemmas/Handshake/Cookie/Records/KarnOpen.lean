import TcpLayer.Lemmas.Handshake.Cookie.Records.Karn
import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts

/-!
# Karn's clause of the record a cookie opens

`KarnUnsampled` (PL_HISTORY_KARN) applies to a once-sent segment of a log
unless the log is a cookie record's and the segment is a <SYN> (RFC 6298 §3,
rfc/tcp/DEVIATIONS.md entry 5: the cookie <SYN,ACK>'s send time is not kept).
The only segment the opened log sends is the rebuilt <SYN,ACK> (`sent_index`),
and the log carries rebuilt entries, so the clause asks nothing of any row:
`openInc_karnUnsampled`.
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerCookieShape

set_option autoImplicit false

namespace TcpLayerCookieRecords

/-- **Karn's clause of the opened record holds for every row.** -/
theorem openInc_karnUnsampled {Bf Rn : Type} (c' : conn.Conn Bf Rn) {inc : Inc Msg} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {es : List (Entry Msg)}
    (clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e)
    (hes : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e)
    (sh : TcpLayerCookieTrace.Shape r s y) :
    TcpLayerTopRowRecovery.KarnUnsampled c' (openInc inc p a r rm s sm y ym es) := by
  intro _ _ i z n hi hflag
  rw [TcpLayerCookieHost.openInc_entries] at hi
  obtain ⟨-, rfl, -⟩ := sent_index clean hes hi
  rw [TcpLayerCookieHost.openInc_rebuilt, TcpLayerCookieTrace.s_syn sh] at hflag
  rcases hflag with h | h <;> cases h

end TcpLayerCookieRecords
