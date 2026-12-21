import TcpLayer.Lemmas.Handshake.Cookie.Compose.Hyps
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Parts
import TcpLayer.Lemmas.Handshake.Cookie.Records.Final
import TcpLayer.Lemmas.Handshake.Cookie.Records.KarnOpen

/-!
# The final row's records, over every composed context

`seatRecordsHyp`, `seatRetryHyp`: `SeatRecordsHyp` and `SeatRetryHyp`, by
`seated_final_records` (lane e3) with Karn's clause of the opened record
(`openInc_karnUnsampled`: its only send is the rebuilt <SYN,ACK>, exempt at
the record's cookie flag, PL_HISTORY_KARN).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape TcpLayerCookieCompose

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRecords

theorem seatRecordsHyp : SeatRecordsHyp := by
  intro M Bf Rn Rw Ow mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
    free seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' ym ctx
    s' l' at' l2 nm2 hok named
  have clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e := fun e he =>
    TcpLayerCookieTrace.listenEntry_of_listenEntryOk (ctx.op.clean.2.2.1 e he)
  have hes := cookieEs_ackObs y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport
    (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg) (cvOf c')
  exact (seated_final_records ctx.run ctx.op ctx.ack.bits ctx.ack.fit ctx.ack.run hes hok named
    (openInc_karnUnsampled c' clean hes ctx.op.shape) []).1

theorem seatRetryHyp : SeatRetryHyp := by
  intro M Bf Rn Rw Ow mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
    free seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' ym
    init ctx _ s' l' at' l2 nm2 hok named
  have clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e := fun e he =>
    TcpLayerCookieTrace.listenEntry_of_listenEntryOk (ctx.op.clean.2.2.1 e he)
  have hes := cookieEs_ackObs y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport
    (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg) (cvOf c')
  exact (seated_final_records ctx.run ctx.op ctx.ack.bits ctx.ack.fit ctx.ack.run hes hok named
    (openInc_karnUnsampled c' clean hes ctx.op.shape) init).2

#print axioms seatRecordsHyp
#print axioms seatRetryHyp

end TcpLayerCookieRecords
