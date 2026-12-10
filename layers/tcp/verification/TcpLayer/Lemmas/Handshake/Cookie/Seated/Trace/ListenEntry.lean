import TcpLayer.Lemmas.Handshake.Cookie.TraceBase
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn

/-!
# An entry the row's LISTEN clauses allow is a listener entry

`listenEntry_of_listenEntryOk`: an entry the row's LISTEN clauses allow
(`ListenEntryOk`, with the bound address) is a listener entry
(`ListenEntry`): the bound address of the passive OPEN is dropped. The seat
lemmas read it without importing the cookie open's proof.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookieTrace

theorem listenEntry_of_listenEntryOk {M : Type} {bound : fictionet_layer_tcp.conn.Bound} {e : Entry M}
    (h : TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e) : ListenEntry e := by
  cases e with
  | user t c =>
    cases c <;> simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk, ListenEntry]
    case receive d => cases d <;> simp_all [UserCall.isSetting]
  | refused t c r => cases c <;> simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk, ListenEntry]
  | _ => simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk]

end TcpLayerCookieTrace
