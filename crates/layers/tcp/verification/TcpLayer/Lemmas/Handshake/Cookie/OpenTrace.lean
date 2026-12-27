import TcpLayer.Lemmas.Handshake.Cookie.Trace
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn

/-!
# A cookie open from a record's checked log in LISTEN

`cookie_open_trace` (RFC 4987 §3.6) reads the record's log in LISTEN at the
cookie connection's own network and agreement. A record in LISTEN carries its
log checked at whatever network and agreement its incarnation had
(`Inc.Ok`). The log has no protocol event (`ListenEntryOk`), so it moves to
the cookie connection's network and agreement
(`endpointTraceUntimed_and_noPending_of_listen_prefix`), as the accept step
moves it for an ordinary <SYN>.

* `listenEntry_of_ok`: an entry the row's LISTEN clauses allow
  (`ListenEntryOk`, with the bound address) is a listener entry
  (`ListenEntry`).
* `cookie_open_trace_of_listen`: the record's checked log in LISTEN,
  extended by the rebuilt <SYN>, the rebuilt <SYN,ACK> and the <ACK>, meets
  the endpoint rules with `cookie := true`, with SYN-RECEIVED after the
  <SYN,ACK>, ESTABLISHED after the <ACK>, ISS = SEG.ACK-1 and IRS = SEG.SEQ-1.
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookieTrace

/-- An entry the row's LISTEN clauses allow is a listener entry: the bound
address of the passive OPEN is dropped. -/
theorem listenEntry_of_ok {M : Type} {bound : conn.Bound} {e : Entry M}
    (h : TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e) : ListenEntry e := by
  cases e with
  | user t c =>
    cases c <;> simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk, ListenEntry]
    case receive d => cases d <;> simp_all [UserCall.isSetting]
  | refused t c r => cases c <;> simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk, ListenEntry]
  | _ => simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk]

/-- **A cookie open from the record's checked log in LISTEN.** The record's
log `tr` in LISTEN was checked (`checked`, at any network, agreement and
flags) and holds only entries its LISTEN clauses allow. At the cookie
connection's network `net` and agreement `a` (where the empty protocol log is
valid, the timestamp policy is the endpoint's and the bound address is the
local one), the log extended by the rebuilt <SYN> `r`, the rebuilt <SYN,ACK>
`s` and the <ACK> `y` meets the endpoint rules with `cookie := true`; it is
SYN-RECEIVED after `s` and ESTABLISHED after `y`, with ISS = SEG.ACK-1 and
IRS = SEG.SEQ-1. -/
theorem cookie_open_trace_of_listen {OldSecret Secret Message : Type}
    (oldCfgOf : OldSecret → LocalConfig) (oldSecret : OldSecret)
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (oldNet net : Network) (oldAgreed a : Agreed) (cfg : EndpointConfig) (bound : conn.Bound)
    (tr : List (Entry Message)) {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (tag : Cookie.Tag) (peerMss localMss : Nat)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore)
    -- The record in LISTEN, checked at its own network and agreement.
    (checked : EndpointTraceUntimed oldCfgOf oldSecret oldNet 0 cfg oldAgreed tr false staleOffer
      handedOff cookie)
    (clean : ∀ e ∈ tr, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (awaiting : listening tr = true)
    (before : ∀ e ∈ tr, e.time ≤ y.t)
    -- The cookie connection's network and agreement.
    (validNil : ValidTraceUntimed cfgOf secret net 0 a [])
    (timestamps : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (localBound : ∀ address, TcpLayerTopInv.boundToAddr bound = some address → net.localAddress = address)
    -- The <ACK> confirms a cookie; the rebuilt segments are the ones it determines, at its time.
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    -- The protocol log meets the RFC 9293 event rules.
    (valid : ValidTraceUntimed cfgOf secret net 0 a [.received r, .sent s, .received y])
    -- What the record decided, and what IP passed with the segments.
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false)
    (synRoute : r.arrival.returnRoute = none)
    (ackRoute : y.arrival.returnRoute.isSome = true → ym.ipOptions.any ipOptionUnderstood = true)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ackAddr : ym.localAddress = net.localAddress)
    (ttl : sm.ttl = ttlNow cfg tr)
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false)
    (ackThrottle : y.d.hostThrottled = false ∧ y.d.throttled = false) :
    EndpointTraceUntimed cfgOf secret net 0 cfg a
        (tr ++ [.received r rm, .sent s sm, .received y ym]) false (fun _ => []) false true ∧
      phase a (proj (tr ++ [.received r rm, .sent s sm])) = .synReceived ∧
      phase a (proj (tr ++ [.received r rm, .sent s sm, .received y ym])) = .synchronized ∧
      (sndState a (proj (tr ++ [.received r rm, .sent s sm, .received y ym]))).iss =
        some (y.seg.header.ack - 1) ∧
      (peerSyn (proj (tr ++ [.received r rm, .sent s sm, .received y ym]))).map
        (·.seg.header.seq) = some irs := by
  have listenOnly : ∀ e ∈ tr, ListenEntry e := fun e member => listenEntry_of_ok (clean e member)
  obtain ⟨moved, -⟩ :=
    TcpLayerTopHandshakeListenSynTrace.endpointTraceUntimed_and_noPending_of_listen_prefix
      oldCfgOf oldSecret cfgOf secret oldNet net oldAgreed a cfg bound tr checked
      (proj_listen listenOnly) clean validNil timestamps localBound
  exact cookie_open_trace cfgOf secret net 0 cfg a tr tag peerMss localMss r rm s sm y ym moved
    listenOnly awaiting before confirms synSeg synAckSeg synAt synAckAt valid synTaken ackTaken
    synPassive synFresh synRoute ackRoute synAddr synAckAddr ackAddr ttl synThrottle ackThrottle

end TcpLayerCookieTrace
