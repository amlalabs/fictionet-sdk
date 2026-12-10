import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Trace
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.ListenEntry

/-!
# A seated cookie connection from a record's checked log in LISTEN

`cookie_seat_trace` (RFC 4987 §3.6) reads the record's log in LISTEN at the
cookie connection's own network and agreement. A record in LISTEN carries its
log checked at whatever network and agreement its incarnation had. The log
has no protocol event (`ListenEntryOk`), so it moves to the cookie
connection's network and agreement
(`endpointTraceUntimed_and_noPending_of_listen_prefix`), as for
`cookie_open_trace_of_listen`.
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookieTrace

/-- **A seated cookie connection from the record's checked log in LISTEN.**
The record's log `tr` in LISTEN was checked (`checked`, at any network,
agreement and flags) and holds only entries its LISTEN clauses allow. At the
cookie connection's network `net` and agreement `a` (where the empty
protocol log is valid, the timestamp policy is the endpoint's and the bound
address is the local one), the log extended by the rebuilt <SYN> `r` and the
rebuilt <SYN,ACK> `s` meets the endpoint rules with `cookie := true`. -/
theorem cookie_seat_trace_of_listen {OldSecret Secret Message : Type}
    (oldCfgOf : OldSecret → LocalConfig) (oldSecret : OldSecret)
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (oldNet net : Network) (oldAgreed a : Agreed) (cfg : EndpointConfig) (bound : conn.Bound)
    (tr : List (Entry Message)) {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (tag : Cookie.Tag) (peerMss localMss : Nat)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx)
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
    (confirms : Cookie.confirms tag net y.t y.seg = some peerMss)
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg peerMss)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg localMss)
    (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    -- The protocol log meets the RFC 9293 event rules.
    (valid : ValidTraceUntimed cfgOf secret net 0 a [.received r, .sent s, .received y])
    -- What the record decided, and what IP passed with the segments.
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false)
    (synRoute : r.arrival.returnRoute = none)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ttl : sm.ttl = ttlNow cfg tr)
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false) :
    EndpointTraceUntimed cfgOf secret net 0 cfg a
        (tr ++ [.received r rm, .sent s sm]) false (fun _ => []) false true := by
  have listenOnly : ∀ e ∈ tr, ListenEntry e := fun e member => listenEntry_of_listenEntryOk (clean e member)
  obtain ⟨moved, -⟩ :=
    TcpLayerTopHandshakeListenSynTrace.endpointTraceUntimed_and_noPending_of_listen_prefix
      oldCfgOf oldSecret cfgOf secret oldNet net oldAgreed a cfg bound tr checked
      (proj_listen listenOnly) clean validNil timestamps localBound
  exact cookie_seat_trace cfgOf secret net 0 cfg a tr tag peerMss localMss r rm s sm y moved
    listenOnly awaiting before confirms synSeg synAckSeg synAt synAckAt valid synTaken ackTaken
    synPassive synFresh synRoute synAddr synAckAddr ttl synThrottle

end TcpLayerCookieTrace

#print axioms TcpLayerCookieTrace.cookie_seat_trace_of_listen
