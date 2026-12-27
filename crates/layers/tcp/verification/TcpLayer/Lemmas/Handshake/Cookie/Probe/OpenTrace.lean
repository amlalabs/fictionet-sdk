import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.OfListen
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.NoPending
import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-!
# The record's log after a seated window probe meets the endpoint rules

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the record in LISTEN logs the rebuilt
<SYN> `r` and the rebuilt <SYN,ACK> `s` (`cookie_seat_trace_of_listen`, with
`cookie := true`), then the probe `y`, which SYN-RECEIVED does not process:
it is answered with an <ACK> (`y.d.action = .replyAck`). The probe is appended
by the non-processing arrival rule (`endpointTraceUntimed_snoc_nonProcess_open`):
the seated log owes nothing pending (`cookie_seat_noPending`), has not ended,
is not in TIME-WAIT or at the start, has one octet in flight (the <SYN,ACK>),
and the probe is not throttled.

`probe_open_trace` is the counterpart of `cookie_open_trace_of_listen` (the
<ACK> case, which the record processes).
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookieTrace

/-- **A seated window probe from the record's checked log in LISTEN.** As
`cookie_seat_trace_of_listen`, with the probe `y` appended: the record
answers it with an <ACK> and does not process it. -/
theorem probe_open_trace {OldSecret Secret Message : Type}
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
    -- The probe confirms a cookie; the rebuilt segments are the ones it determines, at its time.
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    -- The protocol log meets the RFC 9293 event rules.
    (valid : ValidTraceUntimed cfgOf secret net 0 a [.received r, .sent s, .received y])
    -- What the record decided, and what IP passed with the segments.
    (synTaken : r.d.action = .process) (answered : y.d.action = .replyAck)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false)
    (synRoute : r.arrival.returnRoute = none)
    (ackRoute : y.arrival.returnRoute.isSome = true → ym.ipOptions.any ipOptionUnderstood = true)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ackAddr : ym.localAddress = net.localAddress)
    (ttl : sm.ttl = ttlNow cfg tr)
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false)
    (ackThrottle : y.d.hostThrottled = false ∧ y.d.throttled = false) :
    EndpointTraceUntimed cfgOf secret net 0 cfg a
        (tr ++ [.received r rm, .sent s sm, .received y ym]) false (fun _ => []) false true := by
  have listenOnly : ∀ e ∈ tr, ListenEntry e := fun e member => listenEntry_of_listenEntryOk (clean e member)
  have sh := shape_of confirms synSeg synAckSeg synTaken
  have seated := cookie_seat_trace_of_listen oldCfgOf oldSecret cfgOf secret oldNet net oldAgreed a cfg
    bound tr tag peerMss localMss r rm s sm y checked clean awaiting before validNil timestamps
    localBound confirms synSeg synAckSeg synAt synAckAt valid synTaken synPassive synFresh synRoute
    synAddr synAckAddr ttl synThrottle
  have hproj : proj (tr ++ [Entry.received r rm, .sent s sm]) = [.received r, .sent s] :=
    proj_rs listenOnly r rm s sm
  have snd := sndState_rs a sh
  have hflat : tr ++ [Entry.received r rm, .sent s sm, .received y ym] =
      (tr ++ [Entry.received r rm, .sent s sm]) ++ [.received y ym] := by simp
  rw [hflat]
  refine TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess_open seated
    ((cookie_seat_noPending cfg a bound tr r rm s sm clean synTaken).withCookie true)
    ?_ ?_ (by simp [ChallengeArrivalOk, ackThrottle.1, ackThrottle.2])
    ?_ ?_ ?_ ackAddr ackRoute ?_
    (by rw [answered]; nofun) ?_
  · rw [hproj]
    simp [ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx, synTaken]
  · rw [hproj]; exact timeWait_rs a sh
  · rw [hproj, phase_rs a sh]; nofun
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact before e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Nat.le_of_eq synAt
      · exact Nat.le_of_eq synAckAt
  · rw [hproj]; exact valid
  · rw [List.any_append, any_abortCall_listen listenOnly]
    rfl
  · intro _
    rw [hproj, snd.2.2.1, snd.2.1, UInt32.add_comm, UInt32.add_sub_cancel]
    decide


end TcpLayerCookieTrace
