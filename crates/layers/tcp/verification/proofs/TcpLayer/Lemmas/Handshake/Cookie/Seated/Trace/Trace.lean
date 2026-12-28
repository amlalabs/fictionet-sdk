import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Calls
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Timers
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Sending

/-!
# A connection seated from a SYN cookie meets the endpoint rules

RFC 4987 §3.6: "If the SYN was not spoofed, then the acknowledgement number
(along with several other fields) in the ACK that completes the handshake
can be used to reconstruct the state to be put into the TCB." A record in
LISTEN that takes a confirming <ACK> is seated in SYN-RECEIVED with its log
in LISTEN followed by the <SYN> and the <SYN,ACK> the cookie stands for,
rebuilt from the <ACK> (`Cookie.rebuiltSyn`, `Cookie.rebuiltSynAck`), at the
<ACK>'s time; the <ACK> itself is taken next.

`cookie_seat_trace`: that two-entry log meets every endpoint rule
(`EndpointTraceUntimed`) with `cookie := true`, given that the record's log
in LISTEN met them and that the three segments meet the RFC 9293 event rules
(`ValidTraceUntimed` of the protocol log, of which the seated log's is a
prefix, `validTraceUntimed_take`).
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

/-- **A seated cookie connection meets the endpoint rules.** A record in
LISTEN (its log `tr` of listener entries meets `EndpointTraceUntimed` and
awaits a <SYN>) takes the <ACK> `y`, which confirms a cookie of `tag`
(RFC 4987 §3.6), and logs the rebuilt <SYN> `r` and the rebuilt <SYN,ACK>
`s` at `y`'s time. If the three segments meet the RFC 9293 event rules, the
log `tr ++ [r, s]` meets `EndpointTraceUntimed` with `cookie := true`. -/
theorem cookie_seat_trace {Secret Message : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (tag : Cookie.Tag) (peerMss localMss : Nat)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx)
    -- The record in LISTEN.
    (listen : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr false staleOffer handedOff)
    (clean : ∀ e ∈ tr, ListenEntry e)
    (awaiting : listening tr = true)
    (before : ∀ e ∈ tr, e.time ≤ y.t)
    -- The <ACK> confirms a cookie; the rebuilt segments are the ones it determines, at its time.
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    -- The protocol log meets the RFC 9293 event rules.
    (valid : ValidTraceUntimed cfgOf secret net tolPpm a [.received r, .sent s, .received y])
    -- What the record decided, and what IP passed with the segments.
    (synTaken : r.d.action = .process)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false)
    (synRoute : r.arrival.returnRoute = none)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ttl : sm.ttl = ttlNow cfg tr)
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
        (tr ++ [.received r rm, .sent s sm]) false staleOffer handedOff true := by
  have sh := shape_of confirms synSeg synAckSeg synTaken
  have valid2 : ValidTraceUntimed cfgOf secret net tolPpm a [.received r, .sent s] :=
    validTraceUntimed_take 2 valid
  obtain ⟨hShape, hTimes, hCfgV, hTsEq, -, hRttClear, hRetx, -, -, -, -, hR2, -, hKeep, hCong, -, hCwnd, -, -, -, -, -, hSendUrg, -, hUser, hOpen, hPush, -, hIp, -, -, -, hSendData, hSendAfter, hFinAfter, hAbortCall, hRecvData, -, hRefused, -, hLossDet, hSynReq, -, -, -, -, -, -⟩ := listen
  exact ⟨shape_seat hShape, times_seat hTimes before synAt synAckAt, hCfgV, hTsEq,
    by rw [proj_rs clean r rm s sm]; exact valid2, rttClear_seat _ _ hRttClear,
    ⟨retransmitTiming_seat _ _ _ clean hRetx.1, timerExpiry_seat _ _ hRetx.2⟩,
    timeoutResend_seat _ clean, rttSamples_seat _ clean,
    rttPerRtt_seat _ clean sh, r1_seat _ _ clean, r2_seat _ _ clean sh hR2,
    timeoutClose_seat _ _ clean, keepAlive_seat _ _ clean hKeep, congestion_seat _ _ _ _ clean hCong,
    caPerRtt_seat _ clean, cwndBound_seat _ sh hCwnd, eceTimer_seat _ _ clean sh,
    ecnResponse_seat _ clean sh, cwndReduced_seat _ clean sh, closeReport_seat _ clean sh,
    urgentReport_seat _ clean sh, sendUrgent_seat _ sh hSendUrg, windowUpdate_seat _ clean sh,
    userCalls_seat _ hUser, openOk_seat _ clean hOpen synAddr synAckAddr,
    push_seat _ _ sh hPush, icmp_seat _ _ _ clean, ipFields_seat _ clean hIp synRoute ttl,
    lossRecovery_seat _ _ clean, localAddress_seat _ clean synAddr synAckAddr,
    returnRoute_seat clean synRoute, sendData_seat _ sh hSendData,
    sendAfterClose_seat hSendAfter, finAfterClose_seat _ sh hFinAfter, abortCall_seat clean hAbortCall,
    receiveData_seat _ hRecvData, abortClose_seat _ _ _ clean, refused_seat _ _ hRefused,
    closeCall_seat _ clean, lossDetected_seat _ hLossDet,
    synRequiresOpen_seat _ hSynReq sh awaiting synPassive synFresh, userTimeout_seat _ clean,
    reportSound_seat _ _ clean, timestampOffer_seat _ clean sh,
    challenge_seat _ _ _ clean synThrottle, isnClockDriven_seat _ _ _ _ _ _,
    orphanClose_seat _ _ clean⟩

end TcpLayerCookieTrace
