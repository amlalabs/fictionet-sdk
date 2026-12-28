import TcpLayer.Lemmas.Handshake.Cookie.TraceCalls
import TcpLayer.Lemmas.Handshake.Cookie.TraceTimers
import TcpLayer.Lemmas.Handshake.Cookie.TraceSending

/-!
# A connection opened from a SYN cookie meets the endpoint rules

RFC 4987 §3.6: "If the SYN was not spoofed, then the acknowledgement number
(along with several other fields) in the ACK that completes the handshake
can be used to reconstruct the state to be put into the TCB." A record in
LISTEN that takes a confirming <ACK> logs the <SYN> and the <SYN,ACK> the
cookie stands for, rebuilt from the <ACK> (`Cookie.rebuiltSyn`,
`Cookie.rebuiltSynAck`), then the <ACK> itself, all at the <ACK>'s time
(`HostForm.CookieOpensOk`).

`cookie_open_trace`: such a log meets every endpoint rule
(`EndpointTraceUntimed`) with `cookie := true`, given that the record's log
in LISTEN met them and that the three segments meet the RFC 9293 event rules
(`ValidTraceUntimed` of the protocol log). Its state functions read
SYN-RECEIVED after the rebuilt <SYN,ACK> and ESTABLISHED after the <ACK>,
with ISS = SEG.ACK-1 and IRS = SEG.SEQ-1 of the <ACK>.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

/-- **A cookie open meets the endpoint rules.** A record in LISTEN (its log
`tr` of listener entries meets `EndpointTraceUntimed` and awaits a <SYN>)
takes the <ACK> `y`, which confirms a cookie of `tag` (RFC 4987 §3.6), and
logs the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s` and `y`, at `y`'s
time. If the three segments meet the RFC 9293 event rules, the log meets
`EndpointTraceUntimed` with `cookie := true`; the connection is
SYN-RECEIVED after `s` and ESTABLISHED after `y`, with ISS = SEG.ACK-1 and
IRS = SEG.SEQ-1 of `y`. -/
theorem cookie_open_trace {Secret Message : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (tag : Cookie.Tag) (peerMss localMss : Nat)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore)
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
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false)
    (synRoute : r.arrival.returnRoute = none)
    (ackRoute : y.arrival.returnRoute.isSome = true → ym.ipOptions.any ipOptionUnderstood = true)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ackAddr : ym.localAddress = net.localAddress)
    (ttl : sm.ttl = ttlNow cfg tr)
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false)
    (ackThrottle : y.d.hostThrottled = false ∧ y.d.throttled = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
        (tr ++ [.received r rm, .sent s sm, .received y ym]) false staleOffer handedOff true ∧
      phase a (proj (tr ++ [.received r rm, .sent s sm])) = .synReceived ∧
      phase a (proj (tr ++ [.received r rm, .sent s sm, .received y ym])) = .synchronized ∧
      (sndState a (proj (tr ++ [.received r rm, .sent s sm, .received y ym]))).iss =
        some (y.seg.header.ack - 1) ∧
      (peerSyn (proj (tr ++ [.received r rm, .sent s sm, .received y ym]))).map
        (·.seg.header.seq) = some irs := by
  have sh := shape_of confirms synSeg synAckSeg synTaken
  have hp2 : proj (tr ++ [Entry.received r rm, .sent s sm]) = [.received r, .sent s] := by
    rw [proj_listen_append clean]; rfl
  have hp3 : proj (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) =
      [.received r, .sent s, .received y] := by
    rw [proj_listen_append clean]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hShape, hTimes, hCfgV, hTsEq, -, hRttClear, hRetx, -, -, -, -, hR2, -, hKeep, hCong, -, hCwnd, -, -, -, -, -, hSendUrg, -, hUser, hOpen, hPush, -, hIp, -, -, -, hSendData, hSendAfter, hFinAfter, hAbortCall, hRecvData, -, hRefused, -, hLossDet, hSynReq, -, -, -, -, -, -⟩ := listen
    exact ⟨shape_open hShape, times_open hTimes before synAt synAckAt, hCfgV, hTsEq,
      by rw [proj_rsy clean r rm s sm y ym]; exact valid, rttClear_open _ _ hRttClear,
      ⟨retransmitTiming_open _ _ _ clean hRetx.1, timerExpiry_open _ _ hRetx.2⟩,
      timeoutResend_open _ clean, rttSamples_open _ clean,
      rttPerRtt_open _ clean sh, r1_open _ _ clean, r2_open _ _ clean sh hR2,
      timeoutClose_open _ _ clean, keepAlive_open _ _ clean hKeep, congestion_open _ _ _ _ clean hCong,
      caPerRtt_open _ clean, cwndBound_open _ sh hCwnd, eceTimer_open _ _ clean sh,
      ecnResponse_open _ clean sh, cwndReduced_open _ clean sh, closeReport_open _ clean sh ackTaken,
      urgentReport_open _ clean sh, sendUrgent_open _ sh hSendUrg, windowUpdate_open _ clean sh,
      userCalls_open _ hUser, openOk_open _ clean hOpen synAddr synAckAddr ackAddr,
      push_open _ _ sh hPush, icmp_open _ _ _ clean, ipFields_open _ clean hIp synRoute ttl,
      lossRecovery_open _ _ clean, localAddress_open _ clean synAddr synAckAddr,
      returnRoute_open clean synRoute ackRoute, sendData_open _ sh hSendData,
      sendAfterClose_open hSendAfter, finAfterClose_open _ sh hFinAfter, abortCall_open clean hAbortCall,
      receiveData_open _ hRecvData, abortClose_open _ _ _ clean, refused_open _ _ hRefused,
      closeCall_open _ clean, lossDetected_open _ hLossDet,
      synRequiresOpen_open _ clean hSynReq sh awaiting synPassive synFresh, userTimeout_open _ clean,
      reportSound_open _ _ clean, timestampOffer_open _ clean sh,
      challenge_open _ _ _ clean synThrottle ackThrottle, isnClockDriven_open _ _ _ _ _ _,
      orphanClose_open _ _ clean⟩
  · rw [hp2]; exact phase_rs a sh
  · rw [hp3]; exact phase_rsy a sh ackTaken
  · rw [hp3, (sndState_rsy a sh ackTaken).1, sh.s_seq]
  · rw [hp3, peerSyn_rsy sh]
    show some r.seg.header.seq = _
    rw [synSeg]; rfl

end TcpLayerCookieTrace
