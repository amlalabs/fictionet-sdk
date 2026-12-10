import TcpLayer.Lemmas.Handshake.Cookie.Trace
import TcpProtoSpec.CookieTrace

/-!
# `cookie_open_trace` on a concrete cookie open

The passive side of `PeerLog` (10.0.0.2 port 80) logs a passive OPEN
(`listenLog`) and takes the <ACK> `<SEQ=1001><ACK=5004>` that confirms the
cookie 5003 of `CookieTrace` at 12 ms: it logs the rebuilt <SYN> (ISN 1000,
MSS 1460), the rebuilt <SYN,ACK> (`<SEQ=5003><ACK=1001>`, window 0, MSS
1460) and the <ACK> (`openedLog`, the first four entries of
`CookieTrace.cookieWit`).

* `hypotheses`: every premise of `cookie_open_trace` holds for this log, so
  the lemma is not vacuous on it.
* `openedLog_states`: the states it claims, computed on the log itself:
  SYN-RECEIVED, ESTABLISHED, ISS 5003 = 5004 - 1, IRS 1000 = 1001 - 1.
* `openedLog_ok`: the lemma's conclusion on this log.
* `openedLog_needs_cookie`: the same log is rejected with `cookie := false`
  (the ISS 5003 is not the clock's, RFC 9293 §3.4.1 MUST-8), so the flag is
  what admits it.
* `wrongIss_states`: a <SYN,ACK> with ISS 5004 instead (one the <ACK> does
  not determine) gives an ISS other than SEG.ACK-1: it fails the lemma's
  premise `synAckSeg` and its ISS claim.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace.Witness

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.EndpointSatisfiable
  TcpProtoSpec.HandshakeRun TcpProtoSpec.PeerLog TcpProtoSpec.CookieTrace

/-- The record in LISTEN: its passive OPEN. -/
def listenLog : List (Entry Unit) := [.user 0 (.openPassive none)]

/-- The record's log after the cookie open. -/
def openedLog : List (Entry Unit) :=
  listenLog ++ [.received synRebuilt peerRecvMore, .sent synAckRebuilt peerSendMore,
    .received CookieTrace.ackTaken peerRecvMore]

theorem openedLog_eq : openedLog = cookieWit.take 4 := rfl

/-! ## The log in LISTEN meets the endpoint rules -/

theorem listenLog_get {i : Nat} {e : Entry Unit} (h : listenLog[i]? = some e) :
    i = 0 ∧ e = .user 0 (.openPassive none) := by
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  simp only [listenLog, List.length_cons, List.length_nil] at hlt
  obtain rfl : i = 0 := by omega
  simp only [listenLog, List.getElem?_cons_zero, Option.some.injEq] at h
  exact ⟨rfl, h.symm⟩

/-- `h : listenLog[i]? = some e`, for an `e` that is not the passive OPEN. -/
macro "listen_at" h:ident : tactic => `(tactic| (
  obtain ⟨_, he⟩ := listenLog_get $h:ident
  all_goals first | cases he | simp_all))

theorem listenLog_prefixes : prefixes listenLog = [([], .user 0 (.openPassive none))] := rfl

macro "listen_rule" : tactic => `(tactic| (
  rw [listenLog_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  all_goals first | trivial | decide +kernel))

theorem listenLog_valid : ValidTraceUntimed peerCfgOf 0 peerNet 0 peerAgreed (proj listenLog) := by
  show ValidTraceUntimed peerCfgOf 0 peerNet 0 peerAgreed []
  unfold ValidTraceUntimed
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide,
    by decide, trivial, fun _ h => absurd h (by decide +kernel), fun h => absurd h (by decide),
    ⟨fun n => by simp [acksSpent, withPrefix, withPrefixAux, rxs], fun pe h => by
      simp [withPrefix, withPrefixAux] at h⟩,
    fun pe h => by simp [withPrefix, withPrefixAux] at h⟩

theorem listenLog_ok :
    EndpointTraceUntimed peerCfgOf 0 peerNet 0 ecfg peerAgreed listenLog false (fun _ => []) false := by
  refine ⟨?_, ?_, ecfg_valid, rfl, listenLog_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [listenLog, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; trivial
  · intro i j hij x y _ hy
    have := (List.getElem?_eq_some_iff.1 hy).1
    simp only [listenLog, List.length_cons, List.length_nil] at this
    omega
  · unfold RttClearOk; listen_rule
  · unfold RetransmitTimingOkFor; listen_rule
  · intro i j t _ h; listen_at h
  · intro k t r h; listen_at h
  · intro i j s n x m _ _ h; listen_at h
  · intro i j x m z n y _ h; listen_at h
  · refine ⟨fun j z n h => by listen_at h, fun i t h => by listen_at h, ?_⟩
    listen_rule
  · intro i t c _ h; listen_at h
  · unfold KeepAliveOk; listen_rule
  · refine ⟨by listen_rule, fun i t h => by listen_at h, fun i x m h => by listen_at h,
      fun i t n h => by listen_at h⟩
  · intro i j s n x m _ h; listen_at h
  · unfold CwndBoundOk; listen_rule
  · exact ⟨fun i x m h => by listen_at h, fun i x m h => by listen_at h⟩
  · intro i x m pc h; listen_at h
  · exact ⟨fun i t c pc h => by listen_at h, fun i t h => by listen_at h,
      fun i x m pc h => by listen_at h, fun i t h => by listen_at h⟩
  · intro i hi
    simp only [listenLog, List.length_cons, List.length_nil] at hi
    omega
  · intro i x m h; listen_at h
  · unfold SendUrgentOk; listen_rule
  · intro i x m h; listen_at h
  · unfold UserCallsStateOk; listen_rule
  · refine ⟨fun i t c h => ?_, fun i t c e h => by listen_at h⟩
    obtain ⟨rfl, he⟩ := listenLog_get h
    simp only [Entry.user.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rcases hl with ⟨b, r, hc⟩ | hc <;> cases hc
    · intro b r hc
      cases hc
    · intro l b r hc
      cases hc
  · intro _; listen_rule
  · exact ⟨⟨fun i t c h => by listen_at h, fun i t e h => by listen_at h⟩,
      fun i t e h => by listen_at h⟩
  · unfold IpFieldsOk; listen_rule
  · refine ⟨fun i t y h => by listen_at h, ?_, fun i x m h => by listen_at h,
      fun i x m h => by listen_at h, fun i j s n x m h => by listen_at h,
      fun i t y h => by listen_at h, fun i s n e r h => by listen_at h⟩
    unfold RecoveryRoundOk; decide +kernel
  · intro i j x m _ h; listen_at h
  · intro x m h
    simp [listenLog] at h
  · unfold SendDataOk; listen_rule
  · unfold SendAfterCloseOk; listen_rule
  · unfold FinAfterCloseOk; listen_rule
  · unfold AbortCallOk; listen_rule
  · unfold ReceiveDataOk; listen_rule
  · intro i t h; listen_at h
  · unfold RefusedOk; listen_rule
  · exact ⟨fun i t h => by listen_at h, fun i t h => by listen_at h⟩
  · unfold LossDetectedOk; listen_rule
  · unfold SynRequiresOpenOk; listen_rule
  · exact ⟨fun i t h => by listen_at h, fun i t h => by listen_at h⟩
  · intro i t r h; listen_at h
  · exact ⟨fun j x m h => by listen_at h, fun i x m h => by listen_at h⟩
  · intro i x m h; listen_at h
  · intro _ _ _
    listen_rule
  · intro i t h; listen_at h

/-! ## Every premise holds -/

theorem hypotheses :
    (∀ e ∈ listenLog, ListenEntry e) ∧ listening listenLog = true ∧
    (∀ e ∈ listenLog, e.time ≤ CookieTrace.ackTaken.t) ∧
    Cookie.confirms tag peerNet CookieTrace.ackTaken.t CookieTrace.ackTaken.seg = some 1460 ∧
    synRebuilt.seg = Cookie.rebuiltSyn peerNet CookieTrace.ackTaken.seg 1460 ∧
    synAckRebuilt.seg = Cookie.rebuiltSynAck peerNet CookieTrace.ackTaken.seg 1460 ∧
    synRebuilt.t = CookieTrace.ackTaken.t ∧ synAckRebuilt.t = CookieTrace.ackTaken.t ∧
    synRebuilt.d.action = .process ∧ CookieTrace.ackTaken.d.action = .process ∧
    synRebuilt.d.activeOpen = false ∧ synRebuilt.d.reopen = false ∧
    synRebuilt.arrival.returnRoute = none ∧ CookieTrace.ackTaken.arrival.returnRoute = none ∧
    peerRecvMore.localAddress = peerNet.localAddress ∧
    peerSendMore.localAddress = peerNet.localAddress ∧
    peerSendMore.ttl = ttlNow ecfg listenLog ∧
    (synRebuilt.d.hostThrottled = false ∧ synRebuilt.d.throttled = false) ∧
    (CookieTrace.ackTaken.d.hostThrottled = false ∧ CookieTrace.ackTaken.d.throttled = false) := by
  refine ⟨?_, by decide +kernel, ?_, ack_confirms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro e he
    simp only [listenLog, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; trivial
  · intro e he
    simp only [listenLog, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; decide

/-- The protocol log of the three segments meets the RFC 9293 event rules. -/
theorem threeValid : ValidTraceUntimed peerCfgOf 0 peerNet 0 peerAgreed
    [.received synRebuilt, .sent synAckRebuilt, .received CookieTrace.ackTaken] := by
  have e0 : EventOk peerNet peerConfig peerAgreed ([], .received synRebuilt) := by
    event_rules []
  have e1 : EventOk peerNet peerConfig peerAgreed ([.received synRebuilt], .sent synAckRebuilt) := by
    have h1 : synAckRebuilt.loc.held = fun _ => false := rfl
    have h2 : synAckRebuilt.seg.sackValues = [] := by decide +kernel
    have h3 : synAckRebuilt.seg.tsValues = [] := by decide +kernel
    have h4 : owedReplies peerAgreed [.received synRebuilt] = [.synAck] := by decide +kernel
    event_rules [h1, h2, h3, h4]
  have e2 : EventOk peerNet peerConfig peerAgreed
      ([.received synRebuilt, .sent synAckRebuilt], .received CookieTrace.ackTaken) := by
    event_rules []
  unfold ValidTraceUntimed
  rw [peerCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide,
    by decide, by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, peerKeyed⟩, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackCountOk_of_bounded
    decide +kernel
  · show ∀ pe ∈ [(([] : List Event), Event.received synRebuilt),
        ([.received synRebuilt], .sent synAckRebuilt),
        ([.received synRebuilt, .sent synAckRebuilt], .received CookieTrace.ackTaken)], _
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e0, e1, e2⟩

/-! ## The states, computed on the log -/

theorem openedLog_states :
    phase peerAgreed (proj (listenLog ++ [.received synRebuilt peerRecvMore,
      .sent synAckRebuilt peerSendMore])) = .synReceived ∧
    phase peerAgreed (proj openedLog) = .synchronized ∧
    (sndState peerAgreed (proj openedLog)).iss = some (CookieTrace.ackTaken.seg.header.ack - 1) ∧
    (peerSyn (proj openedLog)).map (·.seg.header.seq) =
      some (CookieTrace.ackTaken.seg.header.seq - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `cookie_open_trace` on this log. -/
theorem openedLog_ok :
    EndpointTraceUntimed peerCfgOf 0 peerNet 0 ecfg peerAgreed openedLog false (fun _ => []) false
      true := by
  obtain ⟨clean, awaiting, before, confirms, synSeg, synAckSeg, synAt, synAckAt, synTaken, ackTaken,
    synPassive, synFresh, synRoute, ackRoute, synAddr, synAckAddr, ttl, synThrottle, ackThrottle⟩ :=
    hypotheses
  exact (cookie_open_trace peerCfgOf 0 peerNet 0 ecfg peerAgreed listenLog tag 1460 1460
    synRebuilt peerRecvMore synAckRebuilt peerSendMore CookieTrace.ackTaken peerRecvMore
    listenLog_ok clean awaiting before confirms synSeg synAckSeg synAt synAckAt threeValid synTaken
    ackTaken synPassive synFresh synRoute (fun h => by rw [ackRoute] at h; cases h) synAddr synAckAddr
    synAddr ttl synThrottle ackThrottle).1

/-! ## What must be rejected -/

/-- Without the cookie flag the same log is rejected: the ISS 5003 is the
cookie, not the clock's (RFC 9293 §3.4.1 MUST-8). -/
theorem openedLog_needs_cookie :
    ¬ EndpointTraceUntimed peerCfgOf 0 peerNet 0 ecfg peerAgreed openedLog false (fun _ => []) false
      false := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, isn, -⟩ := h
  have formula := isn rfl rfl rfl _
    (show (listenLog ++ [Entry.received synRebuilt peerRecvMore],
        (Entry.sent synAckRebuilt peerSendMore : Entry Unit)) ∈
      prefixes (listenLog ++ [.received synRebuilt peerRecvMore, .sent synAckRebuilt peerSendMore,
        .received CookieTrace.ackTaken peerRecvMore]) by
      rw [prefixes_append3]; simp)
  revert formula
  unfold IsnFormulaOk
  decide +kernel

/-- A <SYN,ACK> with ISS 5004, which the <ACK> `<ACK=5004>` does not
determine. -/
def wrongSynAck : Tx := { synAckRebuilt with seg := { synAckRebuilt.seg with
  header := { synAckRebuilt.seg.header with seq := 5004 } } }

/-- It is not the rebuilt <SYN,ACK>, and with it the ISS is not SEG.ACK-1. -/
theorem wrongIss_states :
    wrongSynAck.seg ≠ Cookie.rebuiltSynAck peerNet CookieTrace.ackTaken.seg 1460 ∧
    (sndState peerAgreed [.received synRebuilt, .sent wrongSynAck, .received CookieTrace.ackTaken]).iss ≠
      some (CookieTrace.ackTaken.seg.header.ack - 1) := by
  constructor <;> decide +kernel

end TcpLayerCookieTrace.Witness
