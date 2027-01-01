import TcpProtoSpec.PeerEndpoint
import TcpProtoSpec.Cookie

/-!
# A connection opened from a SYN cookie meets the endpoint rules

The passive side of `PeerLog` (10.0.0.2 port 80) is busy when the active
side's <SYN> (ISN 1000, MSS 1460) arrives, and answers it with a cookie
<SYN,ACK> without a record (RFC 4987 §3.6). Its tag here is the peer's ISN
plus 250 plus the epoch (`tag`; which function is this side's choice), so
the cookie for bucket 3 (MSS 1460) in epoch 0 is 5003. The active side's <ACK> (`<SEQ=1001><ACK=5004>`)
confirms it at 12 ms, when a record is in LISTEN: the record rebuilds the
<SYN> and the <SYN,ACK> from it and logs them before the <ACK>.

The record's endpoint log (`cookieWit`): the passive OPEN; the rebuilt
<SYN>; the rebuilt <SYN,ACK> (window 0, MSS only); the <ACK>, which
establishes the connection; the congestion state; a window update; "hello"
from the peer; its acknowledgment.

* `cookieWit_valid`: the log meets every MUST rule of `EndpointTrace` with
  `cookie := true`.
* `cookieWit_not_isnClockDriven`, `cookieWit_not_rttPerRtt`: the two rules
  `cookie` relaxes reject it with `cookie := false`: the cookie is not the
  clock-driven ISS (RFC 9293 §3.4.1 MUST-8), and the rebuilt <SYN,ACK>,
  acknowledged by the <ACK>, has no RTT measurement (RFC 6298 §3).
* `cookieWit_pendingRtt_rejects`: `NoPendingEndpointObligations` (through
  `PendingRttSamplesOk`) rejects it too without the flag, for the second
  reason.
* `cookieWit_pendingRtt`, `cookieWit_noPending`: with `cookie := true`
  (`PendingRttSamplesOkWith`) nothing is left pending.
-/

namespace TcpProtoSpec.CookieTrace

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.EndpointSatisfiable
  TcpProtoSpec.HandshakeRun TcpProtoSpec.PeerLog

/-- This side's tag: the peer's ISN plus 250 plus the epoch. -/
def tag : Cookie.Tag := fun _ _ _ isn e _ => isn + 250 + UInt32.ofNat e

/-- The active side's <ACK> that completes the handshake: `<SEQ=1001><ACK=5004>`. -/
def ackSent : Tx := tx 12 (wire lp rp 1001 5004 16 65535 [] []) []

/-- The <ACK> confirms the cookie of bucket 3 (MSS 1460) and the peer's ISN
1000 (SEG.SEQ-1) at 12 ms. -/
theorem ack_confirms : Cookie.confirms tag peerNet 12 ackSent.seg = some (1460, 1000) := by
  decide +kernel

/-- A window probe at the peer's ISN, `<SEQ=1000><ACK=5004>`, no text. -/
def probeSent : Tx := tx 12 (wire lp rp 1000 5004 16 65535 [] []) []

/-- The probe confirms the same cookie, with the ISN 1000 (SEG.SEQ): the
token is not the one of ISN 999 (SEG.SEQ-1), and is the one of ISN 1000. -/
theorem probe_confirms : Cookie.confirms tag peerNet 12 probeSent.seg = some (1460, 1000) := by
  decide +kernel

/-- An <ACK> two past the ISN, `<SEQ=1002><ACK=5004>`, confirms nothing. -/
theorem twoPast_confirms_none :
    Cookie.confirms tag peerNet 12 (tx 12 (wire lp rp 1002 5004 16 65535 [] []) []).seg = none := by
  decide +kernel

/-- The cookie: the token of the pair, the peer's ISN 1000, epoch 0 and
bucket 3. -/
theorem cookie_token : Cookie.token tag peerNet 80 12345 1000 (Cookie.epoch 12) 3 = 5003 := by
  decide +kernel

/-- The rebuilt <SYN>: the active side's <SYN> as it was sent. -/
def synSeg : Segment := Cookie.rebuiltSyn peerNet ackSent.seg 1000 1460

theorem synSeg_eq : synSeg = openSyn.seg := by decide +kernel

/-- The rebuilt <SYN,ACK>: `<SEQ=5003><ACK=1001><CTL=SYN,ACK><WND=0>`, MSS 1460. -/
def synAckSeg : Segment := Cookie.rebuiltSynAck peerNet ackSent.seg 1000 1460

def synAckBytes : Bytes := wire rp lp 5003 1001 18 0 mss1460 []

theorem synAckSeg_eq : synAckSeg = segOf synAckBytes [.mss 1460] := by decide +kernel

/-- The rebuilt <SYN> as the record takes it in LISTEN. -/
def synRebuilt : Rx :=
  { t := 12, bytes := openSyn.bytes, arrival := { segment := synSeg }, d := synTaken.d }

/-- The rebuilt <SYN,ACK>, with nothing offered: window 0. -/
def synAckRebuilt : Tx :=
  { t := 12, bytes := synAckBytes, seg := synAckSeg, ect := false, loc := { loc with rcvWnd := 0 } }

/-- The <ACK> as the record takes it: RCV.NXT 1001, RCV.WND 0. -/
def ackTaken : Rx :=
  { t := 12, bytes := ackSent.bytes, arrival := { segment := ackSent.seg },
    d := { rcvNxt := 1001, rcvWnd := 0, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

/-- The window update: `<SEQ=5004><ACK=1001><CTL=ACK><WND=65535>`. -/
def update : Tx := tx 12 (wire rp lp 5004 1001 16 65535 [] []) []

/-- "hello" from the peer, and its acknowledgment. -/
def helloIn : Rx := taken 20 (tx 20 (wire lp rp 1001 5004 24 65535 [] hello5) []) 1001
def helloAck : Tx := tx 20 (wire rp lp 5004 1006 16 65535 [] []) []

/-- The record's endpoint log. -/
def cookieWit : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .received synRebuilt peerRecvMore,
   .sent synAckRebuilt peerSendMore,
   .received ackTaken peerRecvMore,
   .congestion 12 cwnd0,
   .sent update peerSendMore,
   .received helloIn peerRecvMore,
   .sent helloAck peerSendMore]

def cookieProto : List Event := proj cookieWit

theorem cookieWit_length : cookieWit.length = 8 := rfl

theorem cookieWit_prefixes : prefixes cookieWit =
    [([], ((.user 0 (.openPassive none)) : Entry Unit)),
     (cookieWit.take 1, ((.received synRebuilt peerRecvMore) : Entry Unit)),
     (cookieWit.take 2, ((.sent synAckRebuilt peerSendMore) : Entry Unit)),
     (cookieWit.take 3, ((.received ackTaken peerRecvMore) : Entry Unit)),
     (cookieWit.take 4, ((.congestion 12 cwnd0) : Entry Unit)),
     (cookieWit.take 5, ((.sent update peerSendMore) : Entry Unit)),
     (cookieWit.take 6, ((.received helloIn peerRecvMore) : Entry Unit)),
     (cookieWit.take 7, ((.sent helloAck peerSendMore) : Entry Unit))] := rfl

theorem k0 : cookieWit[0]? = some ((.user 0 (.openPassive none)) : Entry Unit) := rfl
theorem k1 : cookieWit[1]? = some ((.received synRebuilt peerRecvMore) : Entry Unit) := rfl
theorem k2 : cookieWit[2]? = some ((.sent synAckRebuilt peerSendMore) : Entry Unit) := rfl
theorem k3 : cookieWit[3]? = some ((.received ackTaken peerRecvMore) : Entry Unit) := rfl
theorem k4 : cookieWit[4]? = some ((.congestion 12 cwnd0) : Entry Unit) := rfl
theorem k5 : cookieWit[5]? = some ((.sent update peerSendMore) : Entry Unit) := rfl
theorem k6 : cookieWit[6]? = some ((.received helloIn peerRecvMore) : Entry Unit) := rfl
theorem k7 : cookieWit[7]? = some ((.sent helloAck peerSendMore) : Entry Unit) := rfl

/-- Split `h : cookieWit[i]? = some e` into the entries `cookieWit` holds. -/
macro "cookie_at" i:ident h:ident : tactic => `(tactic| (
  have hlt := (List.getElem?_eq_some_iff.1 $h).1
  rw [cookieWit_length] at hlt
  rcases (show $i:ident = 0 ∨ $i:ident = 1 ∨ $i:ident = 2 ∨ $i:ident = 3 ∨ $i:ident = 4 ∨
      $i:ident = 5 ∨ $i:ident = 6 ∨ $i:ident = 7 by omega) with
    hi | hi | hi | hi | hi | hi | hi | hi <;>
  rw [hi] at $h:ident <;>
  simp only [k0, k1, k2, k3, k4, k5, k6, k7, Option.some.injEq, reduceCtorEq, Entry.sent.injEq,
    Entry.received.injEq, Entry.user.injEq, Entry.wire.injEq, Entry.report.injEq, Entry.rtt.injEq,
    Entry.congestion.injEq, Entry.timerExpired.injEq, Entry.icmp.injEq, Entry.lossDetected.injEq,
    Event.closed.injEq, and_false, false_and] at $h:ident <;>
  subst hi <;>
  try (exfalso; omega)))

/-- A rule over the prefixes of `cookieWit`, one entry at a time. -/
macro "cookie_rule" : tactic => `(tactic| (
  rw [cookieWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals decide +kernel))

/-! ## The protocol log -/

theorem cookieProto_withPrefix : withPrefix cookieProto =
    [([], .received synRebuilt), (cookieProto.take 1, .sent synAckRebuilt),
     (cookieProto.take 2, .received ackTaken), (cookieProto.take 3, .sent update),
     (cookieProto.take 4, .received helloIn), (cookieProto.take 5, .sent helloAck)] := rfl

private theorem c0 : EventOk peerNet peerConfig peerAgreed ([], .received synRebuilt) := by
  event_rules []

private theorem c1 : EventOk peerNet peerConfig peerAgreed (cookieProto.take 1, .sent synAckRebuilt) := by
  have h1 : synAckRebuilt.loc.held = fun _ => false := rfl
  have h2 : synAckRebuilt.seg.sackValues = [] := by decide +kernel
  have h3 : synAckRebuilt.seg.tsValues = [] := by decide +kernel
  have h4 : owedReplies peerAgreed (cookieProto.take 1) = [.synAck] := by decide +kernel
  event_rules [h1, h2, h3, h4]

private theorem c2 : EventOk peerNet peerConfig peerAgreed (cookieProto.take 2, .received ackTaken) := by
  event_rules []

private theorem c3 : EventOk peerNet peerConfig peerAgreed (cookieProto.take 3, .sent update) := by
  have h1 : update.loc.held = fun _ => false := rfl
  have h2 : update.seg.sackValues = [] := rfl
  have h3 : update.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (cookieProto.take 3) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

private theorem c4 : EventOk peerNet peerConfig peerAgreed (cookieProto.take 4, .received helloIn) := by
  event_rules []

private theorem c5 : EventOk peerNet peerConfig peerAgreed (cookieProto.take 5, .sent helloAck) := by
  have h1 : helloAck.loc.held = fun _ => false := rfl
  have h2 : helloAck.seg.sackValues = [] := rfl
  have h3 : helloAck.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (cookieProto.take 5) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem cookieWit_proto_valid : ValidTrace peerCfgOf 0 peerNet 0 peerAgreed (proj cookieWit) := by
  show ValidTrace peerCfgOf 0 peerNet 0 peerAgreed cookieProto
  unfold ValidTrace
  rw [peerCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, peerKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [cookieProto_withPrefix]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨c0, c1, c2, c3, c4, c5⟩

/-! ## The endpoint rules -/

theorem cookieWit_shape : ShapeOk cookieWit := by
  intro e he
  simp only [cookieWit, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h <;> subst h <;> trivial

theorem cookieWit_times : EntryTimesOk cookieWit := by
  intro i j hij x y hx hy
  have := (List.getElem?_eq_some_iff.1 hy).1
  rw [cookieWit_length] at this
  cookie_at i hx <;> cookie_at j hy <;> (try subst hx) <;> (try subst hy) <;> first | omega | decide +kernel

theorem cookieWit_closeReport : CloseReportOk peerAgreed cookieWit := by
  intro i hi
  rw [cookieWit_length] at hi
  constructor
  · intro x m h
    cookie_at i h
    all_goals (obtain ⟨rfl, rfl⟩ := h; intro ha; exact absurd ha (by decide +kernel))
  · intro t c h _
    cookie_at i h

theorem cookieWit_rttClear : RttClearOk ecfg.rto peerAgreed cookieWit := by
  unfold RttClearOk
  cookie_rule

theorem cookieWit_retransmitTiming : RetransmitTimingOk ecfg.rto peerAgreed cookieWit := by
  unfold RetransmitTimingOk
  rw [cookieWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals
    intro _ y hy
    rw [retransmits_none _ _ _ (by decide +kernel) y] at hy
    cases hy

theorem cookieWit_timerExpiry : TimerExpiryOk ecfg.rto peerAgreed cookieWit := by
  unfold TimerExpiryOk
  cookie_rule

theorem cookieWit_timeoutResend : TimeoutResendOk peerAgreed cookieWit := by
  intro i j t _ h
  cookie_at i h

theorem cookieWit_rttSamples : RttSamplesOk peerAgreed cookieWit := by
  intro k t r h
  cookie_at k h

/-- With `cookie := true` no measurement is owed: the rebuilt <SYN,ACK> is
exempt, and the other segments occupy no sequence position. -/
theorem cookieWit_rttPerRtt : RttPerRttOkWith true peerAgreed cookieWit := by
  intro i j s n x m hij hj hs hx hck _ _ hex _
  cookie_at i hs <;> cookie_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals first
    | exact absurd hck (by decide +kernel)
    | exact absurd hex (no_occupied _ _ (by decide +kernel))

theorem cookieWit_r1 : R1Ok ecfg peerAgreed cookieWit := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y hij hx hz _ hox _ hoz
  cookie_at i hx <;> cookie_at j hz
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals obtain ⟨rfl, rfl⟩ := hz
  all_goals
    exact absurd ⟨y, hox, hoz⟩ (no_occupied _ (fun y => occupies _ y = true) (by decide +kernel))

theorem cookieWit_r2 : R2Ok ecfg peerAgreed cookieWit := by
  refine ⟨?_, ?_, ?_, fun _ _ _ sent probe => (by
      rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
  · intro j z n hz _ y _ hout
    cookie_at j hz
    all_goals obtain ⟨rfl, rfl⟩ := hz
    all_goals
      first
      | rw [not_outstanding_of_none _ (by decide +kernel)] at hout
      | rw [not_outstanding_of_eq _ (by decide +kernel)] at hout
    all_goals cases hout
  · intro i t h
    cookie_at i h
  · have noRetry : ∀ pe ∈ prefixes cookieWit, match pe.2 with
        | .sent tx _ => retryAckForm peerAgreed (proj pe.1) tx.seg (owedReplies peerAgreed (proj pe.1)) = false
        | _ => True := by cookie_rule
    intro pe member
    have silent := noRetry pe member
    cases entry : pe.2 with
    | sent tx more =>
      rw [entry] at silent
      simp [RetryAckThresholdOk, silent]
    | _ => trivial

theorem cookieWit_timeoutClose : TimeoutCloseOk ecfg peerAgreed cookieWit := by
  intro i t c hc h
  rcases hc with rfl | rfl <;> cookie_at i h

theorem cookieWit_keepAlive : KeepAliveOk ecfg peerAgreed cookieWit := by
  unfold KeepAliveOk
  cookie_rule

theorem cookieWit_congestion : CongestionRecordsOk (peerCfgOf 0) ecfg.rto peerNet peerAgreed cookieWit := by
  unfold CongestionRecordsOk CongestionStepOk
  refine ⟨?_, fun i t h => by cookie_at i h, ?_, fun i t n h => by cookie_at i h⟩
  · cookie_rule
  · intro i x m h _ hrec
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hrec (by decide +kernel)

theorem cookieWit_caPerRtt : CaPerRttOk peerAgreed cookieWit := by
  intro i j s n x m hij hs hx _ _
  cookie_at i hs <;> cookie_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals exact Nat.le_trans (Nat.le_of_eq (by decide +kernel)) (Nat.zero_le _)

theorem cookieWit_cwndBound : CwndBoundOk peerAgreed cookieWit := by
  unfold CwndBoundOk
  cookie_rule

theorem cookieWit_eceTimer : EceTimerOk ecfg.rto peerAgreed cookieWit := by
  refine ⟨?_, ?_⟩
  · intro i x m h _ hece
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)
  · intro i x m h _ hece
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)

theorem cookieWit_ecnResponse : EcnResponseOk peerAgreed cookieWit := by
  intro i x m pc h _ hece
  cookie_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hece (by decide +kernel)

theorem cookieWit_cwndReduced : CwndReducedOk peerAgreed cookieWit := by
  refine ⟨?_, fun i t h => by cookie_at i h, ?_, fun i t h => by cookie_at i h⟩
  · intro i t c pc h hpc
    cookie_at i h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hpc (ne_some_of_isNone (by decide +kernel) pc)
  · intro i x m pc h _ hece
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)

theorem cookieWit_urgentReport : UrgentReportOk peerAgreed cookieWit := by
  intro i x m h _ _ _ _ _ _ uOff hu
  cookie_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hu (ne_some_of_isNone (by decide +kernel) uOff)

theorem cookieWit_sendUrgent : SendUrgentOk peerAgreed cookieWit := by
  unfold SendUrgentOk
  rw [cookieWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (intro _ _ _ iss _; rfl)

theorem cookieWit_windowUpdateBacked : WindowUpdateBackedOk peerAgreed cookieWit := by
  intro i x m h _ hba _ h0
  cookie_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact absurd hba (by decide +kernel)
    | exact absurd h0 (by decide +kernel)

theorem cookieWit_userCallsState : UserCallsStateOk peerAgreed cookieWit := by
  unfold UserCallsStateOk
  cookie_rule

theorem cookieWit_open : OpenOk peerNet cookieWit := by
  refine ⟨?_, fun i t c e h => by cookie_at i h⟩
  intro i t c h
  cookie_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (rintro l (⟨b, r, h⟩ | h) <;> cases h)
    | (intro b r h; cases h; done)
    | (intro l b r h; cases h)

theorem cookieWit_push : PushOk ecfg peerAgreed cookieWit := by
  intro _
  cookie_rule

theorem cookieWit_icmp : IcmpOk ecfg peerAgreed cookieWit := by
  refine ⟨fun i t c h => by cookie_at i h, fun i t e h => by cookie_at i h⟩

theorem cookieWit_ipFields : IpFieldsOk ecfg cookieWit := by
  unfold IpFieldsOk
  rw [cookieWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals
    split
    · next r hr => exact absurd hr (ne_some_of_isNone (by decide +kernel) r)
    · intro _ hr
      exact absurd hr (by decide +kernel)

theorem cookieWit_lossRecovery : LossRecoveryOk peerAgreed cookieWit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t y h
    cookie_at i h
  · unfold RecoveryRoundOk; decide +kernel
  · intro i x m h hr
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i x m h hr
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i j s n x m h hr
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i t y h
    cookie_at i h
  · intro i s n e r hi _ he _ hlen7
    cookie_at i hi
    all_goals obtain ⟨rfl, rfl⟩ := hi
    all_goals exact absurd (congrArg Option.isSome he) (by rw [Option.isSome_some]; decide +kernel)

theorem cookieWit_localAddress : LocalAddressOk cookieWit := by
  intro i j x m hij hx
  cookie_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals
    refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩ <;> cookie_at i hy <;> obtain ⟨rfl, rfl⟩ := hy <;> rfl

theorem cookieWit_returnRoute : ReturnRouteFromOptionOk cookieWit := by
  intro x m h hr
  simp only [cookieWit, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Entry.received.injEq,
    false_or, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact absurd hr (by decide +kernel)

theorem cookieWit_sendData : SendDataOk peerAgreed cookieWit := by
  unfold SendDataOk
  cookie_rule

theorem cookieWit_receiveData : ReceiveDataOk peerAgreed cookieWit := by
  unfold ReceiveDataOk
  cookie_rule

theorem cookieWit_sendAfterClose : SendAfterCloseOk cookieWit := by
  unfold SendAfterCloseOk
  cookie_rule

theorem cookieWit_finAfterClose : FinAfterCloseOk peerAgreed cookieWit := by
  unfold FinAfterCloseOk
  cookie_rule

theorem cookieWit_abortCall : AbortCallOk cookieWit := by
  unfold AbortCallOk
  cookie_rule

theorem cookieWit_abortClose {lcfg : TcpProtoSpec.LocalConfig} : AbortCloseOk peerNet lcfg peerAgreed cookieWit := by
  intro i t h
  cookie_at i h

theorem cookieWit_refused : RefusedOk peerNet peerAgreed cookieWit := by
  unfold RefusedOk
  cookie_rule

theorem cookieWit_closeCall : CloseCallOk peerAgreed cookieWit := by
  refine ⟨fun i t h => by cookie_at i h, ?_⟩
  intro i t h _ hph
  cookie_at i h

theorem cookieWit_lossDetected : LossDetectedOk peerAgreed cookieWit := by
  unfold LossDetectedOk
  cookie_rule

theorem cookieWit_synRequiresOpen : SynRequiresOpenOk peerAgreed cookieWit := by
  unfold SynRequiresOpenOk
  cookie_rule

theorem cookieWit_userTimeout : UserTimeoutOk peerAgreed cookieWit := by
  refine ⟨fun i t h => by rcases h with h | h <;> cookie_at i h, fun i t h => by cookie_at i h⟩

theorem cookieWit_reportSound : ReportSoundOk ecfg peerAgreed cookieWit := by
  intro i t r h
  cookie_at i h

/-- The record offers no Timestamps, and its rebuilt <SYN,ACK> carries none. -/
theorem cookieWit_timestampOffer : TimestampOfferOk peerAgreed cookieWit false := by
  refine ⟨fun j x m h hsa _ s hs => ?_, fun i x m h _ => ?_⟩
  swap
  · cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals decide +kernel
  cookie_at j h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact absurd hsa (by decide +kernel)
    | (have hall : (peerInitialSyn (proj (cookieWit.take 2))).all (fun s => s.tsValues.isEmpty) = true := by
         decide +kernel
       rw [hs] at hall
       simp only [Option.all_some] at hall
       rw [hall]
       decide +kernel)

theorem cookieWit_challengeThrottle : ChallengeThrottleOk (peerCfgOf 0) ecfg peerAgreed cookieWit := by
  intro i x m h
  cookie_at i h <;> (obtain ⟨rfl, rfl⟩ := h
                     exact ⟨fun hh => absurd hh (by decide), fun hth => absurd hth (by decide)⟩)

/-! ## The log meets every MUST rule, with `cookie := true` -/

/-- **A cookie connection is correct.** The record's log, from its passive
OPEN through the rebuilt handshake, the <ACK> and one data segment, meets
every MUST rule of the endpoint with `cookie := true`. -/
theorem cookieWit_valid :
    EndpointTrace peerCfgOf 0 peerNet 0 ecfg peerAgreed cookieWit false (fun _ => []) false true :=
  ⟨cookieWit_shape, cookieWit_times, ecfg_valid, rfl, cookieWit_proto_valid, cookieWit_rttClear,
   ⟨cookieWit_retransmitTiming, cookieWit_timerExpiry⟩,
   cookieWit_timeoutResend, cookieWit_rttSamples, cookieWit_rttPerRtt,
   cookieWit_r1, cookieWit_r2, cookieWit_timeoutClose, cookieWit_keepAlive, cookieWit_congestion,
   cookieWit_caPerRtt, cookieWit_cwndBound, cookieWit_eceTimer, cookieWit_ecnResponse,
   cookieWit_cwndReduced, cookieWit_closeReport, cookieWit_urgentReport, cookieWit_sendUrgent,
   cookieWit_windowUpdateBacked, cookieWit_userCallsState, cookieWit_open, cookieWit_push,
   ⟨cookieWit_icmp, (fun i _ _ h => by cookie_at i h), fun i _ _ h => by cookie_at i h⟩, cookieWit_ipFields,
   cookieWit_lossRecovery, cookieWit_localAddress, cookieWit_returnRoute, cookieWit_sendData,
   cookieWit_sendAfterClose, cookieWit_finAfterClose, cookieWit_abortCall, cookieWit_receiveData,
   cookieWit_abortClose, cookieWit_refused, cookieWit_closeCall,
   cookieWit_lossDetected, cookieWit_synRequiresOpen, cookieWit_userTimeout, cookieWit_reportSound,
   cookieWit_timestampOffer, cookieWit_challengeThrottle, fun _ hc => absurd hc (by decide),
   fun i _ close => by cookie_at i close⟩

/-! ## The two rules `cookie` relaxes, and one it does not -/

/-- MUST-8 rejects the log without the cookie flag: the rebuilt <SYN,ACK>'s
ISS is the cookie 5003, not the clock-driven ISS of 12 ms. -/
theorem cookieWit_not_isnClockDriven :
    ¬ IsnClockDrivenOk peerNet (peerCfgOf 0) peerAgreed cookieWit false := by
  intro h
  have shown := h rfl _ (show (cookieWit.take 2, (.sent synAckRebuilt peerSendMore : Entry Unit)) ∈
    prefixes cookieWit by rw [cookieWit_prefixes]; simp)
  exact absurd (shown.near (fun _ => rfl) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The rebuilt <SYN,ACK> (2) is sent once before the <ACK> (3). -/
theorem synAck_sentOnce : sentOnce peerAgreed (cookieWit.take 3) 2 synAckRebuilt := by
  intro j hj hne z m hz
  have hj3 : j < 3 := by
    simp only [List.length_take, cookieWit_length] at hj
    omega
  have hz' : cookieWit[j]? = some (.sent z m) := by
    rw [List.getElem?_take_of_lt hj3] at hz
    exact hz
  cookie_at j hz'

/-- Karn's algorithm allows measuring the rebuilt <SYN,ACK> on the <ACK>:
no Timestamps, nothing else sent, nothing lost or retransmitted between, and
the <ACK> acknowledges all of it. -/
theorem synAck_samplingPossible : RttSamplingPossible peerAgreed cookieWit 2 3 := by
  refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun hts => absurd hts (by decide +kernel)⟩
  · intro i' s' n' hi' hs' _ _
    cookie_at i' hs'
    obtain ⟨rfl, rfl⟩ := hs'
    exact synAck_sentOnce
  · intro k e hk1 hk2
    omega
  · intro s n hs y hy
    rw [List.getElem?_take_of_lt (by decide), k2] at hs
    simp only [Option.some.injEq, Entry.sent.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact forall_occupies _ (fun y => lt32 y _ = true) (by decide +kernel) y hy

/-- RFC 6298 §3 rejects the log without the cookie flag: the rebuilt
<SYN,ACK> (2), sent once and acknowledged by the <ACK> (3), has no RTT
measurement by the end of the <ACK>'s reaction. -/
theorem cookieWit_not_rttPerRtt : ¬ RttPerRttOk peerAgreed cookieWit := by
  intro h
  obtain ⟨k, _, _, t, r, hr⟩ := h 2 3 synAckRebuilt peerSendMore ackTaken peerRecvMore
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) synAck_sentOnce
    ⟨5003, by decide +kernel⟩ synAck_samplingPossible
  cookie_at k hr

/-- Without the cookie flag `NoPendingEndpointObligations` rejects the log:
`PendingRttSamplesOk` owes the measurement of the rebuilt <SYN,ACK> as
`RttPerRttOk` does. -/
theorem cookieWit_pendingRtt_rejects : ¬ PendingRttSamplesOk peerAgreed cookieWit := by
  intro h
  obtain ⟨k, _, _, t, r, hr⟩ := h 2 3 synAckRebuilt peerSendMore ackTaken peerRecvMore
    (by decide) rfl rfl (by decide +kernel) synAck_sentOnce
    ⟨5003, by decide +kernel⟩ synAck_samplingPossible
  cookie_at k hr


/-- With `cookie := true` no measurement is owed at the end of the log
either: the rebuilt <SYN,ACK> is exempt, and the other segments occupy no
sequence position. -/
theorem cookieWit_pendingRtt : PendingRttSamplesOkWith true peerAgreed cookieWit := by
  intro i j s n x m hij hs hx hck _ _ hex _
  cookie_at i hs <;> cookie_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals first
    | exact absurd hck (by decide +kernel)
    | exact absurd hex (no_occupied _ _ (by decide +kernel))

/-- **Nothing is left pending for a cookie connection.** With `cookie :=
true` the log meets `NoPendingEndpointObligations`, so `EndpointFinished`
is not refused for the missing sample of the rebuilt <SYN,ACK>. -/
theorem cookieWit_noPending :
    NoPendingEndpointObligations ecfg peerAgreed cookieWit false true := by
  refine ⟨?_, ?_, ?_, fun i t e h => by cookie_at i h, ?_, fun i t h => by cookie_at i h,
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim,
    fun i t y h => by cookie_at i h, ?_, fun i t y h => by cookie_at i h, cookieWit_pendingRtt,
    fun i t h => by rcases h with h | h <;> cookie_at i h, fun i t h => by cookie_at i h⟩
  · intro i x m h ha
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd ha (by decide +kernel)
  · intro i t c h _
    cookie_at i h
  · intro i x m h _ _ _ _ _ uOff hu
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hu (ne_some_of_isNone (by decide +kernel) uOff)
  · intro i t h _ hph
    cookie_at i h
  · intro i x m h hrep
    cookie_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hrep (by decide +kernel)

end TcpProtoSpec.CookieTrace
