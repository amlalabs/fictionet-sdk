import TcpProtoSpec.TcpAuditR3Witnesses

/-!
# Witnesses for rules of the TCP family of RFCs

Each rule here has a positive witness (behavior the
RFC allows, accepted) and a negative witness (behavior the RFC forbids,
rejected). Witnesses are named after the RFC section they test.
-/

namespace TcpProtoSpec.TcpSweepWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

/-! ## Fixtures -/

def ag : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

def seg (seq ack : UInt32) (flags : Nat) (data : Bytes := []) : Segment :=
  { header := { (parseHeader [48, 57, 0, 80, 0, 0, 3, 232, 0, 0, 0, 0, 80, 2, 250, 240, 0, 0, 0, 0])
                  with seq := seq, ack := ack, flags := Flags.ofNat flags, window := 10 },
    options := [], data := data }

def tx (s : Segment) (t : Nat := 0) : Tx :=
  { t := t, bytes := [], seg := s, ect := false,
    loc := { rcvWnd := 10, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

def rx (s : Segment) (n : UInt32) (t : Nat := 0) (act : RxAction := .process)
    (throttled : Bool := false) : Rx :=
  { t := t, bytes := [],
    arrival := { segment := { s with header := { s.header with srcPort := 80, dstPort := 12345 } } },
    d := { rcvNxt := n, rcvWnd := 10, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := act,
           ceHonored := false, throttled := throttled } }

/-- This side's active open: SYN, the peer's SYN,ACK, the ACK. -/
def opened : List (Entry Unit) :=
  [.sent (tx (seg 1000 0 fSyn)) (sMore), .received (rx (seg 2000 1001 fSynAck) 0) (rMore),
   .sent (tx (seg 1001 2001 fAck)) (sMore)]

/-! ## RFC 5961 §7: challenge ACKs are withheld only over the configured limit -/

def cfg5961 : LocalConfig := { exWireConfig with rfc5961Rst := true, ackThrottle := true }

/-- A configuration allowing `n` challenge ACKs per second. -/
def ecfgLimit (n : Nat) : EndpointConfig := { ecfg with challengeLimit := n, challengeIntervalMs := 1000 }

/-- An in-window <RST> at 2005 (RCV.NXT 2001) answered with a challenge ACK
at `t1`, then another at 2006 at `t2`, throttled. -/
def twoRsts (t1 t2 : Nat) : List (Entry Unit) :=
  opened ++
  [.received (rx (seg 2005 0 fRst) 2001 t1 .replyAck) (rMore),
   .received (rx (seg 2006 0 fRst) 2001 t2 .dropSilent true) (rMore)]

/-- A lone in-window <RST> whose challenge ACK is withheld. -/
def loneRst : List (Entry Unit) :=
  opened ++ [.received (rx (seg 2006 0 fRst) 2001 500 .dropSilent true) (rMore)]

/-- RFC 5961 §7 item 1: with one challenge ACK allowed per second, the second
challenge 400 ms after the first may be withheld. -/
theorem rfc5961_7_withheld_over_limit_accepted :
    ChallengeThrottleOk cfg5961 (ecfgLimit 1) ag (twoRsts 100 500) := by
  intro i x m h
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  simp only [twoRsts, opened, List.length_append, List.length_cons, List.length_nil] at hlt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with hi | hi | hi | hi | hi <;>
    subst hi <;> simp only [twoRsts, opened, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
      Entry.received.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel

/-- RFC 5961 §3.2 step 3 ("TCP MUST send an acknowledgment (challenge
ACK)"): with no challenge ACK sent in the interval, withholding is rejected. -/
theorem rfc5961_3_2_withheld_under_limit_rejected :
    ¬ ChallengeThrottleOk cfg5961 (ecfgLimit 1) ag loneRst := by
  intro h
  have := (h 3 _ _ rfl).2 rfl
  revert this
  decide +kernel

/-- RFC 5961 §7 item 1: the interval is a window of time; a challenge ACK
1000 ms earlier is outside a 1000 ms interval, so the second challenge is
owed. -/
theorem rfc5961_7_interval_expired_rejected :
    ¬ ChallengeThrottleOk cfg5961 (ecfgLimit 1) ag (twoRsts 0 1000) := by
  intro h
  have := (h 4 _ _ rfl).2 rfl
  revert this
  decide +kernel

/-- RFC 5961 §7 item 1: with two challenge ACKs allowed per interval, one
sent is not the limit. -/
theorem rfc5961_7_count_below_limit_rejected :
    ¬ ChallengeThrottleOk cfg5961 (ecfgLimit 2) ag (twoRsts 100 500) := by
  intro h
  have := (h 4 _ _ rfl).2 rfl
  revert this
  decide +kernel

/-- RFC 5961 §7 item 2 ("The values for both the time and number of ACKs
SHOULD be tunable"): the application's `setChallengeLimit` call governs. -/
theorem rfc5961_7_limit_call_governs :
    ¬ ChallengeThrottleOk cfg5961 (ecfgLimit 1) ag
      (.user 0 (.setChallengeLimit 2) :: twoRsts 100 500) := by
  intro h
  have := (h 5 _ _ rfl).2 rfl
  revert this
  decide +kernel

/-- `ChallengeOk` itself: a throttled arrival may drop without the ACK; one
not marked throttled may not. -/
theorem rfc5961_7_challengeOk_needs_throttled :
    ChallengeOk cfg5961 true .dropSilent ∧ ¬ ChallengeOk cfg5961 false .dropSilent := by
  decide

/-! ## RFC 9293 §3.7.1 (SHLD-5): the MSS option on every SYN -/

/-- Unfolds the SHOULD rules so `decide` sees their structure. -/
macro "unfold_sweep" : tactic =>
  `(tactic| simp only [MssOfferedOk, WsReplyOk, TsOptionRecommendedOk, MissingTsDropOk])

def segOpt (seq ack : UInt32) (flags : Nat) (opts : List TcpOption) (data : Bytes := []) : Segment :=
  { seg seq ack flags data with options := opts }

/-- MMS_R 1480: the receive MSS, 1460, differs from the IPv4 default. -/
def cfg1480 : LocalConfig := { exWireConfig with mmsR := 1480 }

theorem rfc9293_3_7_1_syn_with_mss_accepted :
    MssOfferedOk .v4 cfg1480 (tx (segOpt 1000 0 fSyn [.mss 1460])) := by
  unfold_sweep; decide

theorem rfc9293_3_7_1_syn_without_mss_rejected :
    ¬ MssOfferedOk .v4 cfg1480 (tx (segOpt 1000 0 fSyn [])) := by
  unfold_sweep; decide

/-- MAY-3: with the default receive MSS (MMS_R 556, MSS 536) the option may
be left out. -/
theorem rfc9293_3_7_1_default_mss_may_omit :
    MssOfferedOk .v4 { exWireConfig with mmsR := 556 } (tx (segOpt 1000 0 fSyn [])) := by
  unfold_sweep; decide

/-! ## RFC 7323 §2.3: a Window Scale option answers one -/

def peerSynWs : List Event :=
  [.received (rx (segOpt 2000 0 fSyn [.windowScale 7]) 0)]

theorem rfc7323_2_3_synack_with_ws_accepted :
    WsReplyOk peerSynWs (tx (segOpt 1000 2001 fSynAck [.windowScale 0])) := by
  unfold_sweep; decide +kernel

theorem rfc7323_2_3_synack_without_ws_rejected :
    ¬ WsReplyOk peerSynWs (tx (segOpt 1000 2001 fSynAck [])) := by
  unfold_sweep; decide +kernel

/-- A peer <SYN> without the option needs none in the answer. -/
theorem rfc7323_2_3_no_offer_no_ws_accepted :
    WsReplyOk [.received (rx (segOpt 2000 0 fSyn []) 0)] (tx (segOpt 1000 2001 fSynAck [])) := by
  unfold_sweep; decide +kernel

/-! ## RFC 7323 §3.2 and §5.2: TSecr without ACK, and Timestamps on <RST> -/

theorem rfc7323_3_2_syn_tsecr_zero_accepted :
    TsOptionRecommendedOk ag [] (tx (segOpt 1000 0 fSyn [.timestamps 5 0])) := by
  unfold_sweep; decide +kernel

theorem rfc7323_3_2_syn_tsecr_nonzero_rejected :
    ¬ TsOptionRecommendedOk ag [] (tx (segOpt 1000 0 fSyn [.timestamps 5 7])) := by
  unfold_sweep; decide +kernel

/-- In SYN-SENT a <SYN,ACK> with an unacceptable ACK (2500 > SND.NXT) and a
Timestamps option (TSval 77) is answered with `<SEQ=SEG.ACK><CTL=RST>`. -/
def badSynAck : List Event :=
  [.sent (tx (segOpt 1000 0 fSyn [.timestamps 5 0])),
   .received (rx (segOpt 2000 2500 fSynAck [.timestamps 77 5]) 0 0 .replyRst)]

theorem rfc7323_5_2_reply_rst_echoes_tsval_accepted :
    TsOptionRecommendedOk ag badSynAck (tx (segOpt 2500 0 fRst [.timestamps 0 77])) := by
  unfold_sweep; decide +kernel

theorem rfc7323_5_2_reply_rst_without_ts_rejected :
    ¬ TsOptionRecommendedOk ag badSynAck (tx (segOpt 2500 0 fRst [])) := by
  unfold_sweep; decide +kernel

theorem rfc7323_5_2_reply_rst_wrong_tsecr_rejected :
    ¬ TsOptionRecommendedOk ag badSynAck (tx (segOpt 2500 0 fRst [.timestamps 0 0])) := by
  unfold_sweep; decide +kernel

theorem rfc7323_5_2_reply_rst_nonzero_tsval_rejected :
    ¬ TsOptionRecommendedOk ag badSynAck (tx (segOpt 2500 0 fRst [.timestamps 9 77])) := by
  unfold_sweep; decide +kernel

/-- An open with Timestamps on both <SYN>s (Snd.TS.OK). -/
def agTs : Agreed := { ag with tsOk := true }

def openedTs : List Event :=
  [.sent (tx (segOpt 1000 0 fSyn [.timestamps 5 0])),
   .received (rx (segOpt 2000 1001 fSynAck [.timestamps 77 5]) 0),
   .sent (tx (segOpt 1001 2001 fAck [.timestamps 6 77]))]

/-- §5.2: the reset of a user abort (`<SEQ=SND.NXT><CTL=RST>`) with
Snd.TS.OK set carries a Timestamps option, with TSecr zero (no ACK, §3.2). -/
theorem rfc7323_5_2_abort_rst_with_ts_accepted :
    TsOptionRecommendedOk agTs openedTs (tx (segOpt 1001 0 fRst [.timestamps 7 0])) := by
  unfold_sweep; decide +kernel

theorem rfc7323_5_2_abort_rst_without_ts_rejected :
    ¬ TsOptionRecommendedOk agTs openedTs (tx (segOpt 1001 0 fRst [])) := by
  unfold_sweep; decide +kernel

theorem rfc7323_3_2_abort_rst_tsecr_nonzero_rejected :
    ¬ TsOptionRecommendedOk agTs openedTs (tx (segOpt 1001 0 fRst [.timestamps 7 77])) := by
  unfold_sweep; decide +kernel

/-! ## RFC 7323 §3.2: a segment missing an expected TSopt is dropped -/

def dataNoTs (v : PawsVerdict) (act : RxAction) : Rx :=
  let r := rx (segOpt 2001 1001 fAck [] [1, 2, 3]) 2001 0 act
  { r with d := { r.d with verdict := v } }

theorem rfc7323_3_2_missing_ts_dropped_accepted :
    MissingTsDropOk agTs openedTs (dataNoTs .dropMissingTs .dropSilent) := by
  unfold_sweep; decide +kernel

theorem rfc7323_3_2_missing_ts_processed_rejected :
    ¬ MissingTsDropOk agTs openedTs (dataNoTs .accept .process) := by
  unfold_sweep; decide +kernel

/-! ## RFC 9293 §3.9.1.8 (SHLD-20): ERROR_REPORT calls can be turned off -/

theorem rfc9293_3_9_1_8_report_while_on_accepted :
    ErrorReportsOffOk ecfg
      ([.user 0 (.setReports true), .report 1 (.icmp false 3 1)] : List (Entry Unit)) := by
  intro i t r h hk
  rcases (show i = 0 ∨ i = 1 by have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega)
    with rfl | rfl <;> simp at h
  decide

theorem rfc9293_3_9_1_8_report_while_off_rejected :
    ¬ ErrorReportsOffOk ecfg
      ([.user 0 (.setReports false), .report 1 (.icmp false 3 1)] : List (Entry Unit)) := by
  intro h
  have := h 1 1 (.icmp false 3 1) rfl rfl
  revert this
  decide

theorem rfc9293_3_9_1_8_r1_report_while_off_rejected :
    ¬ ErrorReportsOffOk ecfg
      ([.user 0 (.setReports false), .report 1 .excessiveRetransmission] : List (Entry Unit)) := by
  intro h
  have := h 1 1 .excessiveRetransmission rfl rfl
  revert this
  decide

/-! ## RFC 9293 §3.10.7.4 Table 6: window-overlap and right-edge empty switches -/

private def winSpanSeg : Segment := seg 95 1001 fAck [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
private def winEdgeAck : Segment := seg 110 1001 fAck
private def winZeroNext : Segment := seg 100 1001 fAck
private def winZeroNext1 : Segment := seg 101 1001 fAck

theorem rfc9293_table6_canonical_defaults_reject_departures :
    let cfg : LocalConfig := exWireConfig
    let rw : RcvWindow := { rcvNxt := 100, rcvWnd := 10, sentAcks := [] }
    InWindowOkWith cfg rw winSpanSeg false ∧
    InWindowOkWith cfg rw winEdgeAck false ∧
    InWindowOk rw winSpanSeg false ∧
    InWindowOk rw winEdgeAck false := by
  unfold InWindowOkWith InWindowOkFlags InWindowOk
  decide +kernel

theorem rfc9293_table6_switches_accept_and_stay_independent :
    let cfgOverlap : LocalConfig := { exWireConfig with acceptWindowOverlap := true }
    let cfgEdge : LocalConfig := { exWireConfig with acceptRightEdgeEmpty := true }
    let cfgBoth : LocalConfig := { exWireConfig with acceptWindowOverlap := true, acceptRightEdgeEmpty := true }
    let rwOpen : RcvWindow := { rcvNxt := 100, rcvWnd := 10, sentAcks := [] }
    let rwZero : RcvWindow := { rcvNxt := 100, rcvWnd := 0, sentAcks := [] }
    InWindowOkWith cfgOverlap rwOpen winSpanSeg true ∧
    InWindowOkWith cfgOverlap rwOpen winEdgeAck false ∧
    InWindowOkWith cfgEdge rwOpen winEdgeAck true ∧
    InWindowOkWith cfgEdge rwOpen winSpanSeg false ∧
    InWindowOkWith cfgBoth rwZero winZeroNext true ∧
    InWindowOkWith cfgBoth rwZero winZeroNext1 false ∧
    InWindowOkWith cfgBoth rwZero winSpanSeg false := by
  unfold InWindowOkWith InWindowOkFlags
  decide +kernel

/-! ## Invalid-ACK and challenge-ACK pacing profile (`LocalConfig.invalidAckPaceMs`) -/

section InvalidAckPacing

open TcpProtoSpec.Decide

def cfgPace500 : LocalConfig :=
  { cfg5961 with rfc5961Syn := true, rfc5961Ack := true, invalidAckPaceMs := some 500 }

def openedEv : List Event := proj opened

def rxOow (s : Segment) (n : UInt32) (t : Nat) (act : RxAction) : Rx :=
  let r := rx s n t act
  { r with d := { r.d with inWindow := false } }

/-- An out-of-window empty ACK at `t1` answered with an ACK, followed by an
in-window non-exact `<RST>` at `t2` marked throttled. -/
def oowThenRst (t1 t2 : Nat) : List (Entry Unit) :=
  opened ++
  [.received (rxOow (seg 2050 1001 fAck) 2001 t1 .replyAck) rMore,
   .received (rx (seg 2005 0 fRst) 2001 t2 .dropSilent true) rMore]

/-- An in-window non-exact `<RST>` at `t1` (answered or count-declined)
followed by an arrival at `t2`. -/
def rstPrefix (t1 : Nat) (act : RxAction) (throttled : Bool) : List Event :=
  openedEv ++ [.received (rx (seg 2005 0 fRst) 2001 t1 act throttled)]

/-- An out-of-window empty ACK at `t1` answered with an ACK. -/
def oowPrefix (t1 : Nat) : List Event :=
  openedEv ++ [.received (rxOow (seg 2050 1001 fAck) 2001 t1 .replyAck)]

/-- Shared interval: an out-of-window empty ACK at 100 ms paces an in-window
non-exact `<RST>` challenge ACK at 599 ms, even when the count limit has not
been reached (`challengeLimit = 2`). -/
theorem invalid_ack_pace_oow_paces_rst_challenge_accepted :
    ChallengeThrottleOk cfgPace500 (ecfgLimit 2) ag (oowThenRst 100 599) := by
  intro i x m h
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  simp only [oowThenRst, opened, List.length_append, List.length_cons, List.length_nil] at hlt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with hi | hi | hi | hi | hi <;>
    subst hi <;> simp only [oowThenRst, opened, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
      Entry.received.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel

/-- Shared interval: an answered `<RST>` challenge ACK at 100 ms paces a
subsequent out-of-window empty ACK at 599 ms (dropped silently, not answered). -/
theorem invalid_ack_pace_rst_challenge_paces_oow_accepted :
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (rstPrefix 100 .replyAck false)
      (rxOow (seg 2050 1001 fAck) 2001 599 .dropSilent) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (rstPrefix 100 .replyAck false)
      (rxOow (seg 2050 1001 fAck) 2001 599 .replyAck) := by
  decide +kernel

/-- Count-declined challenge attempt still refreshes the shared timestamp:
with `challengeLimit = 0`, an in-window `<RST>` at 100 ms is throttled by the
count limit, yet it refreshes `invalidAckAt` so an out-of-window empty ACK at
599 ms is silently dropped. -/
theorem invalid_ack_pace_count_declined_challenge_refreshes_accepted :
    ChallengeThrottleOk cfgPace500 (ecfgLimit 0) ag
      (opened ++ [.received (rx (seg 2005 0 fRst) 2001 100 .dropSilent true) rMore]) ∧
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (rstPrefix 100 .dropSilent true)
      (rxOow (seg 2050 1001 fAck) 2001 599 .dropSilent) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (rstPrefix 100 .dropSilent true)
      (rxOow (seg 2050 1001 fAck) 2001 599 .replyAck) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro i x m h
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  simp only [opened, List.length_append, List.length_cons, List.length_nil] at hlt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with hi | hi | hi | hi <;>
    subst hi <;> simp only [opened, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
      Entry.received.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel

/-- Exact 500 ms boundary on out-of-window empty ACK: at `100 + 500 = 600` ms
the pacing window has expired, so the ACK is owed and silent drop is rejected. -/
theorem invalid_ack_pace_exact_500ms_oow_not_paced :
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAck) 2001 600 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAck) 2001 600 .dropSilent) := by
  decide +kernel

/-- Exact 500 ms boundary on challenge ACK: at `100 + 500 = 600` ms the pacing
interval has expired, so with `challengeLimit = 2` (under count limit)
withholding is rejected, while with `challengeLimit = 1` over a 1000 ms count
window the independent RFC 5961 §7 count limit still permits withholding. -/
theorem invalid_ack_pace_exact_500ms_count_limit_governs :
    ¬ ChallengeThrottleOk cfgPace500 (ecfgLimit 2) ag (twoRsts 100 600) ∧
    ChallengeThrottleOk cfgPace500 (ecfgLimit 1) ag (twoRsts 100 600) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := (h 4 _ _ rfl).2 rfl
    revert this
    decide +kernel
  · intro i x m h
    have hlt := (List.getElem?_eq_some_iff.1 h).1
    simp only [twoRsts, opened, List.length_append, List.length_cons, List.length_nil] at hlt
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with hi | hi | hi | hi | hi <;>
      subst hi <;> simp only [twoRsts, opened, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
        Entry.received.injEq] at h
    · obtain ⟨rfl, rfl⟩ := h; decide +kernel
    · obtain ⟨rfl, rfl⟩ := h; decide +kernel
    · obtain ⟨rfl, rfl⟩ := h; decide +kernel

/-- Payload and FIN exceptions on the out-of-window path: within 500 ms of an
unpaced invalid ACK, an out-of-window segment carrying payload text or `<FIN>`
is still answered with an ACK and may not be dropped silently. -/
theorem invalid_ack_pace_oow_payload_and_fin_not_paced :
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAck [1]) 2001 599 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAck [1]) 2001 599 .dropSilent) ∧
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAckFin) 2001 599 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAckFin) 2001 599 .dropSilent) := by
  decide +kernel

/-- Bad-ACK path (RFC 5961 §5.2): within 500 ms, a zero-length bad ACK is
paced (dropped silently), while a bad ACK carrying payload text or `<FIN>` is
still answered with an ACK. -/
theorem invalid_ack_pace_bad_ack_and_exceptions :
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rx (seg 2001 1050 fAck) 2001 599 .dropSilent) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rx (seg 2001 1050 fAck) 2001 599 .replyAck) ∧
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rx (seg 2001 1050 fAck [1]) 2001 599 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rx (seg 2001 1050 fAck [1]) 2001 599 .dropSilent) ∧
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rx (seg 2001 1050 fAckFin) 2001 599 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rx (seg 2001 1050 fAckFin) 2001 599 .dropSilent) := by
  decide +kernel

/-- Synchronized `<SYN>` with payload data on the out-of-window path is paced
(zero effective pacing length in synchronized non-TIME-WAIT states): silent drop
is accepted even with `throttled = false` (whereas disabling pacing rejects it),
and without the RFC 5961 §4.2 challenge disjunct `.replyAck` is rejected. -/
theorem invalid_ack_pace_synced_oow_syn_with_data_paced :
    ActionOk TcpProtoSpec.exNet cfgPace500 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fSyn [1]) 2001 599 .dropSilent) ∧
    ¬ ActionOk TcpProtoSpec.exNet { cfgPace500 with invalidAckPaceMs := none } ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fSyn [1]) 2001 599 .dropSilent) ∧
    ActionOk TcpProtoSpec.exNet { cfgPace500 with rfc5961Syn := false } ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fSyn [1]) 2001 599 .dropSilent) ∧
    ¬ ActionOk TcpProtoSpec.exNet { cfgPace500 with rfc5961Syn := false } ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fSyn [1]) 2001 599 .replyAck) := by
  decide +kernel

/-- Canonical profile unchanged: with `invalidAckPaceMs = none`, a second
out-of-window empty ACK at 599 ms must still be answered with an ACK. -/
theorem invalid_ack_pace_disabled_canonical_unchanged :
    ActionOk TcpProtoSpec.exNet cfg5961 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAck) 2001 599 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet cfg5961 ag (oowPrefix 100)
      (rxOow (seg 2050 1001 fAck) 2001 599 .dropSilent) := by
  decide +kernel

end InvalidAckPacing

end TcpProtoSpec.TcpSweepWitnesses
