import TcpProtoSpec.TcpAuditR3Witnesses.Core

namespace TcpProtoSpec.TcpAuditR3Witnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide

/-! ## Options, RST and RFC 5961; delivery reports and loss recovery; timers -/

/-! ### `rxEffect` does not update `TS.Recent` on rejected/dropped segments -/

def o1Agreed : Agreed := { agreed with tsOk := true }
def o1Syn : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 10 0])
def o1PeerSynAck : Rx :=
  { mkRx 2 5000 1001 (fSyn ||| fAck) 5000 (opts := [.timestamps 100 10]) with
    d := { rcvNxt := 5000, rcvWnd := 65535, inWindow := true, tsVal := some 100,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }
def o1Ack : Tx := mkTx 3 1001 5001 fAck (opts := [.timestamps 12 100])
def o1Pre : List Event := [.sent o1Syn, .received o1PeerSynAck, .sent o1Ack]
def o1BadAckRx : Rx :=
  { mkRx 20 5001 999999 fAck 5001 (opts := [.timestamps 9000 12]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := some 9000,
           invalidate := false, verdict := .accept, action := .replyAck, ceHonored := false } }
def o1ChalSynRx : Rx :=
  { mkRx 20 5001 1001 (fSyn ||| fAck) 5001 (opts := [.timestamps 9000 12]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := some 9000,
           invalidate := false, verdict := .accept, action := .replyAck, ceHonored := false } }
def o1GoodAckRx : Rx :=
  { mkRx 20 5001 1001 fAck 5001 (opts := [.timestamps 9000 12]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := some 9000,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

/-- **Positive:** An RFC 5961 dropped bad-ACK (`action = .replyAck`) or
challenged SYN (`action = .replyAck`) leaves `TS.Recent` unchanged (`100`),
while a processed ACK (`action = .process`) records `9000`. -/
theorem h2_o1_rejected_seg_no_ts_update_pos :
    (tsState o1Agreed (o1Pre ++ [.received o1BadAckRx])).map (·.st.tsRecent) = some 100 ∧
    (tsState o1Agreed (o1Pre ++ [.received o1ChalSynRx])).map (·.st.tsRecent) = some 100 ∧
    (tsState o1Agreed (o1Pre ++ [.received o1GoodAckRx])).map (·.st.tsRecent) = some 9000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Negative:** A dropped bad-ACK CANNOT advance `TS.Recent` to `9000`. -/
theorem h2_o1_bad_ack_advances_ts_neg :
    (tsState o1Agreed (o1Pre ++ [.received o1BadAckRx])).map (·.st.tsRecent) ≠ some 9000 := by
  decide +kernel

/-! ### `isDuplicateAck` & `KeepAliveOk` ignore unprocessed segments -/

def o2Data : Tx := mkTx 12 1001 5001 fAck (data := [1, 2])
def o2Ack1 : Rx := mkRx 15 5001 1001 fAck 5001
def o2ForgedOow : Rx :=
  { mkRx 16 99999 1001 fAck 5001 (window := 1234) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := false, tsVal := none,
           invalidate := false, verdict := .outsideWindow, action := .replyAck, ceHonored := false } }
def o2Pre : List Event :=
  [.sent openSyn, .received peerSynAck, .sent synAckAck, .sent o2Data,
   .received o2Ack1, .received o2ForgedOow]

/-- **Positive:** An out-of-window forged ACK with a different window
(`action = .replyAck`) does not break `isDuplicateAck` on the next genuine
duplicate ACK, and does not reset `keepAlivesUnanswered`. -/
theorem h2_o2_unprocessed_ignored_pos :
    isDuplicateAck agreed o2Pre o2Ack1 = true ∧
    keepAlivesUnanswered agreed ([.sent openSyn (sMore), .received peerSynAck (rMore),
      .sent synAckAck (sMore), .sent (mkTx 100 1000 5001 fAck) (sMore),
      .received o2ForgedOow (rMore)] : List (Entry Unit)) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **Negative:** A subsequent ACK matching only the forged out-of-window
segment's window (`1234`) is NOT a duplicate ACK. -/
theorem h2_o2_forged_window_not_dupack_neg :
    isDuplicateAck agreed o2Pre (mkRx 17 5001 1001 fAck 5001 (window := 1234)) = false := by
  decide +kernel

/-! ### `LocalConfig.tsOffset` / `tsValue` per-connection TSval offset -/

def o5Cfg : LocalConfig :=
  { exWireConfig with tsOffset := fun _ lp _ => lp.toNat * 1000 }
def o5Tx : Tx :=
  mkTx 50 1000 0 fSyn (opts := [.timestamps 12345050 0])
def o5TxZero : Tx :=
  mkTx 50 1000 0 fSyn (opts := [.timestamps 50 0])

/-- **Positive:** `LocalConfig.tsValue` adds the per-connection `tsOffset`
to the host clock (`12345 * 1000 + 50 = 12345050`). -/
theorem h2_o5_per_conn_ts_offset_pos :
    o5Cfg.tsValue exNet lp rp 50 = 12345050 ∧
    o5Cfg.tsValue exNet lp rp 50 ≠ o5Cfg.tsValue exNet (lp + 1) rp 50 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **Negative:** With non-zero `tsOffset`, sending raw host clock `50`
FAILS `SendRules`. -/
theorem h2_o5_raw_clock_fails_neg :
    ¬ SendRules exNet o5Cfg agreed [] o5TxZero := by
  intro h
  have hts := h.2.2.2.2.2.2.2.2.2.2.2.2.1 (50, 0) (by decide +kernel)
  rcases hts.1 with h1 | ⟨hrst, _⟩
  · revert h1; decide +kernel
  · revert hrst; decide +kernel

/-! ### `OptionsTolerated` accepts non-zero EOL padding & skips wrong-length options -/

/-- **Positive:** `[MSS(2), wrong len 3, 0xaa, EOL(0), 0xff]` is accepted by
`OptionsTolerated` as `[]`. -/
theorem h2_o7_tolerant_options_pos :
    OptionsTolerated [2, 3, 0xaa, 0, 0xff] [] :=
  OptionsTolerated.skipWrongLength (by decide) (by decide) (by decide) (by decide) (by decide)
    (OptionsTolerated.eol [0xff])

/-- **Negative:** Strict `parseOptions` rejects the same option area. -/
theorem h2_o7_strict_options_neg :
    parseOptions [2, 3, 0xaa, 0, 0xff] = .error (.illegalOptionLength 2) := by
  decide +kernel

/-! ### `DeliveryReportOk` uses `inResponse` -/

def leadASyn1 : Tx := mkTx 1001 1000 0 fSyn
def leadASyn2 : Tx := mkTx 3001 1000 0 fSyn
def leadAFillerTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .timerExpired 1001, .sent leadASyn1 (sMore),
   .timerExpired 3001, .sent leadASyn2 (sMore), .timerExpired 200000,
   .negativeAdvice 200000, .wire (.closed 200000 .timeout)]
def leadAReportedTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .timerExpired 1001, .sent leadASyn1 (sMore),
   .timerExpired 3001, .sent leadASyn2 (sMore), .report 3001 .excessiveRetransmission,
   .timerExpired 200000, .negativeAdvice 200000, .wire (.closed 200000 .timeout)]

/-- **Positive:** Reporting `.excessiveRetransmission` before the
closing expiry satisfies `DeliveryReportOk` even with `.negativeAdvice` between
`.timerExpired` and `.closed`. -/
theorem h2_leadA_delivery_report_pos :
    DeliveryReportOk ecfg agreed leadAReportedTr := by
  refine ⟨?_, fun _ _ _ _ _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
  intro i t hi _ _ _ _ _ _ _ _ _ _
  have hlt : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  intro _
  exact ⟨5, 3001, by omega, rfl⟩

/-- **Negative:** Omitting `.excessiveRetransmission` with
`.negativeAdvice` between `.timerExpired` and `.closed` FAILS `DeliveryReportOk`. -/
theorem h2_leadA_delivery_report_filler_neg :
    ¬ DeliveryReportOk ecfg agreed leadAFillerTr := by
  intro h
  obtain ⟨k, _, hk, hrep⟩ :=
    h.1 7 200000 rfl 5 200000 (by decide +kernel) rfl 1000 (by decide +kernel) (.elapsed 180000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hlt : k < 8 := (List.getElem?_eq_some_iff.1 hrep).1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hrep

/-! ### `LossRecoveryOk` Clause 7 (`minRttSample` per-RTT cap) -/

def lbD1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2])
def lbD2 : Tx := mkTx 13 1003 5001 fAck (data := [3, 4])
def lbD3 : Tx := mkTx 14 1005 5001 fAck (data := [5, 6])
def lbD4 : Tx := mkTx 15 1007 5001 fAck (data := [7, 8])
def lbDup1 : Rx := mkRx 20 5001 1001 fAck 5001
def lbDup2 : Rx := mkRx 21 5001 1001 fAck 5001
def lbDup3 : Rx := mkRx 22 5001 1001 fAck 5001
def lbR1 : Tx := mkTx 23 1001 5001 fAck (data := [1, 2])
def lbR2 : Tx := mkTx 23 1003 5001 fAck (data := [3, 4])
def lbR3 : Tx := mkTx 23 1005 5001 fAck (data := [5, 6])
def lbR4 : Tx := mkTx 23 1007 5001 fAck (data := [7, 8])
def lbCwndInit : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
def lbCwndRec : CongestionVars := { cwnd := 7300, ssthresh := 2920, smss := 1460 }

def leadBSilentTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .rtt 10 9, .sent synAckAck (sMore),
   .congestion 11 lbCwndInit, .sent lbD1 (sMore), .sent lbD2 (sMore), .sent lbD3 (sMore),
   .sent lbD4 (sMore), .received lbDup1 (rMore), .received lbDup2 (rMore), .received lbDup3 (rMore),
   .lossDetected 22 1001, .congestion 22 lbCwndRec,
   .sent lbR1 (sMore), .sent lbR2 (sMore), .sent lbR3 (sMore), .sent lbR4 (sMore)]

def leadBThreeRttTr : List (Entry Unit) :=
  leadBSilentTr.take 16 ++
  [.sent (mkTx 33 1009 5001 fAck (data := [9, 10])) (sMore),
   .sent (mkTx 33 1011 5001 fAck (data := [11, 12])) (sMore),
   .sent (mkTx 43 1013 5001 fAck (data := [13, 14])) (sMore),
   .sent (mkTx 43 1015 5001 fAck (data := [15, 16])) (sMore)]

def sackRoundPrefix : List (Entry Unit) :=
  [.sent (mkTx 1 1000 0 fSyn (opts := [.sackPermitted])) sMore,
   .received (mkRx 10 5000 1001 fSynAck 0 (opts := [.sackPermitted])) rMore] ++
  (leadBSilentTr.drop 2).take 12

def sackEntryFeedback (enough : Bool) : Rx :=
  let blocks : List SackBlock := [{ left := 1003, right := 1004 },
    { left := 1005, right := 1006 }, { left := 1007, right := 1008 }]
  mkRx 20 5001 1001 fAck 5001 (window := 65534)
    (opts := [.sack (if enough then blocks else blocks.take 2)])

def sackEntryTrace (enough : Bool) : List (Entry Unit) :=
  sackRoundPrefix.take 9 ++ [.received (sackEntryFeedback enough) rMore, .lossDetected 20 1001]

/-- The negotiated scoreboard opens recovery when its loss predicate is true,
although the arrival changes the window and cannot be the third duplicate ACK. -/
theorem negotiated_sack_loss_on_changed_window_allowed :
    LossDetectedOk agreed (sackEntryTrace true) := by
  intro pe found
  simp only [sackEntryTrace, sackRoundPrefix, leadBSilentTr, List.take,
    List.drop, List.cons_append, List.nil_append, prefixes, prefixesAux,
    List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  exact ⟨by decide +kernel, Or.inl ⟨by decide +kernel,
    Or.inr (by decide +kernel)⟩, fun _ => rfl⟩

/-- Two short blocks at the same ACK cannot initiate a loss episode. -/
theorem negotiated_sack_loss_needs_sufficient_evidence :
    ¬ LossDetectedOk agreed (sackEntryTrace false) := by
  intro valid
  have hm : ((sackEntryTrace false).take 10, Entry.lossDetected 20 1001) ∈
      prefixes (sackEntryTrace false) := by
    simp [sackEntryTrace, sackRoundPrefix, leadBSilentTr, prefixes, prefixesAux]
  obtain ⟨_, reason, _⟩ := valid _ hm
  rcases reason with ⟨_, count | lost⟩ | ⟨hsack, _⟩ | ⟨episode, _, _⟩
  · exact absurd count.1 (by decide +kernel)
  · exact absurd lost (by decide +kernel)
  · exact absurd hsack (by decide +kernel)
  · exact absurd episode (by decide +kernel)

def sackRoundFeedback : Rx :=
  mkRx 24 5001 1001 fAck 5001 (opts := [.sack [{ left := 1005, right := 1009 }]])

def sackRoundPrefixWithFeedback : List (Entry Unit) :=
  sackRoundPrefix ++ [.sent lbR1 sMore, .sent lbR3 sMore,
    .received sackRoundFeedback rMore]

/-- SACK of a retransmission closes the earlier interval and permits the
sender to repair the remaining hole below that block. -/
theorem recovery_sack_of_retransmission_releases_next_send :
    let tr := sackRoundPrefixWithFeedback ++ [.sent { lbR2 with t := 25 } sMore]
    recoveryRoundAck agreed tr 14 16 sackRoundFeedback = true ∧
      RecoveryRoundOk agreed tr := by
  constructor
  · decide +kernel
  · unfold RecoveryRoundOk
    decide +kernel

/-- A third send before any feedback exceeds the budget of two. -/
theorem recovery_third_send_before_feedback_rejected :
    ¬ RecoveryRoundOk agreed (sackRoundPrefix ++
      [.sent lbR1 sMore, .sent lbR3 sMore, .sent lbR2 sMore]) := by
  unfold RecoveryRoundOk
  decide +kernel

def elapsedRoundTail (t : Nat) : List (Entry Unit) :=
  [.sent lbR1 sMore, .sent lbR3 sMore,
   .received { lbDup3 with t := t } rMore, .sent { lbR2 with t := t } sMore]

/-- An arrival at the smoothed RTT can release the next SACK recovery send
even when the arrival acknowledges no recovery segment. -/
theorem recovery_sack_elapsed_round_allowed :
    let tr := sackRoundPrefix ++ elapsedRoundTail 32
    recoveryRoundAck agreed tr 14 16 { lbDup3 with t := 32 } = false ∧
      RecoveryRoundOk agreed tr := by
  constructor
  · decide +kernel
  · unfold RecoveryRoundOk
    decide +kernel

def sackZeroRttRoundPrefix : List (Entry Unit) :=
  [.sent (mkTx 10 1000 0 fSyn (opts := [.sackPermitted])) sMore,
   .received (mkRx 10 5000 1001 fSynAck 0 (opts := [.sackPermitted])) rMore,
   .rtt 10 0] ++ sackRoundPrefix.drop 3

/-- A zero RTT sample still requires the clock to advance before an arrival
can release a recovery send without acknowledgment. -/
theorem recovery_sack_zero_rtt_same_millisecond_rejected :
    ¬ RecoveryRoundOk agreed (sackZeroRttRoundPrefix ++ elapsedRoundTail 23) := by
  unfold RecoveryRoundOk
  decide +kernel

/-- Without negotiated SACK, elapsed time alone never releases the next
recovery send. -/
theorem recovery_without_sack_elapsed_round_rejected :
    ¬ RecoveryRoundOk agreed (leadBSilentTr.take 14 ++ elapsedRoundTail 32) := by
  unfold RecoveryRoundOk
  decide +kernel

/-- **Negative:** Sending 4 segments in a silent burst at `t = 23`
with `minRttSample = 9` and `e.segments = 4` (bound `2`) FAILS `LossRecoveryOk` Clause 7. -/
theorem h2_leadB_silent_burst_neg : ¬ LossRecoveryOk agreed leadBSilentTr := by
  intro h
  have hmap : (lossEpisode agreed (leadBSilentTr.take 14)).1.map (·.segments) = some 4 := by
    decide +kernel
  obtain ⟨e, he⟩ : ∃ e, (lossEpisode agreed (leadBSilentTr.take 14)).1 = some e := by
    cases hx : (lossEpisode agreed (leadBSilentTr.take 14)).1 with
    | none => rw [hx] at hmap; cases hmap
    | some e => exact ⟨e, rfl⟩
  have hseg : e.segments = 4 := by rw [he] at hmap; simpa using hmap
  have h7 := h.2.2.2.2.2.2 14 lbR1 sMore e 9 rfl (by decide +kernel) he (by decide +kernel)
  rw [hseg] at h7
  revert h7; decide +kernel

/-- **Positive (3-RTT NewReno):** Sending 2 segments per RTT across
three consecutive RTTs (`t = 23, 33, 43`, `minRttSample = 9`) with no ACK of
the retransmission satisfies `LossRecoveryOk` Clause 7. -/
theorem h2_leadB_newreno_three_rtt_pos :
    ∀ i s n e r, leadBThreeRttTr[i]? = some (.sent s n) →
      streamSend agreed (proj (leadBThreeRttTr.take i)) s.seg = true →
      (lossEpisode agreed (leadBThreeRttTr.take i)).1 = some e →
      minRttSample (leadBThreeRttTr.take i) = some r → 0 < s.seg.segLen →
      minRttWindowCount agreed leadBThreeRttTr i s.t r ≤ max (e.segments / 2) 1 := by
  intro i s n e r hi _ he hr hlen7
  have hlt : i < 20 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [leadBThreeRttTr, leadBSilentTr] at hi; try cases hi)
  all_goals
    try (have h1 := congrArg Option.isSome he; simp only [Option.isSome_some] at h1; exact absurd h1 (by decide +kernel))
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 14)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 14) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 15)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 15) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 16)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 16) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 17)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 17) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 18)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 18) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 19)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 19) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel

/-! ### Answered zero-window probe resets `stalledSince` (RFC 9293 MUST-37) -/

def t1ZwAck0 : Rx := mkRx 15 5001 1001 fAck 5001 (window := 0)
def t1Probe : Tx := mkTx 20 1001 5001 fAck (data := [1])
def t1ZwAnswer : Rx := mkRx 200000 5001 1001 fAck 5001 (window := 0)
def t1WinOpen : Rx := mkRx 200010 5001 1001 fAck 5001 (window := 4096)

def t1OpenedTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .received t1ZwAck0 (rMore), .sent t1Probe (sMore),
   .received t1ZwAnswer (rMore), .received t1WinOpen (rMore)]

def t1UnansweredTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .received t1ZwAck0 (rMore), .sent t1Probe (sMore)]

/-- **Positive:** After an answered zero-window probe at `t = 200000` and
window opening at `t = 200010`, `stalledSince` is `200010` and R2 (180 s) is
NOT reached at `t = 205000`. -/
theorem h2_t1_zwp_answered_resets_stalledSince_pos :
    stalledSince agreed t1OpenedTr 1001 = some 200010 ∧
    reached agreed t1OpenedTr 1001 205000 (.elapsed 180000) = false := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **Negative:** Without an answered zero-window probe, the same probe
sent at `t = 20` DOES reach R2 (180 s) at `t = 205000`. -/
theorem h2_t1_zwp_unanswered_reaches_r2_neg :
    reached agreed t1UnansweredTr 1001 205000 (.elapsed 180000) = true := by
  decide +kernel

/-! ### `EceTimerOk` once-per-window rule (RFC 3168 §6.1.2) -/

def t2Cwnd1 : CongestionVars := { cwnd := 1460, ssthresh := 1460, smss := 1460 }
def t2Data : Tx := mkTx 10 1001 5001 fAck (data := [1, 2]) (ect := true)
def t2Ece1 : Rx := mkRx 20 5001 1001 (fAck ||| fEce) 5001
def t2EceRepeat : Rx := mkRx 500 5001 1001 (fAck ||| fEce) 5001
def t2RepeatedEceTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 5 t2Cwnd1, .sent t2Data (sMore),
   .received t2Ece1 (rMore), .congestion 20 t2Cwnd1,
   .received t2EceRepeat (rMore),
   .timerExpired 1020]

/-- **Positive:** After the first ECE at `t = 20` reduces in the current
window, a repeated ECE echo at `t = 500` has `reducedThisWindow = true`, so
expiring at `t = 1020` (`20 + 1000`, `< 500 + 1000`) satisfies `EceTimerOk`. -/
theorem h2_t2_ece_repeated_same_window_pos :
    reducedThisWindow agreed (t2RepeatedEceTr.take 7) = true ∧
    EceTimerOk rtoStd agreed t2RepeatedEceTr := by
  refine ⟨by decide +kernel, ⟨?_, ?_⟩⟩
  · intro i x m hi _ _ hecn hred _ _ _ j s n hij hj _
    have hltj : j < 9 := (List.getElem?_eq_some_iff.1 hj).1
    have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t2RepeatedEceTr] at hi; try cases hi)
    · exact absurd hecn (by decide +kernel)
    · rcases (show j = 6 ∨ j = 7 ∨ j = 8 by omega) with rfl | rfl | rfl <;>
        (dsimp only [t2RepeatedEceTr] at hj; cases hj)
    · exact absurd hred (by decide +kernel)
  · intro i x m hi _ _ hecn hred c _ _ k t hik hk _
    have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨e, he, hte⟩ := Option.bind_eq_some_iff.1 hk
    have hltk : k < 9 := (List.getElem?_eq_some_iff.1 he).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t2RepeatedEceTr] at hi; try cases hi)
    · exact absurd hecn (by decide +kernel)
    · rcases (show k = 6 ∨ k = 7 ∨ k = 8 by omega) with rfl | rfl | rfl <;>
        (dsimp only [t2RepeatedEceTr] at he; cases he; dsimp only [Entry.ecnHoldExpiry?] at hte; cases hte)
      decide +kernel
    · exact absurd hred (by decide +kernel)

/-- **Negative:** Expiring at `t = 500 < 20 + 1000` after the FIRST
(fresh-window) ECE at `t = 20` FAILS `EceTimerOk` Clause 2. -/
theorem h2_t2_ece_fresh_window_early_expiry_neg :
    ¬ EceTimerOk rtoStd agreed (t2RepeatedEceTr.take 7 ++ [.timerExpired 500]) := by
  intro h
  have h2 := h.2 5 t2Ece1 rMore rfl rfl rfl (by decide +kernel) (by decide +kernel) t2Cwnd1
    (by decide +kernel) (by decide +kernel) 7 500 (by omega) rfl
    (fun j hj1 hj2 e' he' => by
      have : j = 6 := by omega
      subst this; cases he'; trivial)
  revert h2; decide +kernel

/-! ### Lookup.Dispatch MUST-57/63: Discarded SYNs never reach `.tcb` or `.listen` -/

def dispPair : Lookup.Pair AddressesRoutes.Address :=
  { localSocket := { address := addr1, port := lp },
    remoteSocket := { address := addr2, port := rp } }

def dispListen : Lookup.Awaits AddressesRoutes.Address :=
  { address := some addr1, port := lp, remote := none }

def dispRecTcb : Lookup.Records AddressesRoutes.Address :=
  { tcbs := [dispPair], listening := [] }

def dispRecListen : Lookup.Records AddressesRoutes.Address :=
  { tcbs := [], listening := [dispListen] }

def dispSynSeg : Segment :=
  { header := { srcPort := rp, dstPort := lp, seq := 1000, ack := 0, dataOffset := 5, reserved := 0,
                flags := { cwr := false, ece := false, urg := false, ack := false,
                           psh := false, rst := false, syn := true, fin := false },
                window := 8192, checksum := 0, urgent := 0 },
    options := [], data := [] }

def dispKeptSynArr : Arrival :=
  { segment := dispSynSeg, broadcastDestination := false, sourceValid := true }

def dispBcastSynArr : Arrival :=
  { segment := dispSynSeg, broadcastDestination := true, sourceValid := true }

def dispBadSrcSynArr : Arrival :=
  { segment := dispSynSeg, broadcastDestination := false, sourceValid := false }

def synArrivalFrom (source : AddressesRoutes.Address) : Arrival :=
  { dispKeptSynArr with sourceUnspecified := unspecifiedSource source }

/-- Even when IP supplies a permissible address-learning source, a SYN
cannot open a TCP connection to that source. -/
theorem unspecified_syn_sources_are_discarded :
    Lookup.Dispatch dispRecListen dispPair (synArrivalFrom (.v4 0)) .ignored ∧
    Lookup.Dispatch dispRecListen dispPair (synArrivalFrom (.v4 (BitVec.ofNat 32 42))) .ignored ∧
    Lookup.Dispatch dispRecListen dispPair (synArrivalFrom (.v6 0)) .ignored ∧
    discardsSyn (synArrivalFrom (.v4 (BitVec.ofNat 32 0x0a000002))) = false := by
  exact ⟨show Lookup.discardsIngress (synArrivalFrom (.v4 0)) = true by decide,
    show Lookup.discardsIngress (synArrivalFrom (.v4 (BitVec.ofNat 32 42))) = true by decide,
    show Lookup.discardsIngress (synArrivalFrom (.v6 0)) = true by decide,
    by decide⟩

/-- **Positive:** A valid unicast SYN (`discardsSyn = false`) may be
dispatched to a matching `.tcb` or `.listen` record. -/
theorem h2_lookup_dispatch_kept_syn_pos :
    Lookup.Dispatch dispRecTcb dispPair dispKeptSynArr (.tcb dispPair) ∧
    Lookup.Dispatch dispRecListen dispPair dispKeptSynArr (.listen dispListen) := by
  refine ⟨⟨by decide, rfl, by simp [dispRecTcb]⟩,
    ⟨by decide, by simp [dispRecListen], by simp [dispRecListen], ?_⟩⟩
  refine ⟨rfl, fun a ha => by cases ha; rfl, fun s hs => by cases hs⟩

/-- **Negative:** A broadcast SYN (MUST-57) or invalid-source SYN
(MUST-63) CANNOT satisfy `Lookup.Dispatch` to `.tcb` or `.listen`; it must go
to `.ignored`. -/
theorem h2_lookup_dispatch_discarded_syn_neg :
    ¬ Lookup.Dispatch dispRecTcb dispPair dispBcastSynArr (.tcb dispPair) ∧
    ¬ Lookup.Dispatch dispRecListen dispPair dispBcastSynArr (.listen dispListen) ∧
    ¬ Lookup.Dispatch dispRecTcb dispPair dispBadSrcSynArr (.tcb dispPair) ∧
    ¬ Lookup.Dispatch dispRecListen dispPair dispBadSrcSynArr (.listen dispListen) ∧
    Lookup.Dispatch dispRecTcb dispPair dispBcastSynArr .ignored ∧
    Lookup.Dispatch dispRecListen dispPair dispBadSrcSynArr .ignored := by
  refine ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide),
    fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide),
    show Lookup.discardsIngress dispBcastSynArr = true by decide,
    show Lookup.discardsIngress dispBadSrcSynArr = true by decide⟩

/-! ### `CloseCause.toListenTimeout`: Passive/reopened SYN-RECEIVED R2 return -/

def t5PassiveSynRx : Rx := mkRx 10 1000 0 fSyn 0
def t5ActiveSynRx : Rx := { t5PassiveSynRx with d := { t5PassiveSynRx.d with activeOpen := true } }
def t5SynAckTx : Tx := mkTx 10 5000 1001 fSynAck
def t5ActiveSynTx : Tx := mkTx 5 5000 0 fSyn

def t5SynRecPre : List Event :=
  [.received t5PassiveSynRx, .sent t5SynAckTx]

def t5ActiveSynRecPre : List Event :=
  [.sent t5ActiveSynTx, .received t5ActiveSynRx, .sent t5SynAckTx]

def t5TrPos : List (Entry Unit) :=
  [.received t5PassiveSynRx rMore,
   .sent t5SynAckTx sMore,
   .timerExpired 200010,
   .wire (.closed 200010 .toListenTimeout)]

def t5TrNeg : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 5000)),
   .received t5PassiveSynRx rMore,
   .sent t5SynAckTx sMore,
   .timerExpired 6000,
   .wire (.closed 6000 .toListenTimeout)]

/-- **Positive:** Passive `SYN-RECEIVED` (`phase = .synReceived`,
`passiveOpen = true`) satisfies `CloseOk` for `.toListenTimeout`, and an R2
timer expiry at `t = 200_010` followed by `.closed 200_010 .toListenTimeout`
satisfies `TimeoutCloseOk`. -/
theorem h2_t5_toListenTimeout_passive_r2_pos :
    CloseOk agreed t5SynRecPre 200010 .toListenTimeout ∧
    TimeoutCloseOk ecfg agreed t5TrPos := by
  refine ⟨by decide +kernel, ?_⟩
  intro i t c hc hi
  have hlti : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · cases hi
  · cases hi
  · cases hi
  · cases hi
    left
    refine ⟨2, 200010, 5000, .elapsed 180000, by decide +kernel, rfl,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro _ f hf
    have htr : ordinaryRtoStallSince agreed (t5TrPos.take 3) 5000 = some 10 := by decide +kernel
    rw [htr] at hf; cases hf; omega

/-- **Negative:** Active (simultaneous-open) `SYN-RECEIVED` FAILS
`CloseOk` for `.toListenTimeout`, AND a user-timeout close (without an R2 timer
expiry) FAILS `TimeoutCloseOk` for `.toListenTimeout`. -/
theorem h2_t5_toListenTimeout_active_and_ut_neg :
    ¬ CloseOk agreed t5ActiveSynRecPre 200010 .toListenTimeout ∧
    ¬ TimeoutCloseOk ecfg agreed t5TrNeg := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  rcases h 4 6000 .toListenTimeout (Or.inr rfl) rfl with
    ⟨j, te, y, r2, hir, hj, _, heo, hr2, hreach, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · have hjlt : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> (try cases hj)
    have hy : y = 5000 := by
      have h5 : earliestRtoPosition agreed (t5TrNeg.take 4) = some 5000 := by decide +kernel
      rw [h5] at heo; exact (Option.some.inj heo).symm
    subst hy
    have hr : r2 = .elapsed 180000 := by
      have h6 : (thresholds ecfg agreed (t5TrNeg.take 4) 5000).2 = some (.elapsed 180000) := by
        decide +kernel
      rw [h6] at hr2; exact (Option.some.inj hr2).symm
    subst hr
    revert hreach; decide +kernel
  · cases hc
  · cases hc
  · cases hc
  · cases hc

/-! ### Active-TCB `.start` `ActionOk` (RFC 9293 §3.10.1 / §3.10.7.3) -/

def v21StartAckRx (act : RxAction) : Rx :=
  mkRx 10 100 50 fAck 0 (action := act)

def v21StartRstAckRx (act : RxAction) : Rx :=
  mkRx 10 100 50 (fAck + fRst) 0 (action := act)

def v21StartRstRx (act : RxAction) : Rx :=
  mkRx 10 100 50 fRst 0 (action := act)

def v21StartSynRx (act : RxAction) : Rx :=
  mkRx 10 100 0 fSyn 0 (action := act)

def v21StartBareRx (act : RxAction) : Rx :=
  mkRx 10 100 0 0 0 (action := act)

/-- **Positive:** In `.start` (active OPEN before initial SYN is emitted,
RFC 9293 §3.10.1/§3.10.7.3), ACK without RST replies with RST, RST (with or without
ACK) drops silently, SYN without ACK/RST processes, and bare segment drops silently. -/
theorem v21_start_action_pos :
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartAckRx .replyRst) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartRstAckRx .dropSilent) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartRstRx .dropSilent) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartSynRx .process) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartBareRx .dropSilent) := by
  decide +kernel

/-- **Negative:** In `.start`, processing an ACK, replying RST to
an RST+ACK, or processing a bare segment are all rejected by `ActionOk`. -/
theorem v21_start_action_neg :
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartAckRx .process) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartRstAckRx .replyRst) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (v21StartBareRx .process) := by
  decide +kernel

/-! ### `connRstOwe` (RFC 9293 §3.10.7.4 fifth check) -/

def v21OwedAckBad : Rx :=
  mkRx 20 1001 9999 fAck 0 (action := .replyRst)

def v21OwedPre : List Event :=
  [.received t5PassiveSynRx, .received v21OwedAckBad]

def v21MatchingRstTx : Tx :=
  mkTx 25 9999 0 fRst (window := 0)

def v21WrongRstTx : Tx :=
  mkTx 25 1234 0 fRst (window := 0)

/-- **Positive:** When `owedReplies = [.synAck, .rst o]`, a
matching RST (`RstFormOk o s`) is accepted by `SendRules`, removes `.rst o`
preserving `[.synAck]`, and the subsequent `<SYN,ACK>` drains `owedReplies` to `[]`. -/
theorem v21_owed_rst_out_of_order_pos :
    owedReplies agreed v21OwedPre = [.synAck, .rst v21OwedAckBad.seg] ∧
    SendRules net exWireConfig agreed v21OwedPre v21MatchingRstTx ∧
    owedReplies agreed (v21OwedPre ++ [.sent v21MatchingRstTx]) = [.synAck] ∧
    owedReplies agreed (v21OwedPre ++ [.sent v21MatchingRstTx, .sent t5SynAckTx]) = [] := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have h1 : v21MatchingRstTx.loc.held = fun _ => false := rfl
  have h2 : v21MatchingRstTx.seg.sackValues = [] := rfl
  have h3 : v21MatchingRstTx.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed v21OwedPre = [.synAck, .rst v21OwedAckBad.seg] := by decide +kernel
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals decide +kernel

/-- **Negative:** An RST whose sequence number does not match
any owed `.rst o` (and with `abortMayRst = false`) is rejected by `SendRules`. -/
theorem v21_owed_rst_unmatched_neg :
    ¬ SendRules net exWireConfig agreed v21OwedPre v21WrongRstTx := by
  intro h
  have h3 := h.2.2.1
  have h4 : owedReplies agreed v21OwedPre = [.synAck, .rst v21OwedAckBad.seg] := by decide +kernel
  rw [h4] at h3
  revert h3
  decide +kernel

/-! ### `ReplyOk (.ack n)` (RFC 1122 §4.2.3.2 / RFC 9293 §3.8.6.3) -/

def v21EstabPre : List Event :=
  [.sent (mkTx 0 5000 0 fSyn),
   .received (mkRx 10 1000 5001 fSynAck 0),
   .sent (mkTx 10 5001 1001 fAck)]

def v22RetransPre : List Event :=
  v21EstabPre ++
  [.sent (mkTx 20 5001 1001 (fAck + 8) (data := [65, 66, 67, 68]))]

def v21PiggyAckSeg : Segment :=
  mkSeg lp rp 5001 1001 (fAck + 8 + fFin) (window := 4096) (data := [65, 66])

def v22RetransAckSeg : Segment :=
  mkSeg lp rp 5001 1001 (fAck + 8) (window := 4096) (data := [65, 66, 67, 68])

def v22KeepAliveAckSeg : Segment :=
  mkSeg lp rp 5000 1001 fAck (window := 4096)

def v21StaleAckSeg : Segment :=
  mkSeg lp rp 5001 1000 (fAck + 8 + fFin) (window := 4096) (data := [65, 66])

def v22BareRstSeg : Segment :=
  mkSeg lp rp 5001 0 fRst (window := 0)

/-- **Positive:** `ReplyOk (.ack 1001)` accepts a piggybacked
data/PSH/FIN segment, a retransmission (`SEG.SEQ = SND.UNA < SND.NXT`), and a
keep-alive probe (`SEG.SEQ = SND.NXT - 1`), all carrying `ACK`, `ack ≥ 1001`,
and `SYN = RST = false`. -/
theorem v21_reply_ack_piggyback_pos :
    ReplyOk agreed v21EstabPre v21PiggyAckSeg (.ack 1001) ∧
    ReplyOk agreed v22RetransPre v22RetransAckSeg (.ack 1001) ∧
    ReplyOk agreed v21EstabPre v22KeepAliveAckSeg (.ack 1001) := by
  decide +kernel

/-- **Negative:** `ReplyOk (.ack 1001)` rejects stale `SEG.ACK < 1001`
and rejects a bare `<RST>`. -/
theorem v21_reply_ack_bad_seq_ack_neg :
    ¬ ReplyOk agreed v21EstabPre v21StaleAckSeg (.ack 1001) ∧
    ¬ ReplyOk agreed v21EstabPre v22BareRstSeg (.ack 1001) := by
  decide +kernel

/-- A retransmitted SYN-ACK at ISS can answer the owed ACK during
SYN-RECEIVED. The exception requires the original sequence number and
does not apply to an established connection. -/
theorem reply_ack_syn_received_retransmission :
    let syn := mkRx 1 1000 0 fSyn 0
    let synAck := mkTx 2 5000 1001 fSynAck
    let awaitingAck : List Event := [.received syn, .sent synAck]
    ReplyOk agreed awaitingAck synAck.seg (.ack 1001) ∧
    ¬ ReplyOk agreed awaitingAck (mkTx 3 5001 1001 fSynAck).seg (.ack 1001) ∧
    ¬ ReplyOk agreed v21EstabPre synAck.seg (.ack 1001) := by
  decide +kernel


end TcpProtoSpec.TcpAuditR3Witnesses
