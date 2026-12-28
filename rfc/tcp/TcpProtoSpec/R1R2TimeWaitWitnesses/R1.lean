import TcpProtoSpec.R1R2TimeWaitWitnesses.Helpers

namespace TcpProtoSpec.R1R2TimeWaitWitnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.Progress

/-! ## greater than R1 (RFC 9293 §3.8.3 (c)) -/

/-- The reading's thresholds (`tcpEndpointConfig`): R1 is three
retransmission timeouts for data and for a SYN, R2 three minutes. -/
def ecfgR : EndpointConfig where
  rto := rtoStd
  r1 := .timeouts 3
  r2 := some (.elapsed 180000)
  r1Syn := .timeouts 3
  r2Syn := some (.elapsed 180000)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000

/-- The effective R2 for each pair of units: in one unit, R1 plus one at the
least; an elapsed R2 after an R1 of `n` timeouts needs `n + 1` timeouts and
its time. A SYN keeps its three minutes. -/
theorem r2_above_r1_values :
    r2AboveR1 (.timeouts 3) (some (.elapsed 500)) = some (.timeoutsAndElapsed 4 500) ∧
    r2AboveR1 (.timeouts 3) (some (.elapsed 180000)) = some (.timeoutsAndElapsed 4 180000) ∧
    r2AboveR1 (.timeouts 3) (some (.timeouts 2)) = some (.timeouts 4) ∧
    r2AboveR1 (.timeouts 3) (some (.timeouts 9)) = some (.timeouts 9) ∧
    r2AboveR1 (.count 4) (some (.count 2)) = some (.count 5) ∧
    r2AboveR1 (.elapsed 3000) (some (.elapsed 500)) = some (.elapsed 3001) ∧
    r2AboveR1 (.timeouts 3) none = none ∧
    -- Every other pair of units: R2 passes R1 in R1's own units.
    r2AboveR1 (.elapsed 3000) (some (.timeouts 2)) = some (.timeoutsAndElapsed 2 3001) ∧
    r2AboveR1 (.timeouts 3) (some (.timeoutsAndElapsed 2 500)) =
      some (.timeoutsAndElapsed 4 500) ∧
    r2AboveR1 (.elapsed 3000) (some (.timeoutsAndElapsed 5 500)) =
      some (.timeoutsAndElapsed 5 3001) ∧
    r2AboveR1 (.timeoutsAndElapsed 3 3000) (some (.timeouts 1)) =
      some (.timeoutsAndElapsed 4 3001) ∧
    r2AboveR1 (.timeoutsAndElapsed 3 3000) (some (.elapsed 500)) =
      some (.timeoutsAndElapsed 4 3001) ∧
    r2AboveR1 (.timeoutsAndElapsed 3 3000) (some (.timeoutsAndElapsed 9 500)) =
      some (.timeoutsAndElapsed 9 3001) ∧
    r2AboveR1 (.timeouts 3) (some (.count 1)) = some (.both (.count 1) (.timeouts 4)) ∧
    r2AboveR1 (.count 4) (some (.elapsed 500)) = some (.both (.elapsed 500) (.count 5)) ∧
    r2AboveR1 (.count 4) (some (.timeouts 2)) = some (.both (.timeouts 2) (.count 5)) ∧
    r2AboveR1 (.elapsed 3000) (some (.count 1)) = some (.both (.count 1) (.elapsed 3001)) ∧
    r2AboveR1 (.timeoutsAndElapsed 3 3000) (some (.count 1)) =
      some (.both (.count 1) (.timeoutsAndElapsed 4 3001)) := by
  decide

/-- **Positive, every pair of units.** Whenever the effective R2 is reached,
the user's R2 is reached and R1 has been passed in its own units (`r1Past`):
R2 is greater than R1 (RFC 9293 §3.8.3 (c)) for every R1 and R2. -/
theorem r2AboveR1_past_r1 (a : Agreed) (tr : List (Entry Unit)) (y : UInt32) (now : Nat)
    (r1 r2 e : Threshold) (h : r2AboveR1 r1 (some r2) = some e)
    (hr : reached a tr y now e = true) :
    reached a tr y now r2 = true ∧ reached a tr y now (r1Past r1) = true :=
  reached_of_r2AboveR1 h hr

/-- One octet of data at 1001, sent at `t`. -/
def rData (t : Nat) : Tx := mkTx t 1001 5001 fAck [0x41]

/-- The handshake, the user's R2 of 500 ms, one data octet at 100, and
three timeouts (1100, 3100, 7100) with the data sent again at the first two:
the stall `audit2_row14` describes, with the RTO doubling from one second. -/
def r2Base : List (Entry Unit) :=
  [.sent openSyn sMore,                           -- 0
   .received peerSynAck rMore,                    -- 1
   .sent synAckAck sMore,                         -- 2
   .user 12 (.setR2 (some (.elapsed 500))),       -- 3
   .sent (rData 100) sMore,                       -- 4
   .timerExpired 1100,                            -- 5
   .sent (rData 1100) sMore,                      -- 6
   .timerExpired 3100,                            -- 7
   .sent (rData 3100) sMore,                      -- 8
   .timerExpired 7100]                            -- 9

/-- The same stall with R2 left at its default, three minutes. -/
def r2LongBase : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore, .user 12 .status,
   .sent (rData 100) sMore, .timerExpired 1100, .sent (rData 1100) sMore, .timerExpired 3100,
   .sent (rData 3100) sMore, .timerExpired 7100]

/-- The connection closed at the third timeout, R2 (500 ms)
reached at the same timeout as R1. -/
def row14Tr : List (Entry Unit) := r2Base ++ [.wire (.closed 7100 .timeout)]

/-- The connection closed at the first timeout, with no
retransmission and no negative advice. -/
def item3Tr : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
   .user 12 (.setR2 (some (.elapsed 500))), .sent (rData 100) sMore, .timerExpired 1100,
   .wire (.closed 1100 .timeout)]

/-- R2 shorter than the time R1 takes: negative advice and the report at R1
(the third timeout), the third retransmission, and the close at the fourth
timeout. -/
def r2PosTr : List (Entry Unit) :=
  r2Base ++
  [.negativeAdvice 7100,                          -- 10
   .report 7100 .excessiveRetransmission,         -- 11
   .sent (rData 7100) sMore,                      -- 12
   .timerExpired 15100,                           -- 13
   .wire (.closed 15100 .timeout)]                -- 14

/-- R2 reached at the fourth timeout, and the data sent again instead of the
connection closed. -/
def r2NoCloseTr : List (Entry Unit) :=
  r2Base ++
  [.negativeAdvice 7100, .report 7100 .excessiveRetransmission, .sent (rData 7100) sMore,
   .timerExpired 15100, .sent (rData 15100) sMore]

/-- The fourth timeout with R2 at three minutes: the close comes too early. -/
def r2LongTr : List (Entry Unit) :=
  r2LongBase ++
  [.negativeAdvice 7100, .report 7100 .excessiveRetransmission,
   .sent (rData 7100) sMore, .timerExpired 15100, .wire (.closed 15100 .timeout)]

/-- A close for a timeout at index `i` with no justification: no expiry in
the response reaches R2, no user timeout is set, and data is outstanding. -/
private theorem no_timeout_close (tr : List (Entry Unit)) (i t : Nat)
    (hi : tr[i]? = some (.wire (.closed t .timeout)))
    (hexp : ∀ j te y r2, inResponse tr j i = true → tr[j]? = some (.timerExpired te) →
      earliestRtoPosition agreed (tr.take (j + 1)) = some y →
      (thresholds ecfgR agreed (tr.take (j + 1)) y).2 = some r2 →
      reached agreed (tr.take (j + 1)) y te r2 = false)
    (hut : userTimeoutNow (tr.take i) = none)
    (hout : earliestOutstanding agreed (proj (tr.take i)) ≠ none)
    (hprobe : noProbeTimeouts agreed tr = true) :
    ¬ TimeoutCloseOk ecfgR agreed tr := by
  intro h
  rcases h i t .timeout (Or.inl rfl) hi with
    ⟨j, te, y, r2, hres, hj, -, hy, hth, hre, -⟩ | ⟨-, j, te, r2, -, hj, -⟩ |
    ⟨-, -, ms, y, f, hms, -⟩ | ⟨-, -, -, ms, f, hms, -⟩ | ⟨-, hnone, -⟩
  · rw [hexp j te y r2 hres hj hy hth] at hre
    cases hre
  · exact (noProbeTimeouts_absurd hprobe hj).elim
  · rw [hut] at hms
    cases hms
  · rw [hut] at hms
    cases hms
  · exact hout hnone

/-- **Negative.** R2 = 500 ms, R1 = three timeouts: closing at
the third timeout (7100), where R1 is reached, makes R2 equal to R1 and skips
the negative advice R1 owes. `r2AboveR1` gives R2 = four timeouts and 500 ms,
so the close is not justified. -/
theorem audit2_row14_r2_500ms_closes_at_third_timeout_rejected :
    ¬ TimeoutCloseOk ecfgR agreed row14Tr := by
  refine no_timeout_close row14Tr 10 7100 rfl ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro j te y r2 hres hj hy hth
  have hj10 := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 by
    omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [row14Tr, r2Base, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.timerExpired.injEq] at hj) <;> (try cases hj)
  all_goals
    obtain rfl : y = 1001 := Option.some.inj (hy.symm.trans (by decide +kernel))
    obtain rfl : r2 = .timeoutsAndElapsed 4 500 := Option.some.inj (hth.symm.trans (by decide +kernel))
    decide +kernel

/-- **Negative.** R2 = 500 ms: closing at the first timeout
(1100), with no retransmission, no negative advice and no report, is not
justified. -/
theorem audit1_item3_r2_500ms_no_retransmission_rejected :
    ¬ TimeoutCloseOk ecfgR agreed item3Tr := by
  refine no_timeout_close item3Tr 6 1100 rfl ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro j te y r2 hres hj hy hth
  have hj6 := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [item3Tr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.timerExpired.injEq] at hj; try cases hj)
  all_goals
    obtain rfl : y = 1001 := Option.some.inj (hy.symm.trans (by decide +kernel))
    obtain rfl : r2 = .timeoutsAndElapsed 4 500 := Option.some.inj (hth.symm.trans (by decide +kernel))
    decide +kernel

/-- **Negative.** R2 at three minutes: four timeouts have occurred by 15100
but the R2 time has not passed, so the close at the fourth timeout is not
justified. -/
theorem r2_time_not_passed_close_at_fourth_timeout_rejected :
    ¬ TimeoutCloseOk ecfgR agreed r2LongTr := by
  refine no_timeout_close r2LongTr 14 15100 rfl ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro j te y r2 hres hj hy hth
  have hj14 := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [r2LongTr, r2LongBase, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.timerExpired.injEq] at hj) <;> (try cases hj)
  all_goals
    obtain rfl : y = 1001 := Option.some.inj (hy.symm.trans (by decide +kernel))
    obtain rfl : r2 = .timeoutsAndElapsed 4 180000 := Option.some.inj (hth.symm.trans (by decide +kernel))
    decide +kernel

/-- **Positive.** R2 = 500 ms, shorter than R1's time: the close at the fourth
timeout (15100) is justified by R2, reached there and not before. -/
theorem r2_500ms_closes_at_fourth_timeout_allowed :
    TimeoutCloseOk ecfgR agreed r2PosTr := by
  intro i t c hc hi
  have hlt : i < 15 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [r2PosTr, r2Base, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.wire.injEq, Event.closed.injEq] at hi; try obtain ⟨rfl, rfl⟩ := hi)
  refine Or.inl ⟨13, 15100, 1001, .timeoutsAndElapsed 4 500, inResponse_next _ 13, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd h (by decide +kernel)⟩

/-- **Positive.** R2 = 500 ms: R2 holds of the whole stall. No transmission
happens once R2 is reached, the timeouts before the fourth do not reach it,
and the fourth is answered by the close. -/
theorem r2_500ms_fourth_timeout_r2_ok :
    R2Ok ecfgR agreed r2PosTr := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z n hz _ y hoz _ _ r2 hth
    have hlt : j < 15 := (List.getElem?_eq_some_iff.1 hz).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [r2PosTr, r2Base, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hz) <;> (try obtain ⟨rfl, rfl⟩ := hz)
    · obtain rfl : y = 1000 := (occupies_one (by decide +kernel) hoz).trans rfl
      obtain rfl : r2 = .timeoutsAndElapsed 4 180000 :=
        Option.some.inj (hth.symm.trans (by decide +kernel))
      exact Or.inl (by decide +kernel)
    · exact (occupies_none (by decide +kernel) hoz).elim
    all_goals
      obtain rfl : y = 1001 := (occupies_one (by decide +kernel) hoz).trans rfl
      obtain rfl : r2 = .timeoutsAndElapsed 4 500 :=
        Option.some.inj (hth.symm.trans (by decide +kernel))
      exact Or.inl (by decide +kernel)
  · intro i t hi hlen y hy r2 hth hre _
    have hlt : i < 15 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [r2PosTr, r2Base, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.timerExpired.injEq] at hi) <;> (try cases hi)
    all_goals
      first
      | exact ⟨14, 15100, inResponse_next _ 13, Or.inl rfl⟩
      | (obtain rfl : y = 1001 := Option.some.inj (hy.symm.trans (by decide +kernel))
         obtain rfl : r2 = .timeoutsAndElapsed 4 500 :=
           Option.some.inj (hth.symm.trans (by decide +kernel))
         exact absurd hre (by decide +kernel))
  · refine ⟨?_, ⟨fun _ _ _ sent probe => (by
        rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
      fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩⟩
    have none : (prefixes r2PosTr).all (fun pe => match pe.2 with
        | .sent x _ => !retryAckForm agreed (proj pe.1) x.seg (owedReplies agreed (proj pe.1))
        | _ => true) = true := by decide +kernel
    intro pe member
    have each := List.all_eq_true.mp none pe member
    split
    · rename_i x _ event
      rw [event] at each
      intro form
      simp [form] at each
    · trivial

/-- **Positive.** R2 = 500 ms: R1 is reached at the third timeout, and the
third retransmission is preceded by negative advice and by the report of the
delivery problem (RFC 9293 §3.8.3 (b), (e)). -/
theorem r2_500ms_advice_before_close :
    R1Ok ecfgR agreed r2PosTr := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y hij hx hz hsx hox hsz hoz _ hreach _ hmid
  have hltj : j < 15 := (List.getElem?_eq_some_iff.1 hz).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (exfalso; omega)) <;>
    (simp only [r2PosTr, r2Base, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hz) <;> (try obtain ⟨rfl, rfl⟩ := hz)
  · exact (occupies_none (by decide +kernel) hoz).elim
  · obtain rfl : y = 1001 := (occupies_one (by decide +kernel) hoz).trans rfl
    exact absurd hreach (by decide +kernel)
  · obtain rfl : y = 1001 := (occupies_one (by decide +kernel) hoz).trans rfl
    exact absurd hreach (by decide +kernel)
  · obtain rfl : y = 1001 := (occupies_one (by decide +kernel) hoz).trans rfl
    exact absurd hreach (by decide +kernel)
  · obtain rfl : y = 1001 := (occupies_one (by decide +kernel) hoz).trans rfl
    have hi8 : i = 8 := by
      have hlti : i < 12 := hij
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 ∨ i = 11 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [r2PosTr, r2Base, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hx) <;> (try obtain ⟨rfl, rfl⟩ := hx)
      · exact absurd hox (by decide +kernel)
      · exact absurd hox (by decide +kernel)
      · exact absurd (hmid 8 (by omega) (by omega) (rData 3100) sMore rfl (by decide +kernel))
          (by decide +kernel)
      · exact absurd (hmid 8 (by omega) (by omega) (rData 3100) sMore rfl (by decide +kernel))
          (by decide +kernel)
      · rfl
    subst hi8
    refine ⟨⟨10, 7100, by omega, by omega, rfl⟩, fun _ _ _ _ _ _ => ⟨11, 7100, ?_, by decide +kernel, rfl⟩⟩
    refine Or.inl ⟨by omega, fun l hl1 hl2 => ?_, fun l r mr hl1 hl2 hr => ?_⟩
    · rcases (show l = 11 ∨ l = 12 by omega) with rfl | rfl <;> decide +kernel
    · rcases (show l = 11 by omega) with rfl; cases hr

/-- **Negative.** R2 reached at the fourth timeout: sending the data again
instead of closing violates R2. -/
theorem r2_reached_no_close_rejected : ¬ R2Ok ecfgR agreed r2NoCloseTr := by
  intro h
  obtain ⟨k, t', hres, hk⟩ := h.2.1 13 15100 rfl (by decide) 1001 (by decide +kernel)
    (.timeoutsAndElapsed 4 500) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := lt_of_inResponse hres
  have hk15 : k < 15 := by
    rcases hk with hk | ⟨-, hk⟩ <;> exact (List.getElem?_eq_some_iff.1 hk).1
  obtain rfl : k = 14 := by omega
  rcases hk with hk | ⟨-, hk⟩ <;> cases hk

/-- R1 three retransmission timeouts, the user's R2
one transmission, the connection closed at the first timeout. -/
def row11ColdTr : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
   .user 12 (.setR2 (some (.count 1))), .sent (rData 100) sMore, .timerExpired 1100,
   .wire (.closed 1100 .timeout)]

/-- **Negative.** With R1 three timeouts and R2 set to one
transmission, R2 was reached before R1. The effective R2 is now both one
transmission and four timeouts, so the close at the first timeout is not
justified. -/
theorem coldaudit_row11_count_r2_before_r1_rejected :
    ¬ TimeoutCloseOk ecfgR agreed row11ColdTr := by
  refine no_timeout_close row11ColdTr 6 1100 rfl ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro j te y r2 hres hj hy hth
  have hj6 := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [row11ColdTr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      reduceCtorEq, Entry.timerExpired.injEq] at hj; try cases hj)
  all_goals
    obtain rfl : y = 1001 := Option.some.inj (hy.symm.trans (by decide +kernel))
    obtain rfl : r2 = .both (.count 1) (.timeouts 4) :=
      Option.some.inj (hth.symm.trans (by decide +kernel))
    decide +kernel

/-- A retransmission held behind failed address resolution still accrues
its timeouts: three expiries with nothing sent after the first send reach
R1. A deferred resend that is prepared twice after one expiry counts once. -/
theorem held_resend_timeouts_accrue :
    let held : List (Entry Unit) := r2Base.take 5 ++
      [.timerExpired 1100, .timerExpired 3100, .timerExpired 7100]
    let twice : List (Entry Unit) := r2Base.take 5 ++
      [.timerExpired 1100, .sent (rData 1100) sMore, .sent (rData 1150) sMore]
    retransmissionTimeouts agreed held 1001 = 3 ∧
      reached agreed held 1001 7100 (.timeouts 3) = true ∧
      retransmissionTimeouts agreed twice 1001 = 1 := by
  decide +kernel

/-- Handing off the first SYN starts its retry clock even when the lower layer
defers delivery. The elapsed SYN limit is tested at each due expiry. -/
theorem deferred_syn_counts_until_elapsed_r2 :
    let cfg : EndpointConfig :=
      { ecfgR with rto := { ecfgR.rto with cap := some 60000 }, r2 := some (.elapsed 500) }
    let waiting : List (Entry Unit) := [.lowerDeferred 1000 1000 true]
    let throughR1 := waiting ++ [.timerExpired 2000, .timerExpired 4000, .timerExpired 8000]
    let beforeR2 := throughR1 ++ [.timerExpired 16000, .timerExpired 32000,
      .timerExpired 64000, .timerExpired 124000]
    proj beforeR2 = [] ∧ earliestOutstanding agreed (proj beforeR2) = none ∧
      earliestRtoPosition agreed beforeR2 = some 1000 ∧
      ordinaryRtoStallSince agreed beforeR2 1000 = some 1000 ∧
      (rtoAfter cfg.rto agreed beforeR2).rto = 60000 ∧
      thresholds cfg agreed beforeR2 1000 = (.timeouts 3, some (.timeoutsAndElapsed 4 180000)) ∧
      retransmissionTimeouts agreed throughR1 1000 = 3 ∧
      r2ReachedAtTimeout agreed throughR1 1000 16000 (.timeoutsAndElapsed 4 180000) = false ∧
      r2ReachedAtTimeout agreed beforeR2 1000 184000 (.timeoutsAndElapsed 4 180000) = true := by
  decide +kernel

/-- The first physical send preserves the previous timeout count. The
stream clock begins with that physical send. -/
theorem first_wire_syn_preserves_deferred_retry :
    let waiting : List (Entry Unit) := [.lowerDeferred 1000 1000 true, .timerExpired 2000]
    let sent := waiting ++ [.sent (mkTx 2000 1000 0 fSyn) sMore]
    retransmissionTimeouts agreed sent 1000 = 1 ∧
      ordinaryRtoStallSince agreed sent 1000 = some 1000 ∧
      stalledSince agreed sent 1000 = some 2000 ∧
      retransmissionTimeouts agreed ([.timerExpired 2000] : List (Entry Unit)) 1000 = 0 := by
  decide +kernel

private def deferredSynClose (t : Nat) : List (Entry Unit) :=
  [.lowerDeferred 1000 1000 true, .timerExpired 2000,
   .sent (mkTx 3000 1000 0 fSyn) sMore, .timerExpired 4000, .timerExpired 8000,
   .timerExpired t, .wire (.closed t .timeout)]

/-- Two seconds between lower-layer handoff and the physical SYN leave the
SYN R2 boundary at three minutes from the handoff. -/
theorem deferred_syn_r2_at_handoff_minimum :
    TimeoutCloseOk ecfgR agreed (deferredSynClose 181000) ∧
      ordinaryRtoStallSince agreed ((deferredSynClose 181000).take 6) 1000 = some 1000 ∧
      stalledSince agreed ((deferredSynClose 181000).take 6) 1000 = some 3000 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro i t cause timeout close
  have inside : i < 7 := (List.getElem?_eq_some_iff.mp close).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [deferredSynClose, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      reduceCtorEq, Entry.wire.injEq, Event.closed.injEq] at close
  obtain ⟨rfl, rfl⟩ := close
  refine Or.inl ⟨5, 181000, 1000, .timeoutsAndElapsed 4 180000, inResponse_next _ 5, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro _ first handoff
  obtain rfl : first = 1000 := Option.some.inj (handoff.symm.trans (by decide +kernel))
  decide +kernel

/-- A close one millisecond before the handoff age reaches the SYN minimum
fails even with four counted expiries. -/
theorem deferred_syn_r2_before_handoff_minimum_rejected :
    ¬ TimeoutCloseOk ecfgR agreed (deferredSynClose 180999) := by
  refine no_timeout_close _ 6 180999 rfl ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro j t y r2 response expired oldest threshold
  have earlier := lt_of_inResponse response
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [deferredSynClose, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      reduceCtorEq, Entry.timerExpired.injEq] at expired
  all_goals
    subst t
    obtain rfl : y = 1000 := Option.some.inj (oldest.symm.trans (by decide +kernel))
    obtain rfl : r2 = .timeoutsAndElapsed 4 180000 :=
      Option.some.inj (threshold.symm.trans (by decide +kernel))
    decide +kernel

private def lateSynRetried : List (Entry Unit) :=
  [.lowerDeferred 1000 1000 true, .timerExpired 2000, .timerExpired 4000,
   .timerExpired 8000, .negativeAdvice 8000, .report 8000 .excessiveRetransmission,
   .sent (mkTx 10000 1000 0 fSyn) sMore, .timerExpired 18000, .negativeAdvice 18000,
   .sent (mkTx 18000 1000 0 fSyn) sMore]

/-- The report went to the application before the first physical SYN, during
the same handoff stall counted by the subsequent physical retry. -/
theorem deferred_syn_r1_report_survives_first_wire_send :
    R1Ok ecfgR agreed lateSynRetried := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  have sendIndex : ∀ i x m, lateSynRetried[i]? = some (.sent x m) → i = 6 ∨ i = 9 := by
    intro i x m seen
    have inside : i < 10 := (List.getElem?_eq_some_iff.mp seen).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [lateSynRetried, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at seen
    · exact Or.inl rfl
    · exact Or.inr rfl
  intro i j x m z n y order first retry _ occupiesSyn _ _ _ _ _ _
  obtain rfl | rfl := sendIndex i x m first <;> obtain rfl | rfl := sendIndex j z n retry <;>
    try omega
  cases first
  cases retry
  obtain rfl : y = 1000 := (occupies_one (by decide +kernel) occupiesSyn).trans rfl
  refine ⟨⟨8, 18000, by decide, by decide, rfl⟩, fun _ _ _ _ _ _ => ?_⟩
  refine ⟨5, 8000, Or.inr ⟨by decide, ⟨⟨1000, 1000, true, none⟩, rfl,
    rfl, ?_⟩, ?_⟩, by decide +kernel, rfl⟩
  · intro i first last
    rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro i rx m first last received
    rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl <;> cases received

private def dataRetryAfterSynAck : List (Entry Unit) :=
  lateSynRetried.take 7 ++
    [.received { peerSynAck with t := 11000 } rMore,
     .sent { synAckAck with t := 11001 } sMore, .sent (rData 12000) sMore,
     .timerExpired 13000, .timerExpired 15000, .timerExpired 19000,
     .negativeAdvice 19000, .sent (rData 19000) sMore]

/-- Once the first SYN is acknowledged, its report cannot discharge R1 for
a later independent data stall. -/
theorem deferred_syn_r1_report_does_not_cover_new_data_stall :
    ¬ R1Ok ecfgR agreed dataRetryAfterSynAck := by
  intro good
  obtain ⟨_, explained⟩ := good.1 9 14 (rData 12000) sMore (rData 19000) sMore 1001
    (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by
      intro i early late x m sent
      rcases (show i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega) with
        rfl | rfl | rfl | rfl <;> cases sent)
  obtain ⟨k, tr, same, _, report⟩ := explained 12 19000
    (Or.inl ⟨by decide, fun l early late => by
        rcases (show l = 12 ∨ l = 13 ∨ l = 14 by omega) with rfl | rfl | rfl <;> decide +kernel,
      fun l rx m early late received => by
        rcases (show l = 12 ∨ l = 13 by omega) with rfl | rfl <;> cases received⟩)
    rfl (by decide +kernel) (by decide +kernel)
  have less : k < 14 := same.elim (·.1) (·.1)
  have reportIndex : k = 5 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dataRetryAfterSynAck, lateSynRetried, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq, Entry.report.injEq] at report
    rfl
  subst k
  rcases same with physical | deferred
  · have noFlight : outstanding (sndState agreed (proj (dataRetryAfterSynAck.take 5))) 1001 =
        false := by decide +kernel
    have flight := (physical.2.1 5 (by decide) (by decide)).1
    rw [noFlight] at flight
    cases flight
  · obtain ⟨origin, read, seq, _⟩ := deferred.2.1
    have marker : deferredRtoOrigin agreed (dataRetryAfterSynAck.take 5) =
        some ⟨1000, 1000, true, none⟩ := rfl
    rw [marker] at read
    obtain rfl := Option.some.inj read
    exact (by decide : (1000 : UInt32) ≠ 1001) seq

private def deferredDataWithEce : List (Entry Unit) :=
  [.sent ecnSyn sMore, .received ecnSynAck rMore, .sent ecnAck sMore,
   .user 12 (.setR2 (some (.elapsed 500))),
   .sent (mkTx 100 1001 5001 fAck (data := [1]) (ect := true)) sMore,
   .received (mkRx 110 5001 1002 fAck 5001) rMore,
   .congestion 110 { cwnd := 1460, ssthresh := 1460, smss := 1460 },
   .lowerDeferred 1000 1002 false,
   .received (mkRx 1001 5001 1002 fAckEce 5001) rMore]

private def deferredDataEceExpiries : List (Entry Unit) :=
  deferredDataWithEce ++ [.timerExpired 2001, .timerExpired 4001, .timerExpired 8001,
    .negativeAdvice 8001, .report 8001 .excessiveRetransmission, .timerExpired 16001]

/-- Releasing the ECE hold at the retry deadline leaves the first handoff
live, preserves its original clock and counts the due retransmission timer. -/
theorem deferred_data_ecn_hold_release_keeps_retry :
    earliestOutstanding agreed (proj deferredDataWithEce) = none ∧
      earliestRtoPosition agreed (deferredDataWithEce ++ [.timerExpired 2001]) = some 1002 ∧
      ordinaryRtoStallSince agreed (deferredDataWithEce ++ [.timerExpired 2001]) 1002 =
        some 1000 ∧
      retransmissionTimeouts agreed (deferredDataWithEce ++ [.timerExpired 2001]) 1002 = 1 := by
  decide +kernel

/-- Four expiries after the handed-off data justify the R2 close even if the
data has never made it onto the wire. -/
theorem deferred_data_ecn_hold_r2_close_allowed :
    TimeoutCloseOk ecfgR agreed (deferredDataEceExpiries ++ [.wire (.closed 16001 .timeout)]) := by
  intro i t cause _ closed
  have terminal : i = deferredDataEceExpiries.length := by
    by_cases prior : i < deferredDataEceExpiries.length
    · rw [List.getElem?_append_left prior] at closed
      have selected := List.mem_of_getElem? closed
      simp [deferredDataEceExpiries, deferredDataWithEce] at selected
    · have available := (List.getElem?_eq_some_iff.mp closed).1
      rw [List.length_append, List.length_singleton] at available
      omega
  subst i
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at closed
  change some (Entry.wire (.closed 16001 .timeout)) = some (.wire (.closed t cause)) at closed
  cases closed
  exact Or.inl ⟨14, 16001, 1002, .timeoutsAndElapsed 4 500, inResponse_next _ 14, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd h (by decide +kernel)⟩

/-- ECE does not forgive the fourth due retry. Continuing without the R2
close fails the trace rule even though no segment was physically sent. -/
theorem deferred_data_ecn_hold_no_r2_close_rejected :
    ¬ R2Ok ecfgR agreed (deferredDataEceExpiries ++ [.negativeAdvice 16001]) := by
  intro valid
  obtain ⟨k, t, response, close⟩ := valid.2.1 14 16001 rfl (by decide) 1002
    (by decide +kernel) (.timeoutsAndElapsed 4 500) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have later := lt_of_inResponse response
  have selected : k < 16 := by
    rcases close with closed | ⟨_, closed⟩ <;>
      exact (List.getElem?_eq_some_iff.mp closed).1
  obtain rfl : k = 15 := by omega
  rcases close with closed | ⟨_, closed⟩ <;> cases closed

/-- A retransmission timeout while the stall's first segment (SND.UNA = 1002) is held by the
layer below counts that segment as transmitted (RFC 6582 section 3.2 step 4): NewReno's
`recover` end moves to one past its first position, so no fast retransmit or SACK recovery
starts until SND.UNA passes it. Before the expiry no end stands (the ACK of 1002 passed the
SYN's). -/
theorem held_expiry_moves_newreno_end :
    newRenoRecoveryEnd agreed deferredDataWithEce = none ∧
    newRenoRecoveryEnd agreed (deferredDataWithEce ++ [.timerExpired 2001]) = some 1003 := by
  decide +kernel


end TcpProtoSpec.R1R2TimeWaitWitnesses
