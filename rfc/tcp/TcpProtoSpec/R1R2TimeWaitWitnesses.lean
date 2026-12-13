import TcpProtoSpec.TcpAuditR3Witnesses
import TcpProtoSpec.Progress

/-!
# R1/R2 and TIME-WAIT reopen witnesses

Positive and negative witnesses for two rules.

* R2 greater than R1 (RFC 9293 §3.8.3 (c)): with R1 three retransmission
  timeouts and an elapsed R2, the connection closes by R2 only once both the
  R2 time has passed and at least four timeouts have occurred
  (`r2AboveR1`), so the negative advice owed at R1 comes first.
* TIME-WAIT reopen (RFC 6191 §2): "TCP Timestamps would be enabled for the
  new incarnation" is what the new incarnation's <SYN,ACK> shows
  (`ReopenTsForNewOk`); a listener's <SYN,ACK> follows its setting
  (`TimestampOfferOk`); every branch of the algorithm honors or silently drops
  as RFC 6191 §2 says (`rfc6191Honor`, `TimeWaitReuseOk`).
-/

namespace TcpProtoSpec.R1R2TimeWaitWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.Progress

/-! ## Helpers -/

private theorem inRange32_some' {lo : UInt32} {n : Nat} {y : UInt32}
    (h : inRange32 lo n y = true) : ∃ k < n, y = lo + UInt32.ofNat k := by
  unfold inRange32 at h
  rw [Option.any_eq_true] at h
  obtain ⟨d, hd, hlt⟩ := h
  refine ⟨d, of_decide_eq_true hlt, ?_⟩
  unfold SerialArithmetic.distance at hd
  split at hd
  · cases hd
    have hlo : lo.toNat < 4294967296 := lo.toNat_lt
    have hy : y.toNat < 4294967296 := y.toNat_lt
    have hm : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := rfl
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
    rw [h2]
    omega
  · cases hd

/-- A segment of one octet at `lo` occupies `lo` only. -/
private theorem occupies_one {s : Segment} {y : UInt32} (hlen : s.segLen = 1)
    (h : occupies s y = true) : y = s.header.seq := by
  obtain ⟨k, hk, rfl⟩ := inRange32_some' h
  obtain rfl : k = 0 := by omega
  simp

/-- A segment that occupies no sequence space occupies nothing. -/
private theorem occupies_none {s : Segment} {y : UInt32} (hlen : s.segLen = 0)
    (h : occupies s y = true) : False := by
  obtain ⟨k, hk, -⟩ := inRange32_some' h
  omega

private theorem prefixesAux_snoc {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

private theorem mem_prefixes_snoc {α : Type} (l : List α) (e : α) :
    (l, e) ∈ prefixes (l ++ [e]) := by
  simp [prefixes, prefixesAux_snoc]

/-- The protocol rules of the last segment received in a correct log: a
segment taken with any action but a silent drop meets `ActionOk`. -/
private theorem actionOk_of_validTrace_mem {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr p : List Event} {x : Rx}
    (h : ValidTrace cfgOf secret net tolPpm a tr) (hmem : (p, .received x) ∈ withPrefix tr)
    (hact : x.d.action ≠ .dropSilent) : ActionOk net (cfgOf secret) a p x := by
  have hev := h.2.2.2.2.2.2.2.2.2.2.2 (p, .received x) hmem
  have hrecv : RecvOk net (cfgOf secret) a p x := hev.2.2.2.2.2.2
  have hif := hrecv.2.2.2.2.2.2.2.1
  split at hif
  · exact absurd hif hact
  · exact hif

private theorem actionOk_of_validTrace_last {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (h : ValidTrace cfgOf secret net tolPpm a (p ++ [.received x]))
    (hact : x.d.action ≠ .dropSilent) : ActionOk net (cfgOf secret) a p x :=
  actionOk_of_validTrace_mem h (by rw [withPrefix_append]; simp) hact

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
    (hout : earliestOutstanding agreed (proj (tr.take i)) ≠ none) :
    ¬ TimeoutCloseOk ecfgR agreed tr := by
  intro h
  rcases h i t .timeout (Or.inl rfl) hi with
    ⟨j, te, y, r2, hres, hj, -, hy, hth, hre, -⟩ | ⟨-, -, ms, y, f, hms, -⟩ | ⟨-, hnone, -⟩
  · rw [hexp j te y r2 hres hj hy hth] at hre
    cases hre
  · rw [hut] at hms
    cases hms
  · exact hout hnone

/-- **Negative.** R2 = 500 ms, R1 = three timeouts: closing at
the third timeout (7100), where R1 is reached, makes R2 equal to R1 and skips
the negative advice R1 owes. `r2AboveR1` gives R2 = four timeouts and 500 ms,
so the close is not justified. -/
theorem audit2_row14_r2_500ms_closes_at_third_timeout_rejected :
    ¬ TimeoutCloseOk ecfgR agreed row14Tr := by
  refine no_timeout_close row14Tr 10 7100 rfl ?_ (by decide +kernel) (by decide +kernel)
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
  refine no_timeout_close item3Tr 6 1100 rfl ?_ (by decide +kernel) (by decide +kernel)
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
  refine no_timeout_close r2LongTr 14 15100 rfl ?_ (by decide +kernel) (by decide +kernel)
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
  · have none : (prefixes r2PosTr).all (fun pe => match pe.2 with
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
  refine no_timeout_close row11ColdTr 6 1100 rfl ?_ (by decide +kernel) (by decide +kernel)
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
  refine no_timeout_close _ 6 180999 rfl ?_ (by decide +kernel) (by decide +kernel)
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
  obtain ⟨_, explained⟩ := good 9 14 (rData 12000) sMore (rData 19000) sMore 1001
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

/-! ## TIME-WAIT reopen (RFC 6191 §2) -/

/-- An endpoint that implements RFC 6191, as the reading's does. -/
def cfg6191 : LocalConfig := { exWireConfig with rfc6191 := true }

/-- A <SYN> in TIME-WAIT at `seq`, with TSval `ts` when given, MSS `mss`,
taken with `act`. -/
def twSyn (seq : UInt32) (ts : Option UInt32) (act : RxAction) (mss : UInt16 := 536) : Rx :=
  mkRx 40 seq 0 fSyn 5002
    (opts := [.mss mss] ++ (match ts with | some v => [.timestamps v 0] | none => []))
    (action := act) (inWindow := false) (tsVal := ts)

private def withTimestampOffer (x : Rx) (offer : Bool) : Rx :=
  { x with d := { x.d with timestampOffer := offer } }

/-- The new incarnation's <SYN,ACK>, with Timestamps when `ts`. -/
def twSynAck (ts : Bool) : Tx :=
  mkTx 41 7000 4001 fSynAck (opts := [.mss 1460] ++ (if ts then [.timestamps 41 7] else []))

/-- The new incarnation's log starts with the SYN, processed, and its first
<SYN,ACK>. When that <SYN,ACK> carries no Timestamps option, the new
incarnation does not use Timestamps (`AgreedOk`, RFC 7323 §3.2: negotiated
when "both <SYN> and <SYN,ACK> contain TSopt"). -/
private theorem synAck_without_ts_rejects_tsOk {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {aNew : Agreed} (y : Rx) (sa : Tx)
    (hv : ValidTrace cfgOf secret net tolPpm aNew [.received y, .sent sa])
    (hseen : handshakeSeen [Event.received y, .sent sa] = true)
    (hcross : crossingSyns [Event.received y, .sent sa] = false)
    (hours : (ourSyns [Event.received y, .sent sa]).any (fun o => !o.tsValues.isEmpty) = false) :
    aNew.tsOk = false := by
  have hev := hv.2.2.2.2.2.2.2.2.2.2.2 ([.received y], .sent sa) (by
    rw [show [Event.received y, .sent sa] = [.received y] ++ [.sent sa] from rfl, withPrefix_append]
    simp)
  have hag := hev.1
  simp only [List.cons_append, List.nil_append] at hag
  have h2 := hag.2 hseen
  dsimp only at h2
  have hts := h2.2
  split at hts
  · rename_i hc
    rw [hcross] at hc
    cases hc
  · rcases hts with ⟨hf, -⟩ | ⟨-, -, ho⟩
    · exact hf
    · rw [hours] at ho
      cases ho

/-! ### The old incarnation without Timestamps (`c4ActiveTr`, the peer's FIN at 5001) -/

/-- The SYN carries Timestamps and a sequence number (4000)
below the old FIN; the new incarnation processes it. -/
def row10Syn : Rx := twSyn 4000 (some 7) .reopen
def row10SynNew : Rx := twSyn 4000 (some 7) .process

/-- **Negative.** The old incarnation did not use
Timestamps; a SYN with Timestamps and a lower sequence number reopens it, and
the new incarnation's <SYN,ACK> carries no Timestamps option. Timestamps would
not be enabled for the new incarnation, so RFC 6191 §2 honors the SYN only if
its sequence number is greater: it must be dropped. Whatever the old
incarnation observes as the offer, `ReopenOk` rejects it: `true` makes the new
incarnation use Timestamps (`ReopenTsForNewOk`), which its <SYN,ACK> denies;
`false` leaves the reopen outside `ActionOk`. -/
theorem audit2_row10_no_ts_old_ts_syn_lower_seq_reopen_rejected
    (secret : Nat) (net : Network) (tolPpm : Nat) (b : Bool) (aNew : Agreed)
    (rest : List Event) :
    ¬ ReopenOk (fun _ => cfg6191) secret net tolPpm agreed
      (proj c4ActiveTr ++ [.received (withTimestampOffer row10Syn b)]) aNew
      [.received row10SynNew, .sent (twSynAck false)] rest := by
  rintro ⟨hvOld, hvNew, -, -, -, htie⟩
  cases b
  · exact absurd (actionOk_of_validTrace_last hvOld (by decide)) (not_actionOk_of_versions (by decide +kernel) (by decide +kernel) net)
  · have hts : aNew.tsOk = true := by
      rw [htie (withTimestampOffer row10Syn true) (by simp)]
      decide +kernel
    have hf := synAck_without_ts_rejects_tsOk row10SynNew (twSynAck false) hvNew
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [hts] at hf
    cases hf

/-- **Positive.** The same SYN, with the new incarnation's
<SYN,ACK> carrying Timestamps: Timestamps would be enabled, and RFC 6191 §2
honors the SYN whatever its sequence number. The recorded offer matches,
`ActionOk` takes the reopen, and the <SYN,ACK> meets `TimestampOfferOk`. -/
theorem audit2_row10_ts_syn_ack_reopen_allowed :
    ReopenTsForNewOk (proj c4ActiveTr ++ [.received (withTimestampOffer row10Syn true)])
      { agreed with tsOk := true } ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreed (proj c4ActiveTr) (withTimestampOffer row10Syn true) ∧
    TimestampOfferOk { agreed with tsOk := true }
      ([.user 0 (.setTimestampOffer true), .received row10SynNew rMore,
        .sent (twSynAck true) sMore] : List (Entry Unit)) true := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro x hx
    simp at hx
    subst hx
    decide +kernel
  · refine ⟨fun j x m hj hsa _ s hs => ?_, fun i x m hi htw => ?_⟩
    swap
    · have hlt : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simp at hi
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.received.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact absurd htw (by decide +kernel)
      · simp at hi
    have hlt : j < 3 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        reduceCtorEq, Entry.sent.injEq] at hj)
    obtain ⟨rfl, rfl⟩ := hj
    have hs' : peerInitialSyn (proj (List.take 2
        ([Entry.user 0 (.setTimestampOffer true), .received row10SynNew rMore,
          .sent (twSynAck true) sMore] : List (Entry Unit)))) =
        some row10SynNew.seg := by decide +kernel
    rw [hs'] at hs
    cases hs
    decide +kernel

/-- In TIME-WAIT (no Timestamps on the old incarnation), a
SYN with MSS 12 and Timestamps answered with a reset as leaving no room, then
a SYN with MSS 536 above the FIN reopening, its <SYN,ACK> without Timestamps. -/
def row11cTiny : Rx := twSyn 6000 (some 7) .replyRst (mss := 12)
def row11cReopen : Rx := twSyn 6001 (some 8) .reopen
def row11cReopenNew : Rx := twSyn 6001 (some 8) .process

/-- **Negative.** The reset counted twelve octets of
Timestamps in TCPhdrsize, but the new incarnation's <SYN,ACK> shows that
Timestamps would not be used, so Eff.snd.MSS was twelve and the reset had no
cause. With the offer enabled the new incarnation must use Timestamps, which
its <SYN,ACK> denies; with it false the reset fails `ActionOk`. -/
theorem audit2_row11c_tw_zero_mss_reset_without_ts_syn_ack_rejected
    (secret : Nat) (net : Network) (tolPpm : Nat) (b : Bool) (aNew : Agreed)
    (rest : List Event) :
    ¬ ReopenOk (fun _ => cfg6191) secret net tolPpm agreed
      (proj c4ActiveTr ++ [.received (withTimestampOffer row11cTiny b),
        .received (withTimestampOffer row11cReopen b)]) aNew
      [.received row11cReopenNew, .sent (twSynAck false)] rest := by
  rintro ⟨hvOld, hvNew, -, -, -, htie⟩
  cases b
  · have hmem : (proj c4ActiveTr, Event.received (withTimestampOffer row11cTiny false)) ∈
        withPrefix (proj c4ActiveTr ++ [.received (withTimestampOffer row11cTiny false),
          .received (withTimestampOffer row11cReopen false)]) := by
      rw [show proj c4ActiveTr ++ [Event.received (withTimestampOffer row11cTiny false),
          .received (withTimestampOffer row11cReopen false)] =
          (proj c4ActiveTr ++ [.received (withTimestampOffer row11cTiny false)]) ++
            [.received (withTimestampOffer row11cReopen false)] by simp,
        withPrefix_append, withPrefix_append]
      simp
    exact absurd (actionOk_of_validTrace_mem hvOld hmem (by decide)) (not_actionOk_of_versions (by decide +kernel) (by decide +kernel) net)
  · have hts : aNew.tsOk = true := by
      rw [htie (withTimestampOffer row11cReopen true) (by simp)]
      decide +kernel
    have hf := synAck_without_ts_rejects_tsOk row11cReopenNew (twSynAck false) hvNew
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [hts] at hf
    cases hf

/-! ### The old incarnation with Timestamps -/

def tsSyn : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 10 0])
def tsSynAck : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.timestamps 90 10]) (tsVal := some 90)
def tsAck : Tx := mkTx 11 1001 5001 fAck (opts := [.timestamps 11 90])
def tsPeerFin : Rx :=
  mkRx 20 5001 1001 fAckFin 5001 (opts := [.timestamps 95 11]) (tsVal := some 95)
def tsOurFin : Tx := mkTx 25 1001 5002 fAckFin (opts := [.timestamps 25 95])
def tsPeerAck : Rx :=
  mkRx 30 5002 1002 fAck 5002 (opts := [.timestamps 96 25]) (tsVal := some 96)

/-- An active close with Timestamps in use: TIME-WAIT, the peer's FIN at
5001, its last timestamp seen 96. -/
def tsTwTr : List (Entry Unit) :=
  [.sent tsSyn sMore, .received tsSynAck rMore, .sent tsAck sMore, .user 15 .close,
   .received tsPeerFin rMore, .sent tsOurFin sMore, .received tsPeerAck rMore]

theorem tsTw_state :
    timeWait agreedTs (proj tsTwTr) = true ∧ tsOkNow agreedTs (proj tsTwTr) = true ∧
    lastTsVal agreedTs (proj tsTwTr) = some 96 ∧
    peerFinSeq agreedTs (proj tsTwTr) = some 5001 := by
  decide +kernel

/-- A fresh SYN that the selected listener cannot take (MSS 1 leaves it no
send room). Ruling M (2026-12-08): a refused hand-off leaves ordinary
TIME-WAIT processing in effect, so the old connection answers with its
ordinary acknowledgment; the reset this record used to owe is rejected. -/
private def rejectedFreshSyn : Rx :=
  withTimestampOffer (twSyn 6000 (some 200) .replyAck 1) true

/-- The same SYN classified for the reset of the old rule. -/
private def rejectedFreshSynRst : Rx :=
  withTimestampOffer (twSyn 6000 (some 200) .replyRst 1) true

/-- The retained connection's acknowledgment: SND.NXT 1002, RCV.NXT 5002,
echoing TS.Recent 96. -/
private def rejectedFreshSynAck : Tx :=
  mkTx 40 1002 5002 fAck (opts := [.timestamps 40 96])

/-- A connection acknowledgment still moves the timestamp checkpoint when it
announces the peer's newly consumed sequence position. -/
theorem ordinary_ack_advances_timestamp_checkpoint :
    let before := proj (tsTwTr.take 5)
    let after := before ++ [.sent tsOurFin]
    (tsState agreedTs before).map (·.st.lastAckSent) = some 5001 ∧
    (tsState agreedTs after).map (·.st.lastAckSent) = some 5002 ∧
    lastAckSentIn after = some 5002 := by
  decide +kernel

/-- The ordinary acknowledgment of the refused SYN keeps the acknowledgment
checkpoint at the retained connection's own RCV.NXT. -/
theorem time_wait_refused_ack_keeps_timestamp_checkpoint :
    let before := proj tsTwTr ++ [.received rejectedFreshSyn]
    let after := before ++ [.sent rejectedFreshSynAck]
    rejectedFreshSynAck.seg.header.ack = 5002 ∧
    (tsState agreedTs after).map (·.st.lastAckSent) = some 5002 ∧
    lastAckSentIn after = some 5002 := by
  decide +kernel

/-- Ruling M: the refused SYN is answered by the old connection's ordinary
acknowledgment, which leaves the TIME-WAIT record running; classifying it
for a reset is rejected. -/
theorem time_wait_refused_syn_ordinary_ack :
    let before := proj tsTwTr ++ [.received rejectedFreshSyn]
    let after := before ++ [.sent rejectedFreshSynAck]
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwTr) rejectedFreshSyn ∧
    ¬ ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwTr) rejectedFreshSynRst ∧
    timeWait agreedTs after = true ∧ ended after = false ∧ pendingAbort agreedTs after = false := by
  decide +kernel

/-- A SYN with a newer TSval (200) and a lower sequence
number (4000), and the new incarnation's <SYN,ACK> without Timestamps. -/
def item16Syn : Rx := twSyn 4000 (some 200) .reopen
def item16SynNew : Rx := twSyn 4000 (some 200) .process

/-- **Negative.** The previous incarnation used Timestamps
and the SYN's TSval is newer, but the new incarnation's <SYN,ACK> carries no
Timestamps option: Timestamps would not be enabled, so only a greater
sequence number honors the SYN, and this one is lower. `ReopenOk` rejects the
reopen for either arrival offer. -/
theorem audit1_item16_newer_tsval_lower_seq_reopen_without_ts_syn_ack_rejected
    (secret : Nat) (net : Network) (tolPpm : Nat) (b : Bool) (aNew : Agreed)
    (rest : List Event) :
    ¬ ReopenOk (fun _ => cfg6191) secret net tolPpm agreedTs
      (proj tsTwTr ++ [.received (withTimestampOffer item16Syn b)]) aNew
      [.received item16SynNew, .sent (twSynAck false)] rest := by
  rintro ⟨hvOld, hvNew, -, -, -, htie⟩
  cases b
  · exact absurd (actionOk_of_validTrace_last hvOld (by decide)) (not_actionOk_of_versions (by decide +kernel) (by decide +kernel) net)
  · have hts : aNew.tsOk = true := by
      rw [htie (withTimestampOffer item16Syn true) (by simp)]
      decide +kernel
    have hf := synAck_without_ts_rejects_tsOk item16SynNew (twSynAck false) hvNew
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [hts] at hf
    cases hf

/-- **Positive.** The same SYN with the <SYN,ACK> carrying
Timestamps: a newer TSval honors it regardless of the sequence number. -/
theorem audit1_item16_newer_tsval_lower_seq_reopen_with_ts_syn_ack_allowed :
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwTr) (withTimestampOffer item16Syn true) := by
  decide +kernel

/-! ### The setting the TIME-WAIT connection decides with (drop side) -/

/-- The active close with Timestamps in use, by a host that set its
Timestamps offer before its <SYN>. -/
def tsTwOfferTr : List (Entry Unit) := .user 0 (.setTimestampOffer true) :: tsTwTr

/-- The SYN on the drop side: Timestamps with a newer TSval
(200 > 96) and a lower sequence number (4000 < 5001), taken with `act`. -/
def dropSideSyn (act : RxAction) : Rx := twSyn 4000 (some 200) act

/-- **Negative, drop side.** The previous incarnation used
Timestamps, the SYN carries a newer TSval and a lower sequence number, and the
host offers Timestamps, so they would be enabled for the new incarnation: RFC
6191 §2 honors the SYN. Silently dropping it is rejected whatever the
connection records as the arrival offer: `false` is not its setting
(`TimestampOfferOk`), and with `true` the drop fails `ActionOk`. -/
theorem audit2_row10_drop_side_honor_required_rejected (b : Bool) :
    ¬ (TimestampOfferOk agreedTs
        (tsTwOfferTr ++ [.received (withTimestampOffer (dropSideSyn .dropSilent) b) rMore]) false ∧
      ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwOfferTr)
        (withTimestampOffer (dropSideSyn .dropSilent) b)) := by
  rintro ⟨hoff, hact⟩
  cases b
  · have h := hoff.2 tsTwOfferTr.length (withTimestampOffer (dropSideSyn .dropSilent) false) rMore (by simp)
      (by decide +kernel)
    revert h
    decide +kernel
  · revert hact
    decide +kernel

/-- **Positive, drop side.** The same SYN honored: the
connection decides with its own enabled setting, and `ActionOk`
takes the reopen. -/
theorem audit2_row10_drop_side_honored_allowed :
    TimestampOfferOk agreedTs
      (tsTwOfferTr ++ [.received (withTimestampOffer (dropSideSyn .reopen) true) rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwOfferTr)
      (withTimestampOffer (dropSideSyn .reopen) true) := by
  refine ⟨⟨fun j x m hj hsa _ s hs => ?_, fun i x m hi htw => ?_⟩, by decide +kernel⟩
  · have hlt : j < 9 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [tsTwOfferTr, tsTwTr, List.cons_append, List.nil_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hj) <;>
      (obtain ⟨rfl, rfl⟩ := hj) <;> exact absurd hsa (by decide +kernel)
  · have hlt : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tsTwOfferTr, tsTwTr, List.cons_append, List.nil_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.received.injEq] at hi
    all_goals obtain ⟨rfl, rfl⟩ := hi
    all_goals first | exact absurd htw (by decide +kernel) | decide +kernel

/-! ### Every branch of RFC 6191 §2 -/

/-- **Positive, each honoring branch.** Previous incarnation with
Timestamps: Timestamps enabled for the new one and a newer TSval, whatever
the sequence number; an equal TSval and a greater sequence number;
Timestamps not enabled for the new one and a greater sequence number.
Previous incarnation without Timestamps: Timestamps enabled for the new one,
whatever the sequence number; not enabled and a greater sequence number. -/
theorem rfc6191_honor_branches :
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 4000 (some 200) .reopen).seg = true ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 6000 (some 96) .reopen).seg = true ∧
    rfc6191Honor false agreedTs (proj tsTwTr) (twSyn 6000 (some 50) .reopen).seg = true ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 6000 none .reopen).seg = true ∧
    rfc6191Honor true agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .reopen).seg = true ∧
    rfc6191Honor false agreed (proj c4ActiveTr) (twSyn 6000 (some 7) .reopen).seg = true ∧
    rfc6191Honor true agreed (proj c4ActiveTr) (twSyn 6000 none .reopen).seg = true := by
  decide +kernel

/-- **Negative, each dropping case.** Previous incarnation with Timestamps:
Timestamps enabled and an older TSval, even with a greater sequence number;
an equal TSval without a greater sequence number; Timestamps not enabled
(the <SYN,ACK> would carry none, or the SYN has none) without a greater
sequence number, even with a newer TSval. Previous incarnation without
Timestamps: Timestamps not enabled and no greater sequence number. -/
theorem rfc6191_drop_branches :
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 6000 (some 50) .reopen).seg = false ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 5001 (some 96) .reopen).seg = false ∧
    rfc6191Honor false agreedTs (proj tsTwTr) (twSyn 4000 (some 200) .reopen).seg = false ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 4000 none .reopen).seg = false ∧
    rfc6191Honor false agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .reopen).seg = false ∧
    rfc6191Honor true agreed (proj c4ActiveTr) (twSyn 4000 none .reopen).seg = false := by
  decide +kernel

/-- **Positive, silent drop.** A SYN that meets no branch (previous
incarnation with Timestamps, older TSval, greater sequence number) is
silently dropped: `TimeWaitReuseOk` allows it, and the drop owes no reply
(`owedReplies` stays empty: no ACK, no challenge ACK). -/
theorem rfc6191_silent_drop_allowed :
    TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore]) ∧
    owedReplies agreedTs
      (proj (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore])) = [] := by
  refine ⟨?_, by decide +kernel⟩
  intro pe hpe
  have hp : prefixes (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore]) =
      [([], .user 0 (.setTimestampOffer true)),
       (tsTwOfferTr.take 1, .sent tsSyn sMore),
       (tsTwOfferTr.take 2, .received tsSynAck rMore),
       (tsTwOfferTr.take 3, .sent tsAck sMore),
       (tsTwOfferTr.take 4, .user 15 .close),
       (tsTwOfferTr.take 5, .received tsPeerFin rMore),
       (tsTwOfferTr.take 6, .sent tsOurFin sMore),
       (tsTwOfferTr.take 7, .received tsPeerAck rMore),
       (tsTwOfferTr, .received (twSyn 6000 (some 50) .dropSilent) rMore)] := rfl
  rw [hp] at hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

/-- **Negative, silent drop.** The same SYN answered with an ACK (a challenge
ACK is `RxAction.replyAck` too), or taken to reopen, violates
`TimeWaitReuseOk`: RFC 6191 §2 "Otherwise, silently drop the incoming SYN
segment". -/
theorem rfc6191_drop_with_ack_or_reopen_rejected :
    ¬ TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .replyAck) rMore]) ∧
    ¬ TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .reopen) rMore]) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h _ (mem_prefixes_snoc tsTwOfferTr (.received (twSyn 6000 (some 50) .replyAck) rMore))
    revert h1
    decide +kernel
  · have h1 := h _ (mem_prefixes_snoc tsTwOfferTr (.received (twSyn 6000 (some 50) .reopen) rMore))
    revert h1
    decide +kernel

/-- **Negative, a SYN that must be honored.** With Timestamps not enabled for
the new incarnation and a greater sequence number, dropping the SYN violates
`TimeWaitReuseOk`. -/
theorem rfc6191_honor_required_drop_rejected :
    ¬ TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore]) := by
  intro h
  have h1 := h _ (mem_prefixes_snoc tsTwTr (.received (twSyn 6000 (some 50) .dropSilent) rMore))
  revert h1
  decide +kernel

/-! ### The listener's <SYN,ACK> -/

/-- A <SYN> to a listener, with Timestamps when `ts`. -/
def lSyn (ts : Bool) : Rx :=
  mkRx 5 5000 0 fSyn 0 (opts := (if ts then [.timestamps 7 0] else []))

/-- The listener's <SYN,ACK>, with Timestamps when `ts`. -/
def lSynAck (ts : Bool) : Tx :=
  mkTx 6 1000 5001 fSynAck (opts := (if ts then [.timestamps 6 7] else []))

/-- A passive open with the Timestamps offer `offer`, a SYN with Timestamps
when `synTs`, and the <SYN,ACK> with Timestamps when `ackTs`. -/
def listenTr (offer synTs ackTs : Bool) : List (Entry Unit) :=
  [.user 1 (.openPassive none), .user 2 (.setTimestampOffer offer),
   .received (lSyn synTs) rMore, .sent (lSynAck ackTs) sMore]

private theorem listenTr_rule (offer synTs ackTs : Bool) :
    TimestampOfferOk agreed (listenTr offer synTs ackTs) false ↔
      ((!(lSynAck ackTs).seg.tsValues.isEmpty) =
        (timestampOfferNow agreed ((listenTr offer synTs ackTs).take 2) &&
          !(lSyn synTs).seg.tsValues.isEmpty)) := by
  constructor
  · intro h
    exact h.1 3 _ _ rfl (by cases ackTs <;> decide +kernel) (by cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel)
      (lSyn synTs).seg (by cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel)
  · intro h
    refine ⟨fun j x m hj hsa _ s hs => ?_, fun i x m hi htw => ?_⟩
    swap
    · have hlt : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [listenTr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          reduceCtorEq, Entry.received.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact absurd htw (by cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel)
    have hlt : j < 4 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [listenTr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        reduceCtorEq, Entry.sent.injEq] at hj)
    obtain ⟨rfl, rfl⟩ := hj
    have hs' : peerInitialSyn (proj ((listenTr offer synTs ackTs).take 3)) = some (lSyn synTs).seg := by
      cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel
    rw [hs'] at hs
    cases hs
    exact h

/-- **Positive.** The listener's <SYN,ACK> carries
Timestamps exactly when its offer is on and the SYN carried them. -/
theorem audit2_row11b_syn_ack_follows_offer_allowed :
    TimestampOfferOk agreed (listenTr true true true) false ∧
    TimestampOfferOk agreed (listenTr true false false) false ∧
    TimestampOfferOk agreed (listenTr false true false) false ∧
    TimestampOfferOk agreed (listenTr false false false) false := by
  refine ⟨(listenTr_rule _ _ _).2 (by decide +kernel), (listenTr_rule _ _ _).2 (by decide +kernel),
    (listenTr_rule _ _ _).2 (by decide +kernel), (listenTr_rule _ _ _).2 (by decide +kernel)⟩

/-- **Negative.** A listener whose offer is on, answering a
SYN with Timestamps with a <SYN,ACK> that carries none (the implementation
that ignores its setting, and could then reset a SYN with MSS 12 and
Timestamps as leaving no room), is rejected; so is a <SYN,ACK> with
Timestamps when the offer is off. -/
theorem audit2_row11b_offer_on_syn_ack_without_ts_rejected :
    ¬ TimestampOfferOk agreed (listenTr true true false) false ∧
    ¬ TimestampOfferOk agreed (listenTr false true true) false := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (listenTr_rule _ _ _).1 h
    revert this; decide +kernel
  · have := (listenTr_rule _ _ _).1 h
    revert this; decide +kernel

private def futureOfferAgreed (initial : Bool) : Agreed :=
  { agreed with tsOk := initial, pawsEnabled := initial }

private def passiveTimeWaitTrace (initial : Bool) : List (Entry Unit) :=
  let options v e := if initial then [.timestamps v e] else []
  let timestamp v := if initial then some v else none
  listenTr initial true initial ++
    [.user 7 (.setTimestampOffer (!initial)),
     .received (mkRx 8 5001 1001 fAck 5001 (opts := options 8 6) (tsVal := timestamp 8)) rMore,
     .user 9 .close,
     .sent (mkTx 10 1001 5001 fAckFin (opts := options 10 8)) sMore,
     .received (mkRx 11 5001 1002 fAckFin 5001 (opts := options 11 10) (tsVal := timestamp 11)) rMore,
     .sent (mkTx 12 1002 5002 fAck (opts := options 12 11)) sMore]

private def nextPassiveSyn (initial : Bool) : Rx :=
  { withTimestampOffer (twSyn 4000 (some 200) (if initial then .dropSilent else .reopen))
      (!initial) with t := 13 }

private theorem passive_time_wait_reads_future_offer (initial : Bool) :
    TimestampOfferOk (futureOfferAgreed initial)
      (passiveTimeWaitTrace initial ++ [.received (nextPassiveSyn initial) rMore]) false := by
  cases initial
  · refine ⟨?_, ?_⟩
    · intro j x m hj hsa _ s hs
      have hlt : j < 11 := List.getElem?_eq_some_iff.1 hj |>.1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
          j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.sent.injEq] at hj
      all_goals obtain ⟨rfl, rfl⟩ := hj
      · have peer : peerInitialSyn
            (proj ((passiveTimeWaitTrace false ++ [Entry.received (nextPassiveSyn false) rMore]).take 3)) =
            some (lSyn true).seg := by decide +kernel
        rw [peer] at hs
        cases hs
        decide +kernel
      · exact absurd hsa (by decide +kernel)
      · exact absurd hsa (by decide +kernel)
    · intro i x m hi htw
      dsimp only [TimestampOfferOk, TimestampOfferOkWith] at *
      have hlt : i < 11 := List.getElem?_eq_some_iff.1 hi |>.1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
          i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.received.injEq] at hi
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; decide +kernel
  · refine ⟨?_, ?_⟩
    · intro j x m hj hsa _ s hs
      have hlt : j < 11 := List.getElem?_eq_some_iff.1 hj |>.1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
          j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.sent.injEq] at hj
      all_goals obtain ⟨rfl, rfl⟩ := hj
      · have peer : peerInitialSyn
            (proj ((passiveTimeWaitTrace true ++ [Entry.received (nextPassiveSyn true) rMore]).take 3)) =
            some (lSyn true).seg := by decide +kernel
        rw [peer] at hs
        cases hs
        decide +kernel
      · exact absurd hsa (by decide +kernel)
      · exact absurd hsa (by decide +kernel)
    · intro i x m hi htw
      dsimp only [TimestampOfferOk, TimestampOfferOkWith] at *
      have hlt : i < 11 := List.getElem?_eq_some_iff.1 hi |>.1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
          i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.received.injEq] at hi
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; decide +kernel

/-- After offering Timestamps on the first <SYN,ACK>, a subsequent request
disables them for the later TIME-WAIT decision. -/
theorem time_wait_uses_disabled_future_timestamp_offer :
    let a := futureOfferAgreed true
    let tr := passiveTimeWaitTrace true
    timeWait a (proj tr) = true ∧
    TimestampOfferOk a (tr ++ [.received (nextPassiveSyn true) rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 a (proj tr) (nextPassiveSyn true) := by
  exact ⟨by decide +kernel, passive_time_wait_reads_future_offer true, by decide +kernel⟩

/-- A handshake without Timestamps can enable the offer for the next
incarnation, so TIME-WAIT can honor a new SYN carrying the option. -/
theorem time_wait_uses_enabled_future_timestamp_offer :
    let a := futureOfferAgreed false
    let tr := passiveTimeWaitTrace false
    timeWait a (proj tr) = true ∧
    TimestampOfferOk a (tr ++ [.received (nextPassiveSyn false) rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 a (proj tr) (nextPassiveSyn false) := by
  exact ⟨by decide +kernel, passive_time_wait_reads_future_offer false, by decide +kernel⟩

private def offerChangedBeforeSynAck (initial wireOffer : Bool) : List (Entry Unit) :=
  [.user 1 (.openPassive none), .user 2 (.setTimestampOffer initial),
   .received (lSyn true) rMore, .user 6 (.setTimestampOffer (!initial)),
   .sent { lSynAck wireOffer with t := 7 } sMore]

/-- A request following the peer SYN leaves the first SYN,ACK tied to the
offer in effect at acceptance. -/
theorem passive_syn_acceptance_fixes_timestamp_presence (initial wireOffer : Bool) :
    TimestampOfferOk agreed (offerChangedBeforeSynAck initial wireOffer) false ↔
      wireOffer = initial := by
  constructor
  · intro h
    have observed := h.1 4 _ _ rfl (by cases wireOffer <;> decide +kernel)
      (by cases initial <;> cases wireOffer <;> decide +kernel) (lSyn true).seg
      (by cases initial <;> cases wireOffer <;> decide +kernel)
    revert observed
    cases initial <;> cases wireOffer <;> decide +kernel
  · intro h
    subst wireOffer
    refine ⟨?_, ?_⟩
    · intro j x m hj hsa _ peer hp
      have hjlt : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp only [offerChangedBeforeSynAck, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have firstPeer : peerInitialSyn (proj ((offerChangedBeforeSynAck initial initial).take 4)) =
          some (lSyn true).seg := by cases initial <;> decide +kernel
      rw [firstPeer] at hp
      cases hp
      cases initial <;> decide +kernel
    · intro j x m hj htw
      have hjlt : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp only [offerChangedBeforeSynAck, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, reduceCtorEq, Entry.received.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact absurd htw (by cases initial <;> decide +kernel)

private def timeWaitOfferOff : List (Entry Unit) :=
  tsTwTr ++ [.user 37 (.setTimestampOffer false)]

private def timeWaitDrop : Rx := { dropSideSyn .dropSilent with t := 38 }

private def timeWaitOfferOn : List (Entry Unit) :=
  timeWaitOfferOff ++ [.received timeWaitDrop rMore, .user 39 (.setTimestampOffer true)]

private def timeWaitReopen : Rx := withTimestampOffer (dropSideSyn .reopen) true

private theorem timeWait_offer_history_ok :
    TimestampOfferOk agreedTs (timeWaitOfferOn ++ [.received timeWaitReopen rMore]) false := by
  refine ⟨?_, ?_⟩
  · intro j x m hj hsa _ _ _
    have hlt : j < 11 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [timeWaitOfferOn, timeWaitOfferOff, tsTwTr, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
        Entry.sent.injEq] at hj
    all_goals obtain ⟨rfl, rfl⟩ := hj
    all_goals exact absurd hsa (by decide +kernel)
  · intro j x m hj htw
    have hlt : j < 11 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [timeWaitOfferOn, timeWaitOfferOff, tsTwTr, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
        Entry.received.injEq] at hj
    all_goals obtain ⟨rfl, rfl⟩ := hj
    all_goals first | exact absurd htw (by decide +kernel) | decide +kernel

/-- The same TIME-WAIT row drops a SYN with the offer off, then honors the
same timestamp and sequence after a user call enables the offer. -/
theorem time_wait_reads_each_arrival_after_setting :
    timeWait agreedTs (proj timeWaitOfferOff) = true ∧
    timeWait agreedTs (proj timeWaitOfferOn) = true ∧
    TimestampOfferOk agreedTs (timeWaitOfferOn ++ [.received timeWaitReopen rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj timeWaitOfferOff) timeWaitDrop ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj timeWaitOfferOn) timeWaitReopen ∧
    ReopenTsForNewOk (proj timeWaitOfferOn ++ [.received timeWaitReopen]) agreedTs := by
  refine ⟨by decide +kernel, by decide +kernel, timeWait_offer_history_ok,
    by decide +kernel, by decide +kernel, ?_⟩
  intro x hx
  have he : x = timeWaitReopen := Event.received.inj (Option.some.inj (hx.symm.trans rfl))
  subst x
  decide +kernel

/-- A wire decision cannot supply its own offer when the settings history
says otherwise, in either direction. -/
theorem time_wait_rejects_invented_timestamp_offers :
    ¬ TimestampOfferOk agreedTs
      (timeWaitOfferOff ++ [.received (withTimestampOffer timeWaitReopen true) rMore]) false ∧
    ¬ TimestampOfferOk agreedTs
      (timeWaitOfferOn ++ [.received (withTimestampOffer timeWaitDrop false) rMore]) false := by
  refine ⟨?_, ?_⟩
  · intro h
    have seen := h.2 timeWaitOfferOff.length (withTimestampOffer timeWaitReopen true) rMore
      (by simp) (by decide +kernel)
    revert seen
    decide +kernel
  · intro h
    have seen := h.2 timeWaitOfferOn.length (withTimestampOffer timeWaitDrop false) rMore
      (by simp) (by decide +kernel)
    revert seen
    decide +kernel

private def changedOfferRetry (initial retry : Bool) : List (Entry Unit) :=
  listenTr initial true initial ++
    [.user 7 (.setTimestampOffer (!initial)), .sent { lSynAck retry with t := 8 } sMore]

/-- A retransmitted <SYN,ACK> cannot drop or add the Timestamps option merely
because a new setting was accepted after its first transmission. -/
theorem passive_syn_ack_retry_cannot_change_timestamp_presence (initial : Bool) :
    ¬ TimestampOfferOk agreed (changedOfferRetry initial (!initial)) false := by
  intro h
  have retry := h.1 5 _ _ rfl (by cases initial <;> decide +kernel)
    (by cases initial <;> decide +kernel) (lSyn true).seg
    (by cases initial <;> decide +kernel)
  revert retry
  cases initial <;> decide +kernel

/-! ## TIME-WAIT hand-off (RFC 9293 §3.6.1 MAY-2, RFC 6191 §2, RFC 1122 §4.2.2.13) -/

/-- **Positive.** In TIME-WAIT (`c4ActiveTr`, the peer's FIN at 5001) the
connection may end by the hand-off (`CloseCause.handOff`), for a <SYN> above
the peer's FIN whatever the listener's offer, or for one below it that RFC 6191
§2 honors for a new incarnation with Timestamps (`twSynMayReopen`). -/
theorem handOff_allowed_in_time_wait :
    CloseOk agreed (proj c4ActiveTr) 60 .handOff ∧
    twSynMayReopen false agreed (proj c4ActiveTr) (twSyn 6000 none .process).seg = true ∧
    twSynMayReopen true agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .process).seg = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  show timeWait agreed (proj c4ActiveTr) = true
  decide +kernel

/-- **Negative.** A connection not in TIME-WAIT (`c4PassiveTr`, in LAST-ACK)
never ends by the hand-off, and a <SYN> below the peer's FIN that RFC 6191 §2
does not honor (no Timestamps for the new incarnation) is not one that may
reopen TIME-WAIT, so it is never handed off (`HostForm.HandOffsOk`). -/
theorem handOff_refused :
    ¬ CloseOk agreed (proj c4PassiveTr) 60 .handOff ∧
    twSynMayReopen true agreed (proj c4ActiveTr) (twSyn 4000 none .process).seg = false ∧
    twSynMayReopen false agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .process).seg = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  show ¬ (timeWait agreed (proj c4PassiveTr) = true)
  decide +kernel

#print axioms handOff_allowed_in_time_wait
#print axioms handOff_refused

end TcpProtoSpec.R1R2TimeWaitWitnesses
