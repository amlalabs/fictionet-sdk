import TcpProtoSpec.Endpoint.RetryClocks
import TcpProtoSpec.Endpoint.WindowProbes
import TcpProtoSpec.HandshakeDebt.RetryAck

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.8.3, verbatim:

  (b)  When the number of transmissions of the same segment reaches or
       exceeds threshold R1, pass negative advice (see Section 3.3.1.4
       of [19]) to the IP layer, to trigger dead-gateway diagnosis.

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
-/

/-- The threshold is reached at time `now` for position `y` (§3.8.3 (b),
(c)): "When the number of transmissions of the same segment reaches or
exceeds threshold R1"; "reaches a threshold R2". For zero-window probes,
only transmissions since the last processed ACK count (MUST-37). For
time-based thresholds outside zero-window probing, elapsed time is measured
from `stalledSince` (reset when `SND.UNA` advances). -/
def reached (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (now : Nat) : Threshold → Bool
  | .count n => decide (n ≤ (effectiveTransmissions a tr y).1)
  | .elapsed ms => (rtoStallSince a tr y).any fun f => decide (f + ms ≤ now)
  | .timeouts n => decide (n ≤ retransmissionTimeouts a tr y)
  | .timeoutsAndElapsed n ms =>
    decide (n ≤ retransmissionTimeouts a tr y) &&
      (rtoStallSince a tr y).any fun f => decide (f + ms ≤ now)
  | .both b c => reached a tr y now b && reached a tr y now c

/-- Both thresholds are reached. -/
theorem reached_both (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (now : Nat)
    (b c : Threshold) :
    reached a tr y now (.both b c) = (reached a tr y now b && reached a tr y now c) := rfl

/-- The elapsed component still uses the original stall clock when R2
also requires the R1 timeout count. -/
theorem reached_timeoutsAndElapsed (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (now n ms : Nat) :
    reached a tr y now (.timeoutsAndElapsed n ms) =
      (reached a tr y now (.timeouts n) && reached a tr y now (.elapsed ms)) := rfl

/-- Before acknowledgment of the local SYN, elapsed retransmission time
comes from the ordinary stall clock, whatever window the peer offered. -/
theorem reached_elapsed_of_syn_unacked (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (now ms : Nat) (hsyn : (sndState a (proj tr)).synAcked = false) :
    reached a tr y now (.elapsed ms) =
      (ordinaryRtoStallSince a tr y).any (fun first => decide (first + ms ≤ now)) := by
  simp [reached, rtoStallSince, zeroWindowRegime, hsyn]

/- RFC 9293 §3.8.3, verbatim:

  An attempt to open a TCP connection could fail with excessive
  retransmissions of the SYN segment or by receipt of a RST segment or
  an ICMP Port Unreachable.  SYN retransmissions MUST be handled in the
  general way just described for data retransmissions, including
  notification of the application layer.

  However, the values of R1 and R2 may be different for SYN and data
  segments.  In particular, R2 for a SYN segment MUST be set large
  enough to provide retransmission of the segment for at least 3
  minutes (MUST-23).  The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course.
-/

/-- One step past a threshold, in its own units: the next transmission, the
next timeout, the next millisecond. -/
def r1Past : Threshold → Threshold
  | .count n => .count (n + 1)
  | .elapsed ms => .elapsed (ms + 1)
  | .timeouts n => .timeouts (n + 1)
  | .timeoutsAndElapsed n ms => .timeoutsAndElapsed (n + 1) (ms + 1)
  | .both b c => .both (r1Past b) (r1Past c)

/-- Keep R2 strictly beyond R1 (RFC 9293 §3.8.3 (c): "a threshold R2
greater than R1"), for every pair of units. The effective R2 is reached only
when the user's R2 is reached and R1 has been passed in its own units
(`r1Past`): one more transmission, timeout or millisecond. In one unit that
is the larger of the two; timeouts and elapsed time combine in
`timeoutsAndElapsed`; any other pair is `both`. So an elapsed R2 following an
R1 of `n` retransmission timeouts needs `n + 1` timeouts and its time, and the
negative advice owed at R1 (§3.8.3 (b)) comes before the close, even when the
user's R2 time is shorter than the time R1 takes. -/
def r2AboveR1 (r1 : Threshold) : Option Threshold → Option Threshold
  | none => none
  | some r2 =>
    match r1, r2 with
    | .count n1, .count n2 => some (.count (max n2 (n1 + 1)))
    | .elapsed m1, .elapsed m2 => some (.elapsed (max m2 (m1 + 1)))
    | .timeouts n1, .timeouts n2 => some (.timeouts (max n2 (n1 + 1)))
    | .timeouts n, .elapsed ms => some (.timeoutsAndElapsed (n + 1) ms)
    | .elapsed m, .timeouts n => some (.timeoutsAndElapsed n (m + 1))
    | .timeouts n1, .timeoutsAndElapsed n2 ms => some (.timeoutsAndElapsed (max n2 (n1 + 1)) ms)
    | .elapsed m1, .timeoutsAndElapsed n ms => some (.timeoutsAndElapsed n (max ms (m1 + 1)))
    | .timeoutsAndElapsed n1 m1, .timeouts n2 =>
      some (.timeoutsAndElapsed (max n2 (n1 + 1)) (m1 + 1))
    | .timeoutsAndElapsed n1 m1, .elapsed m2 =>
      some (.timeoutsAndElapsed (n1 + 1) (max m2 (m1 + 1)))
    | .timeoutsAndElapsed n1 m1, .timeoutsAndElapsed n2 m2 =>
      some (.timeoutsAndElapsed (max n2 (n1 + 1)) (max m2 (m1 + 1)))
    | r1, r2 => some (.both r2 (r1Past r1))

/-- R1 and R2 of the probes: those of data (`thresholds`). -/
def windowThresholds (cfg : EndpointConfig) (tr : List (Entry Message)) : Threshold × Option Threshold :=
  (cfg.r1, r2AboveR1 cfg.r1 (r2Now cfg tr))

theorem reached_count_mono {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {now n n' : Nat}
    (hle : n' ≤ n) (h : reached a tr y now (.count n) = true) :
    reached a tr y now (.count n') = true := by
  simp only [reached, decide_eq_true_eq] at h ⊢
  omega

theorem reached_timeouts_mono {a : Agreed} {tr : List (Entry Message)} {y : UInt32}
    {now n n' : Nat} (hle : n' ≤ n) (h : reached a tr y now (.timeouts n) = true) :
    reached a tr y now (.timeouts n') = true := by
  simp only [reached, decide_eq_true_eq] at h ⊢
  omega

theorem reached_elapsed_mono {a : Agreed} {tr : List (Entry Message)} {y : UInt32}
    {now m m' : Nat} (hle : m' ≤ m) (h : reached a tr y now (.elapsed m) = true) :
    reached a tr y now (.elapsed m') = true := by
  simp only [reached, Option.any_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨f, hf, hle'⟩ := h
  exact ⟨f, hf, by omega⟩

/-- Whenever the effective R2 is reached, the user's R2 is reached and R1
has been passed in its own units: R2 is greater than R1 for every pair of
units. -/
theorem reached_of_r2AboveR1 {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {now : Nat}
    {r1 r2 e : Threshold} (h : r2AboveR1 r1 (some r2) = some e)
    (hr : reached a tr y now e = true) :
    reached a tr y now r2 = true ∧ reached a tr y now (r1Past r1) = true := by
  cases r1 <;> cases r2 <;> simp only [r2AboveR1, Option.some.injEq] at h <;> subst h <;>
    simp only [r1Past, reached_timeoutsAndElapsed, reached_both, Bool.and_eq_true] at hr ⊢ <;>
    refine ⟨?_, ?_⟩ <;>
    first
    | exact hr.1
    | exact hr.2
    | exact reached_count_mono (by omega) hr
    | exact reached_timeouts_mono (by omega) hr
    | exact reached_elapsed_mono (by omega) hr
    | exact reached_timeouts_mono (by omega) hr.1
    | exact reached_elapsed_mono (by omega) hr.2
    | exact ⟨reached_timeouts_mono (by omega) hr.1, reached_elapsed_mono (by omega) hr.2⟩

/-- R1 and R2 for position `y`: the SYN's, or the data's, keeping R2 strictly
greater than R1 per RFC 9293 §3.8.3 (c). -/
def thresholds (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (y : UInt32) :
    Threshold × Option Threshold :=
  let st := sndState a (proj tr)
  let deferredSyn := (deferredRtoOrigin a tr).any fun origin => origin.seq == y && origin.syn
  if (st.iss == some y || deferredSyn) && !st.synAcked then
    (cfg.r1Syn, r2AboveR1 cfg.r1Syn cfg.r2Syn)
  else (cfg.r1, r2AboveR1 cfg.r1 (r2Now cfg tr))

/- RFC 9293 §3.8.3, verbatim:

  Excessive retransmission of the same segment by a TCP endpoint
  indicates some failure of the remote host or the internetwork path.
  This failure may be of short or long duration.  The following
  procedure MUST be used to handle excessive retransmissions of data
  segments (MUST-20):

  (a)  There are two thresholds R1 and R2 measuring the amount of
       retransmission that has occurred for the same segment.  R1 and
       R2 might be measured in time units or as a count of
       retransmissions (with the current RTO and corresponding backoffs
       as a conversion factor, if needed).

  (b)  When the number of transmissions of the same segment reaches or
       exceeds threshold R1, pass negative advice (see Section 3.3.1.4
       of [19]) to the IP layer, to trigger dead-gateway diagnosis.

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.

  (d)  An application MUST (MUST-21) be able to set the value for R2
       for a particular connection.  For example, an interactive
       application might set R2 to "infinity", giving the user control
       over when to disconnect.

  (e)  TCP implementations SHOULD inform the application of the
       delivery problem (unless such information has been disabled by
       the application; see the "Asynchronous Reports" section
       (Section 3.9.1.8)), when R1 is reached and before R2 (SHLD-9).
       This will allow a remote login application program to inform the
       user, for example.
-/

/- RFC 9293 §3.9.1.8, verbatim:

  There MUST be a mechanism for reporting soft TCP error conditions to
  the application (MUST-47).  Generically, we assume this takes the
  form of an application-supplied ERROR_REPORT routine that may be
  upcalled asynchronously from the transport layer:

     ERROR_REPORT(local connection name, reason, subreason)

  The precise encoding of the reason and subreason parameters is not
  specified here.  However, the conditions that are reported
  asynchronously to the application MUST include:

  *  ICMP error message arrived (see Section 3.9.2.2 for description of
     handling each ICMP message type since some message types need to
     be suppressed from generating reports to the application)

  *  Excessive retransmissions (see Section 3.8.3)

  *  Urgent pointer advance (see Section 3.8.5)
-/

/-- Index `k < j` belongs to the same uninterrupted retransmission stall of
position `y` as index `j`: `y` remained continuously outstanding with unchanged
`SND.UNA` from `k` through `j`, and no processed zero-window ACK reset the
probe stall between `k` and `j`. The zero window is the effective one, read as
`stalledSince`, `deferredRtoOrigin` and `retransmissionTimeouts` read it
(`zeroWindowRegime`): it resets the stall only once our SYN is acknowledged.

RFC 9293 §3.8.3 (b) requires negative advice on every retransmission at or past
R1, whereas §3.8.3 (e) requires informing the application of the delivery
problem once R1 is reached and before R2 (matching `DeliveryReportOk`). -/
def sameStall (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (k j : Nat) : Prop :=
  k < j ∧
  (∀ l, k ≤ l → l ≤ j →
    outstanding (sndState a (proj (tr.take l))) y = true ∧
    (sndState a (proj (tr.take l))).una = (sndState a (proj (tr.take j))).una) ∧
  (∀ l r m, k ≤ l → l < j → tr[l]? = some (.received r m) →
    r.seg.header.flags.ack = true → r.d.action = .process →
    zeroWindowRegime a (proj (tr.take l)) = false ∧
    zeroWindowRegime a (proj (tr.take (l + 1))) = false)

/-- A report on a first segment held by the lower layer (a SYN or data)
belongs to the same retry stall across its first wire send: the timeouts
counted while it was held carry across that send
(`retransmissionTimeouts_snoc_first_deferred_send`), so the stall is one.
Every intervening prefix must still have that oldest position and handoff
clock. As in `sameStall`, a processed ACK in the zero-window regime
(`zeroWindowRegime`) ends the stall. -/
def sameDeferredSynStall (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (k j : Nat) : Prop :=
  k < j ∧
  (∃ origin, deferredRtoOrigin a (tr.take k) = some origin ∧ origin.seq = y ∧
    ∀ l, k ≤ l → l ≤ j →
      earliestRtoPosition a (tr.take l) = some y ∧
      ordinaryRtoStallSince a (tr.take l) y = some origin.time) ∧
  (∀ l r m, k ≤ l → l < j → tr[l]? = some (.received r m) →
    r.seg.header.flags.ack = true → r.d.action = .process →
    zeroWindowRegime a (proj (tr.take l)) = false ∧
    zeroWindowRegime a (proj (tr.take (l + 1))) = false)

/-- R1 can retain the report for an uninterrupted physical or deferred first-segment stall. -/
def sameR1Stall (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (k j : Nat) : Prop :=
  sameStall a tr y k j ∨ sameDeferredSynStall a tr y k j

theorem sameR1Stall_of_take_eq (a : Agreed) (before after : List (Entry Message))
    (y : UInt32) (k j : Nat) (same : before.take j = after.take j)
    (stall : sameR1Stall a before y k j) : sameR1Stall a after y k j := by
  have takeEq (i : Nat) (within : i ≤ j) : after.take i = before.take i := by
    have taken := congrArg (fun history : List (Entry Message) => history.take i) same.symm
    simpa only [List.take_take, Nat.min_eq_left within] using taken
  have entry (i : Nat) (within : i < j) : after[i]? = before[i]? := by
    have selected := congrArg (fun history : List (Entry Message) => history[i]?) same.symm
    simpa only [List.getElem?_take_of_lt within] using selected
  rcases stall with ⟨order, sent, window⟩ | ⟨order, ⟨origin, selected, position, active⟩, window⟩
  · refine Or.inl ⟨order, ?_, ?_⟩
    · intro i later earlier
      rw [takeEq i earlier, ← same]
      exact sent i later earlier
    · intro i rx m later earlier received ack accepted
      rw [takeEq i (Nat.le_of_lt earlier), takeEq (i + 1) (by omega)]
      exact window i rx m later earlier ((entry i earlier).symm.trans received) ack accepted
  · refine Or.inr ⟨order, ⟨origin, ?_, position, ?_⟩, ?_⟩
    · rw [takeEq k (Nat.le_of_lt order)]
      exact selected
    · intro i later earlier
      rw [takeEq i earlier]
      exact active i later earlier
    · intro i rx m later earlier received ack accepted
      rw [takeEq i (Nat.le_of_lt earlier), takeEq (i + 1) (by omega)]
      exact window i rx m later earlier ((entry i earlier).symm.trans received) ack accepted

/-- RFC 9293 §3.8.3: "The following procedure MUST be used to handle
excessive retransmissions of data segments (MUST-20): ... (b) When the
number of transmissions of the same segment reaches or exceeds threshold
R1, pass negative advice (see Section 3.3.1.4 of [19]) to the IP layer, to
trigger dead-gateway diagnosis." "(e) TCP implementations SHOULD inform the
application of the delivery problem (unless such information has been disabled
by the application; see the "Asynchronous Reports" section (Section 3.9.1.8)),
when R1 is reached and before R2 (SHLD-9)." "SYN retransmissions MUST be
handled in the general way just described for data retransmissions, including
notification of the application layer" (RFC 9293 §3.8.3). RFC 9293 §3.9.1.8:
"the conditions that are reported asynchronously to the application MUST
include: ... Excessive retransmissions (see Section 3.8.3)" (MUST-47). RFC
9293 §3.8.6.1 (MUST-37): answered zero-window probes do not represent delivery
failure.

Once R1 is reached for a segment (not answered zero-window probes), before each
subsequent transmission negative advice has gone to IP, and the application has
been informed at least once during the current stall when an expiry of the stall
reached R1 while reports were on (the application can disable reports,
§3.9.1.8; a report owed when they are switched on goes at the next expiry).

The first <SYN,ACK> is not a transmission of the SYN: §3.8.3 (b) counts
"transmissions of the same segment", and the <SYN,ACK> that answers a crossing
SYN (§3.5, simultaneous open) is another segment at the SYN's sequence number
(as in `RetransmitTimingOk`). -/
def R1Ok (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i j x m z n y, i < j → tr[i]? = some (.sent x m) → tr[j]? = some (.sent z n) →
    streamSend a (proj (tr.take i)) x.seg = true → occupies x.seg y = true →
    streamSend a (proj (tr.take j)) z.seg = true → occupies z.seg y = true →
    ¬ (z.seg.isSynAck = true ∧ (sndState a (proj (tr.take j))).iss = some y ∧
      (ourSyns (proj (tr.take j))).any (·.isSynAck) = false) →
    reached a (tr.take j) y z.t (thresholds cfg a (tr.take j) y).1 = true →
    probesAnswered a (proj (tr.take j)) = false →
    (∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
      streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false) →
    (∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.negativeAdvice t)) ∧
    (∀ k₀ t₀, sameR1Stall a tr y k₀ j → tr[k₀]? = some (.timerExpired t₀) →
      reached a (tr.take (k₀ + 1)) y t₀ (thresholds cfg a (tr.take (k₀ + 1)) y).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameR1Stall a tr y k j ∧
        reached a (tr.take k) y t (thresholds cfg a (tr.take k) y).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission))) ∧
  (∀ i j x m z n, i < j → tr[i]? = some (.sent x m) → tr[j]? = some (.sent z n) →
    isWindowProbe a (tr.take i) x.seg = true → isWindowProbe a (tr.take j) z.seg = true →
    windowProbesReached a (tr.take j) z.t (windowThresholds cfg (tr.take j)).1 = true →
    windowProbesAnswered a (tr.take j) = false →
    (∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
      isWindowProbe a (tr.take k) w.seg = false) →
    (∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.negativeAdvice t)) ∧
    (∀ k₀ t₀, sameProbeStall a tr k₀ j → tr[k₀]? = some (.probeExpired t₀) →
      windowProbesReached a (tr.take (k₀ + 1)) t₀ (windowThresholds cfg (tr.take (k₀ + 1))).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameProbeStall a tr k j ∧
        windowProbesReached a (tr.take k) t (windowThresholds cfg (tr.take k)).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission)))

/-- `R1Ok`'s report clause for the send at `j` reads only the log before `j`. -/
theorem r1Report_of_take_eq {cfg : EndpointConfig} {a : Agreed} {tr tr' : List (Entry Message)}
    {y : UInt32} {j : Nat} (same : tr.take j = tr'.take j)
    (h : ∀ k₀ t₀, sameR1Stall a tr y k₀ j → tr[k₀]? = some (.timerExpired t₀) →
      reached a (tr.take (k₀ + 1)) y t₀ (thresholds cfg a (tr.take (k₀ + 1)) y).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameR1Stall a tr y k j ∧
        reached a (tr.take k) y t (thresholds cfg a (tr.take k) y).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission)) :
    ∀ k₀ t₀, sameR1Stall a tr' y k₀ j → tr'[k₀]? = some (.timerExpired t₀) →
      reached a (tr'.take (k₀ + 1)) y t₀ (thresholds cfg a (tr'.take (k₀ + 1)) y).1 = true →
      reportsOn cfg (tr'.take k₀) = true →
      ∃ k t, sameR1Stall a tr' y k j ∧
        reached a (tr'.take k) y t (thresholds cfg a (tr'.take k) y).1 = true ∧
        tr'[k]? = some (.report t .excessiveRetransmission) := by
  have takeEq (i : Nat) (within : i ≤ j) : tr'.take i = tr.take i := by
    have taken := congrArg (fun history : List (Entry Message) => history.take i) same.symm
    simpa only [List.take_take, Nat.min_eq_left within] using taken
  have entry (i : Nat) (within : i < j) : tr'[i]? = tr[i]? := by
    have selected := congrArg (fun history : List (Entry Message) => history[i]?) same.symm
    simpa only [List.getElem?_take_of_lt within] using selected
  intro k₀ t₀ stall₀ timer₀ hit₀ enabled
  have earlier₀ : k₀ < j := stall₀.elim (·.1) (·.1)
  rw [takeEq k₀ (Nat.le_of_lt earlier₀)] at enabled
  rw [takeEq (k₀ + 1) earlier₀] at hit₀
  rw [entry k₀ earlier₀] at timer₀
  obtain ⟨k, t, continuity, hit, reported⟩ :=
    h k₀ t₀ (sameR1Stall_of_take_eq a tr' tr y k₀ j same.symm stall₀) timer₀ hit₀ enabled
  have earlier : k < j := continuity.elim (·.1) (·.1)
  exact ⟨k, t, sameR1Stall_of_take_eq a tr tr' y k j same continuity,
    by rwa [takeEq k (Nat.le_of_lt earlier)], by rwa [entry k earlier]⟩

private theorem index_before_snoc {α : Type} {tr : List α} {e x : α} {i : Nat}
    (seen : (tr ++ [e])[i]? = some x) (different : e ≠ x) : i < tr.length := by
  by_contra outside
  have available := (List.getElem?_eq_some_iff.mp seen).1
  have terminal : i = tr.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at available
    omega
  subst i
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at seen
  exact different (Option.some.inj seen)

/-- An entry other than a physical send adds no new R1 obligation. -/
theorem r1Ok_snoc_nonSend (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (notSend : ∀ tx m, e ≠ .sent tx m)
    (ok : R1Ok cfg a tr) : R1Ok cfg a (tr ++ [e]) := by
  refine ⟨?_, ?_⟩
  · intro i j x m z n y order first retry firstSend firstOccupies secondSend secondOccupies
      notFirstSynAck reachedR1 unanswered previous
    have retryBound := index_before_snoc retry (notSend z n)
    have firstBound : i < tr.length := Nat.lt_trans order retryBound
    have firstPrefix : (tr ++ [e]).take i = tr.take i :=
      List.take_append_of_le_length (Nat.le_of_lt firstBound)
    have retryPrefix : (tr ++ [e]).take j = tr.take j :=
      List.take_append_of_le_length (Nat.le_of_lt retryBound)
    rw [firstPrefix] at firstSend
    rw [retryPrefix] at secondSend notFirstSynAck reachedR1 unanswered
    rw [List.getElem?_append_left firstBound] at first
    rw [List.getElem?_append_left retryBound] at retry
    have clean : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false := by
      intro k later earlier w o selected sent
      have inside := Nat.lt_trans earlier retryBound
      have selected' : (tr ++ [e])[k]? = some (.sent w o) := by
        rwa [List.getElem?_append_left inside]
      apply previous k later earlier w o selected'
      rwa [List.take_append_of_le_length (Nat.le_of_lt inside)]
    obtain ⟨advice, reports⟩ := ok.1 i j x m z n y order first retry firstSend firstOccupies
      secondSend secondOccupies notFirstSynAck reachedR1 unanswered clean
    refine ⟨?_, ?_⟩
    · obtain ⟨k, t, later, earlier, advised⟩ := advice
      exact ⟨k, t, later, earlier, by rwa [List.getElem?_append_left (Nat.lt_trans earlier retryBound)]⟩
    · intro k₀ t₀ stall₀ timer₀ hit₀ enabled
      have earlier₀ : k₀ < j := stall₀.elim (·.1) (·.1)
      have inside₀ := Nat.lt_trans earlier₀ retryBound
      rw [List.take_append_of_le_length (Nat.le_of_lt inside₀)] at enabled
      rw [List.take_append_of_le_length (Nat.succ_le_of_lt inside₀)] at hit₀
      rw [List.getElem?_append_left inside₀] at timer₀
      obtain ⟨k, t, continuity, hit, reported⟩ := reports k₀ t₀
        (sameR1Stall_of_take_eq a (tr ++ [e]) tr y k₀ j retryPrefix stall₀) timer₀ hit₀ enabled
      have earlier : k < j := continuity.elim (·.1) (·.1)
      have inside := Nat.lt_trans earlier retryBound
      exact ⟨k, t, sameR1Stall_of_take_eq a tr (tr ++ [e]) y k j retryPrefix.symm continuity,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt inside)],
        by rwa [List.getElem?_append_left inside]⟩

  · intro i j x m z n order first retry firstProbe secondProbe reachedR1 unanswered previous
    have retryBound := index_before_snoc retry (notSend z n)
    have firstBound : i < tr.length := Nat.lt_trans order retryBound
    have firstPrefix : (tr ++ [e]).take i = tr.take i :=
      List.take_append_of_le_length (Nat.le_of_lt firstBound)
    have retryPrefix : (tr ++ [e]).take j = tr.take j :=
      List.take_append_of_le_length (Nat.le_of_lt retryBound)
    rw [firstPrefix] at firstProbe
    rw [retryPrefix] at secondProbe reachedR1 unanswered
    rw [List.getElem?_append_left firstBound] at first
    rw [List.getElem?_append_left retryBound] at retry
    have clean : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        isWindowProbe a (tr.take k) w.seg = false := by
      intro k later earlier w o selected
      have inside := Nat.lt_trans earlier retryBound
      have selected' : (tr ++ [e])[k]? = some (.sent w o) := by
        rwa [List.getElem?_append_left inside]
      have clear := previous k later earlier w o selected'
      rwa [List.take_append_of_le_length (Nat.le_of_lt inside)] at clear
    obtain ⟨advice, reports⟩ := ok.2 i j x m z n order first retry firstProbe secondProbe
      reachedR1 unanswered clean
    refine ⟨?_, ?_⟩
    · obtain ⟨k, t, later, earlier, advised⟩ := advice
      exact ⟨k, t, later, earlier, by rwa [List.getElem?_append_left (Nat.lt_trans earlier retryBound)]⟩
    · intro k₀ t₀ stall₀ timer₀ hit₀ enabled
      have earlier₀ : k₀ < j := stall₀.1
      have inside₀ := Nat.lt_trans earlier₀ retryBound
      rw [List.take_append_of_le_length (Nat.le_of_lt inside₀)] at enabled
      rw [List.take_append_of_le_length (Nat.succ_le_of_lt inside₀)] at hit₀
      rw [List.getElem?_append_left inside₀] at timer₀
      obtain ⟨k, t, continuity, hit, reported⟩ := reports k₀ t₀
        (sameProbeStall_of_take_eq a (tr ++ [e]) tr k₀ j retryPrefix stall₀) timer₀ hit₀ enabled
      have earlier : k < j := continuity.1
      have inside := Nat.lt_trans earlier retryBound
      exact ⟨k, t, sameProbeStall_of_take_eq a tr (tr ++ [e]) k j retryPrefix.symm continuity,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt inside)],
        by rwa [List.getElem?_append_left inside]⟩

/- RFC 9293 §3.8.6.1, verbatim:

  A TCP implementation MAY keep its offered receive window closed
  indefinitely (MAY-8).  As long as the receiving TCP peer continues to
  send acknowledgments in response to the probe segments, the sending
  TCP peer MUST allow the connection to stay open (MUST-37).  This
  enables TCP to function in scenarios such as the "printer ran out of
  paper" situation described in Section 4.2.2.17 of [19].  The behavior
  is subject to the implementation's resource management concerns, as
  noted in [41].
-/

/- RFC 9293 §3.8.3, verbatim:

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
-/

/- RFC 9293 §3.8.6.1, verbatim:

  A TCP implementation MAY keep its offered receive window closed
  indefinitely (MAY-8).  As long as the receiving TCP peer continues to
  send acknowledgments in response to the probe segments, the sending
  TCP peer MUST allow the connection to stay open (MUST-37).  This
  enables TCP to function in scenarios such as the "printer ran out of
  paper" situation described in Section 4.2.2.17 of [19].  The behavior
  is subject to the implementation's resource management concerns, as
  noted in [41].
-/

/-- Evaluate the R2 threshold at the expiry itself. The current timeout
contributes to a timeout-count threshold. -/
def r2ReachedAtTimeout (a : Agreed) (tr : List (Entry Message)) (y : UInt32)
    (t : Nat) (r2 : Threshold) : Bool :=
  match r2 with
  | .timeouts _ | .timeoutsAndElapsed _ _ => reached a (tr ++ [.timerExpired t]) y t r2
  | .count _ | .elapsed _ => reached a tr y t r2
  | .both b c => r2ReachedAtTimeout a tr y t b && r2ReachedAtTimeout a tr y t c

/-- A retransmission timeout leaves both elapsed clocks unchanged while the
position is still outstanding. -/
theorem reached_elapsed_snoc_timeout (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t ms : Nat)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    reached a (tr ++ [.timerExpired t]) y t (.elapsed ms) = reached a tr y t (.elapsed ms) := by
  have hp : proj (tr ++ [.timerExpired t]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  have hs : stalledSince a (tr ++ [.timerExpired t]) y = stalledSince a tr y := by
    unfold stalledSince
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, hout]
    rfl
  have hz : probeTransmissions a (tr ++ [.timerExpired t]) y = probeTransmissions a tr y := by
    unfold probeTransmissions
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, hout]
    rfl
  simp only [reached, rtoStallSince, ordinaryRtoStallSince, rtoProbeSince, hp, hs, hz,
    deferredRtoOrigin_snoc_timer]

/-- At an outstanding position the current RTO contributes exactly one to
the R2 count unless a zero-window probe is still waiting to be started. -/
theorem r2ReachedAtTimeout_timeoutsAndElapsed (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t n ms : Nat)
    (holdest : earliestRtoPosition a tr = some y) :
    r2ReachedAtTimeout a tr y t (.timeoutsAndElapsed n ms) =
      (decide (n ≤ if rtoCounts a tr y then
          retransmissionTimeouts a tr y + 1 else retransmissionTimeouts a tr y) &&
        reached a (tr ++ [.timerExpired t]) y t (.elapsed ms)) := by
  simp [r2ReachedAtTimeout, reached, retransmissionTimeouts_snoc_timeout, holdest]

/-- An owed standalone ACK can pass a blocked SYN,ACK only while the oldest
outstanding position is ISS and the configured R2 threshold is reached. -/
def RetryAckThresholdOk (cfg : EndpointConfig) (a : Agreed) (before : List (Entry Message))
    (x : Tx) : Prop :=
  let wire := proj before
  retryAckForm a wire x.seg (owedReplies a wire) = true →
    ∃ y threshold, (sndState a wire).iss = some y ∧ earliestRtoPosition a before = some y ∧
      (thresholds cfg a before y).2 = some threshold ∧ reached a before y x.t threshold = true ∧
      probesAnswered a wire = false

theorem Replies.retryAckThreshold_of_nonStream {M : Type} {cfg a} {tr : List (Entry M)} {x : Tx}
    (nonStream : streamSend a (proj tr) x.seg = false) : RetryAckThresholdOk cfg a tr x := by
  dsimp only [RetryAckThresholdOk]
  intro form
  cases queue : owedReplies a (proj tr) with
  | nil => rw [queue] at form; cases form
  | cons head rest =>
    rw [queue] at form
    have bare := (Replies.retryAckForm_cons.mp form).2.1
    simp only [bareAck, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at bare
    obtain ⟨_, _, _, rst, _, keep⟩ := bare
    simp [streamSend, rst, keep] at nonStream

/-- RFC 9293 §3.8.3: "(c) When the number of transmissions of the same
segment reaches a threshold R2 greater than R1, close the connection." Once
R2 is reached, the segment is not transmitted again; when the timer next
expires the connection is closed in the response to that expiry
(`inResponse`). RFC 9293 §3.8.6.1: "As long as the
receiving TCP peer continues to send acknowledgments in response to the
probe segments, the sending TCP peer MUST allow the connection to stay open
(MUST-37)", so answered probes do not close it.

The first <SYN,ACK> is not a transmission of the SYN (as in `R1Ok` and
`RetransmitTimingOk`): the <SYN,ACK> that answers a crossing SYN (§3.10.7.3,
"form a SYN,ACK segment ... and send it") goes whatever R2 says, and the
connection closes at the next expiry. -/
def R2Ok (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ j z n, tr[j]? = some (.sent z n) → streamSend a (proj (tr.take j)) z.seg = true →
    ∀ y, occupies z.seg y = true → outstanding (sndState a (proj (tr.take j))) y = true →
    ¬ (z.seg.isSynAck = true ∧ (sndState a (proj (tr.take j))).iss = some y ∧
      (ourSyns (proj (tr.take j))).any (·.isSynAck) = false) →
    ∀ r2, (thresholds cfg a (tr.take j) y).2 = some r2 →
      (match r2 with
       | .count n => (effectiveTransmissions a (tr.take j) y).1 < n
       | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ =>
         reached a (tr.take j) y z.t r2 = false) ∨
      probesAnswered a (proj (tr.take j)) = true) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) → i + 1 < tr.length →
    ∀ y, earliestRtoPosition a (tr.take i) = some y →
    ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 → r2ReachedAtTimeout a (tr.take i) y t r2 = true →
    probesAnswered a (proj (tr.take i)) = false →
    ∃ k t', inResponse tr i k = true ∧
      (tr[k]? = some (.wire (.closed t' .timeout)) ∨
        (relistens a (proj (tr.take i)) = true ∧
          tr[k]? = some (.wire (.closed t' .toListenTimeout))))) ∧
  (∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ => RetryAckThresholdOk cfg a pe.1 x
    | _ => True) ∧
  (∀ j z n, tr[j]? = some (.sent z n) → isWindowProbe a (tr.take j) z.seg = true →
    ∀ r2, (windowThresholds cfg (tr.take j)).2 = some r2 →
      (match r2 with
       | .count n => (windowProbes a (tr.take j)).1 < n
       | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ =>
         windowProbesReached a (tr.take j) z.t r2 = false) ∨
      windowProbesAnswered a (tr.take j) = true) ∧
  (∀ i t, tr[i]? = some (.probeExpired t) → i + 1 < tr.length →
    ∀ r2, (windowThresholds cfg (tr.take i)).2 = some r2 →
    windowProbesReached a (tr.take (i + 1)) t r2 = true →
    windowProbesAnswered a (tr.take i) = false →
    ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.wire (.closed t' .timeout)))

/-- A threshold expiry at the end of the trace still needs its response. -/
abbrev NoPendingR2Timeout (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i t, tr[i]? = some (.timerExpired t) →
      ∀ y, earliestRtoPosition a (tr.take i) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
        r2ReachedAtTimeout a (tr.take i) y t r2 = true → probesAnswered a (proj (tr.take i)) = false →
        i + 1 < tr.length) ∧
  (∀ i t, tr[i]? = some (.probeExpired t) →
    ∀ r2, (windowThresholds cfg (tr.take i)).2 = some r2 →
    windowProbesReached a (tr.take (i + 1)) t r2 = true →
    windowProbesAnswered a (tr.take i) = false →
    i + 1 < tr.length)

/-- Appending a non-stream event preserves R2 when each earlier threshold timeout already has its response. -/
theorem R2Ok.snoc_nonStream {cfg a} {tr : List (Entry Message)} {e : Entry Message}
    (ok : R2Ok cfg a tr) (nonStream : ∀ x m, e = .sent x m → streamSend a (proj tr) x.seg = false)
    (nonProbe : ∀ x m, e = .sent x m → isWindowProbe a tr x.seg = false)
    (responded : NoPendingR2Timeout cfg a tr) : R2Ok cfg a (tr ++ [e]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j x m seen stream
    by_cases before : j < tr.length
    · rw [List.getElem?_append_left before] at seen
      rw [List.take_append_of_le_length before.le] at stream ⊢
      exact ok.1 j x m seen stream
    · have bound := (List.getElem?_eq_some_iff.mp seen).1
      simp only [List.length_append, List.length_singleton] at bound
      obtain rfl : j = tr.length := by omega
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at seen
      rw [List.take_left, nonStream x m seen] at stream
      cases stream
  · intro i t timer following y oldest threshold chosen hit unanswered
    have before : i < tr.length := by simpa using following
    rw [List.getElem?_append_left before] at timer
    rw [List.take_append_of_le_length before.le] at oldest chosen hit unanswered
    have next := responded.1 i t timer y oldest threshold chosen hit unanswered
    obtain ⟨k, date, during, response⟩ := ok.2.1 i t timer next y oldest threshold chosen hit unanswered
    have bound : k < tr.length := by
      rcases response with closed | ⟨_, closed⟩ <;> exact (List.getElem?_eq_some_iff.mp closed).1
    refine ⟨k, date, ?_⟩
    rw [inResponse_append _ _ _ _ bound.le, List.getElem?_append_left bound,
      List.take_append_of_le_length before.le]
    exact ⟨during, response⟩
  · intro pe member
    rw [prefixes_append_singleton, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact ok.2.2.1 pe old
    · cases e with
      | sent x m => exact Replies.retryAckThreshold_of_nonStream (nonStream x m rfl)
      | _ => trivial
  · intro j z n seen probe
    by_cases before : j < tr.length
    · rw [List.getElem?_append_left before] at seen
      rw [List.take_append_of_le_length before.le] at probe ⊢
      exact ok.2.2.2.1 j z n seen probe
    · have bound := (List.getElem?_eq_some_iff.mp seen).1
      simp only [List.length_append, List.length_singleton] at bound
      obtain rfl : j = tr.length := by omega
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at seen
      rw [List.take_left, nonProbe z n seen] at probe
      cases probe
  · intro i t timer following r2 threshold hit unanswered
    have before : i < tr.length := by simpa using following
    rw [List.getElem?_append_left before] at timer
    rw [List.take_append_of_le_length before.le] at threshold unanswered
    rw [List.take_append_of_le_length (Nat.succ_le_of_lt before)] at hit
    have next := responded.2 i t timer r2 threshold hit unanswered
    obtain ⟨k, date, during, closed⟩ := ok.2.2.2.2 i t timer next r2 threshold hit unanswered
    have bound : k < tr.length := (List.getElem?_eq_some_iff.mp closed).1
    refine ⟨k, date, ?_⟩
    rw [inResponse_append _ _ _ _ bound.le, List.getElem?_append_left bound]
    exact ⟨during, closed⟩

theorem R2Ok.snoc_nonSend {cfg a} {tr : List (Entry Message)} {e : Entry Message}
    (ok : R2Ok cfg a tr) (noSend : ∀ x m, e ≠ .sent x m) (responded : NoPendingR2Timeout cfg a tr) :
    R2Ok cfg a (tr ++ [e]) :=
  ok.snoc_nonStream (fun x m same => (noSend x m same).elim)
    (fun x m same => (noSend x m same).elim) responded

end TcpProtoSpec
