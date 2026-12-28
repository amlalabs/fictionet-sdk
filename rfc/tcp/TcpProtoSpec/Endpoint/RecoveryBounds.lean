import TcpProtoSpec.Endpoint.CongestionRecords
import TcpProtoSpec.Endpoint.RetransmitTiming
import TcpProtoSpec.Endpoint.RetryClocks

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 5681 §3.2, verbatim:

  1.  On the first and second duplicate ACKs received at a sender, a
      TCP SHOULD send a segment of previously unsent data per [RFC3042]
      provided that the receiver's advertised window allows, the total
      FlightSize would remain less than or equal to cwnd plus 2*SMSS,
      and that new data is available for transmission.  Further, the
      TCP sender MUST NOT change cwnd to reflect these two segments
      [RFC3042].  Note that a sender using SACK [RFC2018] MUST NOT send
      new data unless the incoming duplicate acknowledgment contains
      new SACK information.
-/

/- RFC 3042 §2, verbatim:

   Note: If the connection is using selective acknowledgments [RFC2018],
   the data sender MUST NOT send new segments in response to duplicate
   ACKs that contain no new SACK information, as a misbehaving receiver
   can generate such ACKs to trigger inappropriate transmission of data
   segments.
-/

/-- Whether an ACK acknowledging new data has arrived since the connection
entered ESTABLISHED (RFC 5681 §3.1 initial window segment-count bound). -/
def firstDataAcked (a : Agreed) (p : List Event) : Bool :=
  (withPrefix p).any fun pe => match pe.2 with
    | .received r => established a pe.1 && acksNew a pe.1 r
    | _ => false

/-- A payload octet of an actual prior stream transmission is still
outstanding; SYN and FIN sequence positions do not satisfy this observation. -/
def dataOutstanding (a : Agreed) (tr : List (Entry Message)) : Bool :=
  let st := sndState a (proj tr)
  (prefixes tr).any fun pe => match pe.2 with
    | .sent x _ => streamSend a (proj pe.1) x.seg &&
      (List.range x.seg.data.length).any fun i =>
        outstanding st (x.seg.firstDataSeq + UInt32.ofNat i)
    | _ => false

/-- Once actual loss recovery has been entered, the initial segment count
never governs this connection again. Fast recovery is witnessed by the
existing loss episode, whose detection has independent causal obligations.
An RTO qualifies only for outstanding payload in an established connection
with a nonzero effective window, excluding SYN loss and zero-window probes. -/
def recoveryEntered (a : Agreed) (tr : List (Entry Message)) : Bool :=
  (prefixes tr).any fun pe =>
    (established a (proj (pe.1 ++ [pe.2])) && (lossEpisode a (pe.1 ++ [pe.2])).1.isSome) ||
    match pe.2 with
    | .timerExpired _ => established a (proj pe.1) && dataOutstanding a pe.1 &&
      (0 < ((effectiveWindow a (proj pe.1)).map (·.2)).getD 0)
    | _ => false

theorem recoveryEntered_snoc (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (entered : recoveryEntered a tr = true) : recoveryEntered a (tr ++ [e]) = true := by
  unfold recoveryEntered at entered ⊢
  rw [prefixes_append_singleton, List.any_append]
  simp only [entered, Bool.true_or]

theorem recoveryEntered_append (a : Agreed) (tr tail : List (Entry Message))
    (entered : recoveryEntered a tr = true) : recoveryEntered a (tr ++ tail) = true := by
  induction tail generalizing tr with
  | nil => simpa only [List.append_nil] using entered
  | cons e tail ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (tr ++ [e]) (recoveryEntered_snoc a tr e entered)

theorem recoveryEntered_of_lossEpisode (a : Agreed) (tr : List (Entry Message))
    (live : established a (proj tr) = true) (episode : (lossEpisode a tr).1.isSome = true) :
    recoveryEntered a tr = true := by
  induction tr using List.reverseRecOn with
  | nil => simp [lossEpisode, prefixes, prefixesAux] at episode
  | append_singleton init e _ =>
    unfold recoveryEntered
    rw [prefixes_append_singleton, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    simp only [live, episode, Bool.true_and, Bool.true_or, Bool.or_true]

/-- The window bound of `CwndBoundOk` for payload octet `i` of segment `s`
sent after log `q` under congestion state `c`: within SND.UNA + min(cwnd, rwnd)
(RFC 5681 §2); the retransmission of the octet at SND.UNA into a zero window
(RFC 6298 (5.4)); no new octet goes there, the probe is empty (`isWindowProbe`); a
retransmission of an originally-in-window octet within cwnd (RFC 7323 §2.4
rule 4, RFC 9293 §3.8.6 MAY-7); a Limited Transmit octet within cwnd plus
2*SMSS and rwnd (RFC 3042 §2, RFC 5681 §3.2 step 1), with SACK only when
cwnd - pipe is at least one SMSS (RFC 6675 §5 step 3.3); or the retransmission of
the first unacknowledged segment in a loss episode (RFC 6582 §3.2 step 3). -/
def CwndOctetOk (a : Agreed) (q : List (Entry Message)) (s : Segment) (c : CongestionVars)
    (i : Nat) : Prop :=
  let p := proj q
  let st := sndState a p
  let limited := limitedTransmitAllowed a q && limitedTransmitRoom a q
  let rwnd := ((peerAckWindow a p).map (·.2)).getD 0
  let y := s.firstDataSeq + UInt32.ofNat i
  (y - st.una).toNat < min c.cwnd rwnd ∨
  (rwnd = 0 ∧ (y - st.una).toNat = 0 ∧ sentBefore a p y = true) ∨
  (sentBefore a p y = true ∧ OrigInWindow a p y ∧ (y - st.una).toNat < c.cwnd) ∨
  (limited = true ∧ sentBefore a p y = false ∧ (y - st.una).toNat < c.cwnd + 2 * c.smss ∧
    (y - st.una).toNat < rwnd) ∨
  ((lossEpisode a q).1.isSome = true ∧ s.firstDataSeq = st.una ∧ sentBefore a p y = true ∧
    (y - st.una).toNat < c.smss)

/-- `CwndOctetOk` decided disjunct by disjunct: named, so that deciding
`CwndBoundOk` on a concrete log stays within the default instance search. -/
instance decCwndOctetOk (a : Agreed) (q : List (Entry Message)) (s : Segment) (c : CongestionVars)
    (i : Nat) : Decidable (CwndOctetOk a q s c i) := by
  unfold CwndOctetOk OrigInWindow
  infer_instance

/-- RFC 5681 §2: "At any given time, a TCP MUST NOT send data with a sequence
number higher than the sum of the highest acknowledged sequence number and
the minimum of cwnd and rwnd." §3.1: the initial window MUST NOT be more than
2, 3, or 4 segments until the first data-acknowledging ACK or entry to loss
recovery, whichever occurs first. RFC 5681 §3.2 step 1: on
the first and second duplicate ACKs a TCP may send previously unsent data
while "the total FlightSize would remain less than or equal to cwnd plus
2*SMSS"; "a sender using SACK [RFC2018] MUST NOT send new data unless the
incoming duplicate acknowledgment contains new SACK information." (RFC 5681 §3.2 step 1) Zero-window
probes (MUST-36) and retransmissions of originally-in-window bytes past a
retracted rwnd (RFC 7323 §2.4 rule 4 / RFC 9293 §3.8.6 MAY-7, still bounded
by cwnd) are exempted from the rwnd cap. RFC 6582 §3.2 step 3: on a partial
ACK in fast recovery, "retransmit the first unacknowledged segment"; the
deflation may leave cwnd below one SMSS, and that retransmission is not
gated by cwnd. RFC 3042 §2: Limited Transmit segments are sent outside cwnd
("The congestion window (cwnd) MUST NOT be changed when these new
segments are transmitted"), so the initial window's segment count does
not count them. -/
def CwndBoundOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      streamSend a p x.seg = true → x.seg.data ≠ [] → established a p = true →
      ∃ c, congestionNow pe.1 = some c ∧ x.seg.data.length ≤ c.smss ∧
        (firstDataAcked a p = false → recoveryEntered a pe.1 = false → 0 < newOctets a p x.seg →
          limitedTransmitSend a pe.1 x.seg = false →
          let iwSegs := if synLost p then 1 else initialWindowSegments c.smss
          (((prefixes pe.1).filter fun q => match q.2 with
            | .sent t _ => established a (proj q.1) && streamSend a (proj q.1) t.seg &&
                0 < newOctets a (proj q.1) t.seg && !limitedTransmitSend a q.1 t.seg
            | _ => false).length) < iwSegs) ∧
        ∀ i < x.seg.data.length, CwndOctetOk a pe.1 x.seg c i
    | _ => True

/- Clause 2 uses the floor `max (e.segments / 2) 1`: when
`e.segments = 1`, `length * 2 ≤ 1` would forbid even the single retransmission
needed to repair the lost segment (`k = i` already gives `length ≥ 1`), whereas
RFC 5681 §3.1 equation (4) (`ssthresh = max (FlightSize / 2, 2*SMSS)`) shows
the halving rule never intends a zero send allowance.

RFC text (verbatim):
RFC 5681 4.3:
  Second, until all lost segments in the window of data in question are
  repaired, the number of segments transmitted in each RTT MUST be no
  more than half the number of outstanding segments when the loss was
  detected.

RFC 5681 3.1:
  ssthresh = max (FlightSize / 2, 2*SMSS)            (4)
-/
/-- The least RTT sample observed in `tr` so far (ms), or `none` before the
first RTT sample. Any interval shorter than `minRttSample` lies strictly inside
one RTT (RFC 5681 §4.3 per-RTT recovery transmission bound). -/
def minRttSample (tr : List (Entry Message)) : Option Nat :=
  tr.foldl (fun acc e => match e with
    | .rtt _ r => some (match acc with | none => r | some m => min m r)
    | _ => acc) none

/-- A processed ACK covers a segment's starting position cumulatively or
with an accepted in-flight SACK block. -/
def recoveryAckCovers (a : Agreed) (tr : List (Entry Message)) (x : Rx)
    (y : UInt32) : Bool :=
  let p := proj tr
  let before := sndState a p
  let after := sndState a (p ++ [.received x])
  x.d.action == .process && x.seg.header.flags.ack && outstanding before y &&
    (lt32 y after.una ||
      (sackAgreed p && le32 x.seg.header.ack before.nxt &&
        (x.seg.sackValues.flatten.any fun b =>
          lt32 before.una b.left && le32 b.right before.nxt && b.holds y)))

/-- The ACK covers the starting position of a segment sent in the interval,
including a retransmission. -/
def recoveryRoundAck (a : Agreed) (tr : List (Entry Message)) (start stop : Nat)
    (x : Rx) : Bool :=
  (List.range stop).any fun k =>
    decide (start ≤ k) &&
      match tr[k]? with
      | some (.sent z _) => streamSend a (proj (tr.take k)) z.seg &&
          decide (0 < z.seg.segLen) && recoveryAckCovers a (tr.take stop) x z.seg.header.seq
      | _ => false

/-- RFC 6298 defaults for standalone recovery traces. -/
def recoveryRtoProfile : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }

/-- Count the episode's sends until a received segment acknowledges a
segment sent in the interval, or the observed prefix ends. With negotiated
SACK, a received segment can also close the interval after one smoothed
round trip, with a one millisecond minimum. -/
def recoveryRoundBound (a : Agreed) (tr : List (Entry Message)) (i : Nat)
    (rto : RtoProfile := recoveryRtoProfile) : Bool :=
  match tr[i]?, (lossEpisode a (tr.take i)).1 with
  | some (.sent x _), some ep =>
    let stream := streamSend a (proj (tr.take i)) x.seg && decide (0 < x.seg.segLen)
    if !stream then true else
    let prior := tr.take i
    let marker := lossEpisodeStart a prior
    let smoothed := (rtoAfter rto a prior).estimate.map Prod.fst
    let roundTrip := max 1 (smoothed.getD rto.initial)
    let elapsed := fun (y : Rx) =>
      sackAgreed (proj prior) && decide ((x.t : Rat) + roundTrip ≤ (y.t : Rat))
    let endIndex := ((List.range tr.length).find? fun j =>
      decide (i < j) &&
        match tr[j]? with
        | some (.received y _) => recoveryRoundAck a tr i j y || elapsed y
        | _ => false).getD tr.length
    let count := ((List.range endIndex).filter fun k =>
      decide (i ≤ k) &&
        match tr[k]? with
        | some (.sent y _) => streamSend a (proj (tr.take k)) y.seg &&
            decide (0 < y.seg.segLen) && (lossEpisodeStart a (tr.take k) == marker)
        | _ => false).length
    decide (count ≤ max (ep.segments / 2) 1)
  | _, _ => true

/-- Every prefix of a loss-recovery round respects the original flight cap. -/
def RecoveryRoundOk (a : Agreed) (tr : List (Entry Message))
    (rto : RtoProfile := recoveryRtoProfile) : Prop :=
  ((List.range tr.length).all (fun i => recoveryRoundBound a tr i rto)) = true

private theorem recoveryRoundAck_snoc {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {start stop : Nat} {x : Rx} (hstop : stop ≤ tr.length) :
    recoveryRoundAck a (tr ++ [e]) start stop x = recoveryRoundAck a tr start stop x := by
  unfold recoveryRoundAck
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, ?_⟩
  all_goals
    have hlt := List.mem_range.mp hk
    have hktr : k < tr.length := Nat.lt_of_lt_of_le hlt hstop
    simp only [List.getElem?_append_left hktr, List.take_append_of_le_length (Nat.le_of_lt hktr),
      List.take_append_of_le_length hstop] at *
    exact h

private theorem recoveryRoundBound_snoc_noStreamSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {i : Nat} {rto : RtoProfile} (hi : i < tr.length)
    (he : ∀ s n, e = .sent s n → streamSend a (proj tr) s.seg = false) :
    recoveryRoundBound a (tr ++ [e]) i rto = recoveryRoundBound a tr i rto := by
  rw [recoveryRoundBound, recoveryRoundBound, List.getElem?_append_left hi,
    List.take_append_of_le_length (Nat.le_of_lt hi)]
  cases h : tr[i]? with
  | none => rfl
  | some entry =>
    cases entry <;> try rfl
    rename_i x n
    cases hLoss : (lossEpisode a (tr.take i)).1 with
    | none => rfl
    | some ep =>
      let smoothed := (rtoAfter rto a (tr.take i)).estimate.map Prod.fst
      let roundTrip := max 1 (smoothed.getD rto.initial)
      let feedback (log : List (Entry Message)) (j : Nat) :=
        decide (i < j) &&
          match log[j]? with
          | some (.received y _) =>
            recoveryRoundAck a log i j y ||
              (sackAgreed (proj (tr.take i)) &&
                decide ((x.t : Rat) + roundTrip ≤ (y.t : Rat)))
          | _ => false
      let sends (log : List (Entry Message)) (k : Nat) :=
        decide (i ≤ k) &&
          match log[k]? with
          | some (.sent y _) => streamSend a (proj (log.take k)) y.seg &&
              decide (0 < y.seg.segLen) && (lossEpisodeStart a (log.take k) == lossEpisodeStart a (tr.take i))
          | _ => false
      have hfeedback : (List.range tr.length).find? (feedback (tr ++ [e])) =
          (List.range tr.length).find? (feedback tr) := by
        apply List.find?_congr
        intro j hj
        have hjlt := List.mem_range.mp hj
        simp only [feedback, List.getElem?_append_left hjlt, recoveryRoundAck_snoc (Nat.le_of_lt hjlt)]
      have hsends : ∀ stop ≤ tr.length,
          ((List.range stop).filter (sends (tr ++ [e]))) = (List.range stop).filter (sends tr) := by
        intro stop hstop
        apply List.filter_congr
        intro k hk
        have hktr := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hstop
        simp only [sends, List.getElem?_append_left hktr, List.take_append_of_le_length (Nat.le_of_lt hktr)]
      have hlast : sends (tr ++ [e]) tr.length = false := by
        simp only [sends, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        cases e <;> simp [he]
      have hcounts :
          (List.range (((List.range (tr ++ [e]).length).find? (feedback (tr ++ [e]))).getD
              (tr ++ [e]).length)).filter (sends (tr ++ [e])) =
          (List.range (((List.range tr.length).find? (feedback tr)).getD tr.length)).filter (sends tr) := by
        rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append, hfeedback]
        cases hfound : (List.range tr.length).find? (feedback tr) with
        | some stop =>
          have hstop := Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hfound))
          simpa using hsends stop hstop
        | none =>
          cases hfinal : feedback (tr ++ [e]) tr.length with
          | true => simpa [List.find?_cons, hfinal] using hsends tr.length (Nat.le_refl _)
          | false =>
            simpa [List.find?_cons, hfinal, List.range_succ, List.filter_append, hlast] using
              hsends tr.length (Nat.le_refl _)
      change (if !(streamSend a (proj (tr.take i)) x.seg && decide (0 < x.seg.segLen)) then true else
          decide (((List.range (((List.range (tr ++ [e]).length).find? (feedback (tr ++ [e]))).getD
            (tr ++ [e]).length)).filter (sends (tr ++ [e]))).length ≤ max (ep.segments / 2) 1)) =
        (if !(streamSend a (proj (tr.take i)) x.seg && decide (0 < x.seg.segLen)) then true else
          decide (((List.range (((List.range tr.length).find? (feedback tr)).getD tr.length)).filter
            (sends tr)).length ≤ max (ep.segments / 2) 1))
      rw [hcounts]

/-- Appending a receive can close a recovery round. An entry without a
stream send leaves every checked round's transmission count unchanged. -/
theorem recoveryRoundOk_snoc_noStreamSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {rto : RtoProfile} (h : RecoveryRoundOk a tr rto)
    (he : ∀ s n, e = .sent s n → streamSend a (proj tr) s.seg = false) :
    RecoveryRoundOk a (tr ++ [e]) rto := by
  unfold RecoveryRoundOk at h ⊢
  apply List.all_eq_true.mpr
  intro i hi
  have hle : i ≤ tr.length := by
    have := List.mem_range.mp hi
    simpa using this
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · rw [recoveryRoundBound_snoc_noStreamSend hlt he]
    exact List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  · simp only [recoveryRoundBound, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    cases e <;> try rfl
    rename_i x m
    have control := he x m rfl
    cases (lossEpisode a tr).1
    · rfl
    · simp [control]

/-- An entry that transmits no segment preserves the recovery-round bound. -/
theorem recoveryRoundOk_snoc_nonSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {rto : RtoProfile} (h : RecoveryRoundOk a tr rto)
    (he : ∀ s n, e ≠ .sent s n) : RecoveryRoundOk a (tr ++ [e]) rto :=
  recoveryRoundOk_snoc_noStreamSend h (fun s n sent => (he s n sent).elim)

/-- The end of the minimum-RTT window from `i` by acknowledgment: the first
received entry after `i` that acknowledges, cumulatively or by SACK, the start
of a segment sent from `i` on (`recoveryRoundAck`, as `recoveryRoundBound`
reads it), or the log's end. -/
def recoveryAckEndAt (a : Agreed) (tr : List (Entry Message)) (i j : Nat) : Bool :=
  decide (i < j) &&
    match tr[j]? with
    | some (.received y _) => recoveryRoundAck a tr i j y
    | _ => false

/-- The first entry at which `recoveryAckEndAt` holds, or the log's end. -/
def recoveryAckEnd (a : Agreed) (tr : List (Entry Message)) (i : Nat) : Nat :=
  ((List.range tr.length).find? (recoveryAckEndAt a tr i)).getD tr.length

/-- The stream sends with octets of the loss episode running at `i`, from `i`
on, sent before `t + r` and before an acknowledgment of a segment sent from
`i` on (`recoveryAckEnd`): the sends of one round trip when `r` is the least
RTT sample (RFC 5681 §4.3). -/
def minRttWindowCount (a : Agreed) (tr : List (Entry Message)) (i t r : Nat) : Nat :=
  ((List.range (recoveryAckEnd a tr i)).filter fun k => decide (i ≤ k) &&
    match tr[k]? with
    | some (.sent z _) => decide (z.t < t + r) &&
        streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
        (lossEpisodeStart a (tr.take k) == lossEpisodeStart a (tr.take i))
    | _ => false).length

private theorem recoveryAckEnd_snoc_le {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {i : Nat} :
    recoveryAckEnd a (tr ++ [e]) i = recoveryAckEnd a tr i ∨
      (recoveryAckEnd a tr i = tr.length ∧ recoveryAckEnd a (tr ++ [e]) i = tr.length + 1) := by
  unfold recoveryAckEnd
  rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append]
  have hc : (List.range tr.length).find? (recoveryAckEndAt a (tr ++ [e]) i) =
      (List.range tr.length).find? (recoveryAckEndAt a tr i) := by
    apply List.find?_congr
    intro j hj
    have hjlt := List.mem_range.mp hj
    simp only [recoveryAckEndAt, List.getElem?_append_left hjlt,
      recoveryRoundAck_snoc (Nat.le_of_lt hjlt)]
  rw [hc]
  cases hf : (List.range tr.length).find? (recoveryAckEndAt a tr i) with
  | some j => left; rfl
  | none =>
    cases hl : recoveryAckEndAt a (tr ++ [e]) i tr.length with
    | true => left; simp [hl]
    | false => right; simp [hl]

/-- Appending an entry that is no stream send keeps every minimum-RTT window's
count. -/
theorem minRttWindowCount_snoc_noStreamSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {i t r : Nat} (hi : i < tr.length)
    (he : ∀ s n, e = .sent s n → streamSend a (proj tr) s.seg = false) :
    minRttWindowCount a (tr ++ [e]) i t r = minRttWindowCount a tr i t r := by
  unfold minRttWindowCount
  have hle : recoveryAckEnd a tr i ≤ tr.length := by
    unfold recoveryAckEnd
    cases hf : (List.range tr.length).find? (recoveryAckEndAt a tr i) with
    | none => simp
    | some j =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]; omega
  have hcongr : ∀ stop, stop ≤ tr.length →
      ((List.range stop).filter fun k => decide (i ≤ k) &&
        match (tr ++ [e])[k]? with
        | some (.sent z _) => decide (z.t < t + r) &&
            streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
            (lossEpisodeStart a ((tr ++ [e]).take k) == lossEpisodeStart a ((tr ++ [e]).take i))
        | _ => false) =
      ((List.range stop).filter fun k => decide (i ≤ k) &&
        match tr[k]? with
        | some (.sent z _) => decide (z.t < t + r) &&
            streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
            (lossEpisodeStart a (tr.take k) == lossEpisodeStart a (tr.take i))
        | _ => false) := by
    intro stop hstop
    apply List.filter_congr
    intro k hk
    have hk' := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hstop
    simp only [List.getElem?_append_left hk', List.take_append_of_le_length (Nat.le_of_lt hk'),
      List.take_append_of_le_length (Nat.le_of_lt hi)]
  rcases recoveryAckEnd_snoc_le (a := a) (tr := tr) (e := e) (i := i) with h | ⟨h1, h2⟩
  · rw [h, hcongr _ hle]
  · rw [h2, h1, List.range_succ, List.filter_append, hcongr _ (Nat.le_refl _)]
    have hlast : ((tr.length :: []).filter fun k => decide (i ≤ k) &&
        match (tr ++ [e])[k]? with
        | some (.sent z _) => decide (z.t < t + r) &&
            streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
            (lossEpisodeStart a ((tr ++ [e]).take k) == lossEpisodeStart a ((tr ++ [e]).take i))
        | _ => false) = [] := by
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, List.take_left' rfl]
      cases e with
      | sent z n => simp [he z n rfl]
      | _ => simp
    rw [hlast, List.append_nil]

/-- Appending entries that send nothing keeps every minimum-RTT window's count. -/
theorem minRttWindowCount_append_noSend {a : Agreed} {tr es : List (Entry Message)}
    {i t r : Nat} (hi : i < tr.length) (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) :
    minRttWindowCount a (tr ++ es) i t r = minRttWindowCount a tr i t r := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    rw [← List.append_assoc, minRttWindowCount_snoc_noStreamSend
      (by simp only [List.length_append]; omega)
      (fun s n h => absurd h (hes e (by simp) s n))]
    exact ih (fun e' he' => hes e' (by simp [he']))

/-- RFC 5681 §4.3, the general principles of loss recovery algorithms.

* "when the first loss in a window of data is detected, ssthresh MUST be set
  to no more than the value given by equation (4)": the immediate reaction
  burst after the first `lossDetected` of an episode includes a congestion
  record with ssthresh at most equation (4) over the FlightSize then.
* "until all lost segments in the window of data in question are repaired,
  the number of segments transmitted in each RTT MUST be no more than half
  the number of outstanding segments when the loss was detected": between
  an episode send and the first acknowledgment covering the start of a
  segment sent in the round, at most `max (e.segments / 2) 1` segments go
  out. With SACK, an arriving segment also ends the interval once the
  send is at least one smoothed RTT old (at least one millisecond).
  The initial RTO supplies the interval until the estimator has a sample.
  The floor
  `1` is the minimum needed to retransmit the lost segment when `e.segments = 1`,
  consistent with equation (4)'s non-zero floor.
* "after all loss in the given window of segments has been successfully
  retransmitted, cwnd MUST be set to no more than ssthresh and congestion
  avoidance MUST be used to further increase cwnd": the immediate reaction
  burst after the repairing ACK includes a congestion record with cwnd at
  most ssthresh; then, until the next loss or timeout, cwnd grows by at most
  SMSS per ACK and at most SMSS between a segment's transmission and its ACK.
* RFC 5681 4.3: "Loss in two successive windows of data, or the loss of a retransmission,
  should be taken as two indications of congestion and, therefore, cwnd
  (and ssthresh) MUST be lowered twice in this case": a loss detected of a
  position sent again during the episode (a retransmission), or the first
  loss of an episode at a position in the window immediately succeeding the
  previous episode, is followed in its immediate reaction burst by a
  congestion record that lowers cwnd and ssthresh again (subject to RFC 5681's
  `SMSS` and `2*SMSS` floors), with ssthresh at most equation (4).

Clauses 4 and 5 of `LossRecoveryOk` hold after a repairing ACK until the
next loss detection, RTO expiry, or subsequent `cwnd` reduction after the
repairing ACK's reaction burst (e.g., an RFC 5681 §4.1 idle restart setting
`cwnd ≤ RW < ssthresh`, after which §3.1 slow start resumes:
"Therefore, a TCP SHOULD set cwnd to no more than RW before beginning
transmission if the TCP has not sent data in an interval exceeding the
retransmission timeout", RFC 5681 §4.1). -/
def LossRecoveryOk (a : Agreed) (tr : List (Entry Message))
    (rto : RtoProfile := recoveryRtoProfile) : Prop :=
  (∀ i t y, tr[i]? = some (.lossDetected t y) → reactionEnd tr i < tr.length →
    (lossEpisode a (tr.take i)).1 = none →
    ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss) ∧
  RecoveryRoundOk a tr rto ∧
  (∀ i x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
    reactionEnd tr i < tr.length →
    ∃ k t c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t c) ∧ c.cwnd ≤ c.ssthresh) ∧
  (∀ i x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
    ∀ k t c, reactionEnd tr i ≤ k → tr[k]? = some (.congestion t c) →
    cubicOn (tr.take k) = false →
    (∀ j, i < j → j < k → ∀ e, tr[j]? = some e →
      (match e with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ j →
           ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    ∀ pc, congestionNow (tr.take k) = some pc →
      c.cwnd ≤ pc.cwnd + c.smss) ∧
  (∀ i j s n x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
    ∀ i' , i < i' → i' < j → tr[i']? = some (.sent s n) →
    streamSend a (proj (tr.take i')) s.seg = true →
    ∀ x' m', tr[j]? = some (.received x' m') →
    (∃ y, occupies s.seg y = true ∧
      (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    let hi := reactionEnd tr j - 1
    (∀ k, i < k → k ≤ hi → ∀ e, tr[k]? = some e →
      (match e with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range tr.length).filter (fun k => i' < k ∧ k ≤ hi)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i' hi) ∧
  (∀ i t y, tr[i]? = some (.lossDetected t y) → reactionEnd tr i < tr.length →
    let p := proj (tr.take i)
    let ep := lossEpisode a (tr.take i)
    ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
      (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
    ∃ k t' c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      congestionNow (tr.take i) = some pc ∧
      (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss) ∧
  (∀ i s n e r, tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → (lossEpisode a (tr.take i)).1 = some e →
    minRttSample (tr.take i) = some r → 0 < s.seg.segLen →
    minRttWindowCount a tr i s.t r ≤ max (e.segments / 2) 1)

end TcpProtoSpec
