import TcpProtoSpec.Endpoint.LossDetection

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 6298 §3, verbatim:

  TCP MUST use Karn's algorithm [KP87] for taking RTT samples.  That
  is, RTT samples MUST NOT be made using segments that were
  retransmitted (and thus for which it is ambiguous whether the reply
  was for the first instance of the packet or a later instance).  The
  only case when TCP can safely take RTT samples from retransmitted
  segments is when the TCP timestamp option [JBB92] is employed, since
  the timestamp option removes the ambiguity regarding which instance
  of the data segment triggered the acknowledgment.
-/

/-- A sent segment whose positions were sent once only within the current
outstanding flight: no other transmission occurred while any occupied
position stayed continuously outstanding (RFC 6298 §3, Karn's algorithm).
Earlier transmissions from a prior 4 GiB sequence cycle that were already
acknowledged do not disqualify a fresh transmission. -/
def sentOnce (a : Agreed) (tr : List (Entry Message)) (i : Nat) (s : Tx) : Prop :=
  ∀ j, j < tr.length → j ≠ i → ∀ z m, tr[j]? = some (.sent z m) →
    streamSend a (proj (tr.take j)) z.seg = true →
    ∀ y, occupies s.seg y = true →
      (∀ l, min i j < l → l ≤ max i j → outstanding (sndState a (proj (tr.take l))) y = true) →
      occupies z.seg y = false

/- RFC 6298 §3, verbatim:

  3.  Taking RTT Samples

     TCP MUST use Karn's algorithm [KP87] for taking RTT samples.  That
     is, RTT samples MUST NOT be made using segments that were
     retransmitted (and thus for which it is ambiguous whether the reply
     was for the first instance of the packet or a later instance).  The
     only case when TCP can safely take RTT samples from retransmitted
     segments is when the TCP timestamp option [JBB92] is employed, since
     the timestamp option removes the ambiguity regarding which instance
     of the data segment triggered the acknowledgment.

     Traditionally, TCP implementations have taken one RTT measurement at
     a time (typically, once per RTT).  However, when using the timestamp
     option, each ACK can be used as an RTT sample.  RFC 1323 [JBB92]
     suggests that TCP connections utilizing large congestion windows
     should take many RTT samples per window of data to avoid aliasing
     effects in the estimated RTT.  A TCP implementation MUST take at
     least one RTT measurement per RTT (unless that is not possible per
     Karn's algorithm).

     For fairly modest congestion window sizes, research suggests that
     timing each segment does not lead to a better RTT estimator [AP99].
     Additionally, when multiple samples are taken per RTT, the alpha and
     beta defined in Section 2 may keep an inadequate RTT history.  A
     method for changing these constants is currently an open research
     question.
-/

/- RFC 9293 §3.8.1, verbatim:

  The RTO MUST be computed according to the algorithm in [10],
  including Karn's algorithm for taking RTT samples (MUST-18).
-/

/- RFC 7323 §4.1, verbatim:

   These TSval values are echoed in TSecr values in the reverse
   direction.  The difference between a received TSecr value and the
   current timestamp clock value provides an RTT measurement.
-/

/-- RFC 6298 §3: "TCP MUST use Karn's algorithm [KP87] for taking RTT
samples. That is, RTT samples MUST NOT be made using segments that were
retransmitted (and thus for which it is ambiguous whether the reply was for
the first instance of the packet or a later instance). The only case when
TCP can safely take RTT samples from retransmitted segments is when the TCP
timestamp option [JBB92] is employed, since the timestamp option removes
the ambiguity regarding which instance of the data segment triggered the
acknowledgment" (RFC 6298 §3). RFC 9293 §3.8.1: "The RTO MUST be computed according to
the algorithm in [10], including Karn's algorithm for taking RTT samples
(MUST-18)."

RFC 7323 §4.1: "The difference between a received TSecr value and the
current timestamp clock value provides an RTT measurement." Its event
summary (Appendix D) uses Snd.TSclock - SEG.TSecr, and §5.2 orders timestamp
values like sequence numbers, within 2^31 in unsigned 32-bit arithmetic.

A measurement R occurs in the immediate reaction burst after an arriving ACK
of new data (at most once per arriving ACK), and is either:
- Without Timestamps (Karn): `x.t - s.t` for a newly acknowledged stream
  segment `s` sent once, OR
- With Timestamps (`tsOkNow = true` over the log through the ACK, as
  `RttmOk` reads it, RFC 7323 §4.1): the arrival's own timestamp sample
  `x.d.rttSampleTicks`, which `RttmOk` (in `RecvOk`) makes the current
  timestamp clock less the TSecr of a received TSopt on an ACK that advances
  SND.UNA, with the echo not after the clock (its age below 2^31). The echoed
  value need not be one this end sent. A <SYN,ACK> carrying TSopt agrees
  Timestamps itself (§3.2), and its TSecr measures our SYN's RTT, a
  retransmitted SYN's included. -/
def RttSamplesOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ k t r, tr[k]? = some (.rtt t r) →
    ∃ j x m, j < k ∧ lastTrigger (tr.take k) = some (j, .received x m) ∧
      !((tr.take k).drop (j + 1)).any Entry.isRtt = true ∧
      let p := proj (tr.take j)
      acksNew a p x = true ∧
      ((∃ i s n, i < j ∧ tr[i]? = some (.sent s n) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a p) y = true ∧
            lt32 y (sndState a (p ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a (tr.take j) i s) ∨
       (tsOkNow a (p ++ [.received x]) = true ∧
        ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧ r = ticks.toNat))

/- RFC 6298 §3, verbatim:

  effects in the estimated RTT.  A TCP implementation MUST take at
  least one RTT measurement per RTT (unless that is not possible per
  Karn's algorithm).
-/

/-- With Timestamps, the arrival at `j` echoes in a TSecr the TSval of a
non-<RST> segment this end sent less than 2^31 ms before it (RFC 7323 §4.1:
"These TSval values are echoed in TSecr values in the reverse direction."; §5.2
orders timestamp values within 2^31). Only then does its TSecr give a valid
measurement. TSecr echoes TS.Recent (§3.2), and a received <RST>'s Timestamps
option "MUST NOT be used to update connection state information" (§5.2), so the
TSval of a reset this end sent is never echoed. RFC 7323 defines one Timestamps
option per segment; of a segment carrying more, the first is read, on both
sides. -/
def TsEchoRecent (tr : List (Entry Message)) (j : Nat) : Prop :=
  ∃ x m, tr[j]? = some (.received x m) ∧ ∃ q, x.seg.tsValues.head? = some q ∧
    ∃ k s n, k < j ∧ tr[k]? = some (.sent s n) ∧ s.seg.header.flags.rst = false ∧
      s.t ≤ x.t ∧ x.t - s.t < 2147483648 ∧
      ∃ v, s.seg.tsValues.head? = some v ∧ v.1 = q.2

/-- Karn permits an RTT sample when the ACK covers only singly sent data, no
intervening loss obscures timing, and the ACK acknowledges every octet of
the segment sent at `i` (RFC 6298 §3: the segment is measured from its
transmission to its acknowledgment, and a partial ACK does not acknowledge
it); with Timestamps a sample is possible when the ACK echoes a TSval
this end sent less than 2^31 ms before (`TsEchoRecent`). Timestamps are read
over the log through the ACK at `j` (`tr.take (j + 1)`), as `RttmOk` reads
them: a <SYN,ACK> carrying TSopt agrees them (RFC 7323 §3.2). -/
def RttSamplingPossible (a : Agreed) (tr : List (Entry Message)) (i j : Nat) : Prop :=
  (tsOkNow a (proj (tr.take (j + 1))) = false →
      (∀ i' s' n', i' < j → tr[i']? = some (.sent s' n') →
        streamSend a (proj (tr.take i')) s'.seg = true →
        (∃ y', occupies s'.seg y' = true ∧ outstanding (sndState a (proj (tr.take j))) y' = true ∧
          lt32 y' (sndState a (proj (tr.take (j + 1)))).una = true) →
        sentOnce a (tr.take j) i' s') ∧
      (∀ k e, i < k → k < j → tr[k]? = some e →
        match e with
        | .lossDetected _ _ | .timerExpired _ => False
        | .sent z _ => ∀ y', retransmits a (proj (tr.take k)) z.seg y' = false
        | _ => True) ∧
      (∀ s n, (tr.take j)[i]? = some (.sent s n) → ∀ y, occupies s.seg y = true →
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true)) ∧
  (tsOkNow a (proj (tr.take (j + 1))) = true → TsEchoRecent tr j)

private theorem withPrefixAux_append_rtt (acc l m : List Event) :
    withPrefixAux acc (l ++ m) = withPrefixAux acc l ++ withPrefixAux (acc ++ l) m := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

/-- The peer's handshake SYN segments of a log stay its handshake SYN
segments as the log grows. -/
theorem mem_peerSyns_append {p : List Event} {s : Segment} (q : List Event)
    (h : s ∈ peerSyns p) : s ∈ peerSyns (p ++ q) := by
  unfold peerSyns at h ⊢
  have hrx : rxs (p ++ q) = rxs p ++ rxs q := by simp [rxs, List.filterMap_append]
  have hwp : withPrefix (p ++ q) = withPrefix p ++ withPrefixAux p q := by
    simp [withPrefix, withPrefixAux_append_rtt]
  rw [hrx, hwp, List.find?_append, List.findSome?_append]
  simp only [List.filterMap_cons, List.filterMap_nil, id] at h ⊢
  revert h
  cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
    cases (withPrefix p).findSome? (fun pe => match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
        else none
      | _ => none) <;>
    first
    | (simp_all; done)
    | (simp_all; split <;> simp_all)

/-- Timestamps once in force stay in force as the log grows (RFC 7323 §3.2:
the negotiation reads the first handshake SYN segments of each side). -/
theorem tsOkNow_append_of_true {a : Agreed} {p : List Event} (q : List Event)
    (h : tsOkNow a p = true) : tsOkNow a (p ++ q) = true := by
  unfold tsOkNow handshakeSeen at h ⊢
  simp only [Bool.and_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hps, hos⟩, hts⟩, ⟨s, hs, hs'⟩⟩, ⟨o, ho, ho'⟩⟩ := h
  have hours : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
    simp [ourSyns, txs, List.filterMap_append, List.filter_append]
  obtain ⟨ps, hps'⟩ := Option.isSome_iff_exists.mp hps
  have hpsq : peerSyn (p ++ q) = some ps := by
    unfold peerSyn at hps' ⊢
    rw [show rxs (p ++ q) = rxs p ++ rxs q by simp [rxs, List.filterMap_append],
      List.find?_append, hps']
    rfl
  refine ⟨⟨⟨⟨by rw [hpsq]; rfl, ?_⟩, hts⟩, ⟨s, mem_peerSyns_append q hs, hs'⟩⟩,
    ⟨o, by rw [hours]; exact List.mem_append_left _ ho, ho'⟩⟩
  rw [hours]
  cases hp : ourSyns p with
  | nil => rw [hp] at ho; cases ho
  | cons _ _ => simp

theorem tsEchoRecent_append (tr tail : List (Entry Message)) (j : Nat) (hj : j < tr.length) :
    TsEchoRecent (tr ++ tail) j ↔ TsEchoRecent tr j := by
  unfold TsEchoRecent
  rw [List.getElem?_append_left hj]
  constructor
  · rintro ⟨x, m, hx, q, hq, k, s, n, hk, hs, rest⟩
    exact ⟨x, m, hx, q, hq, k, s, n, hk, by rwa [List.getElem?_append_left (by omega)] at hs, rest⟩
  · rintro ⟨x, m, hx, q, hq, k, s, n, hk, hs, rest⟩
    exact ⟨x, m, hx, q, hq, k, s, n, hk, by rwa [List.getElem?_append_left (by omega)], rest⟩

theorem rttSamplingPossible_append (a : Agreed) (tr tail : List (Entry Message))
    (i j : Nat) (hj : j < tr.length) :
    RttSamplingPossible a (tr ++ tail) i j ↔ RttSamplingPossible a tr i j := by
  have htake : ∀ {k}, k ≤ j + 1 → (tr ++ tail).take k = tr.take k :=
    fun hk => List.take_append_of_le_length (by omega)
  have hget : ∀ {k}, k < j → (tr ++ tail)[k]? = tr[k]? :=
    fun hk => List.getElem?_append_left (by omega)
  unfold RttSamplingPossible
  rw [htake (Nat.le_succ _), htake (Nat.le_refl _), tsEchoRecent_append tr tail j hj]
  refine and_congr_left fun _ => ?_
  constructor <;> intro h hts <;> obtain ⟨cover, gap, whole⟩ := h hts
  · refine ⟨?_, ?_, whole⟩
    · intro k tx n hk htx hstream hack
      exact cover k tx n hk (by rwa [hget hk]) (by rwa [htake (by omega)]) hack
    · intro k e hik hkj he
      have step := gap k e hik hkj (by rwa [hget hkj])
      cases e <;> try exact step
      simpa only [htake (show k ≤ j + 1 by omega)] using step
  · refine ⟨?_, ?_, whole⟩
    · intro k tx n hk htx hstream hack
      exact cover k tx n hk (by rwa [hget hk] at htx) (by rwa [htake (by omega)] at hstream) hack
    · intro k e hik hkj he
      have step := gap k e hik hkj (by rwa [hget hkj] at he)
      cases e <;> try exact step
      simpa only [htake (show k ≤ j + 1 by omega)] using step

/-- RFC 6298 §3: "A TCP implementation MUST take at least one RTT
measurement per RTT (unless that is not possible per Karn's algorithm)."
Between the transmission of a segment sent once and the end of the immediate
reaction burst of the ACK that acknowledges it, a measurement is made —
exempt without Timestamps when Karn's algorithm prevents unambiguous sampling
(either the ACK also newly acknowledges a retransmitted position, or a
retransmission / loss detection / RTO occurred between transmission `i` and
acknowledgment `j`). With Timestamps (`tsOkNow = true`), the measurement is
owed when the ACK echoes a TSval this end sent less than 2^31 ms before
(`TsEchoRecent`); an echo of no such TSval gives no valid measurement. -/
def RttPerRttOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → reactionEnd tr j < tr.length →
    tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

/-- `RttPerRttOk` for a connection that may have opened from a SYN cookie
(RFC 4987 §3.6): the same rule, except that the <SYN,ACK> of a cookie
connection (`cookie = true`) owes no measurement. Its send time is not
kept: the record rebuilt it from the <ACK> that acknowledges it. -/
def RttPerRttOkWith (cookie : Bool) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → reactionEnd tr j < tr.length →
    tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    (cookie = false ∨ s.seg.header.flags.syn = false) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

/-- `RttPerRttOk` gives the rule with any cookie flag. -/
theorem RttPerRttOk.withCookie {a : Agreed} {tr : List (Entry Message)}
    (h : RttPerRttOk a tr) (cookie : Bool) : RttPerRttOkWith cookie a tr :=
  fun i j s n x m hij hend hs hx _ => h i j s n x m hij hend hs hx

/-- Without a cookie the rule is `RttPerRttOk`. -/
theorem rttPerRttOkWith_false_iff (a : Agreed) (tr : List (Entry Message)) :
    RttPerRttOkWith false a tr ↔ RttPerRttOk a tr :=
  ⟨fun h i j s n x m hij hend hs hx => h i j s n x m hij hend hs hx (Or.inl rfl),
    fun h => h.withCookie false⟩

end TcpProtoSpec
