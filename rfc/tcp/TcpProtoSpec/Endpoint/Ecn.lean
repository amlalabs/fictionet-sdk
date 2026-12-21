import TcpProtoSpec.Endpoint.CongestionRecords

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 3168 §5, verbatim:

  Upon the receipt by an ECN-Capable transport of a single CE packet,
  the congestion control algorithms followed at the end-systems MUST be
  essentially the same as the congestion control response to a *single*
  dropped packet.  For example, for ECN-Capable TCP the source TCP is
  required to halve its congestion window for any window of data
  containing either a packet drop or an ECN indication.
-/

/-- Whether the `.congestion` entry immediately following `pre` is a
fast-recovery or loss-episode (including NewReno partial-ACK) deflation of
artificial dupACK inflation rather than a new congestion reduction
(RFC 5681 §3.2 step 6, §4.3; RFC 3168 §6.1.2). With SACK, the recovery
machinery adjusts the window on every ACK in loss recovery, a duplicate one
included (RFC 6675 §5 step C: "cwnd - pipe >= 1 SMSS"; the pipe limit, like
Linux PRR, RFC 6937 §3); that change is recovery deflation too, not a new
response to congestion. -/
def isRecoveryDeflation (a : Agreed) (pre : List (Entry Message)) : Bool :=
  match lastTrigger pre with
  | some (j, .received x _) =>
    !(pre.drop (j + 1)).any Entry.isCongestion &&
    (acksNew a (proj (pre.take j)) x || sackAgreed (proj (pre.take j))) &&
    (inRecovery a (pre.take j) || (lossEpisode a (pre.take j)).1.isSome)
  | _ => false

/- RFC 3168 §5, verbatim:

  Upon the receipt by an ECN-Capable transport of a single CE packet,
  the congestion control algorithms followed at the end-systems MUST be
  essentially the same as the congestion control response to a *single*
  dropped packet.
-/

/-- The reaction that follows `pre` answers a congestion signal: a processed
ECN-Echo ACK on a connection that may mark (RFC 3168 §6.1.2), a third
duplicate ACK that enters fast retransmit (RFC 5681 §3.2, RFC 6582 §3.2), a
retransmission timer expiry (RFC 5681 §3.1) or a loss detection (RFC 5681
§4.3). RFC 3168 §6.1.2 lets a sender skip a second reaction in the same
window ("TCP should not react to congestion indications more than once every
window of data"), so only a reaction to congestion makes the window
"reduced"; a cut for another reason (an idle restart, a voluntary cut) is
not a response to a dropped packet (RFC 3168 §5). -/
def congestionSignal (a : Agreed) (pre : List (Entry Message)) : Bool :=
  match lastTrigger pre with
  | some (j, .received x _) =>
    (x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj (pre.take j))) ||
      entersFastRecovery a (pre.take j) x
  | some (j, .timerExpired _) => !onlyZeroWindowProbeOutstanding a (proj (pre.take j))
  | some (_, .lossDetected _ _) => true
  | _ => false

/-- A committed SYN,ACK repeats our outstanding handshake at its original wire sequence. -/
def repeatsOutstandingSynAck (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  s.isSynAck && !(sndState a p).synAcked &&
    (ourSyns p).any (fun previous => previous.isSynAck && previous.header.seq == s.header.seq)

/-- Unbounded stream offset (`sentNew`) at the most recent congestion window
reduction in `tr` (`.timerExpired _` outside a lone zero-window probe
(`onlyZeroWindowProbeOutstanding = false`), `.lossDetected _ _`, and, when they
answer a congestion signal (`congestionSignal`), `.wire (.cwndReduced _)` and
non-deflation `.congestion` reductions; and `cwnd ≤ smss` congestion
responses to a fresh `ECE = 1`). Safe across 32-bit sequence wraparound (RFC 3168
§§5, 6.1.2).

An echo is fresh when no reduction already covers its window on the history
before the triggering ACK (`reducedThisWindow` of `pe.1.take j` is false):
TCP "should not react to congestion indications more than once every window
of data" (RFC 3168 §6.1.2), so a `cwnd ≤ smss` record after a stale echo (for example recovery deflation
during the fast-retransmit window) is no new reduction. The scan carries the
prior offset `acc`; only reactions lie between the trigger and the record, and
they add no sent octets, so a reduction among them leaves the same offset
either way. -/
def lastReductionOffset (a : Agreed) (tr : List (Entry Message)) : Option Nat :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent tx _ =>
        if repeatsOutstandingSynAck a (proj pe.1) tx.seg then some (sentNew a pe.1) else acc
    | .wire (.cwndReduced _) =>
        if congestionSignal a pe.1 then some (sentNew a pe.1) else acc
    | .timerExpired _ =>
        if onlyZeroWindowProbeOutstanding a (proj pe.1) then acc else some (sentNew a pe.1)
    | .lossDetected _ _ =>
        some (sentNew a pe.1)
    | .congestion _ c =>
        match congestionNow pe.1 with
        | some pc =>
          let strictDrop := decide (c.cwnd < pc.cwnd) && !isRecoveryDeflation a pe.1 &&
            congestionSignal a pe.1
          let floorEce := decide (c.cwnd ≤ c.smss) &&
            (match lastTrigger pe.1 with
             | some (j, .received x _) =>
               x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj (pe.1.take j)) &&
                 (match acc with
                  | some off => !(decide (ackedStreamOffset a (proj (pe.1.take j)) < off ∨
                      sentNew a (pe.1.take j) ≤ off))
                  | none => true)
             | some (j, .timerExpired _) => !onlyZeroWindowProbeOutstanding a (proj (pe.1.take j))
             | _ => false)
          if strictDrop || floorEce then some (sentNew a pe.1) else acc
        | none => acc
    | _ => acc) none

theorem lastReductionOffset_sent (a : Agreed) (p : List (Entry Message)) (tx : Tx) (more : SendMore) :
    lastReductionOffset a (p ++ [.sent tx more]) =
      if repeatsOutstandingSynAck a (proj p) tx.seg then some (sentNew a p) else lastReductionOffset a p := by
  unfold lastReductionOffset
  rw [prefixes_append_singleton, List.foldl_append]
  rfl

/-- Whether a congestion reduction has already occurred in the current flight
window: either bytes from that window remain unacknowledged
(`ackedStreamOffset < off`) or no new data has been transmitted since that
reduction (`sentNew ≤ off`), in unbounded `Nat` (RFC 3168 §6.1.2 "more
than once every window of data"). -/
def reducedThisWindow (a : Agreed) (tr : List (Entry Message)) : Bool :=
  match lastReductionOffset a tr with
  | some off => decide (ackedStreamOffset a (proj tr) < off ∨ sentNew a tr ≤ off)
  | none => false

/- RFC 3168 §6.1.2, verbatim:

  TCP should not react to congestion indications more than once every
  window of data (or more loosely, more than once every round-trip
  time). That is, the TCP sender's congestion window should be reduced
  only once in response to a series of dropped and/or CE packets from a
  single window of data.
-/

/- RFC 3168 §6.1.2, verbatim:

  After the source TCP reduces its congestion window in response to a
  CE packet, incoming acknowledgments that continue to arrive can
  "clock out" outgoing packets as allowed by the reduced congestion
  window.  If the congestion window consists of only one MSS (maximum
  segment size), and the sending TCP receives an ECN-Echo ACK packet,
  then the sending TCP should in principle still reduce its congestion
  window in half. However, the value of the congestion window is
  bounded below by a value of one MSS.  If the sending TCP were to
  continue to send, using a congestion window of 1 MSS, this results in
  the transmission of one packet per round-trip time.  It is necessary
  to still reduce the sending rate of the TCP sender even further, on
  receipt of an ECN-Echo packet when the congestion window is one.  We
  use the retransmit timer as a means of reducing the rate further in
  this circumstance.  Therefore, the sending TCP MUST reset the
  retransmit timer on receiving the ECN-Echo packet when the congestion
  window is one.  The sending TCP will then be able to send a new
  packet only when the retransmit timer expires.
-/

/-- The expiry that permits traffic after a one-segment ECN pacing hold. -/
def Entry.ecnHoldExpiry? : Entry Message → Option Nat
  | .timerExpired t | .ecnHoldReleased t => some t
  | _ => none

/-- A record that leaves the hold in place cannot supply a new expiry. -/
theorem ecnHoldExpiry_snoc_lt {tr : List (Entry Message)} {e : Entry Message} {i t : Nat}
    (found : (tr ++ [e])[i]?.bind Entry.ecnHoldExpiry? = some t)
    (kept : e.ecnHoldExpiry? = none) : i < tr.length := by
  by_contra! notBefore
  rw [List.getElem?_append_right notBefore] at found
  by_cases atEnd : i = tr.length
  · subst i
    simp [kept] at found
  · have past : 1 ≤ i - tr.length := by omega
    rw [List.getElem?_eq_none (by simpa using past)] at found
    cases found

/-- RFC 3168 §6.1.2: "the sending TCP MUST reset the retransmit timer on
receiving the ECN-Echo packet when the congestion window is one. The
sending TCP will then be able to send a new packet only when the
retransmit timer expires." Subject to RFC 3168 §6.1.2's once-per-window
rule (`reducedThisWindow = false`), after a fresh ECN-Echo ACK arrives
with cwnd at one segment: (1) new data (`0 < newOctets`, not retransmissions
or FIN) goes out only after a timer expiry at least one RTO after that ACK,
and (2) the retransmit timer cannot expire earlier than `x.t + RTO` after
that fresh ECE ACK. Repeated ECE echoes for the same window do not push
the retransmit timer again. -/
def EceTimerOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
    reducedThisWindow a (tr.take i) = false →
    ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) → 0 < newOctets a (proj (tr.take j)) s.seg →
      ∃ k t, i < k ∧ k < j ∧ (tr[k]?.bind Entry.ecnHoldExpiry?) = some t ∧
        (x.t : Rat) + rtoAtReaction p a tr i ≤ (t : Rat)) ∧
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
    reducedThisWindow a (tr.take i) = false →
    ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
    ∀ k t, i < k → (tr[k]?.bind Entry.ecnHoldExpiry?) = some t →
      (∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
        e'.ecnHoldExpiry? = none) →
      (x.t : Rat) + rtoAtReaction p a tr i ≤ (t : Rat))

/-- RFC 3168 §5 / §6.1.2 (MUST): when an ECN-capable sender (`ecnMayMark = true`)
receives a processed ACK with `ECE = 1` in `ESTABLISHED`, unless a congestion
reduction already occurred in the current window of data, it MUST reduce
`ssthresh` (per equation (4)) and halve `cwnd` (down to at least `SMSS`) before
sending any subsequent data segment. The SHOULD NOT clause against increasing
`cwnd` on an `ECE = 1` ACK is `EcnNoIncreaseOk` in `EndpointRecommended`, so
RFC 5681 §3.2 step-4 dup-ACK inflation in fast recovery is never blocked. -/
def EcnResponseOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i x m pc, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
    reducedThisWindow a (tr.take i) = false →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) →
      streamSend a (proj (tr.take j)) s.seg = true → s.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then
            max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
          else max (pc.cwnd / 2) c.smss)

/- RFC 3168 §6.1.2, verbatim:

  When an ECN-Capable TCP sender reduces its congestion window for any
  reason (because of a retransmit timeout, a Fast Retransmit, or in
  response to an ECN Notification), the TCP sender sets the CWR flag in
  the TCP header of the first new data packet sent after the window
  reduction.
-/

/-- RFC 3168 §§6.1.1, 6.1.2: once ECT has been set on the connection, every
congestion reduction (excluding fast-recovery exit deflation, and including
timeout or fresh processed `ECE = 1` at `cwnd ≤ smss`) emits
`.wire (.cwndReduced _)` before the next new non-probe data segment is sent
(so `cwrPending` becomes `true` and `SendRules` sets `CWR`); a cut to no less
than the old window rescaled to the new SMSS (`pc.cwnd * c.smss / pc.smss`,
rounded down: the path-MTU rescale of the initial window) is no reduction; and every
`.wire (.cwndReduced _)` must be justified by a fresh reduction, timeout,
loss, or fresh processed `ECE = 1` (`reducedThisWindow = false`) since the
previous `.wire (.cwndReduced _)` (preventing repeated fake `CWR = 1`). -/
def CwndReducedOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i t c pc, tr[i]? = some (.congestion t c) → congestionNow (tr.take i) = some pc →
    (c.cwnd < pc.cwnd ∧ c.cwnd < pc.cwnd * c.smss / pc.smss) → isRecoveryDeflation a (tr.take i) = false →
    ectEver (proj (tr.take i)) = true →
    ∀ j x m, i < j → tr[j]? = some (.sent x m) →
      x.seg.header.flags.syn = false → newData a (proj (tr.take j)) x.seg = true →
      isProbe a (proj (tr.take j)) x.seg = false →
      ∃ k t', i < k ∧ k < j ∧ tr[k]? = some (.wire (.cwndReduced t'))) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∀ j x m, i < j → tr[j]? = some (.sent x m) →
      x.seg.header.flags.syn = false → newData a (proj (tr.take j)) x.seg = true →
      isProbe a (proj (tr.take j)) x.seg = false →
      ∃ k t', i < k ∧ k < j ∧ tr[k]? = some (.wire (.cwndReduced t'))) ∧
  (∀ i x m pc, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    congestionNow (tr.take i) = some pc → pc.cwnd ≤ pc.smss →
    reducedThisWindow a (tr.take i) = false →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) →
      s.seg.header.flags.syn = false → newData a (proj (tr.take j)) s.seg = true →
      isProbe a (proj (tr.take j)) s.seg = false →
      ∃ k t', i < k ∧ k < j ∧ tr[k]? = some (.wire (.cwndReduced t'))) ∧
  (∀ i t, tr[i]? = some (.wire (.cwndReduced t)) →
    ∃ j < i,
      (∀ k, j < k → k < i → ∀ t', tr[k]? ≠ some (.wire (.cwndReduced t'))) ∧
      ((∃ t' c pc, tr[j]? = some (.congestion t' c) ∧ congestionNow (tr.take j) = some pc ∧
          c.cwnd < pc.cwnd ∧ isRecoveryDeflation a (tr.take j) = false) ∨
       (∃ t', tr[j]? = some (.timerExpired t')) ∨
       (∃ t' y, tr[j]? = some (.lossDetected t' y)) ∨
       (∃ x m, tr[j]? = some (.received x m) ∧
          x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
          ecnMayMark (proj (tr.take j)) = true ∧
          reducedThisWindow a (tr.take j) = false)))

end TcpProtoSpec
