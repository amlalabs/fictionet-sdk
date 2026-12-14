import TcpProtoSpec.Endpoint.Congestion

namespace TcpProtoSpec

variable {Message : Type}

/-- One congestion record `c` after the log `tr`, with `pc` the record
before. The record answers `lastTrigger tr`: the last entry before it that
is not one TCP makes beside its records (an RTT sample, a congestion
record, a restart after idle, a report or a cwnd reduction:
`Entry.isReaction`), with the log before that entry. A segment sent, the
clearing of SRTT and RTTVAR and negative advice are not among those, so
each can be what a record answers; a record answering one of them falls
under "anything else" below. Only the first record after a trigger answers
it; a later one, with a record already between the trigger and it, only
lowers cwnd and ssthresh.

* The first record, at the end of the handshake, is IW (RFC 5681 §3.1): at
  most `initialWindow`; "the SYN/ACK and the acknowledgment of the SYN/ACK
  MUST NOT increase the size of the congestion window"; "if the SYN or
  SYN/ACK is lost, the initial window used by a sender after a correctly
  transmitted SYN MUST be one segment consisting of at most SMSS bytes".
* An ACK of new data: in fast recovery, "When the next ACK arrives that
  acknowledges previously unacknowledged data, a TCP MUST set cwnd to
  ssthresh (the value set in step 2)" (RFC 5681 §3.2 step 6); otherwise "During slow
  start, a TCP increments cwnd by at most SMSS bytes for each ACK received
  that cumulatively acknowledges new data" (RFC 5681 §3.1), and in congestion avoidance
  "MUST NOT increment cwnd by more than SMSS bytes" (RFC 5681 §3.1).
  With CUBIC on, slow start is as above ("When _cwnd_ is no more than
  _ssthresh_, CUBIC MUST employ a slow start algorithm", RFC 9438 §4.10).
  In congestion avoidance cwnd stays within RFC 9438's own growth, which
  has two cases. Outside the Reno-friendly region (the concave and convex
  regions, RFC 9438 §§4.4, 4.5), `_cwnd_` is incremented by
  `(target - cwnd)/cwnd` for each received new ACK, with target capped at
  RFC 9438 §4.2 "1.5 * cwnd", so each ACK raises cwnd by at most SMSS (RFC 5681
  §3.1: "MUST NOT increment cwnd by more than SMSS bytes"). In the
  Reno-friendly region, RFC 9438 §4.3: "CUBIC checks whether W_cubic(_t_)
  is less than _W_est_. If so, CUBIC is in the Reno-friendly region and
  _cwnd_ SHOULD be set to _W_est_ at each reception of a new ACK"; that
  step may exceed SMSS, so cwnd is then bounded by the log's `W_est`
  bound instead. Both cases are bounded from the log by
  `cubicCaBounds`. A cwnd kept in whole segments meets both.
* The first and second duplicate ACKs: "the TCP sender MUST NOT change cwnd
  to reflect these two segments" (RFC 5681 §3.2 step 1).
* The third: "When the third duplicate ACK is received, a TCP MUST set
  ssthresh to no more than the value given in equation (4). When [RFC3042]
  is in use, additional data sent in limited transmit MUST NOT be included
  in this calculation." (RFC 5681 §3.2 step 2) "cwnd set to ssthresh plus
  3*SMSS" (RFC 5681 §3.2 step 3).
* Later ones: "For each additional duplicate ACK received (after the
  third), cwnd MUST be incremented by SMSS" (RFC 5681 §3.2 step 4).
* A timer expiry: "When a TCP sender detects segment loss using the
  retransmission timer and the given segment has not yet been resent by way
  of the retransmission timer, the value of ssthresh MUST be set to no more
  than the value given in equation (4)" (RFC 5681 §3.1); "when ... the given segment has
  already been retransmitted by way of the retransmission timer at least
  once, the value of ssthresh is held constant" (RFC 5681 §3.1); "upon a
  timeout ... cwnd MUST be set to no more than the loss window, LW, which equals 1
  full-sized segment" (RFC 5681 §3.1).
* Anything else (an ECN-Echo, RFC 3168 §6.1.2) only lowers cwnd and
  ssthresh.

The restart after an idle period (§4.1) is not a congestion record: it is
an `.idleRestart` entry, checked by `IdleRestartStepOk`, and answers no
cause, so a cause before it still needs its own record.

§3: "a TCP MUST NOT be more aggressive than the following algorithms allow
(that is, MUST NOT send data when the value of cwnd computed by the
following algorithms would not allow the data to be sent)", so each value
is at most what the algorithm sets, and ssthresh never grows. -/
/- RFC 5681 §3.2, verbatim:

  6.  When the next ACK arrives that acknowledges previously
      unacknowledged data, a TCP MUST set cwnd to ssthresh (the value
      set in step 2).  This is termed "deflating" the window.
-/

def CongestionStepOk (a : Agreed) (tr : List (Entry Message)) (pc : Option CongestionVars)
    (c : CongestionVars) : Prop :=
  let p := proj tr
  match pc with
  | none =>
    established a p = true ∧ c.cwnd ≤ initialWindow c.smss ∧ (synLost p = true → c.cwnd ≤ c.smss)
  | some pc =>
    (c.ssthresh ≤ pc.ssthresh ∨
      (match lastTrigger tr with
       | some (j, e) =>
         !(tr.drop (j + 1)).any Entry.isCongestion = true ∧
         match e with
         | .received x _ =>
           entersFastRecovery a (tr.take j) x = true
         | .timerExpired _ => earliestOutstanding a (proj (tr.take j)) ≠ none
         | .lossDetected _ _ => True
         | _ => False
       | none => False)) ∧
    match lastTrigger tr with
    | some (j, e) =>
      if (tr.drop (j + 1)).any Entry.isCongestion then
        c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
      else
        let pre := tr.take j
        let q := proj pre
        match e with
        | .received x _ =>
          if acksNew a q x then
            (if (lossEpisode a pre).1.isSome then
               if repairs a pre x then c.cwnd ≤ c.ssthresh
               else
                 let acked := ((sndState a (q ++ [.received x])).una - (sndState a q).una).toNat
                 if sackAgreed q then c.cwnd ≤ pc.cwnd + c.smss
                 else c.cwnd ≤ pc.cwnd - acked + (if c.smss ≤ acked then c.smss else 0)
             else if inRecovery a pre then c.cwnd ≤ pc.ssthresh
             else if cubicOn pre then
               (if pc.cwnd ≤ pc.ssthresh then c.cwnd ≤ pc.cwnd + c.smss
                else (c.cwnd ≤ pc.cwnd + c.smss ∨ c.cwnd ≤ (cubicCaBounds a tr).2) ∧
                  c.cwnd ≤ (cubicCaBounds a tr).1)
             else c.cwnd ≤ pc.cwnd + c.smss)
          else if isDuplicateAck a q x then
            let dups := dupAcks a (tr.take (j + 1))
            if dups ≤ 2 ∧ inRecovery a pre = false ∧ (lossEpisode a pre).1 = none then
              c.cwnd ≤ pc.cwnd
            else if inRecovery a pre = true ∨ (lossEpisode a pre).1.isSome = true then
              c.cwnd ≤ pc.cwnd + c.smss ∧ c.ssthresh ≤ pc.ssthresh
            else if entersFastRecovery a pre x then
              c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q - limitedSent a pre) c.smss ∧
              c.cwnd ≤ c.ssthresh + 3 * c.smss
            else c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
          else c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
        | .timerExpired _ =>
          if earliestOutstanding a q = none then
            c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
          else
            c.cwnd ≤ c.smss ∧
            (if resentByTimer a pre then c.ssthresh = pc.ssthresh
             else c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q) c.smss)
        | .lossDetected t y =>
          if fastRetransmitLoss a pre t y then
            c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q - limitedSent a pre) c.smss ∧
            c.cwnd ≤ c.ssthresh + 3 * c.smss
          else
            c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q) c.smss ∧
            (c.cwnd ≤ pc.cwnd ∨ c.cwnd ≤ c.ssthresh + 3 * c.smss)
        | .icmp _ ic =>
          if ic.sourceQuench then c.cwnd = pc.cwnd ∧ c.ssthresh = pc.ssthresh
          else c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
        | _ => c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
    | none => c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh

/- RFC 5681 §2, verbatim:

  SENDER MAXIMUM SEGMENT SIZE (SMSS): The SMSS is the size of the
     largest segment that the sender can transmit.  This value can be
     based on the maximum transmission unit of the network, the path
     MTU discovery [RFC1191, RFC4821] algorithm, RMSS (see next item),
     or other factors.  The size does not include the TCP/IP headers
     and options.
-/

/- RFC 5681 §4.3, verbatim:

  The non-SACK algorithms use "partial acknowledgments" (ACKs that
  cover previously unacknowledged data, but not all the data
  outstanding when loss was detected) to trigger retransmissions.
  [...]
  Finally, after all loss in the given window of segments has been
  successfully retransmitted, cwnd MUST be set to no more than ssthresh
  and congestion avoidance MUST be used to further increase cwnd.
-/

/- RFC 3168 §6.1.2, verbatim:

   the TCP source should not decrease the slow-start threshold, ssthresh,
   if it has been decreased within the last round trip time.
-/

/-- A larger path MTU was confirmed (RFC 4821, RFC 1191 §6.3; `.pathMtuConfirmed`)
since the last congestion record. -/
def pathConfirmedSinceRecord (tr : List (Entry Message)) : Bool :=
  (tr.reverse.takeWhile (!·.isCongestion)).any fun e => match e with
    | .wire (.pathMtuConfirmed _ _) => true
    | _ => false

/- RFC 7323 §3.2, verbatim:

   Once TSopt has been successfully negotiated, that is both <SYN> and
   <SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST>
   segment for the duration of the connection, and SHOULD be sent in an
   <RST> segment (see Section 5.2 for details).
-/

/- RFC 1191 §6.4, verbatim:

   TCP implementations that follow the "slow-start" congestion-avoidance
   algorithm [4] typically calculate and cache several other values
   derived from the PMTU.  It may be simpler to receive asynchronous
   notification when the PMTU changes, so that these variables may be
   updated.
-/

/- RFC 791 §3.1, verbatim:

        The option begins with the option type code.  The second octet
        is the option length which includes the option type code and the
        length octet, the pointer octet, and length-3 octets of route
        data.
        [...]
        A route data is composed of a series of internet addresses.
        Each internet address is 32 bits or 4 octets.
  [...]
    The internet header padding is used to ensure that the internet
    header ends on a 32 bit boundary.  The padding is zero.
-/

/-- IPoptionsize of a segment sent with the source route `r` (RFC 9293
§3.7.1: "IPoptionsize is the size of any IPv4 options or IPv6 extension
headers associated with a TCP connection"). The only IP option this
endpoint interface hands IP is the source route of §3.9.2.1 (MUST-51 to
MUST-53), the IPv4 IP Source Route Option: 3 octets and 4 per address
(RFC 791 §3.1), padded to a 32-bit boundary. §3.9.2.1 names no IPv6 form,
so on IPv6 the route adds none here. Any options IP inserts for its own
purposes are inside MMS_S (RFC 1122 §3.3.3: "<IP header size> in this
equation will be 20, unless the IP reserves space to insert IP options for
its own purposes"). -/
def sourceRouteOptionSize (v : IpVersion) : Option (List Nat) → Nat
  | some r => match v with
    | .v4 => (3 + 4 * r.length + 3) / 4 * 4
    | .v6 => 0
  | none => 0

/-- The IP options every segment of the connection carries at least: the
source route the application gave (MUST-51, MUST-52), or, on a passively
opened connection, the smallest of the return routes it may have saved
(MUST-53, `IpFieldsOk`); none otherwise. -/
def routeOptionFloor (net : Network) (tr : List (Entry Message)) : Nat :=
  match userRoute tr with
  | some r => sourceRouteOptionSize net.version (some r)
  | none =>
    if (lastCall tr fun c => match c with
        | .openPassive _ => some true
        | .openActive .. => some false
        | _ => none) == some true then
      (((returnRoutes tr).map fun r => sourceRouteOptionSize net.version (some r)).min?).getD 0
    else 0

/-- The largest segment the sender can transmit after `tr`, in data octets
(RFC 5681 §2: "The SMSS is the size of the largest segment that the sender
can transmit. This value can be based on the maximum transmission unit of
the network, the path MTU discovery [RFC1191, RFC4821] algorithm, RMSS (see
next item), or other factors. The size does not include the TCP/IP headers
and options."): Eff.snd.MSS (RFC 9293 §3.7.1, MUST-16) with SendMSS in
force, MMS_S from the IP layer and its path-MTU state (`pathLimit`; under
PAWS every segment is sent with DF within it, RFC 7323 §5.7), the TCP
header every segment carries (20 octets, 32 with the Timestamps option once
it is agreed, RFC 7323 §3.2: "the TSopt MUST be sent in every non-<RST>
segment"; the Data Offset counts 32-bit words, RFC 9293 §3.1), and the IP
options every segment carries (`routeOptionFloor`). -/
def smssCap (lcfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry Message)) : Nat :=
  effSndMss (sendMssNow net.version a (proj tr)) (pathLimit (lcfg.pathVersion net.version) (proj tr))
    (fixedHeaderLen + (if tsOkNow a (proj tr) then 12 else 0)) (routeOptionFloor net tr)

/-- RFC 5681 §4.1: "a TCP SHOULD set cwnd to no more than RW before
beginning transmission if the TCP has not sent data in an interval
exceeding the retransmission timeout"; "For the purposes of this standard,
we define RW = min(IW,cwnd)." An `.idleRestart t c` record after the log
`tr`: the last segment with data was sent more than the RTO before `t`
(`IdleRestartOk`'s own test), `c.cwnd` is at most RW, and ssthresh and SMSS
are kept. -/
def IdleRestartStepOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (c : CongestionVars) : Prop :=
  ∃ pc, congestionNow tr = some pc ∧
    c.cwnd ≤ min (initialWindow pc.smss) pc.cwnd ∧ c.ssthresh = pc.ssthresh ∧ c.smss = pc.smss ∧
    ∀ t0, ((txs (proj tr)).filter (fun x => !x.seg.data.isEmpty)).getLast?.map (·.t) = some t0 →
      (t0 : Rat) + (rtoAfter p a tr).rto < t

/-- The only outstanding sequence position is the octet first transmitted
as a probe into a closed peer window. An advancing ACK clears that origin,
even when the same wire sequence number is used again after wraparound. -/
def onlyZeroWindowProbeOutstanding (a : Agreed) (p : List Event) : Bool :=
  let zero q := adoptedZero a q
  (zero p && flightSize a p == 1) &&
    (withPrefix p).foldl (fun probe pe =>
      let before := sndState a pe.1
      match pe.2 with
      | .sent x =>
        probe || (zero pe.1 && before.synAcked && before.nxt == before.una &&
          x.seg.firstDataSeq == before.una && x.seg.data.length == 1 && x.seg.segLen == 1)
      | .received _ => probe && (sndStep a before pe).una == before.una
      | .closed .. => false
      | _ => probe) false

/-- Every congestion record follows the rules, SMSS is no more than the
largest segment the sender can transmit (`smssCap`: SendMSS and the current
path limit, less the headers and options every segment carries, RFC 5681
§2) and does not rise again unless a larger path MTU was confirmed
since the last record (SMSS is "the size of the largest segment that the
sender can transmit", RFC 5681 §2: the rules that use it as a count of
segments, the initial window's segment count of §3.1 and the `IsLost` octet
count of RFC 6675 §4, must not read a size the sender lowered for the moment
and then raised again), and mandatory congestion reductions on loss timeout (RFC 5681
§3.1, only when data is outstanding — not an idle ECN timer expiry per RFC
3168 §6.1.2 — including `ssthresh` via equation (4) on the first timeout for
a segment) and recovery exit outside a multi-loss `lossEpisode` (RFC 5681
§3.2 step 6, §4.3) are recorded before any subsequent data segment is sent.
So is a new SMSS after a path-MTU reduction that leaves the sender unable to
transmit a segment of the recorded SMSS. RFC 1191 §6.4 describes
updating values derived from the PMTU when the path MTU changes. RFC 5681
§2 defines SMSS. -/
def CongestionRecordsOk (lcfg : LocalConfig) (p : RtoProfile) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  (∀ pe ∈ prefixes tr, match pe.2 with
    | .congestion _ c => CongestionStepOk a pe.1 (congestionNow pe.1) c ∧
        c.smss ≤ smssCap lcfg net a pe.1 ∧
        (∀ pc, congestionNow pe.1 = some pc → c.smss ≤ pc.smss ∨ pathConfirmedSinceRecord pe.1 = true)
    | .idleRestart t c => IdleRestartStepOk p a pe.1 t c
    | _ => True) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → (congestionNow (tr.take i)).isSome = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∀ j x m, i < j → tr[j]? = some (.sent x m) →
      streamSend a (proj (tr.take j)) x.seg = true → x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.smss ∧
        (resentByTimer a (tr.take i) = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    acksNew a (proj (tr.take i)) x = true → inRecovery a (tr.take i) = true →
    (lossEpisode a (tr.take i)).1.isNone = true →
    ∀ pc, congestionNow (tr.take i) = some pc →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) →
      streamSend a (proj (tr.take j)) s.seg = true → s.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ pc.ssthresh) ∧
  (∀ i t n, tr[i]? = some (.wire (.pathMtuReduced t n)) →
    ∀ pc, congestionNow (tr.take i) = some pc → smssCap lcfg net a (tr.take (i + 1)) < pc.smss →
    ∀ j s m, i < j → tr[j]? = some (.sent s m) →
      streamSend a (proj (tr.take j)) s.seg = true → s.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c))

private theorem old_entry_of_snoc {tr : List (Entry Message)} {e wanted : Entry Message}
    {i : Nat} (found : (tr ++ [e])[i]? = some wanted) (different : e ≠ wanted) :
    i < tr.length ∧ tr[i]? = some wanted := by
  by_cases earlier : i < tr.length
  · rw [List.getElem?_append_left earlier] at found
    exact ⟨earlier, found⟩
  · have bound := (List.getElem?_eq_some_iff.mp found).1
    have index : i = tr.length := by
      simp only [List.length_append, List.length_singleton] at bound
      omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    exact (different (Option.some.inj found)).elim

/-- A new congestion record must respect the current path limit and the
recorded SMSS until the log confirms a larger path. -/
def CongestionRecordOk (lcfg : LocalConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) (c : CongestionVars) : Prop :=
  CongestionStepOk a tr (congestionNow tr) c ∧ c.smss ≤ smssCap lcfg net a tr ∧
    (∀ pc, congestionNow tr = some pc → c.smss ≤ pc.smss ∨ pathConfirmedSinceRecord tr = true)

/-- A non-send entry preserves the existing congestion obligations. A new
congestion record must additionally satisfy the conditions at the old prefix,
and so must a restart after idle. -/
theorem CongestionRecordsOk.snoc_nonSend
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network} {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message}
    (h : CongestionRecordsOk lcfg p net a tr)
    (notSent : ∀ x m, e ≠ .sent x m)
    (record : ∀ t c, e = .congestion t c → CongestionRecordOk lcfg net a tr c)
    (restart : ∀ t c, e = .idleRestart t c → IdleRestartStepOk p a tr t c := by
      intro _ _ h; cases h) :
    CongestionRecordsOk lcfg p net a (tr ++ [e]) := by
  have atOld {i : Nat} (hi : i < tr.length) :
      (tr ++ [e])[i]? = tr[i]? := List.getElem?_append_left hi
  have prefixOld {i : Nat} (hi : i ≤ tr.length) :
      (tr ++ [e]).take i = tr.take i := List.take_append_of_le_length hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pe member
    rw [prefixes_append_singleton, List.mem_append] at member
    rcases member with old | new
    · exact h.1 pe old
    · simp only [List.mem_singleton] at new
      subst pe
      cases e <;> dsimp only
      · exact record _ _ rfl
      · exact restart _ _ rfl
  · intro i t ti est cong out probe j x m ij sent stream payload
    obtain ⟨hj, sentOld⟩ := old_entry_of_snoc sent (notSent x m)
    have hi : i < tr.length := Nat.lt_trans ij hj
    rw [atOld hi] at ti
    rw [prefixOld (Nat.le_of_lt hi)] at est cong out probe ⊢
    rw [prefixOld (Nat.le_of_lt hj)] at stream
    obtain ⟨k, t', c, ik, kj, record, cwnd, ss⟩ :=
      h.2.1 i t ti est cong out probe j x m ij sentOld stream payload
    exact ⟨k, t', c, ik, kj, by rw [atOld (Nat.lt_trans kj hj)]; exact record, cwnd, ss⟩
  · intro i x m received advances recovery episode pc record j seg info ij sent stream payload
    obtain ⟨hj, sentOld⟩ := old_entry_of_snoc sent (notSent seg info)
    have hi : i < tr.length := Nat.lt_trans ij hj
    rw [atOld hi] at received
    rw [prefixOld (Nat.le_of_lt hi)] at advances recovery episode record
    rw [prefixOld (Nat.le_of_lt hj)] at stream
    obtain ⟨k, t, c, ik, kj, old, cwnd⟩ :=
      h.2.2.1 i x m received advances recovery episode pc record j seg info ij sentOld stream payload
    exact ⟨k, t, c, ik, kj, by rw [atOld (Nat.lt_trans kj hj)]; exact old, cwnd⟩
  · intro i t n feedback pc record cap j seg info ij sent stream payload
    obtain ⟨hj, sentOld⟩ := old_entry_of_snoc sent (notSent seg info)
    have hi : i < tr.length := Nat.lt_trans ij hj
    rw [atOld hi] at feedback
    rw [prefixOld (Nat.le_of_lt hi)] at record
    rw [prefixOld (by omega : i + 1 ≤ tr.length)] at cap
    rw [prefixOld (Nat.le_of_lt hj)] at stream
    obtain ⟨k, t', c, ik, kj, old⟩ :=
      h.2.2.2 i t n feedback pc record cap j seg info ij sentOld stream payload
    exact ⟨k, t', c, ik, kj, by rw [atOld (Nat.lt_trans kj hj)]; exact old⟩

/-- An entry without a send, a congestion record or a restart after idle
preserves the existing congestion observations and their ordering. -/
theorem CongestionRecordsOk.snoc_nonSend_nonRecord
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network} {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message}
    (h : CongestionRecordsOk lcfg p net a tr)
    (notSent : ∀ x m, e ≠ .sent x m) (notRecord : ∀ t c, e ≠ .congestion t c)
    (notRestart : ∀ t c, e ≠ .idleRestart t c := by intro _ _ h; cases h) :
    CongestionRecordsOk lcfg p net a (tr ++ [e]) :=
  h.snoc_nonSend notSent (fun t c existsRecord => (notRecord t c existsRecord).elim)
    (fun t c existsRestart => (notRestart t c existsRestart).elim)

/-- The largest SMSS recorded in congestion entries with index in `(lo, hi]`. -/
def maxSmssInRange (tr : List (Entry Message)) (lo hi : Nat) : Nat :=
  (((List.range tr.length).filter (fun k => lo < k ∧ k ≤ hi)).filterMap fun k =>
    match tr[k]? with
    | some (Entry.congestion _ c) => some c.smss
    | _ => none).foldl max 0

/- RFC 5681 §3.1, verbatim:

  The RECOMMENDED way to increase cwnd during congestion avoidance is
  to count the number of bytes that have been acknowledged by ACKs for
  new data.  (A drawback of this implementation is that it requires
  maintaining an additional state variable.)  When the number of bytes
  acknowledged reaches cwnd, then cwnd can be incremented by up to SMSS
  bytes.  Note that during congestion avoidance, cwnd MUST NOT be

  increased by more than SMSS bytes per RTT.  This method both allows
  TCPs to increase cwnd by one segment per RTT in the face of delayed
  ACKs and provides robustness against ACK Division attacks.
-/

/-- The congestion record that follows `pre` responds to an ordinary ACK of
new data: the last non-reaction entry of `pre` is a receive that moves
SND.UNA (`acksNew`, as in `CongestionStepOk`), and before that receive the
connection was neither in fast recovery nor in a loss episode. RFC 5681 §3.1
bounds the growth of cwnd "during congestion avoidance" per RTT, and that
growth is driven by ACKs of new data. A record after a duplicate ACK, a loss
detection or a retransmission timeout is not counted: fast-recovery
inflation (RFC 5681 §3.2 steps 2-4, RFC 6582 §3.2) is bounded per episode by
`LossRecoveryOk` and per step by `CongestionStepOk`, and the timeout's
cwnd = LW (RFC 5681 §3.1) by `CongestionStepOk` and `CongestionRecordsOk`.
The loss state is read before the trigger: an ACK that ends recovery or a
loss episode is the end of recovery, not congestion avoidance. -/
def caGrowth (a : Agreed) (pre : List (Entry Message)) : Bool :=
  match lastTrigger pre with
  | some (j, .received x _) =>
    acksNew a (proj (pre.take j)) x && !inRecovery a (pre.take j) &&
      (lossEpisode a (pre.take j)).1.isNone
  | _ => false

/-- RFC 5681 §3.1: "Note that during congestion avoidance, cwnd MUST NOT be
increased by more than SMSS bytes per RTT." Between the transmission of a
segment and the ACK that acknowledges it, with the response to that ACK
(`inResponse`), the records made in congestion avoidance (cwnd above
ssthresh, Reno) in response to an ordinary ACK of new data (`caGrowth`)
raise cwnd by at most SMSS in all. Records made in response to a duplicate
ACK, a loss detection or a timer expiry count zero here (RFC 5681 §3.2
steps 2-4 and the timeout's cwnd = LW are bounded by their own rules, see
`caGrowth`); so do records of an ACK that arrives in fast recovery or in a
loss episode, since RFC 6582 §3.2 keeps fast recovery across partial ACKs
("Do not exit the fast recovery procedure"). The ACK acknowledges the
segment's position only if that position stayed outstanding from the
transmission to the ACK: a 32-bit position sent 2^32 octets earlier names a
different octet. -/
def CaPerRttOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧
      (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    let hi := reactionEnd tr j - 1
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ hi)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then
          c.cwnd - pc.cwnd
        else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i hi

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

/- RFC 5681 §2, verbatim:

  CONGESTION WINDOW (cwnd): A TCP state variable that limits the amount
     of data a TCP can send.  At any given time, a TCP MUST NOT send
     data with a sequence number higher than the sum of the highest
     acknowledged sequence number and the minimum of cwnd and rwnd.
-/

end TcpProtoSpec
