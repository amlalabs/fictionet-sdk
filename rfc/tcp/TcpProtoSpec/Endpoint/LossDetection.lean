import TcpProtoSpec.Endpoint.Rto

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 5681 §2, verbatim:

  DUPLICATE ACKNOWLEDGMENT: An acknowledgment is considered a
     "duplicate" in the following algorithms when (a) the receiver of
     the ACK has outstanding data, (b) the incoming acknowledgment
     carries no data, (c) the SYN and FIN bits are both off, (d) the
     acknowledgment number is equal to the greatest acknowledgment
     received on the given connection (TCP.UNA from [RFC793]) and (e)
     the advertised window in the incoming acknowledgment equals the
     advertised window in the last incoming acknowledgment.

     Alternatively, a TCP that utilizes selective acknowledgments
     (SACKs) [RFC2018, RFC2883] can leverage the SACK information to
     determine when an incoming ACK is a "duplicate" (e.g., if the ACK
     contains previously unknown SACK information).
-/

/-- The duplicate ACKs received since the last ACK that moved SND.UNA,
newest last (RFC 5681 §2): "An acknowledgment is considered a "duplicate"
in the following algorithms when (a) the receiver of the ACK has
outstanding data, (b) the incoming acknowledgment carries no data, (c) the
SYN and FIN bits are both off, (d) the acknowledgment number is equal to the
greatest acknowledgment received on the given connection (TCP.UNA from
[RFC793]) and (e) the advertised window in the incoming acknowledgment
equals the advertised window in the last incoming acknowledgment." Our SYN
and FIN are not data: while our SYN is unacknowledged (`synAcked` false,
SND.UNA = ISS) the receiver has no outstanding data, so no ACK is a
duplicate. -/
def isDuplicateAck (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let st := sndState a p
  let lastWindow :=
    ((rxs p).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
      (·.seg.header.window)
  x.d.action == .process && x.seg.header.flags.ack && st.iss.isSome && st.synAcked &&
  st.una != st.nxt && x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin &&
  x.seg.header.ack == st.una && lastWindow == some x.seg.header.window

/-- A processed ACK that moves SND.UNA: it "acknowledges new data". -/
def acksNew (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  lt32 (sndState a p).una (sndState a (p ++ [.received x])).una

/- RFC 5681 §3.2, verbatim:

  The TCP sender SHOULD use the "fast retransmit" algorithm to detect
  and repair loss, based on incoming duplicate ACKs.  The fast
  retransmit algorithm uses the arrival of 3 duplicate ACKs (as defined
  in section 2, without any intervening ACKs which move SND.UNA) as an
  indication that a segment has been lost.  After receiving 3 duplicate
  ACKs, TCP performs a retransmission of what appears to be the missing
  segment, without waiting for the retransmission timer to expire.
-/

/-- The number of duplicate ACKs since the last ACK that moved SND.UNA or
the last retransmission timeout (RFC 5681 §§3.1, 3.2). -/
def dupAcks (a : Agreed) (tr : List (Entry Message)) : Nat :=
  (prefixes tr).foldl (fun n pe => match pe.2 with
    | .received x _ =>
      if acksNew a (proj pe.1) x then 0
      else if isDuplicateAck a (proj pe.1) x then n + 1 else n
    | .timerExpired _ => 0
    | _ => n) 0

/- RFC 5681 §3.2, verbatim:

  After the fast retransmit algorithm sends what appears to be the
  missing segment, the "fast recovery" algorithm governs the
  transmission of new data until a non-duplicate ACK arrives.  The
  reason for not performing slow start is that the receipt of the
  duplicate ACKs not only indicates that a segment has been lost, but
  also that segments are most likely leaving the network (although a
  massive segment duplication by the network can invalidate this
  conclusion).  In other words, since the receiver can only generate a
  duplicate ACK when a segment has arrived, that segment has left the
  network and is in the receiver's buffer, so we know it is no longer
  consuming network resources.  Furthermore, since the ACK "clock"
  [Jac88] is preserved, the TCP sender can continue to transmit new
  segments (although transmission must continue using a reduced cwnd,
  since loss is an indication of congestion).
-/

/- RFC 3042 §2, verbatim:

   The congestion window (cwnd) MUST NOT be changed when these new
   segments are transmitted.
-/

/- RFC 5681 §3.2, verbatim:

  4.  For each additional duplicate ACK received (after the third),
      cwnd MUST be incremented by SMSS.  This artificially inflates the
      congestion window in order to reflect the additional segment that
      has left the network.
-/

/- RFC 5681 §4.3, verbatim:

  A number of loss recovery algorithms that augment fast retransmit and
  fast recovery have been suggested by TCP researchers and specified in
  the RFC series.  While some of these algorithms are based on the TCP
  selective acknowledgment (SACK) option [RFC2018], such as [FF96],
  [MM96a], [MM96b], and [RFC3517], others do not require SACKs, such as
  [Hoe96], [FF96], and [RFC3782].  The non-SACK algorithms use "partial
  acknowledgments" (ACKs that cover previously unacknowledged data, but
  not all the data outstanding when loss was detected) to trigger
  retransmissions.  While this document does not standardize any of the
  specific algorithms that may improve fast retransmit/fast recovery,
  these enhanced algorithms are implicitly allowed, as long as they
  follow the general principles of the basic four algorithms outlined
  above.

  That is, when the first loss in a window of data is detected,
  ssthresh MUST be set to no more than the value given by equation (4).
  Second, until all lost segments in the window of data in question are
  repaired, the number of segments transmitted in each RTT MUST be no
  more than half the number of outstanding segments when the loss was
  detected.  Finally, after all loss in the given window of segments
  has been successfully retransmitted, cwnd MUST be set to no more than
  ssthresh and congestion avoidance MUST be used to further increase
  cwnd.  Loss in two successive windows of data, or the loss of a
  retransmission, should be taken as two indications of congestion and,
  therefore, cwnd (and ssthresh) MUST be lowered twice in this case.

  We RECOMMEND that TCP implementors employ some form of advanced loss
  recovery that can cope with multiple losses in a window of data.  The
  algorithms detailed in [RFC3782] and [RFC3517] conform to the general
  principles outlined above.  We note that while these are not the only
  two algorithms that conform to the above general principles these two
  algorithms have been vetted by the community and are currently on the
  Standards Track.
-/

/-- One loss recovery episode of RFC 5681 §4.3: SND.NXT when the loss was
detected (the end of "the window of data in question"), the number of
segments outstanding then, the FlightSize then, and the window of data
before it (the previous episode's end), for "Loss in two successive
windows of data". -/
structure LossEpisode where
  recover : UInt32
  segments : Nat
  flight : Nat

/-- The window of data immediately succeeding a completed loss recovery
episode (`[start, windowEnd)`), tracked for RFC 5681 §4.3 "Loss in two
successive windows of data". -/
structure PrevLossWindow where
  start : UInt32
  windowEnd : UInt32

/-- The segments outstanding: the distinct starting positions of stream
segments that still hold an outstanding position. -/
def outstandingSegments (a : Agreed) (tr : List (Entry Message)) : Nat :=
  let st := sndState a (proj tr)
  (((prefixes tr).filterMap fun pe => match pe.2 with
    | .sent x _ =>
      if streamSend a (proj pe.1) x.seg && (List.range x.seg.segLen).any
          (fun i => outstanding st (x.seg.header.seq + UInt32.ofNat i))
      then some x.seg.header.seq else none
    | _ => none).eraseDups).length

/-- If each of the outstanding segments covers at most `largest` octets,
their total coverage bounds the budget computed from the flight below the
budget computed from the count. -/
theorem recovery_budget_le_of_segment_coverage {flight count largest : Nat}
    (size : 0 < largest) (covered : flight ≤ count * largest) :
    max (((flight + largest - 1) / largest) / 2) 1 ≤ max (count / 2) 1 := by
  have beforeNext : flight + largest - 1 < (count + 1) * largest := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have segments : (flight + largest - 1) / largest ≤ count :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul size).2 beforeNext)
  exact max_le_max (Nat.div_le_div_right segments) (le_refl 1)

/-- The loss recovery episode running after the log, and the window of data
immediately succeeding the previous one (if not yet cleanly acknowledged).
An episode starts when a loss is detected outside one; it ends when an ACK
covers its `recover` point ("after all loss in the given window of segments
has been successfully retransmitted"), or when the retransmission timer
expires (the loss is then handled by §3.1). Outside an episode the previous
window grows to SND.NXT with a send that occupies sequence space while SND.UNA is at
the window's start. -/
def lossEpisode (a : Agreed) (tr : List (Entry Message)) : Option LossEpisode × Option PrevLossWindow :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .lossDetected _ _ =>
      match acc.1 with
      | some _ => acc
      | none =>
        let st := sndState a (proj pe.1)
        (some { recover := st.nxt, segments := outstandingSegments a pe.1,
                flight := if st.iss.isSome then (st.nxt - st.una).toNat else 0 }, acc.2)
    | .sent x _ =>
      match acc.1, acc.2 with
      | none, some w =>
        if streamSend a (proj pe.1) x.seg then
          let afterSt := sndState a (proj (pe.1 ++ [pe.2]))
          if afterSt.una == w.start && decide (0 < x.seg.segLen) &&
              lt32 w.windowEnd afterSt.nxt then
            (none, some { w with windowEnd := afterSt.nxt })
          else acc
        else acc
      | _, _ => acc
    | .received x _ =>
      let afterSt := sndState a (proj (pe.1 ++ [pe.2]))
      match acc.1 with
      | some e =>
        if le32 e.recover afterSt.una && acksNew a (proj pe.1) x then
          if afterSt.una == afterSt.nxt then (none, none)
          else
            let endEst := afterSt.una + UInt32.ofNat (max e.flight 1)
            let wEnd := if lt32 endEst afterSt.nxt then afterSt.nxt else endEst
            (none, some { start := afterSt.una, windowEnd := wEnd })
        else acc
      | none =>
        match acc.2 with
        | some w =>
          if acksNew a (proj pe.1) x &&
              (le32 w.windowEnd afterSt.una || afterSt.una == afterSt.nxt)
          then (none, none)
          else acc
        | none => acc
    | .timerExpired _ =>
      let st := sndState a (proj pe.1)
      let prev := match acc.1 with
        | some e =>
          let endEst := st.nxt + UInt32.ofNat (max e.flight 1)
          some { start := e.recover, windowEnd := endEst }
        | none => acc.2
      (none, prev)
    | _ => acc) (none, none)

/-- The trace position of the loss detection that opened the active episode.
An identical recovery boundary and identical flight can arise again after a
timeout, so the episode's state cannot identify its opening. -/
def lossEpisodeStart (a : Agreed) (tr : List (Entry Message)) : Option Nat :=
  if (lossEpisode a tr).1.isSome then
    ((prefixes tr).filter fun pe =>
      match pe.2 with
      | .lossDetected _ _ => (lossEpisode a pe.1).1.isNone
      | _ => false).getLast?.map fun pe => pe.1.length
  else none

/-- The ACK that repairs the episode: it covers the recover point. -/
def repairs (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Bool :=
  match (lossEpisode a tr).1 with
  | some e => le32 e.recover (sndState a (proj tr ++ [.received x])).una && acksNew a (proj tr) x
  | none => false

/-- Insert an interval `(lo, hi)` (`lo < hi`) into a sorted list of
discontiguous intervals, merging any overlapping or adjacent intervals. -/
def insertSackInterval (iv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [iv]
  | h :: t =>
    if iv.2 < h.1 then iv :: h :: t
    else if h.2 < iv.1 then h :: insertSackInterval iv t
    else insertSackInterval (min iv.1 h.1, max iv.2 h.2) t

/-- Merge a list of `(lo, hi)` byte intervals into sorted discontiguous intervals. -/
def mergeSackIntervals (ivs : List (Nat × Nat)) : List (Nat × Nat) :=
  ivs.foldl (fun acc iv => insertSackInterval iv acc) []

/-- Both SYNs permit SACK for this connection. -/
def sackAgreed (p : List Event) : Bool :=
  (ourSyns p).any (·.hasSackPermitted) && (peerSyn p).any (·.seg.hasSackPermitted)

/-- The SACK blocks of the processed ACK `r`, on a SACK connection, that are
valid: above the SND.UNA the ACK sets, nonempty, and ending at or before
SND.NXT (RFC 2018 §4, RFC 6675 §4: the scoreboard holds valid SACK
information only; a receiver cannot SACK unsent octets). A block that begins
at or below the SND.UNA its own ACK sets is not valid, as in Linux 6.12,
which moves `snd_una` first and then accepts a block only if it begins above
it (`tcp_is_sackblock_valid`). For the loss rules this goes both ways: such
a block counts neither toward a loss nor as new SACK information, and later
ACKs that report its text count as duplicate ACKs. In the order the segment
carries them. -/
def validSackBlocks (a : Agreed) (pre : List (Entry Message)) (r : Rx) : List SackBlock :=
  let una := (sndState a (proj pre ++ [.received r])).una
  if sackAgreed (proj pre) then
    r.seg.sackValues.flatten.filter fun b =>
      lt32 una b.left && lt32 b.left b.right && lt32 una b.right &&
        le32 b.right (sndState a (proj pre)).nxt
  else []

/-- One entry of `sackedBlocksSinceRto`. A retransmission timeout clears
the blocks (RFC 2018 §5.1: prior SACK information is ignored after RTO). A
processed ACK adds its valid blocks (`validSackBlocks`). Every processed ACK
then drops the blocks that end at or below the new SND.UNA, which the
cumulative ACK now covers. -/
def sackHistStep (a : Agreed) (acc : List SackBlock)
    (pe : List (Entry Message) × Entry Message) : List SackBlock :=
  match pe.2 with
  | .timerExpired _ => []
  | .received r _ =>
    if r.d.action == .process && r.seg.header.flags.ack then
      let una := (sndState a (proj pe.1 ++ [.received r])).una
      (acc ++ validSackBlocks a pe.1 r).filter fun b => lt32 una b.right
    else acc
  | _ => acc

/-- The valid SACK blocks received on processed ACKs since the last
retransmission timeout and not yet covered by the cumulative ACK
(`sackHistStep`). -/
def sackedBlocksSinceRto (a : Agreed) (tr : List (Entry Message)) : List SackBlock :=
  (prefixes tr).foldl (sackHistStep a) []

theorem sackedBlocksSinceRto_snoc (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) :
    sackedBlocksSinceRto a (tr ++ [e]) = sackHistStep a (sackedBlocksSinceRto a tr) (tr, e) := by
  unfold sackedBlocksSinceRto
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/- RFC 6675 §4, verbatim:

   IsLost (SeqNum):

      This routine returns whether the given sequence number is
      considered to be lost.  The routine returns true when either
      DupThresh discontiguous SACKed sequences have arrived above
      'SeqNum' or more than (DupThresh - 1) * SMSS bytes with sequence
      numbers greater than 'SeqNum' have been SACKed.  Otherwise, the
      routine returns false.
-/

/-- RFC 6675 §4 `IsLost(y)` with `DupThresh = 3`: either at least 3
discontiguous SACKed blocks above `y` have arrived since the last RTO, or
more than `2 * SMSS` SACKed bytes above `y` have arrived. -/
def sackIsLost (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Bool :=
  let st := sndState a (proj tr)
  if !outstanding st y then false
  else
    let smss := match congestionNow tr with
      | some c => c.smss
      | none => a.sendMss
    let blocks := (sackedBlocksSinceRto a tr).filterMap fun b =>
      if lt32 y b.left && lt32 b.left b.right && le32 b.right st.nxt then
        some ((b.left - y).toNat, (b.right - y).toNat)
      else none
    let merged := mergeSackIntervals blocks
    let totalBytes : Nat := (merged.map fun iv => iv.2 - iv.1).sum
    decide (3 ≤ merged.length) || (decide (0 < smss) && decide (2 * smss < totalBytes))

/- RFC 6675 §5.1, verbatim:

   If an RTO occurs during loss recovery as specified in this document,
   RecoveryPoint MUST be set to HighData.  Further, the new value of
   RecoveryPoint MUST be preserved and the loss recovery algorithm
   outlined in this document MUST be terminated.  In addition, a new
   recovery phase (as described in Section 5) MUST NOT be initiated
   until HighACK is greater than or equal to the new value of
   RecoveryPoint.
-/

/-- The post-RTO `RecoveryPoint` (`SND.NXT` at the latest retransmission
timeout with outstanding data), cleared once an advancing ACK brings
`SND.UNA` to or past it (RFC 6675 §5.1). -/
def rtoRecoveryPoint (a : Agreed) (tr : List (Entry Message)) : Option UInt32 :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .timerExpired _ =>
      if (earliestOutstanding a (proj pe.1)).isSome then
        let nxt := (sndState a (proj pe.1)).nxt
        match acc with
        | none => some nxt
        | some rp => some (if lt32 rp nxt then nxt else rp)
      else acc
    | .received x _ =>
      match acc with
      | none => none
      | some rp =>
        let afterUna := (sndState a (proj (pe.1 ++ [pe.2]))).una
        if acksNew a (proj pe.1) x && le32 rp afterUna then none else acc
    | _ => acc) none

/-- The exclusive end of the sequence range protected by NewReno's
`recover` check. RFC 6582 section 3.2 initializes `recover` to ISS and
sets it to the highest sequence number transmitted on fast retransmit or
RTO (an RTO while the stall's first segment is held by the layer below
counts that segment as transmitted: the end is one past its first position). Eligibility requires the highest cumulatively acknowledged sequence
number to exceed `recover`, so an ACK exactly at this end leaves it blocked.
A loss detection that opens a recovery episode (a SACK loss entry, RFC 6675
section 5, or the fast retransmit that follows its own duplicate ACK) also
moves the end to SND.NXT, the episode's RecoveryPoint: one re-entry guard
for both recovery algorithms. A new SACK episode is still admitted once
SND.UNA reaches that point (`LossDetectedOk`), while NewReno entry stays
strict. -/
def newRenoRecoveryEnd (a : Agreed) (tr : List (Entry Message)) : Option UInt32 :=
  (prefixes tr).foldl (fun bound pe =>
    let q := proj pe.1
    let st := sndState a q
    match pe.2 with
    | .sent x _ =>
      if st.iss.isNone && x.seg.isSyn then some (x.seg.header.seq + 1) else bound
    | .timerExpired _ =>
      if (earliestOutstanding a q).isSome then some st.nxt
      else match deferredRtoOrigin a pe.1 with
        | some o => some (o.seq + 1)
        | none => bound
    | .received x _ =>
      if acksNew a q x then
        match bound with
        | some e =>
          if lt32 e (sndState a (q ++ [.received x])).una then none else bound
        | none => none
      else if bound.isNone && (lossEpisode a pe.1).1.isNone &&
          isDuplicateAck a q x && decide (dupAcks a pe.1 = 2) then
        some st.nxt
      else bound
    | .lossDetected _ _ =>
      if (lossEpisode a pe.1).1.isNone then some st.nxt else bound
    | _ => bound) none

/-- The duplicate ACK passes the RFC 6582 section 3.2 entry test. -/
def entersFastRecovery (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Bool :=
  isDuplicateAck a (proj tr) x && decide (dupAcks a tr = 2) &&
    (lossEpisode a tr).1.isNone && (newRenoRecoveryEnd a tr).isNone

/-- A loss notification that answers a receive eligible for fast retransmit.
The time and first outstanding octet identify the same arrival. -/
def fastRetransmitLoss (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) : Bool :=
  match lastTrigger tr with
  | some (j, .received x _) =>
    let pre := tr.take j
    entersFastRecovery a pre x && (t == x.t) && (y == (sndState a (proj pre)).una)
  | _ => false

theorem fastRetransmitLoss_snoc_received (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    fastRetransmitLoss a (tr ++ [.received x m]) x.t (sndState a (proj tr)).una =
      entersFastRecovery a tr x := by
  have trigger : lastTrigger (tr ++ [.received x m]) = some (tr.length, .received x m) := by
    simpa using lastTrigger_of_getLast (List.getLast?_concat (l := tr) (a := Entry.received x m)) rfl
  simp [fastRetransmitLoss, trigger]

theorem fastRetransmitLoss_snoc_reaction (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (t : Nat) (y : UInt32) (reaction : e.isReaction = true) :
    fastRetransmitLoss a (tr ++ [e]) t y = fastRetransmitLoss a tr t y := by
  unfold fastRetransmitLoss
  rw [lastTrigger_snoc_reaction tr e reaction]
  split
  · rename_i j x m trigger
    have hj := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? trigger)).1
    rw [List.take_append_of_le_length (Nat.le_of_lt hj)]
  · rfl

/-- The arrival that a congestion record answers passed NewReno's test. -/
def fastRetransmitRecord (a : Agreed) (tr : List (Entry Message)) : Bool :=
  match lastTrigger tr with
  | some (j, .received x _) => entersFastRecovery a (tr.take j) x
  | some (j, .lossDetected t y) => fastRetransmitLoss a (tr.take j) t y
  | _ => false

theorem fastRetransmitRecord_snoc_reaction (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (reaction : e.isReaction = true) :
    fastRetransmitRecord a (tr ++ [e]) = fastRetransmitRecord a tr := by
  unfold fastRetransmitRecord
  rw [lastTrigger_snoc_reaction tr e reaction]
  split
  · rename_i j x m last
    have before := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? last)).1
    rw [List.take_append_of_le_length (Nat.le_of_lt before)]
  · rename_i j t y last
    have before := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? last)).1
    rw [List.take_append_of_le_length (Nat.le_of_lt before)]
  · rfl

theorem fastRetransmitRecord_snoc_received (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    fastRetransmitRecord a (tr ++ [.received x m]) = entersFastRecovery a tr x := by
  have hlt : lastTrigger (tr ++ [Entry.received x m]) = some (tr.length, .received x m) := by
    simpa using lastTrigger_of_getLast
      (List.getLast?_concat (l := tr) (a := Entry.received x m)) rfl
  unfold fastRetransmitRecord
  simp only [hlt, List.take_left']

/-- A congestion record starts fast recovery when it answers the receive
that passes NewReno's entry test. An intervening matching loss notification
still answers the same receive. An advancing ACK or RTO clears the latch. -/
def inRecovery (a : Agreed) (tr : List (Entry Message)) : Bool :=
  (prefixes tr).foldl (fun r pe => match pe.2 with
    | .received x _ => if acksNew a (proj pe.1) x then false else r
    | .timerExpired _ => false
    | .congestion _ _ => r || fastRetransmitRecord a pe.1
    | _ => r) false

/-- `b` identifies at least one previously un-SACKed octet between `una`
(`HighACK`) and `nxt` (`HighData`) relative to `held` (RFC 6675 §2). -/
def hasUnsackedOctet (una nxt : UInt32) (held : List SackBlock) (b : SackBlock) : Bool :=
  if lt32 una b.left && lt32 b.left b.right && lt32 una b.right && le32 b.right nxt then
    let bLo := (b.left - una).toNat
    let bHi := (b.right - una).toNat
    let merged := mergeSackIntervals (held.filterMap fun e =>
      if lt32 una e.right && lt32 e.left e.right && le32 e.right nxt then
        let eLo := if le32 e.left una then 0 else (e.left - una).toNat
        let eHi := (e.right - una).toNat
        if eLo < eHi then some (eLo, eHi) else none
      else none)
    !merged.any fun iv => decide (iv.1 ≤ bLo) && decide (bHi ≤ iv.2)
  else false

/-- RFC 6675 §2: an incoming processed ACK on a SACK connection carrying a
SACK block with at least one previously unacknowledged and un-SACKed octet
between the new `HighACK` and `HighData`. -/
def isSackDupAck (a : Agreed) (pre : List (Entry Message)) (x : Rx) : Bool :=
  let p := proj pre
  let st := sndState a p
  let afterUna := (sndState a (p ++ [.received x])).una
  x.d.action == .process && x.seg.header.flags.ack && sackAgreed p &&
  st.iss.isSome && st.synAcked &&
  le32 st.una x.seg.header.ack && le32 x.seg.header.ack st.nxt &&
  lt32 afterUna st.nxt &&
  x.seg.sackValues.flatten.any (hasUnsackedOctet afterUna st.nxt (sackedBlocksSinceRto a pre))

/-- RFC 6675 §5 `DupAcks`: reset to 0 on an advancing ACK or retransmission
timeout, and incremented by 1 on each `isSackDupAck` outside an active loss
episode (after any cumulative-ACK reset on the same segment). -/
def sackDupAcks (a : Agreed) (tr : List (Entry Message)) : Nat :=
  (prefixes tr).foldl (fun n pe => match pe.2 with
    | .received x _ =>
      let afterReset := if acksNew a (proj pe.1) x then 0 else n
      let inEpAfter := match (lossEpisode a pe.1).1 with
        | some e => !(le32 e.recover (sndState a (proj (pe.1 ++ [pe.2]))).una && acksNew a (proj pe.1) x)
        | none => false
      if !inEpAfter && isSackDupAck a pe.1 x then afterReset + 1 else afterReset
    | .timerExpired _ => 0
    | _ => n) 0

/-- RFC 5681 §§3.1, 3.2, 4.3; RFC 6298 §5; RFC 6675 §§2, 4, 5, 5.1: every
`.lossDetected t y` entry must be backed by genuine loss evidence:
1. `y` is currently outstanding (`SND.UNA ≤ y < SND.NXT`).
2. Evidence exists for `y`: (a) at least 3 duplicate ACKs (RFC 5681 §3.2, or
   under SACK RFC 6675 §§2, 5 `sackDupAcks`) with `y = SND.UNA`, or (b) RFC
   6675 §4 `IsLost(y)` from SACK blocks since the last RTO, or (c) a partial
   ACK inside an active loss recovery episode with `y = SND.UNA` (RFC 5681
   §4.3).
3. After a retransmission timeout with outstanding data, no new loss episode
   may be initiated until `SND.UNA` reaches the RTO's `SND.NXT`
   (RFC 6675 §5.1). -/
def LossDetectedOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .lossDetected t y =>
      let p := proj pe.1
      let st := sndState a p
      outstanding st y = true ∧
      ((sackAgreed p = true ∧
          (((3 ≤ dupAcks a pe.1 ∨ 3 ≤ sackDupAcks a pe.1) ∧ y = st.una) ∨
            sackIsLost a pe.1 y = true)) ∨
       (sackAgreed p = false ∧ fastRetransmitLoss a pe.1 t y = true) ∨
       ((lossEpisode a pe.1).1.isSome = true ∧ y = st.una ∧
         match lastTrigger pe.1 with
         | some (j, .received x _) => acksNew a (proj (pe.1.take j)) x = true
         | _ => false)) ∧
      ((lossEpisode a pe.1).1 = none → rtoRecoveryPoint a pe.1 = none)
    | _ => True

/-- Whether position `y` has already been retransmitted during the current
active loss recovery episode (so `RetransmitTimingOk`'s recovery exemption
applies only to the first retransmission of each position per episode,
RFC 6298 §5). -/
def episodeRetransmitted (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Bool :=
  (prefixes tr).foldl (fun done pe =>
    if (lossEpisode a pe.1).1.isNone then false
    else match pe.2 with
      | .sent z _ => done || retransmits a (proj pe.1) z.seg y
      | _ => done) false

/-- A retransmission made by a loss recovery algorithm during an episode of
RFC 5681 §4.3 (for example on a partial acknowledgment), "without waiting
for the retransmission timer to expire" (RFC 5681 §3.2) as fast retransmit does. -/
def recoveryRetransmit (a : Agreed) (tr : List (Entry Message)) : Bool :=
  (lossEpisode a tr).1.isSome

/- RFC 5681 §3.2, verbatim:

  3.  The lost segment starting at SND.UNA MUST be retransmitted and
      cwnd set to ssthresh plus 3*SMSS.  This artificially "inflates"
      the congestion window by the number of segments (three) that have
      left the network and which the receiver has buffered.
-/

/-- A fast retransmit (RFC 5681 §3.2 step 3): "The lost segment starting at
SND.UNA MUST be retransmitted", once fast recovery started, and only the
first such retransmission of the episode. -/
def fastRetransmit (a : Agreed) (tr : List (Entry Message)) (x : Tx) : Bool :=
  let p := proj tr
  inRecovery a tr && x.seg.firstDataSeq == (sndState a p).una &&
  !((prefixes tr).reverse.takeWhile (fun pe => match pe.2 with
      | .received r _ => !acksNew a (proj pe.1) r
      | _ => true)).any (fun pe => match pe.2 with
      | .sent y _ => (sndState a (proj pe.1)).una == y.seg.firstDataSeq && !y.seg.data.isEmpty &&
          retransmits a (proj pe.1) y.seg y.seg.firstDataSeq
      | _ => false)

end TcpProtoSpec
