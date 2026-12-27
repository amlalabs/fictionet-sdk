import TcpProtoSpec.Endpoint.ApplicationReports

namespace TcpProtoSpec

variable {Message : Type}

/-! ## Recommended behavior -/

/- RFC 6298 §2, verbatim:

  (2.1) Until a round-trip time (RTT) measurement has been made for a
        segment sent between the sender and receiver, the sender SHOULD
        set RTO <- 1 second, though the "backing off" on repeated
        retransmission discussed in (5.5) still applies.

        Note that the previous version of this document used an initial
        RTO of 3 seconds [PA00].  A TCP implementation MAY still use
        this value (or any other value > 1 second).  This change in the
        lower bound on the initial RTO is discussed in further detail
        in Appendix A.
-/

/- RFC 6298 §2, verbatim:

  The above SHOULD be computed using alpha=1/8 and beta=1/4 (as
  suggested in [JK88]).
-/

/- RFC 6298 §2, verbatim:

  (2.4) Whenever RTO is computed, if it is less than 1 second, then the
        RTO SHOULD be rounded up to 1 second.
-/

/- RFC 9293 §3.8.3, verbatim:

  The value of R1 SHOULD correspond to at least 3 retransmissions, at
  the current RTO (SHLD-10).  The value of R2 SHOULD correspond to at
  least 100 seconds (SHLD-11).
-/

/- RFC 9293 §3.8.6.2.1, verbatim:

  Here Fs is a fraction whose recommended value is 1/2.  The override
  timeout should be in the range 0.1 - 1.0 seconds.  It may be
  convenient to combine this timer with the timer used to probe zero
  windows (Section 3.8.6.1).
-/

/- RFC 9293 §3.8.6.1, verbatim:

  The transmitting host SHOULD send the first zero-window probe when a
  zero window has existed for the retransmission timeout period (SHLD-
  29) (Section 3.8.1), and SHOULD increase exponentially the interval
  between successive probes (SHLD-30).
-/

/-- RFC 6298 §2 (2.1): "Until a round-trip time (RTT) measurement has been made
for a segment sent between the sender and receiver, the sender SHOULD set
RTO <- 1 second"; "A TCP implementation MAY still use this value (or any
other value > 1 second)". (2.3): "The above SHOULD be computed using
alpha=1/8 and beta=1/4". (2.4): "Whenever RTO is computed, if it is less than
1 second, then the RTO SHOULD be rounded up to 1 second." (RFC 6298 §2) "The
value of R1 SHOULD correspond to at least 3 retransmissions, at the current
RTO (SHLD-10). The value of R2 SHOULD correspond to at least 100 seconds
(SHLD-11)." (RFC 9293 §3.8.3) "The override timeout should be in the range 0.1
- 1.0 seconds." (RFC 9293 §3.8.6.2.1) "SHOULD increase exponentially the interval
between successive probes (SHLD-30)" (RFC 9293 §3.8.6.1). -/
def EndpointConfig.Recommended (c : EndpointConfig) : Prop :=
  c.rto.alpha = 1 / 8 ∧ c.rto.beta = 1 / 4 ∧ 1000 ≤ c.rto.initial ∧ 1000 ≤ c.rto.floor ∧
  (∀ n, c.r1 = .count n → 4 ≤ n) ∧ (∀ n, c.r1Syn = .count n → 4 ≤ n) ∧
  100 ≤ c.overrideMs ∧ c.overrideMs ≤ 1000 ∧ 1 < c.probeBackoff

/- RFC 9293 §3.8.3, verbatim:

  The value of R1 SHOULD correspond to at least 3 retransmissions, at
  the current RTO (SHLD-10).  The value of R2 SHOULD correspond to at
  least 100 seconds (SHLD-11).
-/

/-- R2 is at least 100 seconds (SHLD-11) and R1 at least 3 retransmissions
(SHLD-10), as the deletion shows: a timeout close for R2, in the response to
an expiry of the timer (`inResponse`), comes at least 100 seconds after the
segment's first transmission. -/
def R2LongOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    ∀ j te, inResponse tr j i = true → tr[j]? = some (.timerExpired te) →
    let q := tr.take (j + 1)
    ∀ y f, earliestOutstanding a (proj q) = some y →
      (transmissions a q y).2 = some f → userTimeoutNow q = none →
      f + 100000 ≤ t

/- RFC 6298 §5, verbatim:

  The following is the RECOMMENDED algorithm for managing the
  retransmission timer:

  (5.1) Every time a packet containing data is sent (including a
        retransmission), if the timer is not running, start it running
        so that it will expire after RTO seconds (for the current value
        of RTO).

  (5.2) When all outstanding data has been acknowledged, turn off the
        retransmission timer.

  (5.3) When an ACK is received that acknowledges new data, restart the
        retransmission timer so that it will expire after RTO seconds
        (for the current value of RTO).

  When the retransmission timer expires, do the following:

  (5.4) Retransmit the earliest segment that has not been acknowledged
        by the TCP receiver.

  (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
        maximum value discussed in (2.5) above may be used to provide
        an upper bound to this doubling operation.

  (5.6) Start the retransmission timer, such that it expires after RTO
        seconds (for the value of RTO after the doubling operation
        outlined in 5.5).
-/

/-- RFC 6298 §5 (5.1-5.4), "the RECOMMENDED algorithm for managing the
retransmission timer", together with RFC 3168 §6.1.2's `cwnd = 1*SMSS` ECN-Echo
timer backoff: the timer expires either (a) with data outstanding, at least one
current RTO after it was last started on a non-empty segment (`0 < segLen`),
restarted on an advancing ACK (using post-`.rtt` RTO), or backed off on an
earlier expiry; or (b) to pace new data after a processed `ECE = 1` ACK at
`cwnd ≤ smss` (RFC 3168 §6.1.2), at least one current RTO after that ACK. The
first non-empty segment after an expiry starts at `SND.UNA`. -/
def TimerManagedOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i (t : Nat), tr[i]? = some (.timerExpired t) →
    (earliestRtoPosition a (tr.take i) ≠ none ∧
      ∃ k e, k < i ∧ tr[k]? = some e ∧
        (match e with
         | .sent x _ =>
           streamSend a (proj (tr.take k)) x.seg && decide (0 < x.seg.segLen) &&
           earliestRtoPosition a (tr.take k) == none
         | .lowerDeferred .. => earliestRtoPosition a (tr.take k) == none
         | .received x _ => acksNew a (proj (tr.take k)) x
         | .timerExpired _ => true
         | _ => false) = true ∧
        (∀ j, k < j → j < i → ∀ e', tr[j]? = some e' →
          (match e' with
           | .sent x _ =>
             streamSend a (proj (tr.take j)) x.seg && decide (0 < x.seg.segLen) &&
             earliestRtoPosition a (tr.take j) == none
           | .lowerDeferred .. => earliestRtoPosition a (tr.take j) == none
           | .received x _ => acksNew a (proj (tr.take j)) x
           | .timerExpired _ => true
           | _ => false) = false) ∧
        (e.time : Rat) + rtoAtReaction p a tr k ≤ (t : Rat)) ∨
    (∃ k x m c, k < i ∧ tr[k]? = some (.received x m) ∧
      x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
      ecnMayMark (proj (tr.take k)) = true ∧
      congestionNow (tr.take k) = some c ∧ c.cwnd ≤ c.smss ∧
      (∀ j, k < j → j < i → ∀ e', tr[j]? = some e' →
        (match e' with
         | .timerExpired _ => False
         | .sent s _ => newOctets a (proj (tr.take j)) s.seg = 0
         | .received r _ => acksNew a (proj (tr.take j)) r = false
         | _ => True)) ∧
      (x.t : Rat) + rtoAtReaction p a tr k ≤ (t : Rat))) ∧
  (∀ i j t x m, i < j → tr[i]? = some (.timerExpired t) → tr[j]? = some (.sent x m) →
    streamSend a (proj (tr.take j)) x.seg = true → 0 < x.seg.segLen →
    (∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
      streamSend a (proj (tr.take k)) y.seg = false ∨ y.seg.segLen = 0) →
    x.seg.header.seq = (sndState a (proj (tr.take j))).una)

/- RFC 9293 §3.7.4, verbatim:

  If there is unacknowledged data (i.e., SND.NXT > SND.UNA), then the
  sending TCP endpoint buffers all user data (regardless of the PSH
  bit) until the outstanding data has been acknowledged or until the
  TCP endpoint can send a full-sized segment (Eff.snd.MSS bytes).

  A TCP implementation SHOULD implement the Nagle algorithm to coalesce
  short segments (SHLD-7).  However, there MUST be a way for an
  application to disable the Nagle algorithm on an individual
  connection (MUST-17).  In all cases, sending data is also subject to
-/

/- RFC 9293 §3.8.6.2.1, verbatim:

  3.8.6.2.1.  Sender's Algorithm -- When to Send Data

     A TCP implementation MUST include a SWS avoidance algorithm in the
     sender (MUST-38).

     The Nagle algorithm from Section 3.7.4 additionally describes how to
     coalesce short segments.

     The sender's SWS avoidance algorithm is more difficult than the
     receiver's because the sender does not know (directly) the receiver's
     total buffer space (RCV.BUFF).  An approach that has been found to
     work well is for the sender to calculate Max(SND.WND), which is the
     maximum send window it has seen so far on the connection, and to use
     this value as an estimate of RCV.BUFF.  Unfortunately, this can only
     be an estimate; the receiver may at any time reduce the size of
     RCV.BUFF.  To avoid a resulting deadlock, it is necessary to have a
     timeout to force transmission of data, overriding the SWS avoidance
     algorithm.  In practice, this timeout should seldom occur.

     The "usable window" is:

        U = SND.UNA + SND.WND - SND.NXT

     i.e., the offered window less the amount of data sent but not
     acknowledged.  If D is the amount of data queued in the sending TCP
     endpoint but not yet sent, then the following set of rules is
     recommended.

     Send data:

     (1)  if a maximum-sized segment can be sent, i.e., if:

             min(D,U) >= Eff.snd.MSS;

     (2)  or if the data is pushed and all queued data can be sent now,
          i.e., if:

             [SND.NXT = SND.UNA and] PUSHed and D <= U

          (the bracketed condition is imposed by the Nagle algorithm);

     (3)  or if at least a fraction Fs of the maximum window can be sent,
          i.e., if:

             [SND.NXT = SND.UNA and]

                min(D,U) >= Fs * Max(SND.WND);

     (4)  or if the override timeout occurs.

     Here Fs is a fraction whose recommended value is 1/2.  The override
     timeout should be in the range 0.1 - 1.0 seconds.  It may be
     convenient to combine this timer with the timer used to probe zero
     windows (Section 3.8.6.1).
-/

/-- Eff.snd.MSS for the segment `x` sent with the IP fields `m` after the
endpoint log `tr` (RFC 9293 §3.7.1: "Eff.snd.MSS = min(SendMSS+20, MMS_S) -
TCPhdrsize - IPoptionsize"): SendMSS in force (`sendMssNow`), MMS_S from the
IP layer (`pathLimit`: "TCP obtains MMS_R and MMS_S from the IP layer"),
the segment's TCP header as sent ("TCPhdrsize is the size of the fixed TCP
header and any options"), and the IP options of its source route
(`sourceRouteOptionSize`). -/
def effSndMssNow (lcfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) : Nat :=
  effSndMss (sendMssNow net.version a (proj tr)) (pathLimit (lcfg.pathVersion net.version) (proj tr))
    (4 * x.seg.header.dataOffset) (sourceRouteOptionSize net.version m.sourceRoute)

/-- RCV.USER after `tr` (RFC 9293 §3.8.6.2.2: "RCV.USER octets of this
total may be tied up with data that has been received and acknowledged but
that the user process has not yet consumed"): the octets RCV.NXT advanced
over (`rcvdData`) less those RECEIVE returned (`receivedStream`). -/
def rcvUserNow (a : Agreed) (tr : List (Entry Message)) : Nat :=
  rcvdData a (proj tr) - (receivedStream tr).length

/-- Sender SWS avoidance and the Nagle algorithm (RFC 9293 §§3.7.4,
3.8.6.2.1).

§3.7.4: "If there is unacknowledged data (i.e., SND.NXT > SND.UNA), then the
sending TCP endpoint buffers all user data (regardless of the PSH bit)
until the outstanding data has been acknowledged or until the TCP endpoint
can send a full-sized segment (Eff.snd.MSS bytes). A TCP implementation
SHOULD implement the Nagle algorithm to coalesce short segments (SHLD-7)."

§3.8.6.2.1: "A TCP implementation MUST include a SWS avoidance algorithm in
the sender (MUST-38)." "The "usable window" is: U = SND.UNA + SND.WND -
SND.NXT ... If D is the amount of data queued in the sending TCP endpoint
but not yet sent, then the following set of rules is recommended. Send
data: (1) if a maximum-sized segment can be sent, i.e., if: min(D,U) >=
Eff.snd.MSS; (2) or if the data is pushed and all queued data can be sent
now, i.e., if: [SND.NXT = SND.UNA and] PUSHed and D <= U (the bracketed
condition is imposed by the Nagle algorithm); (3) or if at least a fraction
Fs of the maximum window can be sent, i.e., if: [SND.NXT = SND.UNA and]
min(D,U) >= Fs * Max(SND.WND); (4) or if the override timeout occurs."

A segment carrying new data, other than a zero-window probe, goes out under
one of the four rules, the brackets applying while Nagle is on. The
override timeout occurs once the oldest queued octet has waited for it.
Eff.snd.MSS is the connection's (`effSndMssNow`): SendMSS, MMS_S from the IP
layer and the segment's real headers, never a size the segment reports. -/
def SenderSwsOk (lcfg : LocalConfig) (cfg : EndpointConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x m =>
      let p := proj pe.1
      let st := sndState a p
      0 < newOctets a p x.seg → isProbe a p x.seg = false →
      let u : Int := match peerAckWindow a p with
        | some (_, w) => (w : Int) - ((st.nxt - st.una).toNat : Int)
        | none => 0
      let d : Int := queued a pe.1
      let mss : Int := effSndMssNow lcfg net a pe.1 x m
      let bracket : Bool := !nagleOn cfg pe.1 || st.una == st.nxt
      let pushed : Bool := !cfg.pushFlags ||
        (lastCall pe.1 fun | .send _ _ push => some push | _ => none).getD false
      let oldest : Option Nat := ((prefixes pe.1).foldl (fun acc q => match q.2 with
          | .user t (.send d _ _) => if written q.1 ≤ sentNew a pe.1 ∧ sentNew a pe.1 < written q.1 + d.length
              then some t else acc
          | _ => acc) none)
      min d u ≥ mss ∨
      (bracket = true ∧ pushed = true ∧ d ≤ u) ∨
      (bracket = true ∧ ((min d u : Int) : Rat) ≥ cfg.sendFraction * (st.maxWnd : Rat)) ∨
      (∃ t0, oldest = some t0 ∧ t0 + cfg.overrideMs ≤ x.t)
    | _ => True

/- RFC 9293 §3.8.6.2.2, verbatim:

  3.8.6.2.2.  Receiver's Algorithm -- When to Send a Window Update

     A TCP implementation MUST include a SWS avoidance algorithm in the
     receiver (MUST-39).

     The receiver's SWS avoidance algorithm determines when the right
     window edge may be advanced; this is customarily known as "updating
     the window".  This algorithm combines with the delayed ACK algorithm
     (Section 3.8.6.3) to determine when an ACK segment containing the
     current window will really be sent to the receiver.

     The solution to receiver SWS is to avoid advancing the right window
     edge RCV.NXT+RCV.WND in small increments, even if data is received
     from the network in small segments.

     Suppose the total receive buffer space is RCV.BUFF.  At any given
     moment, RCV.USER octets of this total may be tied up with data that
     has been received and acknowledged but that the user process has not
     yet consumed.  When the connection is quiescent, RCV.WND = RCV.BUFF
     and RCV.USER = 0.

     Keeping the right window edge fixed as data arrives and is
     acknowledged requires that the receiver offer less than its full
     buffer space, i.e., the receiver must specify a RCV.WND that keeps
     RCV.NXT+RCV.WND constant as RCV.NXT increases.  Thus, the total
     buffer space RCV.BUFF is generally divided into three parts:

                    |<------- RCV.BUFF ---------------->|
                         1             2            3
                ----|---------|------------------|------|----
                           RCV.NXT               ^
                                              (Fixed)

                1 - RCV.USER =  data received but not yet consumed;
                2 - RCV.WND =   space advertised to sender;
                3 - Reduction = space available but not yet
                                advertised.

     The suggested SWS avoidance algorithm for the receiver is to keep
     RCV.NXT+RCV.WND fixed until the reduction satisfies:

                  RCV.BUFF - RCV.USER - RCV.WND  >=

                         min( Fr * RCV.BUFF, Eff.snd.MSS )

     where Fr is a fraction whose recommended value is 1/2, and
     Eff.snd.MSS is the effective send MSS for the connection (see
     Section 3.7.1).  When the inequality is satisfied, RCV.WND is set to
     RCV.BUFF-RCV.USER.

     Note that the general effect of this algorithm is to advance RCV.WND
     in increments of Eff.snd.MSS (for realistic receive buffers:
     Eff.snd.MSS < RCV.BUFF/2).  Note also that the receiver must use its
     own Eff.snd.MSS, making the assumption that it is the same as the
     sender's.
-/

/-- The smallest window at least `kept` that SEG.WND can carry: a multiple of
`2^shift` (RFC 7323 §2.3). -/
def windowUp (shift kept : Nat) : Nat := (kept + 2 ^ shift - 1) / 2 ^ shift * 2 ^ shift

/-- Receiver SWS avoidance (RFC 9293 §3.8.6.2.2): "A TCP implementation MUST
include a SWS avoidance algorithm in the receiver (MUST-39)." "The
suggested SWS avoidance algorithm for the receiver is to keep
RCV.NXT+RCV.WND fixed until the reduction satisfies: RCV.BUFF - RCV.USER -
RCV.WND >= min( Fr * RCV.BUFF, Eff.snd.MSS ) where Fr is a fraction whose
recommended value is 1/2, and Eff.snd.MSS is the effective send MSS for the
connection (see Section 3.7.1). When the inequality is satisfied, RCV.WND is
set to RCV.BUFF-RCV.USER."

A sent <ACK> whose right edge RCV.NXT+RCV.WND lies beyond the edge of the
previous one moves it only when the reduction, against the window that
kept the edge fixed, met the inequality, and then offers RCV.BUFF-RCV.USER.
With a scaled window there is one more move. The kept window may have no
encoding, and then "the TCP will have to either advertise a new window that
is beyond what it previously advertised (and perhaps beyond the buffer) or
will have to advertise a smaller window" (RFC 7323 §2.4). The first is
allowed up to the free room: the smallest window with an encoding that holds
the kept one (`windowUp`), so the edge moves by less than `2^Rcv.Wind.Shift`.
RCV.BUFF is the configured buffer (`LocalConfig.rcvBuff`), RCV.USER the
octets received and not yet returned by RECEIVE (`rcvUserNow`), and
Eff.snd.MSS the connection's (`effSndMssNow`); none is a value the segment
reports. -/
def ReceiverSwsOk (lcfg : LocalConfig) (cfg : EndpointConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x m =>
      let p := proj pe.1
      x.seg.header.flags.ack = true → x.seg.header.flags.syn = false → x.seg.header.flags.rst = false →
      let prev := ((txs p).filter fun t =>
        t.seg.header.flags.ack && !t.seg.header.flags.syn && !t.seg.header.flags.rst).getLast?
      ∀ t, prev = some t →
        let e0 := t.seg.header.ack + UInt32.ofNat t.loc.rcvWnd
        let e := x.seg.header.ack + UInt32.ofNat x.loc.rcvWnd
        lt32 e0 e = true →
        let kept := (e0 - x.seg.header.ack).toNat
        let mss := effSndMssNow lcfg net a pe.1 x m
        let user := rcvUserNow a pe.1
        (x.loc.rcvWnd = windowUp (rcvShiftNow a p) kept ∧ x.loc.rcvWnd ≤ lcfg.rcvBuff - user) ∨
        (((lcfg.rcvBuff - user - kept : Nat) : Rat) ≥ min (cfg.receiveFraction * (lcfg.rcvBuff : Rat)) (mss : Rat)) ∧
        x.loc.rcvWnd = lcfg.rcvBuff - user
    | _ => True

/- RFC 9293 §3.8.6.1, verbatim:

  The transmitting host SHOULD send the first zero-window probe when a
  zero window has existed for the retransmission timeout period (SHLD-
  29) (Section 3.8.1), and SHOULD increase exponentially the interval
  between successive probes (SHLD-30).
-/

/-- The time the peer's window last became zero, while it still is. -/
def zeroSince (a : Agreed) (p : List Event) : Option Nat :=
  (withPrefix p).foldl (fun z pe =>
    match peerAckWindow a (pe.1 ++ [pe.2]) with
    | some (_, 0) => z.or (some pe.2.time)
    | _ => none) none

/- RFC 9293 §3.8.6.1, verbatim:

  The transmitting host SHOULD send the first zero-window probe when a
  zero window has existed for the retransmission timeout period (SHLD-
  29) (Section 3.8.1), and SHOULD increase exponentially the interval
  between successive probes (SHLD-30).
-/

/-- A FIN alone at SND.UNA into a window of zero (the effective window, as in
`isProbe`): with all data acknowledged it is what is left to send, so it is
the probe. -/
def isFinProbe (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  s.header.flags.fin && !s.header.flags.rst && s.data.isEmpty &&
    finSeqOf s == (sndState a p).una && adoptedZero a p

/-- Zero-window probe timing (RFC 9293 §3.8.6.1): "The transmitting host
SHOULD send the first zero-window probe when a zero window has existed for
the retransmission timeout period (SHLD-29) (Section 3.8.1), and SHOULD
increase exponentially the interval between successive probes (SHLD-30)."
The first probe after the window closed comes at least one RTO after it
closed; each later interval is at least `probeBackoff` times the last. -/
def ProbeTimingOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      (isProbe a p x.seg || isFinProbe a p x.seg) = true →
      ∀ z, zeroSince a p = some z →
        let probes := ((txs p).filter fun t => decide (z ≤ t.t) &&
          (!t.seg.data.isEmpty || (t.seg.header.flags.fin && !t.seg.header.flags.rst))).map (·.t)
        match probes.reverse with
        | [] => (z : Rat) + (rtoAfter cfg.rto a pe.1).rto ≤ x.t
        | [_] => True
        | last :: before :: _ => cfg.probeBackoff * ((last - before : Nat) : Rat) ≤ ((x.t - last : Nat) : Rat)
    | _ => True

/-- The time the effective window (`effectiveWindow`: SND.UNA to the
last adopted edge) last became zero, while it still is. -/
def zeroSinceEff (a : Agreed) (p : List Event) : Option Nat :=
  (withPrefix p).foldl (fun z pe =>
    if adoptedZero a (pe.1 ++ [pe.2]) then z.or (some pe.2.time) else none) none

/-- Zero-window probe timing (RFC 9293 §3.8.6.1, SHLD-29, SHLD-30) stated on
the effective window: the counterpart of `ProbeTimingOk` for the probes
`OfferedEdgeOk` admits past the highest offered edge (`isEffProbe`). The
first such probe after the effective window closed comes at least one RTO
after it closed; each later interval is at least `probeBackoff` times the
last. An octet or a FIN at SND.UNA that lies before the highest edge offered
is no such probe: the peer announced a window that takes it, and
`OfferedEdgeOk` admits it as it admits any octet before that edge. This is so
when the segment that moved SND.UNA offered a window but was too old to set
SND.WND (§3.10.7.4). `ProbeTimingOk` stays as is, on the literal window. -/
def ProbeTimingEffOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      (isEffProbe a p x.seg || isFinProbe a p x.seg) = true →
      (∀ e, maxOfferedEdge a p = some e → lt32 (sndState a p).una e = false) →
      ∀ z, zeroSinceEff a p = some z →
        let probes := ((txs p).filter fun t => decide (z ≤ t.t) &&
          (!t.seg.data.isEmpty || (t.seg.header.flags.fin && !t.seg.header.flags.rst))).map (·.t)
        match probes.reverse with
        | [] => (z : Rat) + (rtoAfter cfg.rto a pe.1).rto ≤ x.t
        | [_] => True
        | last :: before :: _ => cfg.probeBackoff * ((last - before : Nat) : Rat) ≤ ((x.t - last : Nat) : Rat)
    | _ => True

end TcpProtoSpec
