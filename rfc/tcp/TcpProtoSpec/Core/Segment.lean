import TcpWireSpec
import StackBoundary

namespace TcpProtoSpec

/-! ## Segment acceptability (RFC 9293 §3.10.7.4, Table 6) -/

/- RFC 9293 §3.4, verbatim:

  Actually, it is a little more complicated than this.  Due to zero
  windows and zero-length segments, we have four cases for the
  acceptability of an incoming segment:

      +=========+=========+======================================+
      | Segment | Receive | Test                                 |
      | Length  | Window  |                                      |
      +=========+=========+======================================+
      | 0       | 0       | SEG.SEQ = RCV.NXT                    |
      +---------+---------+--------------------------------------+
      | 0       | >0      | RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND |
      +---------+---------+--------------------------------------+
      | >0      | 0       | not acceptable                       |
      +---------+---------+--------------------------------------+
      | >0      | >0      | RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND |
      |         |         |                                      |
      |         |         | or                                   |
      |         |         |                                      |
      |         |         | RCV.NXT =< SEG.SEQ+SEG.LEN-1 <       |
      |         |         | RCV.NXT+RCV.WND                      |
      +---------+---------+--------------------------------------+

                  Table 5: Segment Acceptability Tests

  Note that when the receive window is zero no segments should be
  acceptable except ACK segments.  Thus, it is possible for a TCP
  implementation to maintain a zero receive window while transmitting
  data and receiving ACKs.  A TCP receiver MUST process the RST and URG
  fields of all incoming segments, even when the receive window is zero
  (MUST-66).
-/

/-- Segment acceptability with the optional window-overlap and right-edge
empty-segment switches (`LocalConfig.acceptWindowOverlap`,
`LocalConfig.acceptRightEdgeEmpty`): when both are false, this is Table 6
(`acceptable`). Zero-window rules and non-overlapping out-of-window segments are
unchanged. -/
def acceptableWith (overlap rightEdge : Bool) (rcvNxt : UInt32) (rcvWnd : Nat)
    (s : Segment) : Bool :=
  let len := s.segLen
  if len = 0 then
    if rcvWnd = 0 then s.header.seq == rcvNxt
    else
      inRange32 rcvNxt rcvWnd s.header.seq ||
        (rightEdge && decide (rcvWnd < 4294967296) &&
          (s.header.seq == rcvNxt + UInt32.ofNat rcvWnd))
  else if rcvWnd = 0 then false
  else
    inRange32 rcvNxt rcvWnd s.header.seq ||
    inRange32 rcvNxt rcvWnd (s.header.seq + UInt32.ofNat len - 1) ||
    (overlap && inRange32 s.header.seq len rcvNxt)

/-- The four cases of Table 6, for a receiver with RCV.NXT = `rcvNxt` and
RCV.WND = `rcvWnd` octets. -/
def acceptable (rcvNxt : UInt32) (rcvWnd : Nat) (s : Segment) : Bool :=
  acceptableWith false false rcvNxt rcvWnd s

/-- The receive window a receiver tests against, and every window it has
announced on this connection. -/
structure RcvWindow where
  rcvNxt : UInt32
  /-- RCV.WND in octets. -/
  rcvWnd : Nat
  /-- (ACK field, window in octets) of every <ACK> this side has sent. -/
  sentAcks : List (UInt32 × Nat)

/-- An advertised window after consuming positions below RCV.NXT
(RFC 9293 §3.10.7.4 first step; RFC 7323 §2.4 rule 1). Keeping only its
unconsumed portion prevents a later sequence-space cycle reviving it. -/
def remainingWindow (n : UInt32) (w : UInt32 × Nat) : Option (UInt32 × Nat) :=
  if le32 w.1 n then
    let used := (n - w.1).toNat
    if used < w.2 then some (n, w.2 - used) else none
  else some w

/- RFC 7323 §2.4, verbatim:

  1)  The receiver MUST honor, as in window, any segment that would
      have been in window for any <ACK> sent by the receiver.
-/

/- RFC 9293 §3.4, verbatim:

  Actually, it is a little more complicated than this.  Due to zero
  windows and zero-length segments, we have four cases for the
  acceptability of an incoming segment:

      +=========+=========+======================================+
      | Segment | Receive | Test                                 |
      | Length  | Window  |                                      |
      +=========+=========+======================================+
      | 0       | 0       | SEG.SEQ = RCV.NXT                    |
      +---------+---------+--------------------------------------+
      | 0       | >0      | RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND |
      +---------+---------+--------------------------------------+
      | >0      | 0       | not acceptable                       |
      +---------+---------+--------------------------------------+
      | >0      | >0      | RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND |
      |         |         |                                      |
      |         |         | or                                   |
      |         |         |                                      |
      |         |         | RCV.NXT =< SEG.SEQ+SEG.LEN-1 <       |
      |         |         | RCV.NXT+RCV.WND                      |
      +---------+---------+--------------------------------------+

                  Table 5: Segment Acceptability Tests

  Note that when the receive window is zero no segments should be
  acceptable except ACK segments.  Thus, it is possible for a TCP
  implementation to maintain a zero receive window while transmitting
  data and receiving ACKs.  A TCP receiver MUST process the RST and URG
  fields of all incoming segments, even when the receive window is zero
  (MUST-66).
-/

/-- The "in window" verdict parameterized by explicit overlap and right-edge
acceptability switches. -/
def InWindowOkFlags (overlap rightEdge : Bool) (rw : RcvWindow) (s : Segment)
    (inWindow : Bool) : Prop :=
  inWindow = true ↔
    (acceptableWith overlap rightEdge rw.rcvNxt rw.rcvWnd s = true ∨
      ∃ p ∈ rw.sentAcks, ∃ w, remainingWindow rw.rcvNxt p = some w ∧
        acceptableWith overlap rightEdge w.1 w.2 s = true)

/-- The "in window" verdict a receiver may give a segment.

* RFC 7323 §2.4 rule 1: "The receiver MUST honor, as in window, any segment
  that would have been in window for any <ACK> sent by the receiver", so a
  segment that passes Table 6 for the current window or for any window it
  announced is in window.
* Otherwise it is not (Table 6). With RCV.WND = 0, §3.10.7.4 says "no
  segments will be acceptable, but special allowance should be made to
  accept valid ACKs, URGs, and RSTs": that allowance covers only the control
  fields of the segment, not its data or its TSval, so it does not make the
  segment in window. It is part of `ActionOk`. -/
def InWindowOk (rw : RcvWindow) (s : Segment) (inWindow : Bool) : Prop :=
  InWindowOkFlags false false rw s inWindow

/- RFC 5961 §3.2, verbatim:

  3.2.  Mitigation

     [RFC0793] currently requires handling of a segment with the RST bit
     when in a synchronized state to be processed as follows:

     1) If the RST bit is set and the sequence number is outside the
        current receive window (SEG.SEQ <= RCV.NXT || SEG.SEQ > RCV.NXT+
        RCV.WND), silently drop the segment.

     2) If the RST bit is set and the sequence number is acceptable, i.e.,
        (RCV.NXT <= SEG.SEQ < RCV.NXT+RCV.WND), then reset the connection.

     Instead, implementations SHOULD implement the following steps in
     place of those specified in [RFC0793] (as listed above).

     1) If the RST bit is set and the sequence number is outside the
        current receive window, silently drop the segment.

     2) If the RST bit is set and the sequence number exactly matches the
        next expected sequence number (RCV.NXT), then TCP MUST reset the
        connection.

     3) If the RST bit is set and the sequence number does not exactly
        match the next expected sequence value, yet is within the current
        receive window (RCV.NXT < SEG.SEQ < RCV.NXT+RCV.WND), TCP MUST
        send an acknowledgment (challenge ACK):

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

        After sending the challenge ACK, TCP MUST drop the unacceptable
        segment and stop processing the incoming packet further.  Further
        segments destined to this connection will be processed as normal.

     The modified RST segment processing would thus become:

     In all states except SYN-SENT, all reset (RST) segments are validated
     by checking their SEQ-fields [sequence numbers].  A reset is valid if
     its sequence number exactly matches the next expected sequence
     number.  If the RST arrives and its sequence number field does NOT
     match the next expected sequence number but is within the window,
     then the receiver should generate an ACK.  In all other cases, where
     the SEQ-field does not match and is outside the window, the receiver
     MUST silently discard the segment.

     In the SYN-SENT state (a RST received in response to an initial SYN),
     the RST is acceptable if the ACK field acknowledges the SYN.  In all
     other cases the receiver MUST silently discard the segment.

     With the above slight change to the TCP state machine, it becomes
     much harder for an attacker to generate an acceptable reset segment.

     In cases where the remote peer did generate a RST, but it fails to
     meet the above criteria (the RST sequence number was within the
     window but NOT the exact expected sequence number), when the
     challenge ACK is sent back, it will no longer have the transmission
     control block (TCB) related to this connection and hence as per
     [RFC0793], the remote peer will send a second RST back.  The sequence
     number of the second RST is derived from the acknowledgment number of
     the incoming ACK.  This second RST, if it reaches the sender, will
     cause the connection to be aborted since the sequence number would
     now be an exact match.

     A valid RST received out of order would still generate a challenge
     ACK in response.  If this RST happens to be a genuine one, the other
     end would send an RST with an exact sequence number match that would
     cause the connection to be dropped.

     Note that the above mitigation may cause a non-amplification ACK
     exchange.  This concern is discussed in Section 10.
-/

/-- RFC 5961 section 3.2 and RFC 9293 section 3.10.7.4, second check:
    reset mitigation validates the sequence number against the current
    receive window. This check is separate from the retained-window segment
    acceptability of RFC 7323 section 2.4. Positions are lifted integers;
    the protocol log uses the modular offset from RCV.NXT and origin zero.
    An exact RCV.NXT reset is handled separately, including at zero window. -/
abbrev rstInCurrentWindow (next : Int) (window : Nat) (position : Int) : Prop :=
  next ≤ position ∧ position < next + (window : Int)

/-! ## Maximum Segment Size (RFC 9293 §3.2, §3.7.1) -/

inductive IpVersion where
  | v4
  | v6
deriving DecidableEq, Repr

def Network.version : Network → IpVersion
  | .ipv4 _ _ => .v4
  | .ipv6 _ _ => .v6

/-- This side's address (`src`) is a multicast address or the IPv4 limited
broadcast address: 224.0.0.0/4 and 255.255.255.255 (RFC 1122 §3.2.1.3),
ff00::/8 (RFC 4291 §2.7). A directed broadcast address cannot be told from
the address alone; IP reports it with each segment
(`StackBoundary.Arrival.broadcastDestination`). -/
def Network.localGroup : Network → Bool
  | .ipv4 src _ =>
    decide ((0xE0000000 ≤ src.toNat ∧ src.toNat < 0xF0000000) ∨ src.toNat = 0xFFFFFFFF)
  | .ipv6 src _ => decide (src.toNat / 2 ^ 120 = 0xFF)

/-- What IP hands up with an arriving segment: the shared boundary record
`StackBoundary.Arrival` (RFC 9293 §§3.1, 3.9.2). IP's verdicts on its
addresses (RFC 9293 §3.9.2.3, RFC 1122 §3.2.1.3): `broadcastDestination`,
it was addressed to a broadcast or multicast address; `sourceValid`, its
source address is valid. `ce`: the IP header carried the CE codepoint (RFC
3168 §5). `returnRoute`: the return route of a completed IP Source Route
option (RFC 9293 §3.9.2.1). -/
abbrev Arrival := StackBoundary.Arrival Segment

/- RFC 9293 §3.9.2.3, verbatim:

  3.9.2.3.  Source Address Validation

     RFC 1122 requires addresses to be validated in incoming SYN packets:

     |  An incoming SYN with an invalid source address MUST be ignored
     |  either by TCP or by the IP layer [(MUST-63)] (see
     |  Section 3.2.1.3).
     |
     |  A TCP implementation MUST silently discard an incoming SYN segment
     |  that is addressed to a broadcast or multicast address [(MUST-57)].

     This prevents connection state and replies from being erroneously
     generated, and implementers should note that this guidance is
     applicable to all incoming segments, not just SYNs, as specifically
     indicated in RFC 1122.
-/

/-- RFC 9293 §3.9.2.3: "An incoming SYN with an invalid source address MUST
be ignored" either by TCP or by the IP layer (MUST-63); "A TCP
implementation MUST silently discard an incoming SYN segment" that is
addressed to a broadcast or multicast address (MUST-57). Such a SYN that
reaches TCP gets no reply and changes nothing. IP's verdicts come with the
segment (`Arrival`). -/
def discardsSyn (e : Arrival) : Bool :=
  e.segment.header.flags.syn && (e.broadcastDestination || !e.sourceValid || e.sourceUnspecified)

/- RFC 9293 §3.7.1, verbatim:

  If an MSS Option is not received at connection setup, TCP
  implementations MUST assume a default send MSS of 536 (576 - 40) for
  IPv4 or 1220 (1280 - 60) for IPv6 (MUST-15).
-/

/-- Default send MSS when the peer sent no MSS option at connection setup:
536 for IPv4, 1220 for IPv6 (MUST-15). -/
def defaultSendMss : IpVersion → Nat
  | .v4 => 536
  | .v6 => 1220

/- RFC 9293 §3.7.1, verbatim:

  TCP endpoints MUST implement both sending and receiving the MSS
  Option (MUST-14).

  TCP implementations SHOULD send an MSS Option in every SYN segment
  when its receive MSS differs from the default 536 for IPv4 or 1220
  for IPv6 (SHLD-5), and MAY send it always (MAY-3).

  If an MSS Option is not received at connection setup, TCP
  implementations MUST assume a default send MSS of 536 (576 - 40) for
  IPv4 or 1220 (1280 - 60) for IPv6 (MUST-15).
-/

/-- The smallest SendMSS this side takes: 48, Linux's `tcp_min_snd_mss`
default, with room for the full forty octets of TCP options
and eight of data. RFC 9293 §3.7.1 sets no floor; a peer's smaller MSS
option is taken as this, so a segment may be larger than the peer offered
(see `rfc/tcp/DEVIATIONS.md` under Send MSS floor of 48). -/
def minSendMss : Nat := 48

/-- A peer's MSS option value as this side takes it: at least
`minSendMss`. -/
def flooredMss (m : Nat) : Nat := max m minSendMss

/-- The smallest IPv4 path MTU IP keeps: Linux's `net.ipv4.route.min_pmtu`
default. A Fragmentation Needed reporting less leaves the path at this, and
datagrams on it go without DF (rfc/ip/DEVIATIONS.md, "IPv4 path MTU floor of
552"). -/
def minPathMtu4 : Nat := 552

/-- A path limit (MMS_S) as this side takes it from a validated report: no
lower than `minPathMtu4` less the IPv4 header, 532 (rfc/tcp/DEVIATIONS.md,
"Send MSS floor of 48"). An IPv6 report is always higher. -/
def flooredLimit (n : Nat) : Nat := max n (minPathMtu4 - 20)

/-- SendMSS from the peer's SYN segment (MUST-14, MUST-15), each MSS option
value taken at least `minSendMss` (`flooredMss`). An MSS option in a segment
without SYN is not part of setup. -/
def SendMss (v : IpVersion) (peerSyn : Segment) (m : Nat) : Prop :=
  peerSyn.isSyn = true ∧
  match peerSyn.mssValues with
  | [] => m = defaultSendMss v
  | vs => m ∈ vs.map flooredMss

/- RFC 9293 §3.7.1, verbatim:

  3.7.1.  Maximum Segment Size Option

     TCP endpoints MUST implement both sending and receiving the MSS
     Option (MUST-14).

     TCP implementations SHOULD send an MSS Option in every SYN segment
     when its receive MSS differs from the default 536 for IPv4 or 1220
     for IPv6 (SHLD-5), and MAY send it always (MAY-3).

     If an MSS Option is not received at connection setup, TCP
     implementations MUST assume a default send MSS of 536 (576 - 40) for
     IPv4 or 1220 (1280 - 60) for IPv6 (MUST-15).

     The maximum size of a segment that a TCP endpoint really sends, the
     "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
     (that reflects the available reassembly buffer size at the remote
     host, the EMTU_R [19]) and the largest transmission size permitted by
     the IP layer (EMTU_S [19]):

     Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize

     where:

     *  SendMSS is the MSS value received from the remote host, or the
        default 536 for IPv4 or 1220 for IPv6, if no MSS Option is
        received.

     *  MMS_S is the maximum size for a transport-layer message that TCP
        may send.

     *  TCPhdrsize is the size of the fixed TCP header and any options.
        This is 20 in the (rare) case that no options are present but may
        be larger if TCP Options are to be sent.  Note that some options
        might not be included on all segments, but that for each segment
        sent, the sender should adjust the data length accordingly, within
        the Eff.snd.MSS.

     *  IPoptionsize is the size of any IPv4 options or IPv6 extension
        headers associated with a TCP connection.  Note that some options
        or extension headers might not be included on all packets, but
        that for each segment sent, the sender should adjust the data
        length accordingly, within the Eff.snd.MSS.

     The MSS value to be sent in an MSS Option should be equal to the
     effective MTU minus the fixed IP and TCP headers.  By ignoring both
     IP and TCP Options when calculating the value for the MSS Option, if
     there are any IP or TCP Options to be sent in a packet, then the
     sender must decrease the size of the TCP data accordingly.  RFC 6691
     [43] discusses this in greater detail.

     The MSS value to be sent in an MSS Option must be less than or equal
     to:

        MMS_R - 20

     where MMS_R is the maximum size for a transport-layer message that
     can be received (and reassembled at the IP layer) (MUST-67).  TCP
     obtains MMS_R and MMS_S from the IP layer; see the generic call
     GET_MAXSIZES in Section 3.4 of RFC 1122.  These are defined in terms
     of their IP MTU equivalents, EMTU_R and EMTU_S [19].

     When TCP is used in a situation where either the IP or TCP headers
     are not fixed, the sender must reduce the amount of TCP data in any
     given packet by the number of octets used by the IP and TCP options.
     This has been a point of confusion historically, as explained in RFC
     6691, Section 3.1.
-/

/-- Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize
(MUST-16). -/
def effSndMss (sendMss mmsS tcpHdrSize ipOptionSize : Nat) : Nat :=
  min (sendMss + 20) mmsS - tcpHdrSize - ipOptionSize

/- RFC 9293 §3.7.1, verbatim:

     The maximum size of a segment that a TCP endpoint really sends, the
     "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
     (that reflects the available reassembly buffer size at the remote
     host, the EMTU_R [19]) and the largest transmission size permitted by
     the IP layer (EMTU_S [19]):

     Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize

     *  TCPhdrsize is the size of the fixed TCP header and any options.

-/

/- The RFC leaves open what happens when a send MSS leaves no room for data. This
  specification names one (an exception to the SYN processing of
  §3.10.7.2 and §3.10.7.3, and an abort cause in `AbortCloseOk`): a
  connection whose effective send MSS is zero can never send data, since
  every segment it sends MUST stay within Eff.snd.MSS (MUST-16), so the SYN
  that would set it up may be answered with a reset instead of being
  processed.
-/

/-- Timestamps will be used on the connection a SYN `s` sets up: this side
offers them (`ourTs`: its own SYN carried the option, or, for a SYN it
answers, its SYN,ACK would) and `s` carries the option. RFC 7323 §3.2:
"Once TSopt has been successfully negotiated, that is both <SYN> and
<SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST> segment
for the duration of the connection". -/
def tsUsedWith (ourTs : Bool) (s : Segment) : Bool :=
  ourTs && !s.tsValues.isEmpty

/-- TCPhdrsize of the segments a connection sends: the twenty octets of the
fixed header, and the twelve of the Timestamps option (ten, padded; RFC 7323
§3.2, Appendix A) when Timestamps are used (`tsUsed`, `tsUsedWith`), since
then it goes in every segment (RFC 7323 §3.2). -/
def synHdrSize (tsUsed : Bool) : Nat :=
  20 + (if tsUsed then 12 else 0)

/-- The effective send MSS of the connection the SYN `s` would set up is zero
(RFC 9293 §3.7.1: Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize -
IPoptionsize): the MSS option of `s`, taken at least `minSendMss`
(`flooredMss`), leaves no octet past TCPhdrsize, or MMS_S (`mmsS`, what IP
lets the connection send) leaves none. The Timestamps option counts in
TCPhdrsize only when Timestamps will be used (`tsUsed`). A SYN without an MSS
option sets the default SendMSS (536 or 1220, MUST-15), which always leaves
room, and so does every MSS option with the floor; so only MMS_S can leave no
room (`noSendRoom_false`, `effSndMss_zero_of_noSendRoom`). -/
def noSendRoom (mmsS : Nat) (tsUsed : Bool) (s : Segment) : Bool :=
  s.mssValues.any (fun m => decide (flooredMss m + 20 ≤ synHdrSize tsUsed)) ||
    decide (mmsS ≤ synHdrSize tsUsed)

/-- No MSS option leaves no room: an MSS option counts at least
`minSendMss`, more than the twelve octets of the Timestamps option. -/
theorem noSendRoom_mss_false (tsUsed : Bool) (s : Segment) :
    (s.mssValues.any fun m => decide (flooredMss m + 20 ≤ synHdrSize tsUsed)) = false := by
  rw [List.any_eq_false]
  intro m _ hle
  have floor : 48 ≤ flooredMss m := Nat.le_max_right _ _
  have tooSmall := of_decide_eq_true hle
  cases tsUsed <;> simp only [synHdrSize, Bool.false_eq_true, ↓reduceIte] at tooSmall <;> omega

/-- A SYN leaves room whenever MMS_S exceeds TCPhdrsize. -/
theorem noSendRoom_false (mmsS : Nat) (tsUsed : Bool) (s : Segment)
    (room : synHdrSize tsUsed < mmsS) : noSendRoom mmsS tsUsed s = false := by
  rw [noSendRoom, noSendRoom_mss_false, Bool.false_or]
  exact decide_eq_false (Nat.not_le.mpr room)

/-- A SYN leaves no room exactly when MMS_S is at most TCPhdrsize. -/
theorem noSendRoom_iff (mmsS : Nat) (tsUsed : Bool) (s : Segment) :
    noSendRoom mmsS tsUsed s = true ↔ mmsS ≤ synHdrSize tsUsed := by
  rw [noSendRoom, noSendRoom_mss_false, Bool.false_or, decide_eq_true_iff]

/-- A SYN that leaves room with the Timestamps option counted leaves room
whether or not Timestamps are used. -/
theorem noSendRoom_false_of_true (mmsS : Nat) (tsUsed : Bool) (s : Segment)
    (h : noSendRoom mmsS true s = false) : noSendRoom mmsS tsUsed s = false := by
  have room : ¬ mmsS ≤ synHdrSize true := fun le => by
    rw [(noSendRoom_iff mmsS true s).mpr le] at h; cases h
  apply noSendRoom_false
  cases tsUsed <;> simp only [synHdrSize, Bool.false_eq_true, ↓reduceIte] at room ⊢ <;> omega

/-- A SYN that leaves no room leaves an effective send MSS of zero whatever
SendMSS it sets. -/
theorem effSndMss_zero_of_noSendRoom (mmsS : Nat) (tsUsed : Bool) (s : Segment)
    (h : noSendRoom mmsS tsUsed s = true) (sendMss : Nat) :
    effSndMss sendMss mmsS (synHdrSize tsUsed) 0 = 0 := by
  have le := (noSendRoom_iff mmsS tsUsed s).mp h
  unfold effSndMss
  omega

/- RFC 9293 §3.7.1, verbatim:

  3.7.1.  Maximum Segment Size Option

     TCP endpoints MUST implement both sending and receiving the MSS
     Option (MUST-14).

     TCP implementations SHOULD send an MSS Option in every SYN segment
     when its receive MSS differs from the default 536 for IPv4 or 1220
     for IPv6 (SHLD-5), and MAY send it always (MAY-3).

     If an MSS Option is not received at connection setup, TCP
     implementations MUST assume a default send MSS of 536 (576 - 40) for
     IPv4 or 1220 (1280 - 60) for IPv6 (MUST-15).

     The maximum size of a segment that a TCP endpoint really sends, the
     "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
     (that reflects the available reassembly buffer size at the remote
     host, the EMTU_R [19]) and the largest transmission size permitted by
     the IP layer (EMTU_S [19]):

     Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize

     where:

     *  SendMSS is the MSS value received from the remote host, or the
        default 536 for IPv4 or 1220 for IPv6, if no MSS Option is
        received.

     *  MMS_S is the maximum size for a transport-layer message that TCP
        may send.

     *  TCPhdrsize is the size of the fixed TCP header and any options.
        This is 20 in the (rare) case that no options are present but may
        be larger if TCP Options are to be sent.  Note that some options
        might not be included on all segments, but that for each segment
        sent, the sender should adjust the data length accordingly, within
        the Eff.snd.MSS.

     *  IPoptionsize is the size of any IPv4 options or IPv6 extension
        headers associated with a TCP connection.  Note that some options
        or extension headers might not be included on all packets, but
        that for each segment sent, the sender should adjust the data
        length accordingly, within the Eff.snd.MSS.

     The MSS value to be sent in an MSS Option should be equal to the
     effective MTU minus the fixed IP and TCP headers.  By ignoring both
     IP and TCP Options when calculating the value for the MSS Option, if
     there are any IP or TCP Options to be sent in a packet, then the
     sender must decrease the size of the TCP data accordingly.  RFC 6691
     [43] discusses this in greater detail.

     The MSS value to be sent in an MSS Option must be less than or equal
     to:

        MMS_R - 20

     where MMS_R is the maximum size for a transport-layer message that
     can be received (and reassembled at the IP layer) (MUST-67).  TCP
     obtains MMS_R and MMS_S from the IP layer; see the generic call
     GET_MAXSIZES in Section 3.4 of RFC 1122.  These are defined in terms
     of their IP MTU equivalents, EMTU_R and EMTU_S [19].

     When TCP is used in a situation where either the IP or TCP headers
     are not fixed, the sender must reduce the amount of TCP data in any
     given packet by the number of octets used by the IP and TCP options.
     This has been a point of confusion historically, as explained in RFC
     6691, Section 3.1.
-/

/-- A segment's data fits the effective send MSS (MUST-16). TCPhdrsize is the
segment's own header, fixed part and options (§3.7.1: "for each segment sent,
the sender should adjust the data length accordingly"). -/
def SegmentSizeOk (sendMss mmsS ipOptionSize : Nat) (s : Segment) : Prop :=
  s.data.length ≤ effSndMss sendMss mmsS (4 * s.header.dataOffset) ipOptionSize

/-! ## Window Scale (RFC 7323 §2) -/

/- RFC 7323 §2.3, verbatim:

  window is guaranteed to be < 2^30 if S <= 14.  Thus, the shift count
  MUST be limited to 14 (which allows windows of 2^30 = 1 GiB).  If a
  Window Scale option is received with a shift.cnt value larger than
  14, the TCP SHOULD log the error but MUST use 14 instead of the
  specified value.  This is safe as a sender can always choose to only
-/

/-- A received shift.cnt above 14 MUST be used as 14 (RFC 7323 §2.3). -/
def effectiveShift (shiftCnt : Nat) : Nat := min shiftCnt maxShift

/- RFC 7323 §2.2, verbatim:

  The window field in a segment where the SYN bit is set (i.e., a <SYN>
  or <SYN,ACK>) MUST NOT be scaled.
-/

/- RFC 7323 §2.3, verbatim:

  o  The window field (SEG.WND) in the header of every incoming
     segment, with the exception of <SYN> segments, MUST be left-
     shifted by Snd.Wind.Shift bits before updating SND.WND:

                   SND.WND = SEG.WND << Snd.Wind.Shift
-/

/-- The send window a received segment offers: the window field unscaled in
a SYN segment, otherwise shifted left by Snd.Wind.Shift (RFC 7323 §2.2,
§2.3); always unsigned (MUST-1). -/
def peerWindow (s : Segment) (sndShift : Nat) : Nat :=
  if s.isSyn then s.header.window.toNat else s.header.window.toNat * 2 ^ sndShift


end TcpProtoSpec
