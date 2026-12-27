import TcpProtoSpec.Core.Trace

namespace TcpProtoSpec

/-! ## Recommended behavior: the SHOULD rules

`ValidTrace` holds the MUST and MUST NOT rules. The rules below are the
SHOULD and SHOULD NOT rules of the same sections that it leaves out; RFC
2119 lets an implementation depart from them only for a reason it has
weighed. `RecommendedTrace` is a log that follows them all. -/

/- RFC 9293 §3.8.6, verbatim:

  A TCP receiver SHOULD NOT shrink the window, i.e., move the right
  window edge to the left (SHLD-14).  However, a sending TCP peer MUST
  be robust against window shrinking, which may cause the "usable
  window" (see Section 3.8.6.2.1) to become negative (MUST-34).
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  Once the TCP endpoint takes responsibility for the data, it
     advances RCV.NXT over the data accepted, and adjusts RCV.WND
     as appropriate to the current buffer availability.  The
     total of RCV.NXT and RCV.WND should not be reduced.
-/

/- RFC 7323 §2.4, verbatim:

   When a non-zero scale factor is in use, there are instances when a
   retracted window can be offered -- see Appendix F for a detailed
   example.  The end of the window will be on a boundary based on the
   granularity of the scale factor being used.  If the sequence number
   is then updated by a number of bytes smaller than that granularity,
   the TCP will have to either advertise a new window that is beyond
   what it previously advertised (and perhaps beyond the buffer) or will
   have to advertise a smaller window, which will cause the TCP window
   to shrink.
-/

/-- SHLD-14 (RFC 9293 §3.8.6) with RFC 7323 §2.4 scaling granularity:
"A TCP receiver SHOULD NOT shrink the window, i.e., move the right window edge
to the left" (RFC 9293 §3.8.6); with a non-zero receive window scale factor
`a.rcvShift`, downward right-shift rounding may retract the announced edge by
strictly less than `2^a.rcvShift` (RFC 7323 §2.4). -/
def WindowKeptOk (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  x.seg.header.flags.ack = true → x.seg.header.flags.rst = false →
  ∀ w ∈ sentAcks a p, ∀ r, remainingWindow x.seg.header.ack w = some r →
    r.1 = x.seg.header.ack → r.2 ≤ announcedWindow a p x.seg + (2 ^ a.rcvShift - 1)

/- RFC 3168 §6.1.1, verbatim:

  packet.  If a host has received at least one non-ECN-setup SYN
  or non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on
  data packets.
-/

/-- RFC 3168 §6.1.1: "If a host has received at least one non-ECN-setup SYN
or non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on data
packets." -/
def EctKeptOffOk (p : List Event) (x : Tx) : Prop :=
  x.ect = true → (peerSyns p).any (·.isNonEcnSetup) = false

/-- Octet `y` lies in block `b`. -/
def SackBlock.holds (b : SackBlock) (y : UInt32) : Bool :=
  inRange32 b.left (b.right - b.left).toNat y

/-- The first blocks of the SACK options sent so far, newest first
(RFC 2018 §4: "the most recently reported SACK blocks (based on first SACK
blocks in previous SACK options)"). -/
def sackFirsts (p : List Event) : List SackBlock :=
  (txs p).reverse.filterMap fun t => t.seg.sackValues.head?.bind (·.head?)

/- RFC 2018 §4, verbatim:

  If sent at all, SACK options SHOULD be included in all ACKs which do
  not ACK the highest sequence number in the data receiver's queue.  In
  this situation the network has lost or mis-ordered data, such that
  the receiver holds non-contiguous data in its queue.  RFC 1122,
  Section 4.2.2.21, discusses the reasons for the receiver to send ACKs
  in response to additional segments received in this state.  The
  receiver SHOULD send an ACK for every valid segment that arrives
  containing new data, and each of these "duplicate" ACKs SHOULD bear a
  SACK option.

  If the data receiver chooses to send a SACK option, the following
  rules apply:

     * The first SACK block (i.e., the one immediately following the
     kind and length fields in the option) MUST specify the contiguous
     block of data containing the segment which triggered this ACK,
     unless that segment advanced the Acknowledgment Number field in
     the header.  This assures that the ACK with the SACK option
     reflects the most recent change in the data receiver's buffer
     queue.

     * The data receiver SHOULD include as many distinct SACK blocks as
     possible in the SACK option.  Note that the maximum available
     option space may not be sufficient to report all blocks present in
     the receiver's queue.

     * The SACK option SHOULD be filled out by repeating the most
     recently reported SACK blocks (based on first SACK blocks in
     previous SACK options) that are not subsets of a SACK block
     already included in the SACK option being constructed.  This
-/

/-- The SHOULD rules of RFC 2018 §4 for a data receiver that sends SACK
options (`sendsSack`: "If the data receiver generates SACK options under any
circumstance, it SHOULD generate them under all permitted circumstances").

* "SACK options SHOULD be included in all ACKs which do not ACK the highest
  sequence number in the data receiver's queue": an <ACK> sent once the
  peer's SYN, which permitted SACK, was processed, while octets are held
  above the Acknowledgment Number, carries a SACK option.
* "The data receiver SHOULD include as many distinct SACK blocks as
  possible": every block that may be reported is in the option, unless one
  more block (8 octets) no longer fits the 60-octet header.
* "The SACK option SHOULD be filled out by repeating the most recently
  reported SACK blocks (based on first SACK blocks in previous SACK options)
  that are not subsets of a SACK block already included": when a block is
  left out, no block after the first was reported less recently than it. -/
def SackFullOk (a : Agreed) (sendsSack : Bool) (p : List Event) (x : Tx) : Prop :=
  let s := x.seg
  let st : SackState := { held := x.loc.held, trigger := sackTrigger a p, priorHeld := sackPriorQueued a p }
  let permitted : Bool := match peerSyn p with
    | some ps => ps.seg.hasSackPermitted
    | none => false
  let recent (b : SackBlock) : Option Nat := (sackFirsts p).findIdx? (·.within b)
  (sendsSack = true → permitted = true → synced a p = true →
    s.header.flags.ack = true → s.header.flags.syn = false → s.header.flags.rst = false →
    (∃ y, st.reported y = true ∧ lt32 s.header.ack y = true) → s.sackValues ≠ []) ∧
  ∀ bs ∈ s.sackValues,
    (60 < 4 * s.header.dataOffset + 8 ∨
      ∀ y, st.reported y = true → lt32 s.header.ack y = true → ∃ b ∈ bs, b.holds y = true) ∧
    ∀ c, SackBlockOk st s.header.ack c → c ∉ bs → ∀ b ∈ bs.tail,
      ∀ i, recent c = some i → ∃ j, recent b = some j ∧ j ≤ i

/- RFC 9293 §3.8.6.3, verbatim:

  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
  least every second full-sized segment or 2*RMSS bytes of new data
  (where RMSS is the MSS specified by the TCP endpoint receiving the
  segments to be acknowledged, or the default value if not specified)
  (SHLD-19).  Excessive delays on ACKs can disturb the round-trip
-/

/-- RMSS: "the MSS specified by the TCP endpoint receiving the segments to
be acknowledged, or the default value if not specified" (SHLD-19): the MSS
option of this side's first SYN segment, else the default. -/
def rmss (v : IpVersion) (tr : List Event) : Nat :=
  match (ourSyns tr).head? with
  | some s => s.mssValues.headD (defaultSendMss v)
  | none => defaultSendMss v

/- RFC 5681 §4.2, verbatim:

  Out-of-order data segments SHOULD be acknowledged immediately, in
  order to accelerate loss recovery.  To trigger the fast retransmit
  algorithm, the receiver SHOULD send an immediate duplicate ACK when
  it receives a data segment above a gap in the sequence space.  To
  provide feedback to senders recovering from losses, the receiver
  SHOULD send an immediate ACK when it receives a data segment that
  fills in all or part of a gap in the sequence space.
-/

/- RFC 9293 §3.8.6.3, verbatim:

  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
  least every second full-sized segment or 2*RMSS bytes of new data
  (where RMSS is the MSS specified by the TCP endpoint receiving the
  segments to be acknowledged, or the default value if not specified)
  (SHLD-19).  Excessive delays on ACKs can disturb the round-trip
-/

/-- An arrival that SHOULD be acknowledged at once.

* RFC 5681 §4.2: "Out-of-order data segments SHOULD be acknowledged
  immediately"; "the receiver SHOULD send an immediate duplicate ACK when it
  receives a data segment above a gap in the sequence space"; "the receiver
  SHOULD send an immediate ACK when it receives a data segment that fills in
  all or part of a gap in the sequence space". A gap is there when octets
  are held above RCV.NXT, before the arrival or after it.
* SHLD-19 (RFC 9293 §3.8.6.3): "An ACK SHOULD be generated for at least
  every second full-sized segment or 2*RMSS bytes of new data": the arrival
  brings the octets taken and not yet acknowledged to 2*RMSS. -/
def ackNow (v : IpVersion) (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  x.taken && !x.seg.data.isEmpty && established a (p ++ [.received x]) &&
  match receiveArrival a p (receiveState a p) x with
  | none => false
  | some q =>
    let gapBefore := ((receiveState a p).map (!·.queued.isEmpty)).getD false
    let acked := (lastRcvNxtSent p).getD q.next
    gapBefore || !q.queued.isEmpty || decide (2 * rmss v p ≤ (q.next - acked).toNat)

/- RFC 5681 §4.2, verbatim:

  Out-of-order data segments SHOULD be acknowledged immediately, in
  order to accelerate loss recovery.  To trigger the fast retransmit
  algorithm, the receiver SHOULD send an immediate duplicate ACK when
  it receives a data segment above a gap in the sequence space.  To
  provide feedback to senders recovering from losses, the receiver
  SHOULD send an immediate ACK when it receives a data segment that
  fills in all or part of a gap in the sequence space.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  In general, the processing of received segments MUST be
     implemented to aggregate ACK segments whenever possible
     (MUST-58).  For example, if the TCP endpoint is processing a
     series of queued segments, it MUST process them all before
     sending any ACK segments (MUST-59).
-/

/-- The arrivals of `ackNow` are acknowledged at once: after such an
arrival, the first entry that is not another arrival (MUST-58 and MUST-59
let queued arrivals be processed first) is a sent segment that acknowledges
it (`acksRx`). -/
def AckPromptOk (v : IpVersion) (a : Agreed) (tr : List Event) : Prop :=
  ∀ i j r e, i < j → tr[i]? = some (.received r) → ackNow v a (tr.take i) r = true →
    tr[j]? = some e → e.rx? = none →
    ∃ k t, i < k ∧ k ≤ j ∧ tr[k]? = some (.sent t) ∧ acksRx a (tr.take i) r t = true ∧
      ∀ m, i < m → m < k → ∃ r', tr[m]? = some (.received r')

/- RFC 3168 §6.1.2, verbatim:

   Thus, the
   CWR bit in the TCP header SHOULD NOT be set on retransmitted packets.

   When the TCP data sender is ready to set the CWR bit after reducing
   the congestion window, it SHOULD set the CWR bit only on the first
   new data packet that it transmits.
-/

/-- RFC 3168 §6.1.2: "the CWR bit in the TCP header SHOULD NOT be set on
retransmitted packets. When the TCP data sender is ready to set the CWR bit
after reducing the congestion window, it SHOULD set the CWR bit only on the
first new data packet that it transmits." -/
def CwrRetransmitOk (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  ectEver p = true → x.seg.header.flags.syn = false → newData a p x.seg = false →
    x.seg.header.flags.cwr = false

/- RFC 9293 §3.4.1, verbatim:

  A TCP implementation MUST use the above type of "clock" for clock-
  driven selection of initial sequence numbers (MUST-8), and SHOULD
  generate its initial sequence numbers with the expression:

     ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

  where M is the 4 microsecond timer, and F() is a pseudorandom
  function (PRF) of the connection's identifying parameters ("localip,
  localport, remoteip, remoteport") and a secret key ("secretkey")
  (SHLD-1).
-/

/-- SHLD-1 (RFC 9293 §3.4.1): the first SYN selects its ISS using
`ISN = M + F(localip, localport, remoteip, remoteport, secretkey)`, M at the
microsecond of the selection, which is in the millisecond of the send or before it. Kept in
`RecommendedTrace` (SHLD-1) so MAY-2 TIME-WAIT reopen on fast connections
(`ReopenIsnOk`) is allowed in `ValidTrace`. -/
def IsnFormulaOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  x.seg.header.flags.syn = true → (sndState a p).iss = none →
    let chosen := x.isnChosenAt.getD (1000 * x.t)
    chosen / 1000 ≤ x.t ∧ x.seg.header.seq =
      UInt32.ofNat (cfg.isnClock chosen + cfg.isnOffset net x.seg.header.srcPort x.seg.header.dstPort)

/- RFC 9293 §3.8.6, verbatim:

  A TCP receiver SHOULD NOT shrink the window, i.e., move the right
  window edge to the left (SHLD-14).
-/

/-- SHLD-14 (RFC 9293 §3.8.6) at segment arrival: `x.d.rcvNxt + x.d.rcvWnd`
does not shrink left of any previously announced window edge in `sentAcks a p`,
mirroring `WindowKeptOk` on sent ACKs. -/
def RecvWindowKeptOk (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  synced a p = true →
  ∀ w ∈ sentAcks a p, ∀ r, remainingWindow x.d.rcvNxt w = some r →
    r.1 = x.d.rcvNxt → r.2 ≤ x.d.rcvWnd

/- RFC 9293 §3.10.7.4, verbatim:

  if the segment then begins at RCV.NXT.  Segments with higher
  beginning sequence numbers SHOULD be held for later
  processing (SHLD-31).
-/

/- RFC 2018 §8, verbatim:

  Note that the data receiver is permitted to discard data in its queue
  that has not been acknowledged to the data sender, even if the data
  has already been reported in a SACK option.  Such discarding of
  SACKed packets is discouraged, but may be used if the receiver runs
  out of buffer space.
-/

/- RFC 3168 §6.1.5, verbatim:

   To prevent such a denial-of-service attack, we
   specify that a legitimate TCP data sender MUST NOT set an ECT
   codepoint on retransmitted data packets, and that the TCP data
   receiver SHOULD ignore the CE codepoint on out-of-window packets.
-/

/-- RFC 3168 §6.1.5: "the TCP data receiver SHOULD ignore the CE codepoint on
out-of-window packets" (and PAWS-rejected segments). -/
def CeInWindowOk (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  synced a p = true →
  (x.d.inWindow = false ∨ x.d.verdict = .rejectSendAck ∨ x.d.verdict = .dropMissingTs) →
  x.d.ceHonored = false

/-- Number of maximal contiguous sequence runs in a queued out-of-order set. -/
def oooRunCount (qs : List UInt32) : Nat :=
  let u := qs.eraseDups
  (u.filter fun y => !(u.contains (y - 1))).length

/-- SHLD-31 (RFC 9293 §3.10.7.4) and RFC 2018 §8 on segment arrival:
in-window out-of-order positions arriving on a taken segment SHOULD be held
in `x.d.queued` for later processing, unless the receive buffer has no space
for them (`x.d.rcvWnd < q.queued.eraseDups.length`) or the receiver's bounded
run table (`cfg.maxOooRuns`) is exceeded (RFC 2018 §8). -/
def RetainOutOfOrderOk (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  x.taken = true →
  match receiveArrival a p (receiveState a p) x with
  | none => True
  | some q =>
    q.queued.eraseDups.length ≤ x.d.rcvWnd →
    cfg.maxOooRuns.all (fun cap => decide (oooRunCount q.queued ≤ cap)) = true →
    ∀ y ∈ q.queued, y ∈ x.d.queued

/-- SHLD-31 (RFC 9293 §3.10.7.4) and RFC 2018 §8 across outgoing segments:
a sent segment's SACK/queue observation `x.loc.held` SHOULD retain previously
queued out-of-order positions unless the receive buffer has no space for them
(`x.loc.rcvWnd < q.queued.eraseDups.length`). -/
def RetainOutOfOrderSendOk (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  match receiveState a p with
  | none => True
  | some q =>
    q.queued.eraseDups.length ≤ x.loc.rcvWnd →
    ∀ y ∈ q.queued, q.fin ≠ some y → x.loc.held y = true

/- RFC 9293 §3.7.1, verbatim:

  TCP implementations SHOULD send an MSS Option in every SYN segment
  when its receive MSS differs from the default 536 for IPv4 or 1220
  for IPv6 (SHLD-5), and MAY send it always (MAY-3).
-/

/-- The receive MSS this side chose (RFC 9293 §3.7.1, "its receive MSS"):
the configured value, or MMS_R - 20 when it chose that, the largest MUST-67
allows. -/
def LocalConfig.receiveMss (cfg : LocalConfig) : Nat := cfg.rcvMss.getD (cfg.mmsR - 20)

/-- SHLD-5 (RFC 9293 §3.7.1, with the IPv4 recommendation in RFC 1122
§4.2.2.6) recommends sending the MSS option when the receive MSS differs
from the default of 536 for IPv4 or 1220 for IPv6. MAY-3 permits it always.
Every SYN this side sends carries
an MSS option when the receive MSS it chose (`LocalConfig.receiveMss`)
differs from the default for the IP version. A stack that chose the default
may omit it, whatever MMS_R is. -/
def MssOfferedOk (v : IpVersion) (cfg : LocalConfig) (x : Tx) : Prop :=
  x.seg.header.flags.syn = true → cfg.receiveMss ≠ defaultSendMss v → x.seg.mssValues ≠ []

/- RFC 7323 §2.3, verbatim:

  o  If a TCP receives a <SYN> segment containing a Window Scale
     option, it SHOULD send its own Window Scale option in the <SYN,ACK>
     segment.
-/

/-- RFC 7323 §2.3: a <SYN,ACK> answering a <SYN> that carried a Window Scale
option carries one too. -/
def WsReplyOk (p : List Event) (x : Tx) : Prop :=
  x.seg.isSynAck = true → peerInitialSynHas p (fun o => !o.wsValues.isEmpty) = true →
    x.seg.wsValues ≠ []

/- RFC 7323 §3.2, verbatim:

  The TSecr field is valid if the ACK bit is set in the TCP header.  If
  the ACK bit is not set in the outgoing TCP header, the sender of that
  segment SHOULD set the TSecr field to zero.
-/

/- RFC 7323 §5.2, verbatim:

  While still under discussion, to enable research into this area it is
  now RECOMMENDED that when generating an <RST>, if the segment causing
  the <RST> to be generated contains a Timestamps option, the <RST>
  should also contain a Timestamps option.  In the <RST> segment,
  SEG.TSecr SHOULD be set to SEG.TSval from the incoming segment and
  SEG.TSval SHOULD be set to zero.  If an <RST> is being generated
  because of a user abort, and Snd.TS.OK is set, then a Timestamps
  option SHOULD be included in the <RST>.
-/

/-- RFC 7323 §5.2 for the <RST> `s` and the reply `q` owed: when `q` is the
reset owed to the segment `orig` and `s` has its form (`RstFormOk`), and
`orig` carried a Timestamps option, `s` carries exactly one, with TSval
zero and TSecr the TSval of `orig`. -/
def rstEchoesTs (s : Segment) : Reply → Bool
  | .rst orig => !decide (RstFormOk orig s) || orig.tsValues.head?.all (fun v => s.tsValues == [(0, v.1)])
  | _ => true

/-- The Timestamps option SHOULD rules of RFC 7323 on a sent segment:

* §3.2: "If the ACK bit is not set in the outgoing TCP header, the sender of
  that segment SHOULD set the TSecr field to zero", except for an <RST>
  answering a segment, whose TSecr §5.2 sets to that segment's TSval.
* §5.2: an <RST> answering a segment that carried a Timestamps option (the
  reset owed to it, `owedReplies`, of the form `RstFormOk`) carries one, with "SEG.TSecr ... set to SEG.TSval from the incoming
  segment and SEG.TSval ... set to zero".
* §5.2: an <RST> of this side's own (a user abort, not an owed reply) while
  Snd.TS.OK is set carries a Timestamps option. -/
def TsOptionRecommendedOk (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  let s := x.seg
  let reply := (owedReplies a p).any fun q => match q with
    | .rst orig => decide (RstFormOk orig s)
    | _ => false
  (s.header.flags.ack = false → (s.header.flags.rst = true → reply = false) →
    ∀ q ∈ s.tsValues, q.2 = 0) ∧
  (s.header.flags.rst = true → ∀ q ∈ owedReplies a p, rstEchoesTs s q = true) ∧
  (s.header.flags.rst = true → reply = false → tsOkNow a p = true → s.tsValues ≠ [])

/- RFC 7323 §3.2, verbatim:

  If a
  non-<RST> segment is received without a TSopt, a TCP SHOULD silently
  drop the segment.  A TCP MUST NOT abort a TCP connection because any
  segment lacks an expected TSopt.
-/

/-- RFC 7323 §3.2: once Timestamps were negotiated, a non-<RST> segment
received without a TSopt is silently dropped (`missingTs`,
`PawsVerdict.dropMissingTs`, which `ActionOk` turns into the silent drop). -/
def MissingTsDropOk (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  missingTs a p x = true → x.d.verdict = .dropMissingTs

/-- A log that follows the MUST rules (`ValidTrace`) and the SHOULD rules
above. -/
def RecommendedTrace {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) : Prop :=
  ValidTrace cfgOf secret net tolPpm a tr ∧
  AckPromptOk net.version a tr ∧
  ∀ pe ∈ withPrefix tr,
    match pe.2 with
    | .sent x =>
      WindowKeptOk a pe.1 x ∧ EctKeptOffOk pe.1 x ∧ CwrRetransmitOk a pe.1 x ∧
      SackFullOk a ((txs tr).any fun t => !t.seg.sackValues.isEmpty) pe.1 x ∧
      IsnFormulaOk net (cfgOf secret) a pe.1 x ∧
      RetainOutOfOrderSendOk a pe.1 x ∧
      MssOfferedOk net.version (cfgOf secret) x ∧ WsReplyOk pe.1 x ∧
      TsOptionRecommendedOk a pe.1 x
    | .received x =>
      RecvWindowKeptOk a pe.1 x ∧ RetainOutOfOrderOk (cfgOf secret) a pe.1 x ∧
      CeInWindowOk a pe.1 x ∧ MissingTsDropOk a pe.1 x
    | _ => True


end TcpProtoSpec
