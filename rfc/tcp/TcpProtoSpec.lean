import TcpWireSpec
import StackBoundary

/-!
# TCP segment format and options, specified from the RFCs

## Mandatory requirements

The table inventories the existing rules, including the connection rules
still present in this protocol spec. Service obligations are identified
explicitly; naming a service does not prove its implementation.

| RFC section | MUST or MUST NOT requirement | Definition |
| --- | --- | --- |
| 9293 §3.1 | Interpret the advertised window without a sign | `Header.window`, `peerWindow` |
| 9293 §3.1 | Generate the checksum on transmission | `Encodes`, `computedChecksum` |
| 9293 §3.1 | Verify the checksum on reception | `decode`, `Received` |
| 9293 §3.1 | Zero-fill the remainder after option termination | `parseOptions`, `Encodes` |
| 9293 §§3.1–3.2 | Support the base option forms | `TcpOption`, `parseOptions` |
| 9293 §3.1 | Accept options regardless of segment kind | `decode`, `Received` |
| 9293 §3.1 | Ignore unfamiliar option kinds | `decodeOption`, `TcpOption.unknown` |
| 9293 §3.1 | Require lengths except for termination and no-op | `parseOptions` |
| 9293 §3.1 | Handle malformed lengths by discard or reset | `HasError`, `Received` |
| 9293 §3.2 | Accept options at arbitrary octet boundaries | `parseOptions` |
| 9293 §3.2 | Send MSS only during synchronization | `SendRules` |
| 9293 §3.4 | Process RST and URG even with an empty receive window, for a segment that begins at RCV.NXT | `InWindowOk`, `ActionOk`, `SyncedActionOk` |
| 9293 §3.4.1 | Select ISNs using a 32-bit clock that counts once every 4 microseconds and takes more than an MSL to cycle | `IsnClockOk`, `IsnClockOk.no_cycle_in_msl`, `SendOk` |
| 9293 §3.4.1; 6528 §3 | F() of the ISN is not computable from outside (MUST-9) | `IsnKeyedOk`, required by `ValidTrace` when a SYN is sent; `SendOk` puts F() in the ISN. F() is `LocalConfig.isnOffset` of the configuration for the secret (`cfgOf secret`): it is not the same for every secret, and the timer M is (`IsnClockIndependent`). Which PRF and which secret are this side's choice (RFC 6528 §3) |
| 9293 §3.5 | Support crossed opens and remember open origin | `crossingSyns`, `ActionOk`, `passiveOpen` |
| 9293 §3.6 | Retain active-close state for twice the segment lifetime, restarted by the peer's retransmitted FIN | `CloseOk`, `timeWait`, `twAnchor`, `restartsTimeWait` |
| 9293 §3.6 | Reopen from TIME-WAIT only with a larger ISN, returning to TIME-WAIT on an old duplicate SYN (MAY-2) | `ReopenOk`, `ReopenIsnOk` |
| 9293 §3.6; 6191 §2; 1122 §4.2.2.13 | End TIME-WAIT early only to hand a SYN that may reopen it to a record in LISTEN, whose ISS is larger | `CloseCause.handOff`, `CloseOk`, `twSynMayReopen`; the host rule `HostForm.HandOffsOk` |
| 9293 §3.7.1 | Implement MSS advertisement and reception | `parseOptions`, `SendRules`, `SendMss` |
| 9293 §3.7.1 | Use the family-specific MSS when no offer exists | `defaultSendMss`, `sendMssNow` |
| 9293 §3.7.1 (deviation) | Take a peer's MSS option below 48, and a path leaving less, as 48 | `minSendMss`, `flooredMss`, `SendMss`, `flooredLimit`, `IcmpError.pathMtuFeedback` |
| 9293 §3.7.1 | Bound payload by peer and local transport limits | `effSndMss`, `SegmentSizeOk`, `SendOk` |
| 9293 §3.7.1 (named rule) | A SYN whose effective send MSS would be zero may be answered with a reset; an abort cause | `noSendRoom`, `ListenOk`, `AbortCloseOk` |
| 9293 §3.7.1 | Base advertised MSS on actual receive capability | `SendRules`, `LocalConfig.mmsR` |
| 9293 §3.8.5 | Support urgency, including arbitrarily long urgent sequences | `Segment.urgentPointer?`, `SendRules` |
| 9293 §3.8.5 | Point urgency past the last urgent octet | `Segment.urgentPointer?`, `SendRules` |
| 9293 §3.8.6 | Tolerate a retracted send window | `DataWindowOk` |
| 9293 §§3.8, 3.8.6 | Send no octet past the highest right edge the peer offered | `OfferedEdgeOk`, `maxOfferedEdge`, `effectiveWindow`, `isEffProbe` |
| 9293 §3.8.6.1 | Support zero-window probes, one octet at SND.UNA | `isProbe`, `DataWindowOk` |
| 9293 §3.8.6.3 | Acknowledge within the half-second limit | `AckDeadlinesOk`, `ackDelayMs` |
| 5681 §4.2 | At most one ACK for each arriving segment, window updates apart | `AckCountOk`, `bareAck`, `windowUpdate` |
| 9293 §3.9.2.3 | Silently discard a SYN addressed to a broadcast or multicast address, or from an invalid source | `discardsSyn`, `RecvOk`, `ClosedOk`, `ListenOk` |
| 9293 §3.10.7.4 | Aggregate queued reception before replying | `owedStep`, `demandedReply` |
| 9293 §§3.10.7.2–3.10.7.4 | Send the replies segment processing forms, in an endless run too | `owedReplies`, `ValidFinishedTrace`, `RepliesSent` |
| 9293 §3.10.5 | After this side's own reset (ABORT), delete the connection | `pendingAbort`, `EventOk`, `CloseOk` |
| 9293 §3.10.7.4, §3.10.8 | In LAST-ACK, once this side's FIN is acknowledged, delete the connection; in TIME-WAIT, delete it when the time-wait timeout expires; a finished log is not left in either | `EventOk`, `ValidFinishedTrace`, `CloseOk` |
| 9293 §3.10.7.4; 5961 §3.2 | With reset mitigation, exact RST resets; nonexact RST in the current window challenges and stops; other RSTs are silently dropped | `rstInCurrentWindow`, `SyncedActionOk`, `ActionOk`, `ReplyOk` |
| 9293 §3.10.7.4 | SYN challenges stop further processing | `SyncedActionOk`, `ReplyOk` |
| 9293 §3.10.7.4; 5961 §7 | A challenge ACK is sent unless the ACK throttling mechanism withholds it, which it may only once the configured number went out in the configured interval; the segment is dropped either way | `ChallengeOk`, `RxDecision.throttled`, `LocalConfig.ackThrottle`, `ChallengeThrottleOk` |
| 9293 §3.10.7.4 | A SYN before the window is trimmed off and does not reach the fourth check | `synInWindow`, `SyncedActionOk` |
| 9293 §3.10.7.4 | When enabled, reject ACKs outside the mitigation range | `SyncedActionOk`, `LocalConfig.rfc5961Ack` |
| 7323 §2.2 | Enable scaling only after bilateral offers | `AgreedOk`, `rcvShiftNow`, `sndShiftNow` |
| 7323 §2.2 | Ignore scaling offers outside synchronization | `peerSyns`, `AgreedOk` |
| 7323 §2.2 | Leave SYN windows unscaled | `peerWindow`, `SendRules` |
| 7323 §2.3 | Advertise the desired receive shift | `SendRules` |
| 7323 §2.3 | Install both negotiated shifts, or zero both | `AgreedOk`, `effectiveShift` |
| 7323 §2.3 | Expand incoming windows by the peer shift | `peerWindow` |
| 7323 §2.3 | Contract outgoing windows by the local shift | `SendRules` |
| 7323 §2.3 | Limit shifts to fourteen and clamp larger offers | `maxShift`, `effectiveShift`, `AgreedOk` |
| 7323 §2.4 | Handle window shrinkage | `DataWindowOk`, `remainingWindow` |
| 7323 §2.4 | Honor every previously advertised receive window | `InWindowOk`, `sentAcks` |
| 7323 §2.4 | Keep first transmissions within the latest window | `DataWindowOk`, `OrigInWindow` |
| 7323 §3.2 | Echo the selected recent timestamp when acknowledging | `SendRules`, `tsState` |
| 7323 §3.2 | Ignore the echoed timestamp without ACK | `tsEcrMeaningful`, `RttmOk` |
| 7323 §3.2 | Include negotiated timestamps on non-reset sends | `SendRules` |
| 7323 §3.2 | Do not abort for a missing timestamp | `missingTs`, `ActionOk` |
| 7323 §3.2 | Ignore unnegotiated timestamps | `PawsTsInput`, `tsOkNow`, `tsState` |
| 7323 §4.1 | Use a clock approximately proportional to elapsed time | `TsClockProportional`, `TsClockOk` |
| 7323 §4.3 | Echo the timestamp of a newly filled hole | `pawsRecords`, `rxEffect`, `SendRules` |
| 7323 §5.2 | Saved comparison timestamps never decrease | `pawsRecords`, `paws` |
| 7323 §5.2 | Resets bypass PAWS and cannot update timestamp state | `paws`, `rxEffect`, `RttmOk` |
| 7323 §5.3 | Apply PAWS before sequence acceptance | `paws`, `RecvOk`, `ActionOk` |
| 7323 §5.3 | Check timestamps on arrival, including queued data | `RecvOk`, `receivePositions` |
| 7323 §5.4 | Tick before half the sequence space is consumed | `TsClockOk` |
| 7323 §5.4 | Timestamp wrap takes longer than segment lifetime | `TsClockOk` |
| 7323 §5.7 | Supply path discovery whenever PAWS is used | `PathMtuSendOk`, `pathLimit`, `Event.pathMtuReduced`, `Event.pathMtuConfirmed` |
| 2018 §2 | Send SACK permission only with SYN | `SendRules` |
| 2018 §4 | Send SACK only after peer permission | `SendRules` |
| 2018 §4 | First block covers the triggering arrival unless ACK advanced | `SackOptionOk` |
| 2018 §8 | Report the newest arrival even if it will be discarded | `SackState.newest`, `SackState.reported`, `SackOptionOk` |
| 2018 §8 | Other coverage cannot describe discarded old bytes | `SackBlockOk`, `SackState.reported` |
| 2018 §8 | Retain sent data until cumulative acknowledgment | `sentOctets`, `sndStep` |
| 3168 §6.1.1 | Send an ECN SYN reply only to an ECN offer | `SendRules` |
| 3168 §6.1.1 | Mark data only after both sides offered ECN and no non-ECN-setup SYN arrived | `ecnMayMark`, `SendRules` |
| 3168 §6.1.1 | Maintain CWR after ever marking traffic | `cwrPending`, `SendRules` |
| 3168 §6.1.1 | Honor CE after the required ECN exchange | `ecnRequired`, `RecvOk`, `eceOn` |
| 3168 §6.1.1 | Handle every non-ECN synchronization form | `Segment.isNonEcnSetup`, `RecvOk` |
| 3168 §6.1.1 | Never mark SYN traffic ECT | `SendRules` |
| 3168 §6.1.4 | Never mark pure ACK traffic ECT | `SendRules` |
| 3168 §6.1.5 | Never mark retransmitted traffic ECT | `SendRules`, `sentBefore` |
| 3168 §6.1.6 | Never set ECT or CWR on window probes | `SendRules`, `isProbe` |

Written from the RFC text alone (RFC 9293, RFC 7323, RFC 2018), independent
of any implementation, so it can judge one.

## Scope

* RFC 9293 §3.1: the TCP header, every field, the checksum over the IPv4 and
  IPv6 pseudo-headers, the control bits, the data offset and the option area.
  The segment length is bounded by the IP length fields (RFC 791 §3.1,
  RFC 8200 §3).
* RFC 9293 §3.2: the option framing (kind, length, data), End of Option List,
  No-Operation and Maximum Segment Size, with the rules for receiving unknown
  options (MUST-5, MUST-6, MUST-68) and illegal lengths (MUST-7), word
  alignment (MUST-64), padding after EOL (MUST-69), and MSS placement (MUST-65).
* RFC 9293 §3.7.1: what the MSS option means and the effective send MSS
  every sent segment must fit (MUST-14, MUST-15, MUST-16, MUST-67), since §3.2
  points there for the option's meaning.
* RFC 9293 §3.1 / §3.4 / §3.8.5: what the sequence number, acknowledgment
  number, window and urgent pointer of a decoded segment mean (MUST-1,
  MUST-62), and when a sender must set URG.
* RFC 9293 §3.8.4: a keep-alive uses the preceding sequence position and
  carries no data or one compatibility octet. That octet is not new stream
  data; idle time and absence of outstanding data are `KeepAliveOk` in
  `TcpProtoSpec.Endpoint`.
* RFC 9293 §3.10.7.4 (Table 6): the segment acceptability test, which
  RFC 7323 §2.4 rule 1 and PAWS rule R2 are stated over, and the RCV.WND = 0
  allowance for control fields.
* RFC 9293 §3.4.1, §3.5.2, §3.10.5, §3.10.7.1-§3.10.7.4 and MUST-13, MUST-40:
  what an arriving segment makes this side do and send. The reset for a
  segment in CLOSED and in LISTEN; in SYN-SENT the reset for a bad ACK, the
  reset by an <RST>, the <SYN,ACK> or the ACK completing the open; in
  SYN-RECEIVED and later the ACK for an unacceptable segment (and PAWS R1),
  the RST, SYN and ACK checks with and without the RFC 5961 mitigations
  (challenge ACK, ACK range check), the reset for a bad ACK in SYN-RECEIVED,
  the return to LISTEN; the exact fields of every such reply; SND.UNA,
  SND.NXT and the send window update (SND.WL1, SND.WL2); the clock-driven
  ISN (MUST-8); the reset ABORT sends; when the connection may be deleted,
  with TIME-WAIT held for 2 MSL (MUST-13); ACKs for taken data and FIN within
  0.5 seconds (MUST-40).
* RFC 7323 §2: the Window Scale option, its format, where it may be sent,
  negotiation, the shift limit of 14, how the window field is scaled, and the
  window retraction rules of §2.4 (rules 1, 3, 4 and 5).
* RFC 7323 §3, §4, §5: the Timestamps option, its format, where it may and
  must be sent, the TSecr echo rule, TS.Recent initialization from the
  handshake (§5.2, Appendix D), the TS.Recent update rule, PAWS (R1-R5), RST
  handling including optional TSecr acceptance checks, the 24-day invalidation
  (§5.5), RTT samples actually used to update the averaged RTT (§4.1), the
  mandatory IP path-MTU boundary (§5.7), and timestamp clock requirements
  (§4.1, §5.4), which every sent TSval must meet.
* RFC 2018 §2-§4 and §8: SACK-Permitted and SACK, their formats, where they
  may be sent, and the MUST rules on the blocks a data receiver reports,
  including a receiver that discards data it has reported.
* RFC 3168 §6.1.1-§6.1.6: ECN for TCP. ECN-setup SYN and <SYN,ACK>, when an
  ECN-setup <SYN,ACK> may be sent, when ECT may be set in the IP header of a
  sent segment (never on SYN segments, pure ACKs, retransmissions or window
  probes), the CWR rule for the sender, and the ECN-Echo rule for the
  receiver (set ECE from a CE mark until a CWR arrives).

## How the sending and receiving rules are stated

The rules that depend on the connection's past (TS.Recent, the negotiated
shifts and Snd.TS.OK, Last.ACK.sent, the windows announced, which octets are
retransmissions, the ECN state) are stated over the connection's actual log
(`Event`): every segment sent and received in order, with times, the IP ECN
marks, the receiver's decision and action on each arrival, and the deletion
of the connection. Every value the rules use is computed from that log, and
each logged decision must itself meet the receiving rules (`RecvOk`). A
reply the RFC requires is owed by the arrival and must be the next segment
sent (`owedReplies`, `ReplyOk`). `ValidOutgoing` judges a new segment
against the whole log before it (`ValidTrace`); `ValidFinishedTrace` also
requires that nothing is left owed. The log also records actual IP path-MTU
observations and any RTT sample used to update the average. External inputs
and local choices remain constrained by the predicates below: RCV.WND, MMS_S, the IP
option size, SND.UP, the queue of out-of-order octets (bounded by what
actually arrived), congestion window reductions, MMS_R, the R this side
wants, its timestamp clock (`TsClockOk`), its ISN clock and offset
(`IsnClockOk`, `IsnKeyedOk`), the initial route/interface size, the optional RST echo policy,
and which RFC 5961 mitigations it implements (`LocalConfig`). The receive
PAWS policy is an explicit local choice alongside the handshake values in
`Agreed`; it is not negotiated on the wire.
One log is one connection; segments that match no connection, or reach a
listening socket without opening one, are judged by `ClosedOk` and
`ListenOk`.

## Endpoint rules and lower-layer services

* The endpoint rules that speak of more than the segments are stated in
  `TcpProtoSpec.Endpoint` (TcpProtoSpec/Endpoint.lean), over the endpoint
  log `Entry`, whose protocol log is this one: retransmission timing and
  Karn sampling (RFC 9293 §3.8.1, RFC 6298), the R1 and R2 retransmission
  thresholds (§3.8.3), keep-alives (§3.8.4), Nagle and the sender's SWS
  avoidance (§3.7.4, §3.8.6.2.1), the receiver's SWS avoidance rule for how
  RCV.WND grows against its buffer (§3.8.6.2.2), zero-window probe timing
  (§3.8.6.1), congestion control (RFC 5681), TIME-WAIT reuse (RFC 6191 §2),
  quiet time (§3.4.3), and the application and IP interfaces (§3.9). Here RCV.WND
  and the congestion window reductions are inputs; in particular RFC 3168
  §6.1.2 on how the congestion window reacts to ECE is congestion control,
  and the reductions appear in the log as `Event.cwndReduced`, which the CWR
  rule is stated over. A deletion for a timeout is allowed except in
  TIME-WAIT.
* The estimator, Karn sampling, the sampling frequency and the timer
  backoff of RFC 6298 are `TcpProtoSpec.Endpoint`'s (`rtoAfter`,
  `RttSamplesOk`, `RttPerRttOk`, `RetransmitTimingOk`), and so is the
  retransmission itself (RFC 9293 §3.10.8, RFC 6298 §5.4): on a complete log
  after each expiry (`RetransmittedOnExpiry`), on an endless run whenever
  SND.UNA is outstanding (`RetransmittedInRun`). RTT samples used to update the averaged RTT are observed on each
  arrival and constrained by the RTTM rule (`RttmOk`), independently of RTO.
  An <RST> cannot update TS.Recent or provide an RTT sample (§5.2).
* MUST-9 (F() of the ISN "MUST NOT be computable from the outside"): RFC
  6528 §3 describes F() as a pseudorandom function of the connection's
  identifying parameters and a secret key, and leaves the function (it
  suggests MD5) and the secret to the implementation. The rules here take
  this side's configuration as a function of its secret (`cfgOf`), so F()
  is `(cfgOf secret).isnOffset`. `IsnKeyedOk` requires that F() is not the
  same for every secret, so an F() fixed in advance fails it, and that the
  timer M is the same for every secret (`IsnClockIndependent`), so a timer
  that cancels F() fails it (both checked below). That an observer cannot
  compute F() further rests on the chosen function being pseudorandom and
  on the secret being kept from the observer (RFC 6528 §§3 and 4).
  RFC 6528 §4: "If random numbers are used as the sole source of the
  secret, they MUST be chosen in accordance with the recommendations given
  in [RFC4086]." A log shows one secret, not how it was chosen, so this is
  a requirement on the secret this side is given.
* The IP security/compartment checks of §3.10.7.2-§3.10.7.4 are conditional
  on a labelled-IP service (§3.1 and Appendix A.1). This ordinary unlabelled
  endpoint has no security compartments (they "can
  be ignored for non-MLS implementations", RFC 9293 §A.1.2).
* RFC 9293 §3.6's optional TIME-WAIT reuse and RFC 6191 §2 relate two
  incarnations. `ReopenOk` states both conditions of MAY-2 over the two
  incarnations' logs; the RFC 6191 §2 cases (SHLD-4) are
  `TcpProtoSpec.TimeWaitReuseOk`.
* The state-specific details that do not change what goes on the wire: the
  signals to the user, the URG bookkeeping RCV.UP, and the processing order
  of queued segments beyond MUST-58 and MUST-59 (one ACK may answer them
  all, `owedStep`).
* Accurate ECN redefines the CWR, ECE and reserved bit 8 feedback and is a
  separate extension. Here the bits have their RFC 9293 / RFC 3168 meaning
  and bit 8 is reserved.
* The ECN nonce (RFC 3540): Historic.
* RFC 2018 §5, how a sender uses SACK to schedule retransmissions, is outside
  the selected standards. Outstanding data is retained until cumulatively
  acknowledged (`sentOctets`, §8); SACK alone cannot retire it. The §8
  rules for a receiver discarding data are stated (`SackState.reported`).
* SHOULD rules are stated apart from the MUST rules of `ValidTrace`, in
  `RecommendedTrace`: the receive window is not shrunk (SHLD-14,
  `WindowKeptOk`); ECT stays off after a non-ECN-setup SYN arrived (RFC 3168
  §6.1.1, `EctKeptOffOk`); SACK options are sent whenever permitted, with as
  many blocks as fit and the most recently reported ones repeated (RFC 2018
  §4, `SackFullOk`); out-of-order and gap-filling data and every second
  full-sized segment are acknowledged at once (SHLD-19, RFC 5681 §4.2,
  `AckPromptOk`).
* RFC 7323 §2.4 rule 2 and RFC 7323 §4.3 (A) and (B) (which TSval to echo
  with delayed ACKs or holes): SHOULD-level choices. The sender's TSecr is
  stated as an echo of TS.Recent, which §4.3 rules 1-3 fix.
* D-SACK (RFC 2883): an optional extension a receiver may use; a stack that
  never sends D-SACK conforms, and D-SACK blocks received decode as SACK
  blocks, since the format is the same.
* TCP Fast Open (RFC 7413), MPTCP (RFC 8684), TCP-AO (RFC 5925), experimental
  options (RFC 6994): separate extensions, each with its own RFC, that a TCP
  need not implement. Here they are options with a length field that the
  receiver ignores (MUST-6), and they decode as `TcpOption.unknown` with
  their bytes kept.
* IPv6 jumbograms (RFC 2675): opt-in at the IP layer; without them the IPv6
  Payload Length field bounds the segment to 65535 octets.
* The IP-layer validation of path-MTU notifications and successful probes
  (RFC 1191, RFC 1981, RFC 4821) is a mandatory boundary obligation of the
  PAWS implementation (RFC 7323 §5.7). The log records the resulting actual
  path-MTU observations; `PathMtuSendOk` enforces their current bound and
  nonfragmenting transmission. A whole-stack conformance claim must also
  establish that the IP layer implements discovery and faithfully supplies
  these observations, including every validated reduction; an arbitrary
  MMS_S value or omission of such observations does not establish that claim.
  The log's `pathMtuReduced` and `pathMtuConfirmed` entries are that feed,
  including every reduction. Larger
  test packets consume a specific `pathProbeRequested` authorization;
  neither sending a probe nor logging its request confirms a larger PMTU.
  The IP path-MTU values include the fixed IP header; the segment limits
  here exclude it, so the header is subtracted once (`maxSegmentLen`).
  RFC 9293 §3.7.2 assigns discovery jointly to TCP, IP and ICMP; the IP
  service is required, rather than an endpoint exclusion.
* RFC 7323 Appendix A (option layout) is a recommendation, not a rule, so
  option order and NOP placement are free here.
-/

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

/-! ## Timestamps (RFC 7323 §3, §4, §5) -/

/- RFC 7323 §3.2, verbatim:

  The TSecr field is valid if the ACK bit is set in the TCP header.  If
  the ACK bit is not set in the outgoing TCP header, the sender of that
  segment SHOULD set the TSecr field to zero.  When the ACK bit is set
  in an outgoing segment, the sender MUST echo a recently received
  TSval sent by the remote TCP in the TSval field of a Timestamps
  option.  The exact rules on which TSval MUST be echoed are given in
  Section 4.3.  When the ACK bit is not set, the receiver MUST ignore
  the value of the TSecr field.
-/

/-- TSecr is valid only if ACK is set; otherwise the receiver MUST ignore it
(RFC 7323 §3.2). -/
def tsEcrMeaningful (s : Segment) : Bool := s.header.flags.ack

/-- The receiver's timestamp state (RFC 7323 §4.3, §5.5). -/
structure TsState where
  tsRecent : UInt32
  /-- False after invalidation (§5.5). -/
  tsRecentValid : Bool
  lastAckSent : UInt32
deriving DecidableEq, Repr

/-- The timestamp state with the times the 24-day rule needs (ms). -/
structure TsConn where
  st : TsState
  /-- When the last segment was sent or received. -/
  lastSegmentMs : Nat
  /-- When TS.Recent was last recorded. -/
  lastRecordMs : Nat
deriving DecidableEq, Repr

/- RFC 7323 §5.5, verbatim:

  5.5.  Outdated Timestamps

     If a connection remains idle long enough for the timestamp clock of
     the other TCP to wrap its sign bit, then the value saved in TS.Recent
     will become too old; as a result, the PAWS mechanism will cause all
     subsequent segments to be rejected, freezing the connection (until
     the timestamp clock wraps its sign bit again).

     With the chosen range of timestamp clock frequencies (1 sec to 1 ms),
     the time to wrap the sign bit will be between 24.8 days and 24800
     days.  A TCP connection that is idle for more than 24 days and then
     comes to life is exceedingly unusual.  However, it is undesirable in
     principle to place any limitation on TCP connection lifetimes.

     We therefore require that an implementation of PAWS include a
     mechanism to "invalidate" the TS.Recent value when a connection is
     idle for more than 24 days.  (An alternative solution to the problem
     of outdated timestamps would be to send keep-alive segments at a very
     low rate, but still more often than the wrap-around time for
     timestamps, e.g., once a day.  This would impose negligible overhead.
     However, the TCP specification has never included keep-alives, so the
     solution based upon invalidation was chosen.)

     Note that a TCP does not know the frequency, and therefore the wrap-
     around time, of the other TCP, so it must assume the worst.  The
     validity of TS.Recent needs to be checked only if the basic PAWS
     timestamp check fails, i.e., only if SEG.TSval < TS.Recent.  If
     TS.Recent is found to be invalid, then the segment is accepted,
     regardless of the failure of the timestamp check, and rule R3 updates
     TS.Recent with the TSval from the new segment.

     To detect how long the connection has been idle, the TCP MAY update a
     clock or timestamp value associated with the connection whenever
     TS.Recent is updated, for example.  The details will be
     implementation dependent.
-/

/-- 24 days in milliseconds (RFC 7323 §5.5). -/
def tsIdleLimitMs : Nat := 24 * 24 * 60 * 60 * 1000

/- RFC 7323 §3.2, verbatim:

  If a TSopt is received on a connection where TSopt was not negotiated
  in the initial three-way handshake, the TSopt MUST be ignored and the
  packet processed normally.
-/

/-- The TSval PAWS uses for a segment: when TSopt was negotiated, one of its
Timestamps options, or none if it has none; none otherwise, since a TSopt on
a connection that did not negotiate it MUST be ignored (RFC 7323 §3.2). The
RFCs give no rule for a segment carrying more than one Timestamps option
(RFC 7323 §4.3 "choose only one of the TSvals" is about options in several
segments received before a reply), so which one is used is left open
(`OptionChoice`). -/
def PawsTsInput (negotiated : Bool) (s : Segment) (tsVal : Option UInt32) : Prop :=
  if negotiated then OptionChoice (s.tsValues.map (·.1)) tsVal else tsVal = none

/-- What PAWS decides for an arriving segment (RFC 7323 §5.3), or the
silent drop of a segment missing its TSopt (§3.2). -/
inductive PawsVerdict where
  /-- R1: not acceptable; send an ACK and drop the segment (the ACK is owed,
  `demandedReply`). -/
  | rejectSendAck
  /-- R2: outside the window; normal TCP rejection (`ActionOk`). -/
  | outsideWindow
  /-- RFC 7323 R4/R5: accept, in sequence or queued out of sequence. -/
  | accept
  /-- RFC 7323 §3.2: "If a non-<RST> segment is received without a TSopt, a
  TCP SHOULD silently drop the segment" (`missingTs`). -/
  | dropMissingTs
deriving DecidableEq, Repr

/- RFC 7323 §4.3, verbatim:

  (1)  The connection state is augmented with two 32-bit slots:

       TS.Recent holds a timestamp to be echoed in TSecr whenever a
       segment is sent, and Last.ACK.sent holds the ACK field from the
       last segment sent.  Last.ACK.sent will equal RCV.NXT except when
       <ACK>s have been delayed.

  (2)  If:

           SEG.TSval >= TS.Recent and SEG.SEQ <= Last.ACK.sent

       then SEG.TSval is copied to TS.Recent; otherwise, it is ignored.

  (3)  When a TSopt is sent, its TSecr field is set to the current
       TS.Recent value.
-/

/- RFC 7323 §5.3, verbatim:

  5.3.  Basic PAWS Algorithm

     If the PAWS algorithm is used, the following processing MUST be
     performed on all incoming segments for a synchronized connection.
     Also, PAWS processing MUST take precedence over the regular TCP
     acceptability check (Section 3.3 in [RFC0793]), which is performed
     after verification of the received Timestamps option:

     R1)  If there is a Timestamps option in the arriving segment,
          SEG.TSval < TS.Recent, TS.Recent is valid (see later
          discussion), and if the RST bit is not set, then treat the
          arriving segment as not acceptable:

             Send an acknowledgment in reply as specified in Section 3.9
             of [RFC0793], page 69, and drop the segment.

             Note: it is necessary to send an <ACK> segment in order to
             retain TCP's mechanisms for detecting and recovering from
             half-open connections.  For an example, see Figure 10 of
             [RFC0793].

     R2)  If the segment is outside the window, reject it (normal TCP
          processing).

     R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
          SEG.SEQ <= Last.ACK.sent (see Section 4.3), then record its
          timestamp in TS.Recent.

     R4)  If an arriving segment is in sequence (i.e., at the left window
          edge), then accept it normally.

     R5)  Otherwise, treat the segment as a normal in-window,
          out-of-sequence TCP segment (e.g., queue it for later delivery
          to the user).

     Steps R2, R4, and R5 are the normal TCP processing steps specified by
     [RFC0793].

     It is important to note that the timestamp MUST be checked only when
     a segment first arrives at the receiver, regardless of whether it is
     in sequence or it must be queued for later delivery.

     Consider the following example.

        Suppose the segment sequence: A.1, B.1, C.1, ..., Z.1 has been
        sent, where the letter indicates the sequence number and the digit
        represents the timestamp.  Suppose also that segment B.1 has been
        lost.  The timestamp in TS.Recent is 1 (from A.1), so C.1, ...,
        Z.1 are considered acceptable and are queued.  When B is
        retransmitted as segment B.2 (using the latest timestamp), it
        fills the hole and causes all the segments through Z to be
        acknowledged and passed to the user.  The timestamps of the queued
        segments are *not* inspected again at this time, since they have
        already been accepted.  When B.2 is accepted, TS.Recent is set to
        2.

     This rule allows reasonable performance under loss.  A full window of
     data is in transit at all times, and after a loss a full window less
     one segment will show up out of sequence to be queued at the receiver
     (e.g., up to ~2^30 bytes of data); the Timestamps option must not
     result in discarding this data.

     In certain unlikely circumstances, the algorithm of rules R1-R5 could
     lead to discarding some segments unnecessarily, as shown in the
     following example:

        Suppose again that segments: A.1, B.1, C.1, ..., Z.1 have been
        sent in sequence and that segment B.1 has been lost.  Furthermore,
        suppose delivery of some of C.1, ... Z.1 is delayed until *after*
        the retransmission B.2 arrives at the receiver.  These delayed
        segments will be discarded unnecessarily when they do arrive,
        since their timestamps are now out of date.

     This case is very unlikely to occur.  If the retransmission was
     triggered by a timeout, some of the segments C.1, ... Z.1 must have
     been delayed longer than the RTO time.  This is presumably an
     unlikely event, or there would be many spurious timeouts and
     retransmissions.  If B's retransmission was triggered by the "Fast
     Retransmit" algorithm, i.e., by duplicate <ACK>s, then the queued
     segments that caused these <ACK>s must have been received already.

     Even if a segment were delayed past the RTO, the Fast Retransmit
     mechanism [Jacobson90c] will cause the delayed segments to be
     retransmitted at the same time as B.2, avoiding an extra RTT and,
     therefore, causing a very small performance penalty.

     We know of no case with a significant probability of occurrence in
     which timestamps will cause performance degradation by unnecessarily
     discarding segments.
-/

/-- R3 applies: the segment's TSval is recorded in TS.Recent. -/
def pawsRecords (st : TsState) (s : Segment) (tsVal : Option UInt32) (inWindow : Bool) : Bool :=
  !s.header.flags.rst &&
  match tsVal with
  | none => false
  | some v => (!st.tsRecentValid || le32 st.tsRecent v) && inWindow && le32 s.header.seq st.lastAckSent

/- RFC 7323 §5.3, verbatim:

  5.3.  Basic PAWS Algorithm

     If the PAWS algorithm is used, the following processing MUST be
     performed on all incoming segments for a synchronized connection.
     Also, PAWS processing MUST take precedence over the regular TCP
     acceptability check (Section 3.3 in [RFC0793]), which is performed
     after verification of the received Timestamps option:

     R1)  If there is a Timestamps option in the arriving segment,
          SEG.TSval < TS.Recent, TS.Recent is valid (see later
          discussion), and if the RST bit is not set, then treat the
          arriving segment as not acceptable:

             Send an acknowledgment in reply as specified in Section 3.9
             of [RFC0793], page 69, and drop the segment.

             Note: it is necessary to send an <ACK> segment in order to
             retain TCP's mechanisms for detecting and recovering from
             half-open connections.  For an example, see Figure 10 of
             [RFC0793].

     R2)  If the segment is outside the window, reject it (normal TCP
          processing).

     R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
          SEG.SEQ <= Last.ACK.sent (see Section 4.3), then record its
          timestamp in TS.Recent.

     R4)  If an arriving segment is in sequence (i.e., at the left window
          edge), then accept it normally.

     R5)  Otherwise, treat the segment as a normal in-window,
          out-of-sequence TCP segment (e.g., queue it for later delivery
          to the user).

     Steps R2, R4, and R5 are the normal TCP processing steps specified by
     [RFC0793].

     It is important to note that the timestamp MUST be checked only when
     a segment first arrives at the receiver, regardless of whether it is
     in sequence or it must be queued for later delivery.

     Consider the following example.

        Suppose the segment sequence: A.1, B.1, C.1, ..., Z.1 has been
        sent, where the letter indicates the sequence number and the digit
        represents the timestamp.  Suppose also that segment B.1 has been
        lost.  The timestamp in TS.Recent is 1 (from A.1), so C.1, ...,
        Z.1 are considered acceptable and are queued.  When B is
        retransmitted as segment B.2 (using the latest timestamp), it
        fills the hole and causes all the segments through Z to be
        acknowledged and passed to the user.  The timestamps of the queued
        segments are *not* inspected again at this time, since they have
        already been accepted.  When B.2 is accepted, TS.Recent is set to
        2.

     This rule allows reasonable performance under loss.  A full window of
     data is in transit at all times, and after a loss a full window less
     one segment will show up out of sequence to be queued at the receiver
     (e.g., up to ~2^30 bytes of data); the Timestamps option must not
     result in discarding this data.

     In certain unlikely circumstances, the algorithm of rules R1-R5 could
     lead to discarding some segments unnecessarily, as shown in the
     following example:

        Suppose again that segments: A.1, B.1, C.1, ..., Z.1 have been
        sent in sequence and that segment B.1 has been lost.  Furthermore,
        suppose delivery of some of C.1, ... Z.1 is delayed until *after*
        the retransmission B.2 arrives at the receiver.  These delayed
        segments will be discarded unnecessarily when they do arrive,
        since their timestamps are now out of date.

     This case is very unlikely to occur.  If the retransmission was
     triggered by a timeout, some of the segments C.1, ... Z.1 must have
     been delayed longer than the RTO time.  This is presumably an
     unlikely event, or there would be many spurious timeouts and
     retransmissions.  If B's retransmission was triggered by the "Fast
     Retransmit" algorithm, i.e., by duplicate <ACK>s, then the queued
     segments that caused these <ACK>s must have been received already.

     Even if a segment were delayed past the RTO, the Fast Retransmit
     mechanism [Jacobson90c] will cause the delayed segments to be
     retransmitted at the same time as B.2, avoiding an extra RTT and,
     therefore, causing a very small performance penalty.

     We know of no case with a significant probability of occurrence in
     which timestamps will cause performance degradation by unnecessarily
     discarding segments.
-/

/- RFC 7323 §5.2, verbatim:

  5.2.  The PAWS Mechanism

     PAWS uses the TCP Timestamps option described earlier and assumes
     that every received TCP segment (including data and <ACK> segments)
     contains a timestamp SEG.TSval whose values are monotonically non-
     decreasing in time.  The basic idea is that a segment can be
     discarded as an old duplicate if it is received with a timestamp
     SEG.TSval less than some timestamps recently received on this
     connection.

     In the PAWS mechanism, the "timestamps" are 32-bit unsigned integers
     in a modular 32-bit space.  Thus, "less than" is defined the same way
     it is for TCP sequence numbers, and the same implementation
     techniques apply.  If s and t are timestamp values,

                         s < t  if 0 < (t - s) < 2^31,

     computed in unsigned 32-bit arithmetic.

     The choice of incoming timestamps to be saved for this comparison
     MUST guarantee a value that is monotonically non-decreasing.  For
     example, an implementation might save the timestamp from the segment
     that last advanced the left edge of the receive window, i.e., the
     most recent in-sequence segment.  For simplicity, the value TS.Recent
     introduced in Section 4.3 is used instead, as using a common value
     for both PAWS and RTTM simplifies the implementation.  As Section 4.3
     explained, TS.Recent differs from the timestamp from the last in-
     sequence segment only in the case of delayed <ACK>s, and therefore by
     less than one window.  Either choice will, therefore, protect against
     sequence number wrap-around.

     PAWS submits all incoming segments to the same test, and therefore
     protects against duplicate <ACK> segments as well as data segments.
     (An alternative non-symmetric algorithm would protect against old
     duplicate <ACK>s: the sender of data would reject incoming <ACK>
     segments whose TSecr values were less than the TSecr saved from the

     last segment whose ACK field advanced the left edge of the send
     window.  This algorithm was deemed to lack economy of mechanism and
     symmetry.)

     TSval timestamps sent on <SYN> and <SYN,ACK> segments are used to
     initialize PAWS.  PAWS protects against old duplicate non-<SYN>
     segments and duplicate <SYN> segments received while there is a
     synchronized connection.  Duplicate <SYN> and <SYN,ACK> segments
     received when there is no connection will be discarded by the normal
     3-way handshake and sequence number checks of TCP.

     [RFC1323] recommended that <RST> segments NOT carry timestamps and
     that they be acceptable regardless of their timestamp.  At that time,
     the thinking was that old duplicate <RST> segments should be
     exceedingly unlikely, and their cleanup function should take
     precedence over timestamps.  More recently, discussions about various
     blind attacks on TCP connections have raised the suggestion that if
     the Timestamps option is present, SEG.TSecr could be used to provide
     stricter acceptance tests for <RST> segments.

     While still under discussion, to enable research into this area it is
     now RECOMMENDED that when generating an <RST>, if the segment causing
     the <RST> to be generated contains a Timestamps option, the <RST>
     should also contain a Timestamps option.  In the <RST> segment,
     SEG.TSecr SHOULD be set to SEG.TSval from the incoming segment and
     SEG.TSval SHOULD be set to zero.  If an <RST> is being generated
     because of a user abort, and Snd.TS.OK is set, then a Timestamps
     option SHOULD be included in the <RST>.  When an <RST> segment is
     received, it MUST NOT be subjected to the PAWS check by verifying an
     acceptable value in SEG.TSval, and information from the Timestamps
     option MUST NOT be used to update connection state information.
     SEG.TSecr MAY be used to provide stricter <RST> acceptance checks.
-/

/-- Basic PAWS on a synchronized connection, run once when the segment first
arrives (RFC 7323 §5.3), before the regular acceptability check.
`tsVal` is the TSval chosen by `PawsTsInput`, `inWindow` the acceptability
result (`InWindowOk`).

* An <RST> is never PAWS-checked and its Timestamps option never updates
  state (RFC 7323 §5.2).
* R1: TSval < TS.Recent with TS.Recent valid → reject and send an ACK.
* R2: outside the window → reject.
* R3: if TSval ≥ TS.Recent (or TS.Recent invalid, §5.5) and
  SEG.SEQ ≤ Last.ACK.sent, record TSval in TS.Recent (§4.3 rule 2). -/
def paws (st : TsState) (s : Segment) (tsVal : Option UInt32) (inWindow : Bool) :
    PawsVerdict × TsState :=
  if s.header.flags.rst then (if inWindow then .accept else .outsideWindow, st)
  else
    match tsVal with
    | none => (if inWindow then .accept else .outsideWindow, st)
    | some v =>
      if st.tsRecentValid && lt32 v st.tsRecent then (.rejectSendAck, st)
      else if !inWindow then (.outsideWindow, st)
      else if (!st.tsRecentValid || le32 st.tsRecent v) && le32 s.header.seq st.lastAckSent then
        (.accept, { st with tsRecent := v, tsRecentValid := true })
      else (.accept, st)

/-- The sender's timestamp clock (RFC 7323 §5.4): `ticks t` is the number of
ticks at time `t` (ms), and TSval at time `t` is `offset + ticks t` modulo
2^32 (a per-connection offset is allowed, §5.4). -/
structure TsClock where
  ticks : Nat → Nat
  offset : Nat

def TsClock.value (c : TsClock) (t : Nat) : UInt32 := UInt32.ofNat (c.offset + c.ticks t)

/- RFC 7323 §4.1, verbatim:

  (RTT) of virtually every packet acknowledged.  The RTTM mechanism
  requires a Timestamps option in every measured segment, with a TSval
  that is obtained from a (virtual) "timestamp clock".  Values of this
  clock MUST be at least approximately proportional to real time, in
  order to measure actual RTT.
-/

/-- RFC 7323 §4.1: "Values of this clock MUST be at least approximately
proportional to real time". The RFC does not quantify "approximately", so the
tolerance is a parameter below one million parts per million that a statement
using this spec must name. Section 5.4 chooses between one tick per second
and one tick per millisecond: there is a rate of `num / den` ticks per ms
in that range such that, over every interval, the ticks
counted differ from the rate times the elapsed time by at most one tick plus
`tolPpm` parts per million of the ideal count. -/
def TsClockProportional (c : TsClock) (tolPpm : Nat) : Prop :=
  tolPpm < 1000000 ∧
  ∃ num den : Nat, 0 < num ∧ 0 < den ∧ den ≤ 1000 * num ∧ num ≤ den ∧
    ∀ t₁ t₂, t₁ ≤ t₂ →
      let dTicks := c.ticks t₂ - c.ticks t₁
      let dt := t₂ - t₁
      dTicks * den * 1000000 ≤ dt * num * 1000000 + den * 1000000 + tolPpm * dt * num ∧
      dt * num * 1000000 ≤ dTicks * den * 1000000 + den * 1000000 + tolPpm * dt * num

/- RFC 9293 §3.4.2, verbatim:

  For this specification the MSL is taken to be 2 minutes.  This is an
  engineering choice, and may be changed if experience indicates it is
  desirable to do so.  Note that if a TCP endpoint is reinitialized in
-/

/-- MSL, 2 minutes (RFC 9293 §3.4.2: "For this specification the MSL is
taken to be 2 minutes"), in ms. -/
def mslMs : Nat := 2 * 60 * 1000

/- RFC 7323 §5.4, verbatim:

  5.4.  Timestamp Clock

     It is important to understand that the PAWS algorithm does not
     require clock synchronization between the sender and receiver.  The
     sender's timestamp clock is used as a source of monotonic non-
     decreasing values to stamp the segments.  The receiver treats the
     timestamp value as simply a monotonically non-decreasing serial
     number, without any connection to time.  From the receiver's
     viewpoint, the timestamp is acting as a logical extension of the
     high-order bits of the sequence number.

     The receiver algorithm does place some requirements on the frequency
     of the timestamp clock.

     (a)  The timestamp clock must not be "too slow".

          It MUST tick at least once for each 2^31 bytes sent.  In fact,
          in order to be useful to the sender for round-trip timing, the
          clock SHOULD tick at least once per window's worth of data, and
          even with the window extension defined in Section 2.2, 2^31
          bytes must be at least two windows.

          To make this more quantitative, any clock faster than 1 tick/sec
          will reject old duplicate segments for link speeds of ~8 Gbps.
          A 1 ms timestamp clock will work at link speeds up to 8 Tbps
          (8*10^12) bps!

     (b)  The timestamp clock must not be "too fast".

          The recycling time of the timestamp clock MUST be greater than
          MSL seconds.  Since the clock (timestamp) is 32 bits and the
          worst-case MSL is 255 seconds, the maximum acceptable clock
          frequency is one tick every 59 ns.

          However, it is desirable to establish a much longer recycle
          period, in order to handle outdated timestamps on idle
          connections (see Section 5.5), and to relax the MSL requirement
          for preventing sequence number wrap-around.  With a 1 ms
          timestamp clock, the 32-bit timestamp will wrap its sign bit in
          24.8 days.  Thus, it will reject old duplicates on the same
          connection if MSL is 24.8 days or less.  This appears to be a
          very safe figure; an MSL of 24.8 days or longer can probably be
          assumed in the Internet without requiring precise MSL
          enforcement.

     Based upon these considerations, we choose a timestamp clock
     frequency in the range 1 ms to 1 sec per tick.  This range also
     matches the requirements of the RTTM mechanism, which does not need
     much more resolution than the granularity of the retransmit timer,
     e.g., tens or hundreds of milliseconds.

     The PAWS mechanism also puts a strong monotonicity requirement on the
     sender's timestamp clock.  The method of implementation of the
     timestamp clock to meet this requirement depends upon the system
     hardware and software.

     o  Some hosts have a hardware clock that is guaranteed to be
        monotonic between hardware resets.

     o  A clock interrupt may be used to simply increment a binary integer
        by 1 periodically.

     o  The timestamp clock may be derived from a system clock that is
        subject to being abruptly changed by adding a variable offset
        value.  This offset is initialized to zero.  When a new timestamp
        clock value is needed, the offset can be adjusted as necessary to
        make the new value equal to or larger than the previous value
        (which was saved for this purpose).

     o  A random offset may be added to the timestamp clock on a per-
        connection basis.  See [RFC6528], Section 3, on randomizing the
        initial sequence number (ISN).  The same function with a different
        secret key can be used to generate the per-connection timestamp
        offset.
-/

/-- RFC 7323 §4.1 and §5.4: the clock is approximately proportional to real
time (within `tolPpm`); monotonic non-decreasing (§5.4 "a strong monotonicity
requirement on the sender's timestamp clock"); it MUST tick at least once for
each 2^31 bytes sent (`bytesSent t` counts bytes sent by time `t`). Its
actual rate stays between one tick per second and one per millisecond,
allowing one tick for quantization (§5.4), independently of the tolerance.
These sender requirements remain necessary when local receive PAWS is
disabled, because the peer may use PAWS independently.
Its recycling time MUST be greater than MSL (fewer than 2^32 ticks in any
interval of `mslMs`).

Sent TSvals are this clock's value at the time of sending (`SendRules`), so
they never go back in the clock's own count. Compared in the modular order of
§5.2, two of them are in order whenever fewer than 2^31 ticks lie between
them; after a longer idle time the modular order wraps, which §5.5 handles by
invalidation, so the spec does not require the modular order across such a
gap. -/
def TsClockOk (c : TsClock) (tolPpm : Nat) (bytesSent : Nat → Nat) (mslMs : Nat) : Prop :=
  TsClockProportional c tolPpm ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → c.ticks t₁ ≤ c.ticks t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ →
    c.ticks t₂ - c.ticks t₁ ≤ t₂ - t₁ + 1 ∧
    t₂ - t₁ ≤ 1000 * (c.ticks t₂ - c.ticks t₁ + 1)) ∧
  bytesSent 0 < 2 ^ 31 ∧
  (∀ t₁ t₂, t₁ ≤ t₂ →
    bytesSent t₂ - bytesSent t₁ < (c.ticks t₂ - c.ticks t₁ + 1) * 2 ^ 31) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → t₂ - t₁ ≤ mslMs → c.ticks t₂ - c.ticks t₁ < 2 ^ 32)

/-! ## SACK (RFC 2018 §3, §4, §8) -/

/-- The segment that triggered an ACK: its accepted/trimmed data span
(`firstSeq`, `len`), whether it advanced the Acknowledgment Number, its
untrimmed raw data span (`rawFirstSeq`, `rawLen`) for RFC 2883 D-SACK,
whether it was taken into the receive state, the pre-arrival `RCV.NXT`
(`priorRcvNxt`), and whether an ACK was already sent after this arrival
(`alreadyAcked`, RFC 2883 §4 (2)). -/
structure AckTrigger where
  firstSeq : UInt32
  len : Nat
  advancedAck : Bool
  rawFirstSeq : UInt32 := firstSeq
  rawLen : Nat := len
  taken : Bool := true
  priorRcvNxt : UInt32 := firstSeq
  alreadyAcked : Bool := false
deriving DecidableEq, Repr

/-- What the data receiver has when it builds a SACK option: `held x` is
true when octet `x` has been received and is still queued above RCV.NXT,
`trigger` is the newest segment (the one that triggered this ACK), and
`priorHeld x` is true when octet `x` was already queued above RCV.NXT
before the triggering segment arrived (for RFC 2883 §4 duplicate checks). -/
structure SackState where
  held : UInt32 → Bool
  trigger : Option AckTrigger
  priorHeld : UInt32 → Bool := fun _ => false

/- RFC 2018 §4, verbatim:

  * The first SACK block (i.e., the one immediately following the
  kind and length fields in the option) MUST specify the contiguous
  block of data containing the segment which triggered this ACK,
  unless that segment advanced the Acknowledgment Number field in
  the header.  This assures that the ACK with the SACK option
-/

/- RFC 2018 §8, verbatim:

  The data receiver MAY elect not to keep data which it has reported in
  a SACK option.  In this case, the receiver SACK generation is
  additionally qualified:

     * The first SACK block MUST reflect the newest segment.  Even if
     the newest segment is going to be discarded and the receiver has
     already discarded adjacent segments, the first SACK block MUST
     report, at a minimum, the left and right edges of the newest
     segment.
-/

/-- Octet `x` belongs to the newest segment, which did not advance the
Acknowledgment Number. -/
def SackState.newest (st : SackState) (x : UInt32) : Bool :=
  match st.trigger with
  | some tr => !tr.advancedAck && inRange32 tr.firstSeq tr.len x
  | none => false

/- RFC 2018 §8, verbatim:

  The data receiver MAY elect not to keep data which it has reported in
  a SACK option.  In this case, the receiver SACK generation is
  additionally qualified:

     * The first SACK block MUST reflect the newest segment.  Even if
     the newest segment is going to be discarded and the receiver has
     already discarded adjacent segments, the first SACK block MUST
     report, at a minimum, the left and right edges of the newest
     segment.

     * Except for the newest segment, all SACK blocks MUST NOT report
     any old data which is no longer actually held by the receiver.
-/

/-- Octet `x` may be reported: it is held, or it belongs to the newest
segment. RFC 2018 §8 lets the receiver discard queued data, and then: "Even
if the newest segment is going to be discarded ... the first SACK block MUST
report, at a minimum, the left and right edges of the newest segment", and
"Except for the newest segment, all SACK blocks MUST NOT report any old data
which is no longer actually held by the receiver". Without discarding, the
newest segment is held and this is `held`. -/
def SackState.reported (st : SackState) (x : UInt32) : Bool := st.held x || st.newest x

/- RFC 2018 §3, verbatim:

  Each contiguous block of data queued at the data receiver is defined
  in the SACK option by two 32-bit unsigned integers in network byte
  order:

  *    Left Edge of Block

       This is the first sequence number of this block.
-/

/- RFC 2018 §8, verbatim:

  8.  Data Receiver Reneging

     Note that the data receiver is permitted to discard data in its queue
     that has not been acknowledged to the data sender, even if the data
     has already been reported in a SACK option.  Such discarding of
     SACKed packets is discouraged, but may be used if the receiver runs
     out of buffer space.

     The data receiver MAY elect not to keep data which it has reported in
     a SACK option.  In this case, the receiver SACK generation is
     additionally qualified:

        * The first SACK block MUST reflect the newest segment.  Even if
        the newest segment is going to be discarded and the receiver has
        already discarded adjacent segments, the first SACK block MUST
        report, at a minimum, the left and right edges of the newest
        segment.

        * Except for the newest segment, all SACK blocks MUST NOT report
        any old data which is no longer actually held by the receiver.

     Since the data receiver may later discard data reported in a SACK
     option, the sender MUST NOT discard data before it is acknowledged by
     the Acknowledgment Number field in the TCP header.
-/

/-- One reported block (RFC 2018 §3): it is non-empty, lies above the
Acknowledgment Number ("non-contiguous blocks of data that have been received
and queued"), every octet in it may be reported, and it is "contiguous and
isolated": the octets at Left Edge - 1 and at Right Edge are not. (With data
discarded under §8, "have not been received" is read over what is still
reported, since §8 forbids reporting discarded data.) -/
def SackBlockOk (st : SackState) (ack : UInt32) (b : SackBlock) : Prop :=
  lt32 b.left b.right = true ∧ lt32 ack b.left = true ∧
  (∀ x : UInt32, inRange32 b.left (b.right - b.left).toNat x = true → st.reported x = true) ∧
  st.reported (b.left - 1) = false ∧ st.reported b.right = false

/- RFC 2018 §4, verbatim:

  4.  Generating Sack Options: Data Receiver Behavior

     If the data receiver has received a SACK-Permitted option on the SYN
     for this connection, the data receiver MAY elect to generate SACK
     options as described below.  If the data receiver generates SACK
     options under any circumstance, it SHOULD generate them under all
     permitted circumstances.  If the data receiver has not received a
     SACK-Permitted option for a given connection, it MUST NOT send SACK
     options on that connection.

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
        assures that in normal operation, any segment remaining part of a
        non-contiguous block of data held by the data receiver is reported
        in at least three successive SACK options, even for large-window
        TCP implementations [RFC1323]).  After the first SACK block, the
        following SACK blocks in the SACK option may be listed in
        arbitrary order.

     It is very important that the SACK option always reports the block
     containing the most recently received segment, because this provides
     the sender with the most up-to-date information about the state of
     the network and the data receiver's queue.
-/

/- RFC 2883 §4, verbatim:

  4. Use of the SACK option for reporting a duplicate segment

     This section specifies the use of SACK blocks when the SACK option is
     used in reporting a duplicate segment.  When D-SACK is used, the
     first block of the SACK option should be a D-SACK block specifying
     the sequence numbers for the duplicate segment that triggers the
     acknowledgement.  If the duplicate segment is part of a larger block
     of non-contiguous data in the receiver's data queue, then the
     following SACK block should be used to specify this larger block.
     Additional SACK blocks can be used to specify additional non-
     contiguous blocks of data, as specified in RFC 2018.

     The guidelines for reporting duplicate segments are summarized below:

     (1) A D-SACK block is only used to report a duplicate contiguous
     sequence of data received by the receiver in the most recent packet.

     (2) Each duplicate contiguous sequence of data received is reported
     in at most one D-SACK block.  (I.e., the receiver sends two identical
     D-SACK blocks in subsequent packets only if the receiver receives two
     duplicate segments.)

     (3) The left edge of the D-SACK block specifies the first sequence
     number of the duplicate contiguous sequence, and the right edge of
     the D-SACK block specifies the sequence number immediately following
     the last sequence in the duplicate contiguous sequence.

     (4) If the D-SACK block reports a duplicate contiguous sequence from
     a (possibly larger) block of data in the receiver's data queue above
     the cumulative acknowledgement, then the second SACK block in that
     SACK option should specify that (possibly larger) block of data.

     (5) Following the SACK blocks described above for reporting duplicate
     segments, additional SACK blocks can be used for reporting additional
     blocks of data, as specified in RFC 2018.
-/

/-- Block `f` is contained within block `b` in 32-bit sequence space. -/
def SackBlock.within (f b : SackBlock) : Bool :=
  decide ((f.left - b.left).toNat + (f.right - f.left).toNat ≤ (b.right - b.left).toNat)

/-- A valid RFC 2883 §4 D-SACK first block: non-empty, not already reported on
an earlier ACK after the same triggering arrival (RFC 2883 §4 (2)), contained
within the untrimmed data span of the duplicate segment that triggered the ACK,
and reporting only genuinely duplicate octets — either at or below the
cumulative acknowledgment number `ack` where every octet was already received
before this segment arrived (`lt32 y tr.priorRcvNxt` or `st.priorHeld y`), or
above `ack` for data already held before the triggering arrival and reported in
an out-of-order block (whose full contiguous block RFC 2883 §4 (4) reports in
the second SACK block). -/
def DsackBlockOk (st : SackState) (ack : UInt32) (b : SackBlock) : Prop :=
  match st.trigger with
  | none => False
  | some tr =>
      tr.alreadyAcked = false ∧
      lt32 b.left b.right = true ∧
      (∀ y, inRange32 b.left (b.right - b.left).toNat y = true →
        inRange32 tr.rawFirstSeq tr.rawLen y = true) ∧
      ((le32 b.right ack = true ∧
          ∀ y, inRange32 b.left (b.right - b.left).toNat y = true →
            lt32 y tr.priorRcvNxt = true ∨ st.priorHeld y = true) ∨
        (lt32 ack b.left = true ∧
          ∀ y, inRange32 b.left (b.right - b.left).toNat y = true →
            st.priorHeld y = true ∧ st.reported y = true))

/-- The blocks of one SACK option (RFC 2018 §4, §8; RFC 2883 §4):
* Standard RFC 2018 SACK: every block meets `SackBlockOk`, and the first
  specifies the contiguous block containing the triggering segment unless it
  advanced the Acknowledgment Number (§4, §8).
* RFC 2883 D-SACK: the first block is a D-SACK block (`DsackBlockOk`)
  reporting the duplicate sequence of the triggering segment, every
  subsequent block meets `SackBlockOk`, and if the D-SACK block lies above
  `ack`, the second block covers it (RFC 2883 §4 (4)). -/
def SackOptionOk (st : SackState) (ack : UInt32) : List SackBlock → Prop
  | [] => False
  | first :: rest =>
      (SackBlockOk st ack first ∧ (∀ b ∈ rest, SackBlockOk st ack b) ∧
        match st.trigger with
        | some tr =>
            tr.advancedAck = false →
            ∀ y, inRange32 tr.firstSeq tr.len y = true → le32 ack y = true →
              inRange32 first.left (first.right - first.left).toNat y = true
        | none => True) ∨
      (DsackBlockOk st ack first ∧ (∀ b ∈ rest, SackBlockOk st ack b) ∧
        (lt32 ack first.left = true →
          match rest with
          | second :: _ => SackBlock.within first second = true
          | [] => False))

/-! ## ECN (RFC 3168 §6.1) -/

/-- An ECN-setup SYN: a SYN without ACK, with ECE and CWR set; an ECN-setup
<SYN,ACK>: ECE set and CWR clear (RFC 3168 §6.1.1). Every other SYN or
<SYN,ACK> is non-ECN-setup. -/
def Segment.isEcnSetupSyn (s : Segment) : Bool :=
  s.isInitialSyn && s.header.flags.ece && s.header.flags.cwr

def Segment.isEcnSetupSynAck (s : Segment) : Bool :=
  s.isSynAck && s.header.flags.ece && !s.header.flags.cwr

/- RFC 3168 §6.1.1, verbatim:

  the responding host as Host B.  We call a SYN packet with the ECE and
  CWR flags set an "ECN-setup SYN packet", and we call a SYN packet
  with at least one of the ECE and CWR flags not set a "non-ECN-setup
  SYN packet".  Similarly, we call a SYN-ACK packet with only the ECE
  flag set but the CWR flag not set an "ECN-setup SYN-ACK packet", and
  we call a SYN-ACK packet with any other configuration of the ECE and
  CWR flags a "non-ECN-setup SYN-ACK packet".
-/

def Segment.isEcnSetup (s : Segment) : Bool := s.isEcnSetupSyn || s.isEcnSetupSynAck

/- RFC 3168 §6.1.1, verbatim:

  the responding host as Host B.  We call a SYN packet with the ECE and
  CWR flags set an "ECN-setup SYN packet", and we call a SYN packet
  with at least one of the ECE and CWR flags not set a "non-ECN-setup
  SYN packet".  Similarly, we call a SYN-ACK packet with only the ECE
  flag set but the CWR flag not set an "ECN-setup SYN-ACK packet", and
  we call a SYN-ACK packet with any other configuration of the ECE and
  CWR flags a "non-ECN-setup SYN-ACK packet".
-/

/-- A SYN or <SYN,ACK> that is not ECN-setup. -/
def Segment.isNonEcnSetup (s : Segment) : Bool := s.isSyn && !s.isEcnSetup

/-! ## Replies fixed by the RFC (RFC 9293 §3.5.2, §3.10.7) -/

/- RFC 9293 §3.5.2, verbatim:

  3.5.2.  Reset Generation

     A TCP user or application can issue a reset on a connection at any
     time, though reset events are also generated by the protocol itself
     when various error conditions occur, as described below.  The side of
     a connection issuing a reset should enter the TIME-WAIT state, as
     this generally helps to reduce the load on busy servers for reasons
     described in [70].

     As a general rule, reset (RST) is sent whenever a segment arrives
     that apparently is not intended for the current connection.  A reset
     must not be sent if it is not clear that this is the case.

     There are three groups of states:

     1.  If the connection does not exist (CLOSED), then a reset is sent
         in response to any incoming segment except another reset.  A SYN
         segment that does not match an existing connection is rejected by
         this means.

         If the incoming segment has the ACK bit set, the reset takes its
         sequence number from the ACK field of the segment; otherwise, the
         reset has sequence number zero and the ACK field is set to the
         sum of the sequence number and segment length of the incoming
         segment.  The connection remains in the CLOSED state.

     2.  If the connection is in any non-synchronized state (LISTEN, SYN-
         SENT, SYN-RECEIVED), and the incoming segment acknowledges
         something not yet sent (the segment carries an unacceptable ACK),
         or if an incoming segment has a security level or compartment
         (Appendix A.1) that does not exactly match the level and
         compartment requested for the connection, a reset is sent.

         If the incoming segment has an ACK field, the reset takes its
         sequence number from the ACK field of the segment; otherwise, the
         reset has sequence number zero and the ACK field is set to the
         sum of the sequence number and segment length of the incoming
         segment.  The connection remains in the same state.

     3.  If the connection is in a synchronized state (ESTABLISHED, FIN-
         WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING, LAST-ACK, TIME-WAIT),
         any unacceptable segment (out-of-window sequence number or
         unacceptable acknowledgment number) must be responded to with an
         empty acknowledgment segment (without any user data) containing
         the current send sequence number and an acknowledgment indicating
         the next sequence number expected to be received, and the
         connection remains in the same state.

         If an incoming segment has a security level or compartment that
         does not exactly match the level and compartment requested for
         the connection, a reset is sent and the connection goes to the
         CLOSED state.  The reset takes its sequence number from the ACK
         field of the incoming segment.
-/

/-- `r` is the reset §3.5.2 prescribes for the offending segment `s`
("If the incoming segment has the ACK bit set, the reset takes its sequence
number from the ACK field of the segment; otherwise, the reset has sequence
number zero and the ACK field is set to the sum of the sequence number and
segment length of the incoming segment"): `<SEQ=SEG.ACK><CTL=RST>` or
`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` (also §3.10.7.1). Diagnostic
RST data is allowed by §3.5.3 and is not part of the reliable byte stream. -/
def RstFormOk (s r : Segment) : Prop :=
  r.header.srcPort = s.header.dstPort ∧ r.header.dstPort = s.header.srcPort ∧
  r.header.flags.psh = false ∧
  r.header.flags.rst = true ∧ r.header.flags.syn = false ∧ r.header.flags.fin = false ∧
  r.header.flags.urg = false ∧
  if s.header.flags.ack then
    r.header.flags.ack = false ∧ r.header.seq = s.header.ack
  else
    r.header.flags.ack = true ∧ r.header.seq = 0 ∧
    r.header.ack = s.header.seq + UInt32.ofNat s.segLen

instance (s r : Segment) : Decidable (RstFormOk s r) := by
  unfold RstFormOk
  infer_instance

/- RFC 9293 §3.10.7.1, verbatim:

  3.10.7.1.  CLOSED STATE

     If the state is CLOSED (i.e., TCB does not exist), then

        all data in the incoming segment is discarded.  An incoming
        segment containing a RST is discarded.  An incoming segment not
        containing a RST causes a RST to be sent in response.  The
        acknowledgment and sequence field values are selected to make the
        reset sequence acceptable to the TCP endpoint that sent the
        offending segment.

        If the ACK bit is off, sequence number zero is used,

           <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>

        If the ACK bit is on,

           <SEQ=SEG.ACK><CTL=RST>

        Return.
-/

/- RFC 1122 §4.2.5, the TCP requirements summary, verbatim:

  Silently discard seg to bcast/mcast addr       |4.2.3.14|x| | | | |
-/

/-- A segment addressed to a broadcast or multicast address, whatever its
flags, is silently discarded: RFC 1122 §4.2.5 "Silently discard seg to
bcast/mcast addr" (MUST), and RFC 9293 §3.9.2.3, "implementers should note
that this guidance is applicable to all incoming segments, not just SYNs, as
specifically indicated in RFC 1122". IP's verdict comes with the segment
(`Arrival.broadcastDestination`). -/
def discardsBroadcast (e : Arrival) : Bool := e.broadcastDestination

/-- CLOSED state (§3.10.7.1): a segment that matches no connection ("If the
state is CLOSED (i.e., TCB does not exist)"). An <RST> is discarded; any
other segment is answered with the reset of `RstFormOk`, except a SYN the
address rules of §3.9.2.3 silence (`discardsSyn`) and any segment addressed
to a broadcast or multicast address (`discardsBroadcast`), which is
silently discarded. `reply` is the segment sent in response, if any. A SYN
for which a host has no listening TCB to give, because none was opened or
because it admits no more connections, is in this state: it matches no
TCB. -/
def ClosedOk (e : Arrival) (reply : Option Segment) : Prop :=
  if discardsSyn e || discardsBroadcast e || e.segment.header.flags.rst then reply = none
  else ∃ r, reply = some r ∧ RstFormOk e.segment r

/-- What a listening socket does with an arriving segment (§3.10.7.2). -/
inductive ListenOutcome where
  /-- Dropped with no reply. -/
  | ignore
  /-- Answered with this segment. -/
  | reply (r : Segment)
  /-- A connection starts; its log begins with this segment (the log rules
  then require the <SYN,ACK>). -/
  | opens
deriving DecidableEq, Repr

/- RFC 9293 §3.10.7.2, verbatim:

  3.10.7.2.  LISTEN STATE

     If the state is LISTEN, then

        First, check for a RST:

        -  An incoming RST segment could not be valid since it could not
           have been sent in response to anything sent by this incarnation
           of the connection.  An incoming RST should be ignored.  Return.

        Second, check for an ACK:

        -  Any acknowledgment is bad if it arrives on a connection still
           in the LISTEN state.  An acceptable reset segment should be
           formed for any arriving ACK-bearing segment.  The RST should be
           formatted as follows:

              <SEQ=SEG.ACK><CTL=RST>

        -  Return.

        Third, check for a SYN:

        -  If the SYN bit is set, check the security.  If the security/
           compartment on the incoming segment does not exactly match the
           security/compartment in the TCB, then send a reset and return.

              <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>

        -  Set RCV.NXT to SEG.SEQ+1, IRS is set to SEG.SEQ, and any other
           control or text should be queued for processing later.  ISS
           should be selected and a SYN segment sent of the form:

              <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>

        -  SND.NXT is set to ISS+1 and SND.UNA to ISS.  The connection
           state should be changed to SYN-RECEIVED.  Note that any other
           incoming control or data (combined with SYN) will be processed
           in the SYN-RECEIVED state, but processing of SYN and ACK should
           not be repeated.  If the listen was not fully specified (i.e.,
           the remote socket was not fully specified), then the
           unspecified fields should be filled in now.

        Fourth, other data or control:

        -  This should not be reached.  Drop the segment and return.  Any
           other control or data-bearing segment (not containing SYN) must
           have an ACK and thus would have been discarded by the ACK
           processing in the second step, unless it was first discarded by
           RST checking in the first step.
-/

/-- A SYN that LISTEN takes into a new connection (§3.10.7.2, the outcome
`opens` of `ListenOk`): not silenced by the address rules, no RST, no ACK, a
SYN, and not a SYN,FIN the listener drops (`dropSynFin`). -/
def ListenOpens (e : Arrival) (dropSynFin : Bool := false) : Prop :=
  discardsSyn e = false ∧ discardsBroadcast e = false ∧
    e.segment.header.flags.rst = false ∧ e.segment.header.flags.ack = false ∧
    e.segment.header.flags.syn = true ∧
    (dropSynFin = false ∨ e.segment.header.flags.fin = false)

instance (e : Arrival) (dropSynFin : Bool) : Decidable (ListenOpens e dropSynFin) := by
  unfold ListenOpens; infer_instance

/-- LISTEN (§3.10.7.2): "An incoming RST should be ignored"; "An acceptable
reset segment should be formed for any arriving ACK-bearing segment",
`<SEQ=SEG.ACK><CTL=RST>`; a SYN opens a connection; anything else is dropped
("Drop the segment and return"). A SYN the address rules of §3.9.2.3
silence is ignored before these checks (`discardsSyn`), and so is any
segment addressed to a broadcast or multicast address (`discardsBroadcast`;
RFC 1122 §4.2.5 "Silently discard seg to bcast/mcast addr", MUST): it gets
no reset. One named exception
(not an RFC 9293 rule): a SYN whose effective send MSS would be zero
(`noSendRoom`, §3.7.1, with MMS_S `mmsS`, what IP lets a connection on the
segment's IP version send at OPEN) may be answered with the reset of
`RstFormOk` (`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`) instead of opening
a connection that could never send. The Timestamps option counts in
TCPhdrsize only when Timestamps would be used: the listener's SYN,ACK would
carry the option (`tsForNew`, a setting of the listener) and the SYN
carries it. When `dropSynFin` is enabled (the Linux listener profile, default
`false`), a segment carrying both SYN and FIN that reaches the SYN check
(after the earlier RST and ACK checks) is silently ignored and excluded from
both opening and the zero-effective-MSS reset path. -/
def ListenOk (mmsS : Nat) (tsForNew : Bool) (e : Arrival) (out : ListenOutcome)
    (dropSynFin : Bool := false) : Prop :=
  match out with
  | .ignore =>
      discardsSyn e = true ∨ discardsBroadcast e = true ∨ e.segment.header.flags.rst = true ∨
      (e.segment.header.flags.rst = false ∧ e.segment.header.flags.ack = false ∧
        (e.segment.header.flags.syn = false ∨
          (dropSynFin = true ∧ e.segment.header.flags.fin = true)))
  | .reply r =>
      discardsSyn e = false ∧ discardsBroadcast e = false ∧
      e.segment.header.flags.rst = false ∧
      (e.segment.header.flags.ack = true ∨
        (e.segment.header.flags.syn = true ∧
          (dropSynFin = false ∨ e.segment.header.flags.fin = false) ∧
          noSendRoom mmsS (tsUsedWith tsForNew e.segment) e.segment = true)) ∧
      RstFormOk e.segment r
  | .opens => ListenOpens e dropSynFin

/-- A reply a received segment owes, sent as the next segment. -/
inductive Reply where
  /-- `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` with no data (RFC 9293 §3.5.2 group 3 "an
  empty acknowledgment segment (without any user data)"; §3.10.7.4 first,
  second, fourth and fifth checks; RFC 7323 §5.3 R1). `rcvNxt` is RCV.NXT
  when the segment that owes it arrived. -/
  | ack (rcvNxt : UInt32)
  /-- `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` completing an active open, which
  "Data or controls that were queued for transmission MAY" join
  (§3.10.7.3 fourth check). -/
  | ackData
  /-- `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>` (§3.10.7.2 third check,
  §3.10.7.3 fourth check). -/
  | synAck
  /-- The reset of `RstFormOk` for the offending segment (§3.10.7.3 first
  check, §3.10.7.4 fourth and fifth checks). -/
  | rst (offending : Segment)
deriving DecidableEq, Repr

def Reply.isAck : Reply → Bool
  | .ack _ | .ackData => true
  | _ => false

/-! ## The connection's log -/

/-- What the receiver did with an arriving segment after the PAWS and
acceptability verdict (RFC 9293 §3.10.7, RFC 7323 §3.2, §5.3). `ActionOk`
says which actions are allowed, `demandedReply` which reply each one owes. -/
inductive RxAction where
  /-- Dropped with no reply. -/
  | dropSilent
  /-- Dropped; an ACK or a passive duplicate-SYN SYN,ACK is owed. -/
  | replyAck
  /-- Dropped; the reset of `RstFormOk` owed; the connection stays. -/
  | replyRst
  /-- The reset of `RstFormOk` owed, then the connection is closed (a SYN in
  window without the RFC 5961 mitigation, RFC 9293 §3.10.7.4 fourth check: "send a
  reset ... enter the CLOSED state"). -/
  | rstClose
  /-- The connection is reset by this <RST> and closed (§3.10.7.3 second
  check, §3.10.7.4 second check). -/
  | reset
  /-- SYN-RECEIVED after a passive OPEN returns to LISTEN (§3.10.7.4 second
  and fourth checks); this connection's log ends. -/
  | toListen
  /-- A new SYN reopens the connection directly from TIME-WAIT (MAY-2); this
  connection's log ends. -/
  | reopen
  /-- Processed: its ACK, URG, data and FIN (§3.10.7.2 third check,
  §3.10.7.3 fourth check, §3.10.7.4 fifth to eighth checks). -/
  | process
deriving DecidableEq, Repr

/-- What the receiver decided for one arriving segment, with the receive
state it tested the segment against. `RecvOk` says which decisions are
allowed. -/
structure RxDecision where
  /-- RCV.NXT when the segment arrived. -/
  rcvNxt : UInt32
  /-- RCV.WND in octets when the segment arrived. -/
  rcvWnd : Nat
  /-- The acceptability verdict (`InWindowOk`). -/
  inWindow : Bool
  /-- The TSval used: for a handshake SYN the one saved in TS.Recent, else
  the one PAWS uses (`PawsTsInput`). -/
  tsVal : Option UInt32
  /-- TS.Recent was invalidated before PAWS ran (RFC 7323 §5.5). -/
  invalidate : Bool
  /-- The PAWS and acceptability verdict (`rxEffect`, or the silent drop of
  RFC 7323 §3.2). -/
  verdict : PawsVerdict
  /-- What was done with the segment (`ActionOk`). -/
  action : RxAction
  /-- A CE mark on this segment was taken as congestion (RFC 3168 §6.1.3). -/
  ceHonored : Bool
  /-- Sequence positions retained out of order after this arrival. Only
  positions actually received and not cumulatively consumed may occur
  (RFC 9293 §3.10.7.4; RFC 2018 §8 permits discarding queued data). -/
  queued : List UInt32 := []
  /-- A timestamp sample actually used to update the averaged RTT, in clock
  ticks (RFC 7323 §4.1). No update is represented by `none`; `RttmOk` ties
  every reported update to this arrival and its advancement of SND.UNA. -/
  rttSampleTicks : Option UInt32 := none
  /-- The selected TSecr for the optional stricter RST acceptance test of
  RFC 7323 §5.2. Its value comes from an actually received TSopt. -/
  rstEcho : Option UInt32 := none
  /-- The ACK throttling mechanism of RFC 5961 §7 withheld the challenge ACK
  this arrival would otherwise get (`ChallengeOk`). The endpoint rule
  `ChallengeThrottleOk` allows it only once the configured number of
  challenge ACKs went out within the configured interval. -/
  throttled : Bool := false
  /-- The challenge ACK was withheld by the host-wide throttle of RFC 5961 §7
  ("The system administrator can configure the number of challenge ACKs
  that can be sent out in a given interval"): `LocalConfig.hostChallengeLimit`
  is set, and the host rule (`HostCalls.HostChallengeThrottleOk` in
  `core/verification/rfc-form`) allows it only once that many challenge ACKs
  of all the host's connections went out within the interval. The endpoint
  rule `ChallengeThrottleOk` ties `throttled` to it. -/
  hostThrottled : Bool := false
  /-- Whether Timestamps are locally offered at this arrival (used in
  TIME-WAIT and before this side's initial `<SYN>` is sent). The endpoint
  trace ties this to the latest request (`TimestampOfferOk`). -/
  timestampOffer : Bool := false
  /-- Whether this connection was initiated with an active `OPEN` rather than a
  passive `OPEN` or `TIME-WAIT` reopen (RFC 9293 §3.5 MUST-11, §3.10.1,
  §3.10.7.3). The endpoint rule `SynRequiresOpenOk` ties this on `peerSyn` to
  the endpoint's `OPEN` entry. -/
  activeOpen : Bool := false
  /-- Whether this connection was opened by a SYN that reopened it directly
  from `TIME-WAIT` (RFC 9293 §3.6.1 MAY-2). The endpoint rule
  `SynRequiresOpenOk` ties this on `peerSyn` to the endpoint log's start. -/
  reopen : Bool := false
deriving DecidableEq, Repr

/-- The local inputs of one sent segment: values with no wire rule of their
own (see the header). -/
structure SendLocal where
  /-- RCV.WND, the receive window offered, in octets. -/
  rcvWnd : Nat
  /-- IPoptionsize: the IPv4 options or IPv6 extension headers sent with the
  segment (§3.7.1). -/
  ipOptionSize : Nat
  /-- SND.UP, if urgent data has been sent by the user (§3.8.5, §3.10.2). -/
  sndUp : Option UInt32
  /-- The out-of-order queue: octets received and queued above RCV.NXT
  (RFC 2018 §4). The receiver may discard queued octets, even ones it has
  reported in a SACK option (RFC 2018 §8, "The data receiver MAY elect not
  to keep data which it has reported in a SACK option"), but can hold only
  octets that arrived (`SendRules`). -/
  held : UInt32 → Bool

/-- A segment this side sent at time `t` (ms): its octets, the segment they
encode, whether the IP header carried an ECT codepoint (RFC 3168 §5), and
the local inputs. -/
structure Tx where
  t : Nat
  bytes : Bytes
  seg : Segment
  ect : Bool
  /-- RFC 7323 §5.7: whether TCP requests no fragmentation. For IPv4, TCP
  requests path MTU discovery with Want and IP decides the wire DF bit from
  its path state. For IPv6, TCP requests no source fragmentation. -/
  dontFragment : Bool := true
  /-- RFC 9293 §3.7.2: an actual discovery probe authorized by the IP
  service immediately before this send, not an arbitrary size exemption. -/
  pathProbeLimit : Option Nat := none
  loc : SendLocal
  /-- The clock when the initial sequence number was selected, if earlier
  than the transmission. The wire time remains `t`. -/
  isnChosenAt : Option Nat := none

/-- A segment that arrived at time `t` and that the receiver accepted as a
segment (`Received net bytes (.accept seg)`; dropped or reset octets leave
no entry): what IP handed up with it (`arrival`: the segment, IP's address
verdicts, whether the IP header carried CE (RFC 3168 §5), the return route),
and the receiver's decision. -/
structure Rx where
  t : Nat
  bytes : Bytes
  arrival : Arrival
  d : RxDecision

/-- The segment the octets decode as. -/
abbrev Rx.seg (x : Rx) : Segment := x.arrival.segment

/-- The IP header carried the CE codepoint (RFC 3168 §5). -/
abbrev Rx.ce (x : Rx) : Bool := x.arrival.ce

/-- The segment's data and FIN were taken: in window, kept by PAWS, and
processed. -/
def Rx.taken (r : Rx) : Bool := r.d.verdict == .accept && r.d.action == .process

/- RFC 9293 §3.10.8, verbatim:

  3.10.8.  Timeouts

     USER TIMEOUT

     *  For any state if the user timeout expires, flush all queues,
        signal the user "error: connection aborted due to user timeout" in
        general and for any outstanding calls, delete the TCB, enter the
        CLOSED state, and return.

     RETRANSMISSION TIMEOUT

     *  For any state if the retransmission timeout expires on a segment
        in the retransmission queue, send the segment at the front of the
        retransmission queue again, reinitialize the retransmission timer,
        and return.

     TIME-WAIT TIMEOUT

     *  If the time-wait timeout expires on a connection, delete the TCB,
        enter the CLOSED state, and return.
-/

/- RFC 9293 §3.10.4, CLOSE Call, verbatim:

   LISTEN STATE

   *  Any outstanding RECEIVEs are returned with "error: closing"
      responses.  Delete TCB, enter CLOSED state, and return.

   SYN-SENT STATE

   *  Delete the TCB and return "error: closing" responses to any queued
      SENDs, or RECEIVEs.
-/

/-- Why this side deleted the connection (RFC 9293 §3.10.4, §3.10.5,
§3.10.7.4, §3.10.8). -/
inductive CloseCause where
  /-- The user's ABORT (§3.10.5), or the stack resetting the connection
  itself (MUST-7, SHLD-3, SHLD-26, or for resource management, §3.8.6.1),
  in the manner of ABORT (the endpoint rule `AbortCloseOk` lists the
  causes). -/
  | abort
  /-- The user timeout or the retransmission limit (§3.8.3, §3.10.8). -/
  | timeout
  /-- Resource management deletes an orphan in FIN-WAIT-2 after its deadline
  (§3.10.7.4, RFC 1122 §4.2.3.5). -/
  | orphanExpired
  /-- LAST-ACK: "If our FIN is now acknowledged, delete the TCB" (§3.10.7.4
  fifth check). -/
  | finished
  /-- The time-wait timeout (§3.10.8, MUST-13). -/
  | timeWaitDone
  /-- The user's CLOSE in LISTEN ("Delete TCB, enter CLOSED state, and
  return") or SYN-SENT ("Delete the TCB") (§3.10.4). -/
  | userClose
  /-- Passive (or TIME-WAIT reopened) SYN-RECEIVED hit R2 retransmission limit
  and returned to LISTEN or resumed TIME-WAIT without aborting the listener or
  the prior TIME-WAIT incarnation (RFC 9293 §3.8.3, §3.10.7.3, §3.6.1 MAY-2);
  a passive one only if the user has not called CLOSE (`relistens`). -/
  | toListenTimeout
  /-- A validated hard ICMP error ends an opening connection. A passive
  record is eligible to return to LISTEN. -/
  | hardIcmp (passive : Bool)
  /-- TIME-WAIT ends to hand a <SYN> that may reopen the connection (RFC 9293
  §3.6.1 MAY-2, RFC 6191 §2, `twSynMayReopen`) to a record in LISTEN, which
  takes it as a new connection with a larger ISS. The host rule that ties
  the deletion to that SYN is `HostForm.HandOffsOk`. -/
  | handOff
deriving DecidableEq, Repr

/-- One entry of the log. -/
inductive Event where
  | sent (x : Tx)
  | received (x : Rx)
  /-- The congestion window was reduced at time `t`, for a retransmit
  timeout, a Fast Retransmit or an ECN-Echo (RFC 3168 §6.1.2). -/
  | cwndReduced (t : Nat)
  /-- An actual validated IP path-MTU reduction, expressed as the maximum
  TCP size after the fixed IP header (RFC 7323 §5.7; RFC 1191, RFC 1981).
  Validation and reporting every such input are IP boundary obligations. -/
  | pathMtuReduced (t transportLimit : Nat)
  /-- An actual IP discovery result confirming a larger usable path size,
  after a successful probe or route revalidation (RFC 7323 §5.7, RFC 4821).
  This is an input from the IP layer, not a TCP assertion of probe success. -/
  | pathMtuConfirmed (t transportLimit : Nat)
  /-- RFC 9293 §3.7.2 and RFC 4821: the path service requests one larger
  nonfragmenting test packet at this stream position and transport size.
  Sending it does not confirm the larger PMTU; delivery feedback must do so. -/
  | pathProbeRequested (t : Nat) (seq : UInt32) (transportLimit : Nat)
  /-- The application called CLOSE at time `t` (RFC 9293 §3.10.4: active
  close starts at the CLOSE call, even before the FIN is emitted on the wire). -/
  | closeRequested (t : Nat)
  /-- This side deleted the connection at time `t` (it enters CLOSED). -/
  | closed (t : Nat) (cause : CloseCause)

def Event.time : Event → Nat
  | .sent x => x.t
  | .received x => x.t
  | .cwndReduced t => t
  | .pathMtuReduced t _ | .pathMtuConfirmed t _ => t
  | .pathProbeRequested t _ _ => t
  | .closeRequested t => t
  | .closed t _ => t

def Event.tx? : Event → Option Tx
  | .sent x => some x
  | _ => none

def Event.rx? : Event → Option Rx
  | .received x => some x
  | _ => none

/-- Segments sent, oldest first. -/
def txs (tr : List Event) : List Tx := tr.filterMap Event.tx?

/-- Segments received, oldest first. -/
def rxs (tr : List Event) : List Rx := tr.filterMap Event.rx?

def withPrefixAux (acc : List Event) : List Event → List (List Event × Event)
  | [] => []
  | e :: r => (acc, e) :: withPrefixAux (acc ++ [e]) r

/-- Every entry with the entries before it. -/
def withPrefix (tr : List Event) : List (List Event × Event) := withPrefixAux [] tr

theorem ZeroWindow.withPrefixAux_append (acc l : List Event) (e : Event) :
    withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

theorem Progress.withPrefix_append (tr : List Event) (e : Event) :
    withPrefix (tr ++ [e]) = withPrefix tr ++ [(tr, e)] := by
  simp [withPrefix, ZeroWindow.withPrefixAux_append]

/-- Times never go back. -/
def TimesOk : List Event → Prop
  | a :: b :: rest => a.time ≤ b.time ∧ TimesOk (b :: rest)
  | _ => True

/-- The peer's SYN segment: the first SYN segment received and processed
(its initial <SYN> on the passive side or with crossing SYNs, its <SYN,ACK>
on the active side). IRS, RCV.NXT, TS.Recent and SendMSS start from it
(§3.10.7.2, §3.10.7.3). -/
def peerSyn (tr : List Event) : Option Rx :=
  (rxs tr).find? fun r => r.seg.isSyn && r.d.action == .process

/-- The send variables: ISS, SND.NXT, SND.UNA, SND.WND with SND.WL1 and
SND.WL2 (once set), and MAX.SND.WND (§3.3.1, §3.10.7.4). -/
structure SndState where
  iss : Option UInt32
  nxt : UInt32
  una : UInt32
  /-- Once a processed ACK covers our SYN, establishment remains true
  across later sequence cycles (RFC 9293 §3.10.7.3–§3.10.7.4; RFC 7323 §5). -/
  synAcked : Bool := false
  /-- (SND.WL1, SND.WL2, SND.WND in octets). -/
  wnd : Option (UInt32 × UInt32 × Nat)
  /-- The effective send width: octets from SND.UNA to the right edge of the
  last adopted window, 0 once SND.UNA reaches or passes that edge. A window
  update sets it to SND.WND; an ACK that moves SND.UNA without updating the
  window takes the octets acknowledged off it, saturating at 0, so the edge
  stays where the peer put it however far SND.UNA moves (§3.8.6, MUST-34). -/
  effWnd : Nat := 0
  maxWnd : Nat
deriving DecidableEq, Repr

def SndState.init : SndState := { iss := none, nxt := 0, una := 0, wnd := none, maxWnd := 0 }

/- RFC 9293 §3.8.4, verbatim:

  To confirm that an idle connection is still active, these
  implementations send a probe segment designed to elicit a response
  from the TCP peer.  Such a segment generally contains SEG.SEQ =
  SND.NXT-1 and may or may not contain one garbage octet of data.  If
-/

/-- RFC 9293 §3.8.4: a keep-alive probes the preceding sequence position
    with zero or one garbage octet (never SYN, FIN, RST, or URG). It cannot
    extend or rewrite the stream. Idle scheduling is `KeepAliveOk`
    (`TcpProtoSpec.Endpoint`). -/
def keepAliveForm (st : SndState) (s : Segment) : Bool :=
  st.synAcked && st.una == st.nxt && s.header.flags.ack &&
    !s.header.flags.syn && !s.header.flags.fin && !s.header.flags.rst && !s.header.flags.urg &&
    s.header.seq == st.nxt - 1 && decide (s.data.length ≤ 1)

/-- The sequence number a FIN occupies: the last of the segment. -/
def finSeqOf (s : Segment) : UInt32 := s.header.seq + UInt32.ofNat (s.segLen - 1)

/-- The sequence number of this side's FIN, once sent. -/
def ourFinSeq (tr : List Event) : Option UInt32 :=
  ((txs tr).find? fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst).map (finSeqOf ·.seg)

/-- One log entry's effect on the part of the send variables that does not
read the agreement: ISS, SND.NXT, SND.UNA and the latch that our SYN was
acknowledged. These fields of `sndStep` change exactly so
(`ourSynAcked_eq`); the send window, which `sndStep` scales by the agreed
shift, is left alone. -/
def synAckStep (st : SndState) (pe : List Event × Event) : SndState :=
  match pe.2 with
  | .sent t =>
    if t.seg.header.flags.rst || keepAliveForm st t.seg then st
    else
      let e := t.seg.header.seq + UInt32.ofNat t.seg.segLen
      match st.iss with
      | none =>
        if t.seg.isSyn then { st with iss := some t.seg.header.seq, nxt := e, una := t.seg.header.seq }
        else st
      | some _ => { st with nxt := if lt32 st.nxt e then e else st.nxt }
  | .received r =>
    if r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome then
      let ak := r.seg.header.ack
      let advances := lt32 st.una ak && le32 ak st.nxt
      { st with
        una := if advances then ak else st.una
        synAcked := st.synAcked || (st.iss == some st.una && advances) }
    else st
  | _ => st

/-- A processed ACK has acknowledged our SYN: `(sndState a tr).synAcked`
for every agreement `a` (`ourSynAcked_eq`). -/
def ourSynAcked (tr : List Event) : Bool :=
  ((withPrefix tr).foldl synAckStep SndState.init).synAcked

/-- A processed ACK has completed this side of a simultaneous open
(RFC 9293 §3.10.7.4): our initial SYN was sent, and a processed ACK
acknowledged it (`ourSynAcked`: SND.UNA < SEG.ACK =< SND.NXT while SND.UNA is
ISS, SND.NXT being the sequence space actually sent before that ACK, so a
cumulative ACK of our SYN and a FIN sent after it counts as well). Once this
happens, later SYNACKs cannot negotiate a previously absent timestamp option
(RFC 7323 §3.2). -/
def crossingAckSeen (p : List Event) : Bool :=
  (txs p).any (·.seg.isInitialSyn) && ourSynAcked p

/-- A legitimate SYNACK in a simultaneous open (RFC 7323 §3.2, §5.2).
Its SYN repeats the peer ISN, so normal TCP may answer the duplicate with
an ACK; it still supplies the handshake timestamp. The ACK must cover
our actually sent SYN, without acknowledging unsent SYN data, and no
PAWS rejection or completed handshake may be bypassed. It exists only while
this side is in SYN-RECEIVED: no FIN sent and our SYN not yet acknowledged.
In a synchronized state a SYN is answered with an ACK and changes nothing
(RFC 9293 §3.10.7.4 fourth check, RFC 5961 §4.2;
`crossingSynAck_false_of_synchronized`). These are its tests; `crossingSynAck`
adds that it is the first one. -/
def crossingSynAckTests (p : List Event) (x : Rx) : Bool :=
  match (txs p).find? (·.seg.isInitialSyn),
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
  | some ours, some theirs =>
    let len := ((txs p).filter (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq)).foldl
      (fun n t => max n t.seg.segLen) 0
    x.seg.isSynAck && !x.seg.header.flags.rst &&
    x.seg.header.seq == theirs.seg.header.seq &&
    lt32 ours.seg.header.seq x.seg.header.ack &&
    le32 x.seg.header.ack (ours.seg.header.seq + UInt32.ofNat len) &&
    !crossingAckSeen p &&
    x.d.verdict != .rejectSendAck && x.d.verdict != .dropMissingTs &&
    (x.d.action == .process || x.d.action == .replyAck) &&
    (ourFinSeq p).isNone && !ourSynAcked p
  | _, _ => false

/-- A received <SYN,ACK> that counts as the peer's handshake <SYN,ACK>:
processed, or meeting the crossing tests at its own prefix. -/
def handshakeSynAckTest (pe : List Event × Event) : Bool :=
  match pe.2 with
  | .received r => r.seg.isSynAck && (r.d.action == .process || crossingSynAckTests pe.1 r)
  | _ => false

/-- A crossing SYN,ACK: the crossing tests, and it is the first one. No
<SYN,ACK> of the peer has counted yet (`peerSyns p` holds none,
`crossingSynAck_eq_peerSyns`). A retransmitted copy of the crossing
SYN,ACK repeats a SYN already received: it is a duplicate SYN, answered by
the fourth check (RFC 9293 §3.10.7.4) and negotiating nothing. -/
def crossingSynAck (p : List Event) (x : Rx) : Bool :=
  crossingSynAckTests p x && !(withPrefix p).any handshakeSynAckTest

theorem crossingSynAck_false_of_tests {p : List Event} {x : Rx}
    (h : crossingSynAckTests p x = false) : crossingSynAck p x = false := by
  unfold crossingSynAck; rw [h]; rfl

theorem crossingSynAckTests_of {p : List Event} {x : Rx}
    (h : crossingSynAck p x = true) : crossingSynAckTests p x = true := by
  unfold crossingSynAck at h
  exact ((Bool.and_eq_true _ _).mp h).1

/-- The peer's handshake SYN segments (RFC 7323 §2.3, §3.2).
A recognized crossed SYNACK can supply timestamp negotiation even when
its duplicate SYN causes an ACK reply. Other rejected SYN segments cannot. -/
def peerSyns (tr : List Event) : List Segment :=
  let syn := ((rxs tr).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg)
  let synAck := (withPrefix tr).findSome? fun pe =>
    match pe.2 with
    | .received r =>
      if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
    | _ => none
  [syn, synAck].filterMap id

/-- The first received initial <SYN>, if any. -/
def peerInitialSyn (tr : List Event) : Option Segment :=
  ((rxs tr).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg)

/-- A received handshake SYN: the first initial <SYN> or the first
<SYN,ACK> received, coming after `p`. -/
def isHandshakeSyn (p : List Event) (x : Rx) : Bool :=
  (x.d.action == .process || crossingSynAck p x) && !x.seg.header.flags.rst &&
  ((x.seg.isInitialSyn && !(peerSyns p).any (·.isInitialSyn)) ||
   (x.seg.isSynAck && !(peerSyns p).any (·.isSynAck)))

/-- This side's SYN segments, every transmission. -/
def ourSyns (tr : List Event) : List Segment := ((txs tr).map (·.seg)).filter (·.isSyn)

/-- Both sides have sent a SYN segment. -/
def handshakeSeen (tr : List Event) : Bool := (peerSyn tr).isSome && !(ourSyns tr).isEmpty

/-- Crossing SYNs (simultaneous open, RFC 7323 §3.2): this side sent an
initial <SYN> and received one. -/
def crossingSyns (tr : List Event) : Bool :=
  (ourSyns tr).any (·.isInitialSyn) &&
  (rxs tr).any (fun r => r.seg.isInitialSyn && r.d.action == .process)

/-- Both sides actually offered window scaling in handshake SYN segments,
which include SYNACKs (RFC 7323 §2.2). -/
def windowScaleSeen (tr : List Event) : Bool :=
  (ourSyns tr).any (fun s => !s.wsValues.isEmpty) &&
  (peerSyns tr).any (fun s => !s.wsValues.isEmpty)

/-- A crossed handshake has completed its option exchange (RFC 7323 §2.2,
§3.2). A peer SYNACK received before our own SYNACK leaves room for our
permitted offer; absence is final only after both responses or a completing
processed ACK. -/
def crossingOptionsSettled (tr : List Event) : Bool :=
  crossingAckSeen tr ||
  ((ourSyns tr).any (·.isSynAck) && (peerSyns tr).any (·.isSynAck))

/- RFC 9293 §3.5, verbatim:

   Note that a TCP implementation MUST keep track of whether a
   connection has reached SYN-RECEIVED state as the result of a passive
   OPEN or an active OPEN (MUST-11).
-/

/-- Whether the connection came from a passive `OPEN` (or `TIME-WAIT` reopen)
rather than an active `OPEN` (RFC 9293 §3.5 MUST-11; RFC 9293 §3.10.7.4
"initiated with a passive OPEN"): read solely from the endpoint-linked
`activeOpen` marker on `peerSyn`. -/
def passiveOpen (tr : List Event) : Bool :=
  !(peerSyn tr).any (·.d.activeOpen)

/-- Whether the connection was reopened directly from `TIME-WAIT` (RFC 9293
§3.6.1 MAY-2): read from the endpoint-linked `reopen` marker on `peerSyn`. -/
def reopenedLog (tr : List Event) : Bool :=
  (peerSyn tr).any (·.d.reopen)

/-- Whether the user has called CLOSE on the connection (§3.10.4). -/
def closeRequestedIn (tr : List Event) : Bool :=
  tr.any fun e => match e with
    | .closeRequested _ => true
    | _ => false

/-! ## What the handshake agreed -/

/-- What the handshake fixed: SendMSS, Snd.Wind.Shift, Rcv.Wind.Shift and
Snd.TS.OK. One value per connection, which every prefix of the log must
allow (`AgreedOk`); the rules use it once both sides have sent a SYN.
The local PAWS policy is stored alongside these values, but is not negotiated. -/
structure Agreed where
  sendMss : Nat
  rcvShift : Nat
  sndShift : Nat
  tsOk : Bool
  /-- Local receive policy, not a value negotiated on the wire. RFC 7323
  §5.3 conditions its algorithm on PAWS being used. Timestamp echoing and
  the peer-facing sender clock requirements apply independently. -/
  pawsEnabled : Bool := true
deriving DecidableEq, Repr

/- RFC 7323 §2.2, verbatim:

  This option is an offer, not a promise; both sides MUST send Window
  Scale options in their <SYN> segments to enable window scaling in
  either direction.  If window scaling is enabled, then the TCP that
-/

/- RFC 7323 §2.3, verbatim:

  o  If a TCP receives a <SYN> segment containing a Window Scale
     option, it SHOULD send its own Window Scale option in the
     <SYN,ACK> segment.

  o  The Window Scale option MUST be sent with shift.cnt = R, where R
     is the value that the TCP would like to use for its receive
     window.

  o  Upon receiving a <SYN> segment with a Window Scale option
     containing shift.cnt = S, a TCP MUST set Snd.Wind.Shift to S and
     MUST set Rcv.Wind.Shift to R; otherwise, it MUST set both
     Snd.Wind.Shift and Rcv.Wind.Shift to zero.
-/

/- RFC 7323 §3.2, verbatim:

  A TCP MAY send the TSopt in an initial <SYN> segment (i.e., segment
  containing a SYN bit and no ACK bit), and MAY send a TSopt in
  <SYN,ACK> only if it received a TSopt in the initial <SYN> segment
  for the connection.

  Once TSopt has been successfully negotiated, that is both <SYN> and
  <SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST>
  segment for the duration of the connection, and SHOULD be sent in an
-/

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

/-- The values the log allows.

* SendMSS from the peer's SYN segment (MUST-14, MUST-15).
* Window scaling (RFC 7323 §2.2, §2.3): "both sides MUST send Window Scale
  options in their <SYN> segments to enable window scaling"; then
  Snd.Wind.Shift is the peer's S, used as at most 14, and Rcv.Wind.Shift is
  R, the shift.cnt this side sent; "otherwise, it MUST set both
  Snd.Wind.Shift and Rcv.Wind.Shift to zero" (RFC 7323 §2.3).
* Snd.TS.OK (RFC 7323 §3.2): set exactly when TSopt was negotiated, "that is
  both <SYN> and <SYN,ACK> contain TSopt".
  With crossed SYNs, a TSopt only in the peer's <SYN,ACK> (its initial
  <SYN> carried none) allows either outcome: RFC 7323 §3.2 lets a host send
  TSopt later only if it received one in the initial <SYN> or <SYN,ACK>, and
  does not require it to take the crossed <SYN,ACK>'s.
* With crossed SYNs, the peer's initial <SYN> decides Window Scale: a
  Window Scale option only on the peer's crossed <SYN,ACK> (its initial
  <SYN> carried none) leaves both shifts zero (rfc/tcp/DEVIATIONS.md,
  "Window Scale on a crossed SYN,ACK is not taken").

A side may send its SYN more than once, and with crossing SYNs each side sends
two SYN segments, so the SYN "of" a side is not always one segment. Where the
SYN segments of one side disagree about an option, the RFC leaves open which
one the other side acted on, and both outcomes are allowed. Where they agree,
the outcome is fixed. For crossed SYNs, an initially absent option leaves
negotiation pending until the permitted SYNACK exchange or a completing ACK;
only actual bilateral offers enable scaling or timestamps (§2.2, §3.2). -/
def AgreedOk (v : IpVersion) (r : Nat) (tr : List Event) (a : Agreed) : Prop :=
  (∀ ps, peerSyn tr = some ps → SendMss v ps.seg a.sendMss) ∧
  (handshakeSeen tr = true →
    let theirs := peerSyns tr
    let ours := ourSyns tr
    (if crossingSyns tr then
      if windowScaleSeen tr then
        if theirs.any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) then
          a.rcvShift = r ∧ ∃ ps ∈ theirs, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc
        else a.rcvShift = 0 ∧ a.sndShift = 0
      else if crossingOptionsSettled tr then a.rcvShift = 0 ∧ a.sndShift = 0
      else True
    else
      (((a.rcvShift = 0 ∧ a.sndShift = 0) ∧
          (theirs.any (·.wsValues.isEmpty) = true ∨ ours.any (·.wsValues.isEmpty) = true)) ∨
        (a.rcvShift = r ∧ (∃ ps ∈ theirs, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc) ∧
          ours.any (fun o => !o.wsValues.isEmpty) = true))) ∧
    (if crossingSyns tr then
      if theirs.any (fun o => !o.tsValues.isEmpty) && ours.any (fun o => !o.tsValues.isEmpty) then
        (theirs.any (fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true → a.tsOk = true)
      else if crossingOptionsSettled tr then a.tsOk = false
      else True
    else
      ((a.tsOk = false ∧
          (theirs.any (·.tsValues.isEmpty) = true ∨ ours.any (·.tsValues.isEmpty) = true)) ∨
        (a.tsOk = true ∧ theirs.any (fun o => !o.tsValues.isEmpty) = true ∧
          ours.any (fun o => !o.tsValues.isEmpty) = true))))

/-- Rcv.Wind.Shift in force after `tr`. -/
def rcvShiftNow (a : Agreed) (tr : List Event) : Nat :=
  if handshakeSeen tr && windowScaleSeen tr then a.rcvShift else 0

/-- Snd.Wind.Shift in force after `tr`. -/
def sndShiftNow (a : Agreed) (tr : List Event) : Nat :=
  if handshakeSeen tr && windowScaleSeen tr then a.sndShift else 0

/-- Snd.TS.OK after actual bilateral timestamp evidence, including crossed
SYNACKs (RFC 7323 §3.2). A final agreement cannot enable TSopt prematurely
while the crossed initial SYNs still leave negotiation pending. -/
def tsOkNow (a : Agreed) (tr : List Event) : Bool :=
  handshakeSeen tr && a.tsOk &&
  (peerSyns tr).any (fun s => !s.tsValues.isEmpty) &&
  (ourSyns tr).any (fun s => !s.tsValues.isEmpty)

/-- SendMSS after `tr`: the agreed one once the peer's SYN segment has
arrived, the default before (MUST-15). -/
def sendMssNow (v : IpVersion) (a : Agreed) (tr : List Event) : Nat :=
  if (peerSyn tr).isSome then a.sendMss else defaultSendMss v

/-! ## What this side fixes -/

/-- What this side fixes for the connection, and the choices the RFC leaves
it. -/
structure LocalConfig where
  /-- MMS_S when the connection opens: the largest transport message the IP
  layer lets it send, excluding the fixed IP header (RFC 9293 §3.7.1,
  RFC 1122 §4.2.2.6 and §3.4 GET_MAXSIZES, RFC 7323 §5.7). An observed environment input; path discovery lowers it
  and confirms larger values up to it (`pathLimit`). -/
  initialPathLimit : Nat := 65515
  /-- IPv6 MMS_S at OPEN when the host supplies separate path limits. -/
  initialIpv6PathLimit : Option Nat := none
  /-- Optional stricter RST acceptance using TSecr (RFC 7323 §5.2). The
  fixed local policy receives previously sent TSvals and the received echo,
  never the RST TSval; its result cannot update timestamp state. -/
  rstEchoCheck : List UInt32 → UInt32 → Bool := fun _ _ => true
  /-- MMS_R: the largest transport message it can receive (§3.7.1). -/
  mmsR : Nat
  /-- RCV.BUFF, the total receive buffer space in octets (RFC 9293
  §3.8.6.2.2: "Suppose the total receive buffer space is RCV.BUFF"), which
  receiver SWS avoidance reads (`ReceiverSwsOk`). -/
  rcvBuff : Nat
  /-- The receive MSS it chose: the value it tells the peer in the MSS option
  (RFC 9293 §3.7.1, "its receive MSS"; MUST-67 bounds what it may send by
  MMS_R - 20). `none` when it chose MMS_R - 20. `MssOfferedOk` (SHLD-5)
  reads it. -/
  rcvMss : Option Nat := none
  /-- R: the shift it would like for its receive window (RFC 7323 §2.3). -/
  rcvShiftWanted : Nat
  /-- Its timestamp clock (RFC 7323 §5.4). -/
  clock : TsClock
  /-- Per-connection timestamp clock offset (RFC 7323 §7.1, RECOMMENDED), a
  function of the connection's addresses and ports `(localPort, remotePort)`.
  Defaults to zero when a single host-wide offset is used. -/
  tsOffset : Network → UInt16 → UInt16 → Nat := fun _ _ _ => 0
  /-- Its ISN clock (MUST-8, `IsnClockOk`): the counter value at time `t`
  (ms), taken modulo 2^32. -/
  isnClock : Nat → Nat
  /-- The ISN offset for a connection, a function of its addresses and ports
  (local port, remote port), the F() of §3.4.1. MUST-9 constrains it
  (`IsnKeyedOk`). -/
  isnOffset : Network → UInt16 → UInt16 → Nat
  /-- It implements the RFC 5961 RST mitigation (§3.10.7.4 second check). -/
  rfc5961Rst : Bool
  /-- Optional bounded out-of-order run table capacity (RFC 2018 §8 bounded
  buffer space exemption in `RetainOutOfOrderOk`); `none` means unbounded. -/
  maxOooRuns : Option Nat := none
  /-- It implements the RFC 5961 SYN mitigation (§3.10.7.4 fourth check). -/
  rfc5961Syn : Bool
  /-- It implements the RFC 5961 ACK check (MAY-12, §3.10.7.4 fifth check). -/
  rfc5961Ack : Bool
  /-- MAX.SND.WND hard-coded "to a maximum permissible window value" in place
  of the largest window received (§3.10.7.4 fifth check). -/
  maxSndWndCap : Option Nat
  /-- Once our SYN is acknowledged, the RFC 5961 ACK check reaches back at
  most to the first octet after the SYN: MAX.SND.WND is capped at the octets
  acknowledged after it (`ackedStreamOffset`), as Linux `tcp_ack`
  (`min(max_window, bytes_acked)`). -/
  boundAckByAcknowledged : Bool := false
  /-- In SYN-SENT, an ACK carrying a nonzero timestamp echo outside the
  timestamps sent since the opening SYN (`synSentUnsentEcho`) is answered with
  a reset (or silently dropped when RST is set), as Linux
  `tcp_rcv_synsent_state_process`. -/
  checkSynSentTsEcho : Bool := false
  /-- It implements the RFC 5961 §7 ACK throttling mechanism (SHOULD), so a
  challenge ACK of the second or fourth check may be withheld
  (`ChallengeOk`). -/
  ackThrottle : Bool := false
  /-- A host-wide ACK throttle of RFC 5961 §7, `(count, interval in ms)`:
  "The system administrator can configure the number of challenge ACKs that
  can be sent out in a given interval." `none` when the host has none; the
  per-connection limit (`ChallengeThrottleOk`) applies either way. -/
  hostChallengeLimit : Option (Nat × Nat) := none
  /-- It implements RFC 6191 TIME-WAIT state reduction with timestamps
  (RFC 9293 §3.6.1 SHLD-4, §3.10.7.4 First Check). -/
  rfc6191 : Bool := false
  /-- A listener silently discards a segment carrying both SYN and FIN that
  reaches the SYN check (after RST and ACK), excluding it from opening and
  from the zero-effective-MSS reset path. -/
  dropListenSynFin : Bool := false
  /-- A nonempty segment overlapping the receive window is acceptable even
  when it begins before RCV.NXT and ends at or past RCV.NXT + RCV.WND, so its
  in-window text can be trimmed and taken (Linux `tcp_sequence`). -/
  acceptWindowOverlap : Bool := false
  /-- A zero-length segment at the right edge RCV.NXT + RCV.WND is acceptable
  even when RCV.WND > 0, so pure ACKs from a peer that filled the window are
  processed (Linux `tcp_sequence`). -/
  acceptRightEdgeEmpty : Bool := false
  /-- A keep-alive timeout after unanswered probes closes with an active `<RST>`
  (`CloseCause.abort`) when no user timeout is in force (`AbortCloseOk`). -/
  keepAliveAbortRst : Bool := false
  /-- Optional per-connection pacing interval (ms) for ACKs owed on
  unacceptable segments occupying no sequence space and on challenge ACKs
  (Linux `tcp_invalid_ratelimit`). `none` keeps canonical unpaced RFC 9293
  §3.10.7.4 and RFC 5961 §7 behavior. -/
  invalidAckPaceMs : Option Nat := none
  /-- It allows RFC 1191 §6.4 path-MTU retransmission of packets that were
  outstanding and oversized at an earlier unconfirmed `.pathMtuReduced` cut,
  across intervening inputs such as partial ACKs, window updates, or ignored
  ICMP notices (`RetransmitTimingOk`). -/
  delayedPathMtuRetry : Bool := false
/-- A fresh connection starts with the default offered Timestamp setting. -/
def LocalConfig.timestampsForNew (_ : LocalConfig) : Bool := false

/- RFC 7323 §7.1, verbatim:

  It is therefore RECOMMENDED to generate a random, per-
  connection offset to be used with the clock source when generating
  the Timestamps option value (see Section 5.4).
-/

/-- The sender's 32-bit TSval at time `t` for connection `(net, lp, rp)`
(RFC 7323 §§4.1, 5.4, 7.1): host clock plus per-connection offset modulo 2^32. -/
def LocalConfig.tsValue (cfg : LocalConfig) (net : Network) (lp rp : UInt16) (t : Nat) : UInt32 :=
  UInt32.ofNat (cfg.clock.offset + cfg.tsOffset net lp rp + cfg.clock.ticks t)

/- RFC 7323 §5.7, verbatim:

  5.7.  IP Fragmentation

     At high data rates, the protection against old segments provided by
     PAWS can be circumvented by errors in IP fragment reassembly (see
     [RFC4963]).  The only way to protect against incorrect IP fragment
     reassembly is to not allow the segments to be fragmented.  This is
     done by setting the Don't Fragment (DF) bit in the IP header.

     Setting the DF bit implies the use of Path MTU Discovery as described
     in [RFC1191], [RFC1981], and [RFC4821]; thus, any TCP implementation
     that implements PAWS MUST also implement Path MTU Discovery.
-/

/- RFC 9293 §3.7.2, verbatim:

  3.7.2.  Path MTU Discovery

     A TCP implementation may be aware of the MTU on directly connected
     links, but will rarely have insight about MTUs across an entire
     network path.  For IPv4, RFC 1122 recommends an IP-layer default
     effective MTU of less than or equal to 576 for destinations not
     directly connected, and for IPv6 this would be 1280.  Using these
     fixed values limits TCP connection performance and efficiency.
     Instead, implementation of Path MTU Discovery (PMTUD) and
     Packetization Layer Path MTU Discovery (PLPMTUD) is strongly
     recommended in order for TCP to improve segmentation decisions.  Both
     PMTUD and PLPMTUD help TCP choose segment sizes that avoid both on-
     path (for IPv4) and source fragmentation (IPv4 and IPv6).

     PMTUD for IPv4 [2] or IPv6 [14] is implemented in conjunction between
     TCP, IP, and ICMP.  It relies both on avoiding source fragmentation
     and setting the IPv4 DF (don't fragment) flag, the latter to inhibit
     on-path fragmentation.  It relies on ICMP errors from routers along
     the path whenever a segment is too large to traverse a link.  Several
     adjustments to a TCP implementation with PMTUD are described in RFC
     2923 in order to deal with problems experienced in practice [27].
     PLPMTUD [31] is a Standards Track improvement to PMTUD that relaxes
     the requirement for ICMP support across a path, and improves
     performance in cases where ICMP is not consistently conveyed, but
     still tries to avoid source fragmentation.  The mechanisms in all
     four of these RFCs are recommended to be included in TCP
     implementations.

     The TCP MSS Option specifies an upper bound for the size of packets
     that can be received (see [43]).  Hence, setting the value in the MSS
     Option too small can impact the ability for PMTUD or PLPMTUD to find
     a larger path MTU.  RFC 1191 discusses this implication of many older
     TCP implementations setting the TCP MSS to 536 (corresponding to the
     IPv4 576 byte default MTU) for non-local destinations, rather than
     deriving it from the MTUs of connected interfaces as recommended.
-/

/-- Read the path limit for the connection's IP version. -/
def LocalConfig.pathVersion (cfg : LocalConfig) (version : IpVersion) : LocalConfig :=
  match version with
  | .v4 => cfg
  | .v6 =>
    match cfg.initialIpv6PathLimit with
    | none => cfg
    | some limit => { cfg with initialPathLimit := limit }

/-- MMS_S at OPEN for IP version `version`: what IP supplies a new
connection on it (RFC 9293 §3.7.1, RFC 1122 §3.3.3). -/
def LocalConfig.mmsSAtOpen (cfg : LocalConfig) (version : IpVersion) : Nat :=
  (cfg.pathVersion version).initialPathLimit

@[simp] theorem LocalConfig.pathVersion_v4 (cfg : LocalConfig) :
    cfg.pathVersion .v4 = cfg := rfl

@[simp] theorem LocalConfig.pathVersion_v6_default (cfg : LocalConfig)
    (h : cfg.initialIpv6PathLimit = none) : cfg.pathVersion .v6 = cfg := by
  simp [LocalConfig.pathVersion, h]

/-- MMS_S now: the largest transport message the IP layer lets the
connection send after `p`, excluding the fixed IP header (RFC 9293 §3.7.1
and RFC 1122 §4.2.2.6). RFC 1122 §3.3.3 requires a means for transport to
learn MMS_S.
It starts at what IP supplied at open (`initialPathLimit`); validated
path-MTU reductions lower it (RFC 1191, RFC 8201, RFC 7323 §5.7), each
recorded no lower than `flooredLimit` takes it (`IcmpError.pathMtuFeedback`,
`IcmpPathMtuOk`); a subsequently confirmed path limit may raise it, but never
above the value at open. -/
def pathLimit (cfg : LocalConfig) (p : List Event) : Nat :=
  p.foldl (fun limit e =>
    match e with
    | .pathMtuReduced _ n => min limit n
    | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
    | _ => limit) cfg.initialPathLimit

/-- The path service requested, as the entry right before this send, a
probe of exactly `limit` octets at this segment's sequence number (RFC 9293
§3.7.2, RFC 4821; `Event.pathProbeRequested`). -/
def probeAuthorized (p : List Event) (x : Tx) (limit : Nat) : Bool :=
  p.getLast?.any fun e => match e with
    | .pathProbeRequested _ seq n => seq == x.seg.header.seq && n == limit
    | _ => false

/-- MMS_S for the segment `x` sent after `p`, read from the IP layer's
inputs in the log (RFC 9293 §3.7.1, MUST-16, and RFC 1122 §4.2.2.6):
the current
`pathLimit`, or, for a discovery probe the path service authorized for this
very segment (`probeAuthorized`), the probe size it authorized. -/
def mmsSFor (cfg : LocalConfig) (p : List Event) (x : Tx) : Nat :=
  match x.pathProbeLimit with
  | some limit => if probeAuthorized p x limit then limit else pathLimit cfg p
  | none => pathLimit cfg p

/- RFC 7323 §5.7, verbatim:

  5.7.  IP Fragmentation

     At high data rates, the protection against old segments provided by
     PAWS can be circumvented by errors in IP fragment reassembly (see
     [RFC4963]).  The only way to protect against incorrect IP fragment
     reassembly is to not allow the segments to be fragmented.  This is
     done by setting the Don't Fragment (DF) bit in the IP header.

     Setting the DF bit implies the use of Path MTU Discovery as described
     in [RFC1191], [RFC1981], and [RFC4821]; thus, any TCP implementation
     that implements PAWS MUST also implement Path MTU Discovery.
-/

/-- RFC 7323 §5.7 requires TCP with PAWS to request nonfragmenting path-MTU
discovery. TCP must obey the current discovery result, and
the packet plus any IP options/extensions must fit it. The IP side of the
contract must validate and report reductions and successful probe results;
this predicate checks TCP use of those inputs, not IP discovery itself. -/
def PathMtuSendOk (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  a.pawsEnabled = true → tsOkNow a (p ++ [.sent x]) = true →
    x.dontFragment = true ∧
    match x.pathProbeLimit with
    | none => x.bytes.length + x.loc.ipOptionSize ≤ pathLimit cfg p
    | some limit =>
        probeAuthorized p x limit = true ∧
        limit ≤ cfg.initialPathLimit ∧
        x.bytes.length + x.loc.ipOptionSize ≤ limit

/-- The ISN clock's rate: §3.4.1 "M is the 4 microsecond timer", 250 counts
per ms. -/
def isnCountsPerMs : Nat := 250

/- RFC 9293 §3.4.1, verbatim:

  TCP initial sequence numbers are generated from a number sequence
  that monotonically increases until it wraps, known loosely as a
  "clock".  This clock is a 32-bit counter that typically increments at
  least once every roughly 4 microseconds, although it is neither
  assumed to be realtime nor precise, and need not persist across
  reboots.  The clock component is intended to ensure that with a
  Maximum Segment Lifetime (MSL), generated ISNs will be unique since
  it cycles approximately every 4.55 hours, which is much longer than
  the MSL.  Please note that for modern networks that support high data
  rates where the connection might start and quickly advance sequence
  numbers to overlap within the MSL, it is recommended to implement the
  Timestamp Option as mentioned later in Section 3.4.3.

  A TCP implementation MUST use the above type of "clock" for clock-
  driven selection of initial sequence numbers (MUST-8), and SHOULD
-/

/-- MUST-8, "MUST use the above type of 'clock'": "a number sequence that
monotonically increases until it wraps", "a 32-bit counter that typically
increments at least once every roughly 4 microseconds, although it is
neither assumed to be realtime nor precise", and that "cycles approximately
every 4.55 hours, which is much longer than the MSL".

`clk t` is the counter at time `t` (ms) before it is taken modulo 2^32.

* It increases over every interval.
* Its rate is one count every 4 microseconds. The RFC does not quantify
  "roughly" and "approximately", so the tolerance is the parameter a
  statement using this spec must name, below one million parts per million
  (as for `TsClockProportional`): over every interval the counts differ
  from 250 per ms by at most one count plus `tolPpm` parts per million.

A counter that stands still, or one that jumps a whole cycle per ms and so
repeats its 32-bit value, fails the rate. Within the tolerance the counter
takes more than an MSL to cycle (`IsnClockOk.no_cycle_in_msl`), which is
what makes ISNs unique within an MSL. -/
def IsnClockOk (clk : Nat → Nat) (tolPpm : Nat) : Prop :=
  tolPpm < 1000000 ∧
  (∀ t₁ t₂, t₁ < t₂ → clk t₁ < clk t₂) ∧
  ∀ t₁ t₂, t₁ ≤ t₂ →
    let counts := clk t₂ - clk t₁
    let ideal := isnCountsPerMs * (t₂ - t₁)
    counts * 1000000 ≤ ideal * 1000000 + 1000000 + tolPpm * ideal ∧
    ideal * 1000000 ≤ counts * 1000000 + 1000000 + tolPpm * ideal

/-- §3.4.1: "it cycles approximately every 4.55 hours, which is much longer
than the MSL": over any interval of at most one MSL the counter advances by
less than 2^32, so two ISN clock values taken within an MSL differ. -/
theorem IsnClockOk.no_cycle_in_msl {clk : Nat → Nat} {tolPpm : Nat}
    (ok : IsnClockOk clk tolPpm) (t₁ t₂ : Nat) (order : t₁ ≤ t₂) (near : t₂ - t₁ ≤ mslMs) :
    clk t₂ - clk t₁ < 2 ^ 32 := by
  obtain ⟨tol, -, rate⟩ := ok
  have upper := (rate t₁ t₂ order).1
  simp only [isnCountsPerMs] at upper
  have ideal : 250 * (t₂ - t₁) ≤ 250 * mslMs := Nat.mul_le_mul_left _ near
  have scaled : tolPpm * (250 * (t₂ - t₁)) ≤ 1000000 * (250 * (t₂ - t₁)) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt tol)
  simp only [mslMs] at ideal
  omega

/-- The exact 4 microsecond timer, counted from any origin, meets the clock
rule with no tolerance. -/
theorem isnClockOk_exact (origin : Nat) : IsnClockOk (fun t => t * 250 + origin) 0 := by
  refine ⟨by decide, fun t₁ t₂ h => by dsimp only; omega, fun t₁ t₂ h => ?_⟩
  have counts : t₂ * 250 + origin - (t₁ * 250 + origin) = 250 * (t₂ - t₁) := by omega
  simp only [isnCountsPerMs, counts]
  constructor <;> omega

/- RFC 6528 §3, verbatim:

  3.  Proposed Initial Sequence Number Generation Algorithm

     TCP SHOULD generate its Initial Sequence Numbers with the expression:

        ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

     where M is the 4 microsecond timer, and F() is a pseudorandom
     function (PRF) of the connection-id.  F() MUST NOT be computable from
     the outside, or an attacker could still guess at sequence numbers
     from the ISN used for some other connection.  The PRF could be
     implemented as a cryptographic hash of the concatenation of the
     connection-id and some secret data; MD5 [RFC1321] would be a good
     choice for the hash function.

     The result of F() is no more secure than the secret key.  If an
     attacker is aware of which cryptographic hash function is being used
     by the victim (which we should expect), and the attacker can obtain
     enough material (i.e., ISNs selected by the victim), the attacker may
     simply search the entire secret-key space to find matches.  To
     protect against this, the secret key should be of a reasonable
     length.  Key lengths of 128 bits should be adequate.  The secret key
     can either be a true random number [RFC4086] or some per-host secret.
     A possible mechanism for protecting the secret key would be to change
     it on occasion.  For example, the secret key could be changed
     whenever one of the following events occur:

     o  The system is being bootstrapped (e.g., the secret key could be a
        combination of some secret and the boot time of the machine).

     o  Some predefined/random time has expired.

     o  The secret key has been used sufficiently often that it should be
        regarded as insecure at that point.

     Note that changing the secret would change the ISN space used for
     reincarnated connections, and thus could cause the 4.4BSD heuristics
     to fail; to maintain safety, either dead connection state could be
     kept or a quiet time observed for two maximum segment lifetimes
     before such a change.

     It should be noted that while there have been concerns about the
     security properties of MD5 [RFC6151], the algorithm specified in this
     document simply aims at reducing the chances of an off-path attacker
     guessing the ISN of a new connection, and thus in our threat model it
     is not worth the effort for an attacker to try to learn the secret
     key.  Since MD5 is faster than other "stronger" alternatives, and is
     used in virtually all existing implementations of this algorithm, we
     consider that use of MD5 in the specified algorithm is acceptable.
     However, implementations should consider the trade-offs involved in
     using functions with stronger security properties, and employ them if
     it is deemed appropriate.
-/

/- RFC 9293 §3.4.1, verbatim:

  ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

  where M is the 4 microsecond timer, and F() is a pseudorandom
  function (PRF) of the connection's identifying parameters ("localip,
  localport, remoteip, remoteport") and a secret key ("secretkey")
  (SHLD-1).  F() MUST NOT be computable from the outside (MUST-9), or
-/

/-- RFC 9293 section 3.4.1 and RFC 6528 section 3: in ISN = M + F(), M is
    the timer and F() takes the secret key. `cfgOf secret` is this side's
    configuration for the secret `secret`. The timer is the same for every
    secret. Otherwise a timer origin that subtracts F() could make the wire
    ISN public while F() has the keyed form. -/
def IsnClockIndependent {Secret : Type} (cfgOf : Secret → LocalConfig) : Prop :=
  ∀ secret₁ secret₂, (cfgOf secret₁).isnClock = (cfgOf secret₂).isnClock

/- RFC 9293 §3.4.1, verbatim:

  ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

  where M is the 4 microsecond timer, and F() is a pseudorandom
  function (PRF) of the connection's identifying parameters ("localip,
  localport, remoteip, remoteport") and a secret key ("secretkey")
  (SHLD-1).  F() MUST NOT be computable from the outside (MUST-9), or
  an attacker could still guess at sequence numbers from the ISN used
  for some other connection.  The PRF could be implemented as a
  cryptographic hash of the concatenation of the TCP connection
  parameters and some secret data.  For discussion of the selection of
  a specific hash algorithm and management of the secret key data,
  please see Section 3 of [42].
-/

/- RFC 6528 §3, verbatim:

  3.  Proposed Initial Sequence Number Generation Algorithm

     TCP SHOULD generate its Initial Sequence Numbers with the expression:

        ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

     where M is the 4 microsecond timer, and F() is a pseudorandom
     function (PRF) of the connection-id.  F() MUST NOT be computable from
     the outside, or an attacker could still guess at sequence numbers
     from the ISN used for some other connection.  The PRF could be
     implemented as a cryptographic hash of the concatenation of the
     connection-id and some secret data; MD5 [RFC1321] would be a good
     choice for the hash function.

     The result of F() is no more secure than the secret key.  If an
     attacker is aware of which cryptographic hash function is being used
     by the victim (which we should expect), and the attacker can obtain
     enough material (i.e., ISNs selected by the victim), the attacker may
     simply search the entire secret-key space to find matches.  To
     protect against this, the secret key should be of a reasonable
     length.  Key lengths of 128 bits should be adequate.  The secret key
     can either be a true random number [RFC4086] or some per-host secret.
     A possible mechanism for protecting the secret key would be to change
     it on occasion.  For example, the secret key could be changed
     whenever one of the following events occur:

     o  The system is being bootstrapped (e.g., the secret key could be a
        combination of some secret and the boot time of the machine).

     o  Some predefined/random time has expired.

     o  The secret key has been used sufficiently often that it should be
        regarded as insecure at that point.

     Note that changing the secret would change the ISN space used for
     reincarnated connections, and thus could cause the 4.4BSD heuristics
     to fail; to maintain safety, either dead connection state could be
     kept or a quiet time observed for two maximum segment lifetimes
     before such a change.

     It should be noted that while there have been concerns about the
     security properties of MD5 [RFC6151], the algorithm specified in this
     document simply aims at reducing the chances of an off-path attacker
     guessing the ISN of a new connection, and thus in our threat model it
     is not worth the effort for an attacker to try to learn the secret
     key.  Since MD5 is faster than other "stronger" alternatives, and is
     used in virtually all existing implementations of this algorithm, we
     consider that use of MD5 in the specified algorithm is acceptable.
     However, implementations should consider the trade-offs involved in
     using functions with stronger security properties, and employ them if
     it is deemed appropriate.
-/

/- RFC 6528 §4, verbatim:

  4.  Security Considerations

     Good sequence numbers are not a replacement for cryptographic
     authentication, such as that provided by IPsec [RFC4301] or the TCP
     Authentication Option (TCP-AO) [RFC5925].  At best, they are a
     palliative measure.

     If random numbers are used as the sole source of the secret, they
     MUST be chosen in accordance with the recommendations given in
     [RFC4086].

     A security consideration that should be made about the algorithm
     proposed in this document is that it might allow an attacker to count
     the number of systems behind a Network Address Translator (NAT)
     [RFC3022].  Depending on the ISN generators implemented by each of
     the systems behind the NAT, an attacker might be able to count the
     number of systems behind a NAT by establishing a number of TCP
     connections (using the public address of the NAT) and identifying the
     number of different sequence number "spaces".  [Gont2009] discusses
     how this and other information leakages at NATs could be mitigated.

     An eavesdropper who can observe the initial messages for a connection
     can determine its sequence number state, and may still be able to
     launch sequence number guessing attacks by impersonating that
     connection.  However, such an eavesdropper can also hijack existing
     connections [Joncheray1995], so the incremental threat is not that
     high.  Still, since the offset between a fake connection and a given
     real connection will be more or less constant for the lifetime of the
     secret, it is important to ensure that attackers can never capture

     such packets.  Typical attacks that could disclose them include both
     eavesdropping and the variety of routing attacks discussed in
     [Bellovin1989].

     Off-path attacks against TCP connections require the attacker to
     guess or know the four-tuple (localip, localport, remoteip,
     remoteport) that identifies the target connection.  TCP port number
     randomization [RFC6056] reduces the chances of an attacker of
     guessing such a four-tuple by obfuscating the selection of TCP
     ephemeral ports, therefore contributing to the mitigation of such
     attacks.  [RFC6056] provides advice on the selection of TCP ephemeral
     ports, such that the overall protection of TCP connections against
     off-path attacks is improved.

     [CPNI-TCP] contains a discussion of all the currently known attacks
     that require an attacker to know or be able to guess the TCP sequence
     numbers in use by the target connection.
-/

/- RFC 6528 §3, verbatim:

   where M is the 4 microsecond timer, and F() is a pseudorandom
   function (PRF) of the connection-id.  F() MUST NOT be computable from
   the outside, or an attacker could still guess at sequence numbers
   from the ISN used for some other connection.
-/

/-- RFC 9293 section 3.4.1 (MUST-9) and RFC 6528 section 3: structural keyed
    ISN rule. `cfgOf secret` is this side's configuration for `secret`, and
    `F()` is its `isnOffset`.
    1. The 4-microsecond timer `M` (`isnClock`) does not depend on `secret`
       (`IsnClockIndependent`), so a timer cannot cancel `F()`.
    2. `F()` genuinely depends on `secret` (not fixed in advance across keys).
    3. `F()` genuinely depends on the connection 4-tuple `(net, lp, rp)` (not
       constant across connections for a given key).
    The cryptographic unpredictability property ("F() MUST NOT be computable
    from the outside") is stated separately as the named assumption structure
    `IsnPrfOk` below (never an axiom). Which PRF and which secret are this
    side's choice (RFC 6528 section 3). -/
def IsnKeyedOk {Secret : Type} (cfgOf : Secret → LocalConfig) : Prop :=
  IsnClockIndependent cfgOf ∧
  (∃ s₁ s₂ net lp rp, (cfgOf s₁).isnOffset net lp rp ≠ (cfgOf s₂).isnOffset net lp rp) ∧
  (∃ (s : Secret) (net₁ net₂ : Network) (lp₁ rp₁ lp₂ rp₂ : UInt16),
    (net₁, lp₁, rp₁) ≠ (net₂, lp₂, rp₂) ∧
    (cfgOf s).isnOffset net₁ lp₁ rp₁ ≠ (cfgOf s).isnOffset net₂ lp₂ rp₂)

/-- Named cryptographic assumption for RFC 9293 section 3.4.1 (MUST-9) and
    RFC 6528 section 3 ("F() MUST NOT be computable from the outside, or an
    attacker could still guess at sequence numbers from the ISN used for some
    other connection"): knowing `F()` on one connection-id `(net₁, lp₁, rp₁)`
    does not determine `F()` on any distinct connection-id `(net₂, lp₂, rp₂)`.
    Stated as an explicit `Prop` structure rather than an axiom so concrete
    cipher instantiations (e.g., 20-round ChaCha20) make the cryptographic PRF
    assumption explicit in theorem hypotheses. -/
structure IsnPrfOk {Secret : Type} (cfgOf : Secret → LocalConfig) : Prop where
  unpredictable :
    ∀ s (net₁ net₂ : Network) (lp₁ rp₁ lp₂ rp₂ : UInt16),
      (net₁, lp₁, rp₁) ≠ (net₂, lp₂, rp₂) →
      ∃ s', (cfgOf s').isnOffset net₁ lp₁ rp₁ = (cfgOf s).isnOffset net₁ lp₁ rp₁ ∧
            (cfgOf s').isnOffset net₂ lp₂ rp₂ ≠ (cfgOf s).isnOffset net₂ lp₂ rp₂

/-! ## Values computed from the log -/

/- RFC 7323 §2.4, verbatim:

  1)  The receiver MUST honor, as in window, any segment that would
      have been in window for any <ACK> sent by the receiver.
-/

/-- Unconsumed (ACK field, window in octets) of <ACK>s this side sent: the window
field shifted by the Rcv.Wind.Shift in force, unscaled in a SYN segment
(RFC 7323 §2.2, §2.3). Consumed positions are retired before sequence wrap
(RFC 9293 §3.10.7.4). An <RST> is not an <ACK> here. -/
def sentAcks (a : Agreed) (tr : List Event) : List (UInt32 × Nat) :=
  (withPrefix tr).foldl (fun windows pe =>
    match pe.2 with
    | .sent t =>
      if t.seg.header.flags.ack && !t.seg.header.flags.rst then
        windows.filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
          if t.seg.isSyn then t.seg.header.window.toNat
          else t.seg.header.window.toNat * 2 ^ rcvShiftNow a pe.1)]
      else windows
    | .received r =>
      if (peerSyn pe.1).isSome then windows.filterMap (remainingWindow r.d.rcvNxt)
      else windows
    | _ => windows) []

/- RFC 7323 §4.3, verbatim:

  (1)  The connection state is augmented with two 32-bit slots:

       TS.Recent holds a timestamp to be echoed in TSecr whenever a
       segment is sent, and Last.ACK.sent holds the ACK field from the
       last segment sent.  Last.ACK.sent will equal RCV.NXT except when
       <ACK>s have been delayed.

  (2)  If:

           SEG.TSval >= TS.Recent and SEG.SEQ <= Last.ACK.sent

       then SEG.TSval is copied to TS.Recent; otherwise, it is ignored.

  (3)  When a TSopt is sent, its TSecr field is set to the current
       TS.Recent value.
-/

/-- Last.ACK.sent is the ACK field from the last connection acknowledgment.
A reset reply acknowledges the segment it answers in that segment's sequence
space. -/
def lastAckSentIn (tr : List Event) : Option UInt32 :=
  ((txs tr).filter fun t => t.seg.header.flags.ack && !t.seg.header.flags.rst).getLast?.map
    (·.seg.header.ack)

/-- The RCV.NXT last announced: the ACK field of the last non-<RST> segment
sent with ACK (an <RST> reply's ACK field is SEG.SEQ+SEG.LEN of the segment
it answers, `RstFormOk`, not RCV.NXT). -/
def lastRcvNxtSent (tr : List Event) : Option UInt32 :=
  ((txs tr).filter fun t => t.seg.header.flags.ack && !t.seg.header.flags.rst).getLast?.map
    (·.seg.header.ack)

/- RFC 9293 §3.10.7.4, verbatim:

  +  If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <-
     SEG.ACK.  Any segments on the retransmission queue that
     are thereby entirely acknowledged are removed.  Users
     should receive positive acknowledgments for buffers that
     have been SENT and fully acknowledged (i.e., SEND buffer
     should be returned with "ok" response).  If the ACK is a
     duplicate (SEG.ACK =< SND.UNA), it can be ignored.  If
     the ACK acks something not yet sent (SEG.ACK > SND.NXT),
     then send an ACK, drop the segment, and return.

  +  If SND.UNA =< SEG.ACK =< SND.NXT, the send window should
     be updated.  If (SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ
     and SND.WL2 =< SEG.ACK)), set SND.WND <- SEG.WND, set
     SND.WL1 <- SEG.SEQ, and set SND.WL2 <- SEG.ACK.
-/

/- RFC 9293 §3.10.7.3, verbatim:

  -  If the SYN bit is on and the security/compartment is
     acceptable, then RCV.NXT is set to SEG.SEQ+1, IRS is set to
     SEG.SEQ.  SND.UNA should be advanced to equal SEG.ACK (if there
     is an ACK), and any segments on the retransmission queue that
     are thereby acknowledged should be removed.
-/

/- RFC 9293 §3.10.7.3, verbatim:

  -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

        <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>

  -  and send it.  Set the variables:

        SND.WND <- SEG.WND

        SND.WL1 <- SEG.SEQ

        SND.WL2 <- SEG.ACK
-/

/-- SND.WL2 before the first window update, with the peer's SYN `ps` taken and
our ISS `iss` chosen: ISS on a passive open (RFC 9293 leaves it unset there;
Linux tcp_create_openreq_child sets it to ISS), and the SYN's SEG.ACK when the
peer's SYN arrived in SYN-SENT (§3.10.7.3: "SND.WL2 <- SEG.ACK"). -/
def initialWl2 (ps : Rx) (iss : UInt32) : UInt32 :=
  if ps.d.activeOpen then ps.seg.header.ack else iss

/-- The window update test before any window is set (the peer's SYN `ps`
taken, our ISS `iss` chosen): it reads SND.WL1 = IRS (§3.10.7.3 "SND.WL1 <-
SEG.SEQ"; Linux tcp_create_openreq_child sets snd_wl1 to the peer's ISN) and
SND.WL2 = `initialWl2`; otherwise every segment is newer. -/
def initialNewer (ps : Option Rx) (iss : Option UInt32) (seq ack : UInt32) : Bool :=
  match ps, iss with
  | some ps, some i =>
    lt32 ps.seg.header.seq seq || (ps.seg.header.seq == seq && le32 (initialWl2 ps i) ack)
  | _, _ => true

/-- One log entry's effect on the send variables.

* A sent segment other than an <RST>: the first SYN fixes ISS, with
  SND.UNA = ISS and SND.NXT just past it (§3.10.7.2, §3.10.7.3, §3.10.4);
  after that SND.NXT is just past the furthest sequence number sent. When
  that SYN answers a processed peer <SYN> (passive open, §3.10.7.2), the
  SYN's window (unscaled, RFC 7323 §2.2) counts toward MAX.SND.WND; before
  ISS is fixed a received segment changes nothing.
* A processed segment with ACK (§3.10.7.3 fourth check, §3.10.7.4 fifth
  check): "If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK";
  the window is taken when SND.UNA =< SEG.ACK =< SND.NXT and, once a window
  is set, "SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)"
  (RFC 9293 §3.10.7.4 fifth check); before a window is set (a peer <SYN>
  taken), the same test reads SND.WL1 = IRS and SND.WL2 = `initialWl2` (ISS on
  a passive open, the SYN's SEG.ACK when it arrived in SYN-SENT before our SYN
  was sent), scaled by Snd.Wind.Shift (RFC 7323 §2.3; unscaled on SYN/SYN,ACK, §2.2).
* Simultaneous open (§3.10.7.3 fourth check): a processed initial <SYN>
  without ACK in SYN-SENT sets SND.WND <- SEG.WND (unscaled, RFC 7323 §2.2),
  SND.WL1 <- SEG.SEQ, SND.WL2 <- SEG.ACK.
* MAX.SND.WND is "the largest window that the local sender has ever received
  from its peer (subject to window scaling)" (RFC 9293 §3.10.7.4 fifth check). -/
def sndStep (a : Agreed) (st : SndState) (pe : List Event × Event) : SndState :=
  match pe.2 with
  | .sent t =>
    if t.seg.header.flags.rst || keepAliveForm st t.seg then st
    else
      let e := t.seg.header.seq + UInt32.ofNat t.seg.segLen
      match st.iss with
      | none =>
        if t.seg.isSyn then
          { st with iss := some t.seg.header.seq, nxt := e, una := t.seg.header.seq,
                    maxWnd := max st.maxWnd ((peerSyn pe.1).elim 0 fun r => peerWindow r.seg 0) }
        else st
      | some _ => { st with nxt := if lt32 st.nxt e then e else st.nxt }
  | .received r =>
    if r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome then
      let ak := r.seg.header.ack
      let advances := lt32 st.una ak && le32 ak st.nxt
      let w := peerWindow r.seg (sndShiftNow a pe.1)
      let newer : Bool := (!st.synAcked && advances) || match st.wnd with
        | none => initialNewer (peerSyn pe.1) st.iss r.seg.header.seq ak
        | some (wl1, wl2, _) => lt32 wl1 r.seg.header.seq || (wl1 == r.seg.header.seq && le32 wl2 ak)
      let adopt := le32 st.una ak && le32 ak st.nxt && newer
      { st with
        una := if advances then ak else st.una
        synAcked := st.synAcked || (st.iss == some st.una && advances)
        wnd := if adopt then some (r.seg.header.seq, ak, w) else st.wnd
        effWnd := if adopt then w else if advances then st.effWnd - (ak - st.una).toNat else st.effWnd
        maxWnd := max st.maxWnd w }
    else if r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone then
      let w := peerWindow r.seg 0
      { st with
        wnd := some (r.seg.header.seq, r.seg.header.ack, w)
        effWnd := w
        maxWnd := max st.maxWnd w }
    else st
  | _ => st

/-- The send variables after the log. -/
def sndState (a : Agreed) (tr : List Event) : SndState :=
  (withPrefix tr).foldl (sndStep a) SndState.init

/-- Unbounded count of sent stream data octets cumulatively acknowledged by
the peer (excluding the SYN sequence space octet), safe across 4 GiB wraps. -/
def ackedStreamOffset (a : Agreed) (p : List Event) : Nat :=
  (withPrefix p).foldl (fun acc pe =>
    let before := sndState a pe.1
    let after := sndStep a before pe
    if before.iss.isSome && lt32 before.una after.una then
      let delta := (after.una - before.una).toNat
      let synBytes := if !before.synAcked && after.synAcked then 1 else 0
      acc + (delta - synBytes)
    else acc) 0

/- RFC 7323 §4.1, verbatim:

  RTTM Rule: A TSecr value received in a segment MAY be used to update
             the averaged RTT measurement only if the segment advances
             the left edge of the send window, i.e., SND.UNA is
             increased.
-/

/- RFC 7323 §5.2, verbatim:

  option SHOULD be included in the <RST>.  When an <RST> segment is
  received, it MUST NOT be subjected to the PAWS check by verifying an
  acceptable value in SEG.TSval, and information from the Timestamps
  option MUST NOT be used to update connection state information.
  SEG.TSecr MAY be used to provide stricter <RST> acceptance checks.
-/

/-- RFC 7323 §4.1 RTTM rule: a received TSecr may update the averaged RTT
only when this segment advances SND.UNA. The sample is the current timestamp
clock minus the echoed timestamp, in the same modular clock space. ACK must
be set (§3.2), TSopt must have been negotiated, and the option must be one
actually received with the selected TSval. An RST supplies no sample (§5.2).
The update is optional; `rttSampleTicks` observes whether it actually occurs. -/
def RttmOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  match x.d.rttSampleTicks with
  | none => True
  | some sample =>
    x.d.action = .process ∧ x.seg.header.flags.ack = true ∧
    x.seg.header.flags.rst = false ∧ tsOkNow a (p ++ [.received x]) = true ∧
    lt32 (sndState a p).una (sndState a (p ++ [.received x])).una = true ∧
    ∃ q ∈ x.seg.tsValues, x.d.tsVal = some q.1 ∧
      sample = cfg.tsValue net x.seg.header.dstPort x.seg.header.srcPort x.t - q.2

/- RFC 9293 §3.8.6, verbatim:

  A TCP receiver SHOULD NOT shrink the window, i.e., move the right
  window edge to the left (SHLD-14).  However, a sending TCP peer MUST
  be robust against window shrinking, which may cause the "usable
  window" (see Section 3.8.6.2.1) to become negative (MUST-34).

  If this happens, the sender SHOULD NOT send new data (SHLD-15), but
  SHOULD retransmit normally the old unacknowledged data between
  SND.UNA and SND.UNA+SND.WND (SHLD-16).  The sender MAY also
  retransmit old data beyond SND.UNA+SND.WND (MAY-7), but SHOULD NOT
  time out the connection if data beyond the right window edge is not
  acknowledged (SHLD-17).  If the window shrinks to zero, the TCP
  implementation MUST probe it in the standard way (described below)
  (MUST-35).
-/

/- RFC 9293 §3.8.6.2.1, verbatim:

  The "usable window" is:

     U = SND.UNA + SND.WND - SND.NXT
-/

/-- SND.UNA and SND.WND: the base and size of the send window (RFC 7323
§2.4 rules 3 and 5, "the window announced by the most recent <ACK>", kept
by the update rule of §3.10.7.4). RFC 9293 measures the window from
SND.UNA: §3.8.6 "the old unacknowledged data between SND.UNA and
SND.UNA+SND.WND", §3.8.6.2.1 "U = SND.UNA + SND.WND - SND.NXT". An ACK that
advances SND.UNA without passing the SND.WL1/SND.WL2 test moves the base
and leaves SND.WND. -/
def peerAckWindow (a : Agreed) (tr : List Event) : Option (UInt32 × Nat) :=
  (sndState a tr).wnd.map fun w => ((sndState a tr).una, w.2.2)

/-- Without a transmitted SYN, the sender cannot have acknowledged its SYN. -/
theorem sndState_synAcked_false_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).synAcked = false := by
  have hgen : ∀ (pre rest : List Event) (st : SndState),
      st.iss = none → st.synAcked = false →
      (∀ e ∈ rest, match e with | .sent x => x.seg.isSyn = false | _ => True) →
      ((withPrefixAux pre rest).foldl (sndStep a) st).synAcked = false := by
    intro pre rest
    induction rest generalizing pre with
    | nil => intro st _ hsa _; exact hsa
    | cons e rs ih =>
      intro st hiss hsa hns
      have he := hns e List.mem_cons_self
      have hrs := fun x hx => hns x (List.mem_cons_of_mem _ hx)
      simp only [withPrefixAux, List.foldl_cons]
      cases e with
      | sent x =>
        dsimp only at he
        have hstep : sndStep a st (pre, .sent x) = st := by
          dsimp only [sndStep]; split
          · rfl
          · rw [hiss]; simp [he]
        rw [hstep]; exact ih (pre ++ [.sent x]) st hiss hsa hrs
      | received x =>
        have hstep : sndStep a st (pre, .received x) = st := by
          simp [sndStep, hiss]
        rw [hstep]; exact ih (pre ++ [.received x]) st hiss hsa hrs
      | _ =>
        exact ih _ st hiss hsa hrs
  apply hgen [] p SndState.init rfl rfl
  intro e he
  cases e with
  | sent x =>
    cases hsyn : x.seg.isSyn with
    | false => exact hsyn
    | true =>
      exfalso
      have hmem : x.seg ∈ ourSyns p := by
        unfold ourSyns
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨.sent x, he, rfl⟩, rfl⟩, hsyn⟩
      rw [h] at hmem; cases hmem
  | _ => trivial

/-- The connection is established once the peer's SYN was processed and
our SYN was acknowledged (§3.10.7.3, §3.10.7.4). That event is latched;
comparing current SND.UNA against ISS would fail after half the sequence
space, contrary to RFC 7323's support for wrapped sequence numbers. -/
def established (a : Agreed) (tr : List Event) : Bool :=
  (peerSyn tr).isSome && (sndState a tr).synAcked

/-- Where the connection stands, for the rules of §3.10.7. -/
inductive Phase where
  /-- Nothing sent or processed yet: LISTEN, or before an active OPEN. -/
  | start
  /-- SYN-SENT: this side sent an initial <SYN>; no SYN of the peer
  processed. -/
  | synSent
  /-- SYN-RECEIVED: the peer's SYN processed; this side's SYN not yet
  acknowledged. -/
  | synReceived
  /-- ESTABLISHED and the states after it. -/
  | synchronized
deriving DecidableEq, Repr

/- RFC 9293 §3.3.2, verbatim:

  LISTEN -  represents waiting for a connection request from any remote
     TCP peer and port.

  SYN-SENT -  represents waiting for a matching connection request
     after having sent a connection request.

  SYN-RECEIVED -  represents waiting for a confirming connection
     request acknowledgment after having both received and sent a
     connection request.

  ESTABLISHED -  represents an open connection, data received can be
     delivered to the user.  The normal state for the data transfer
     phase of the connection.

  FIN-WAIT-1 -  represents waiting for a connection termination request
     from the remote TCP peer, or an acknowledgment of the connection
     termination request previously sent.

  FIN-WAIT-2 -  represents waiting for a connection termination request
     from the remote TCP peer.

  CLOSE-WAIT -  represents waiting for a connection termination request
     from the local user.

  CLOSING -  represents waiting for a connection termination request
     acknowledgment from the remote TCP peer.

  LAST-ACK -  represents waiting for an acknowledgment of the
     connection termination request previously sent to the remote TCP
     peer (this termination request sent to the remote TCP peer already
     included an acknowledgment of the termination request sent from
     the remote TCP peer).

  TIME-WAIT -  represents waiting for enough time to pass to be sure
     the remote TCP peer received the acknowledgment of its connection
     termination request and to avoid new connections being impacted by
     delayed segments from previous connections.

  CLOSED -  represents no connection state at all.
-/

/- RFC 9293 §3.10.4, verbatim:

   SYN-RECEIVED STATE

   *  If no SENDs have been issued and there is no pending data to send,
      then form a FIN segment and send it, and enter FIN-WAIT-1 state;
      otherwise, queue for processing after entering ESTABLISHED state.
-/

def phase (a : Agreed) (tr : List Event) : Phase :=
  if established a tr || ((peerSyn tr).isSome && (ourFinSeq tr).isSome) then .synchronized
  else if (peerSyn tr).isSome then .synReceived
  else if (ourSyns tr).isEmpty then .start
  else .synSent

/-- An established connection is synchronized. -/
theorem phase_synchronized_of_established {a : Agreed} {tr : List Event}
    (h : established a tr = true) : phase a tr = .synchronized := by
  unfold phase; simp [h]

/-- Before our FIN, the connection is synchronized exactly when it is established. -/
theorem phase_synchronized_beq_of_no_fin {a : Agreed} {tr : List Event}
    (hf : ourFinSeq tr = none) : (phase a tr == .synchronized) = established a tr := by
  unfold phase
  cases he : established a tr
  · simp only [hf, Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  · rfl

/-- Before our FIN, a connection not established is not synchronized. -/
theorem phase_ne_synchronized_of_no_fin {a : Agreed} {tr : List Event}
    (h : established a tr = false) (hf : ourFinSeq tr = none) : phase a tr ≠ .synchronized := by
  intro hs
  have hb := phase_synchronized_beq_of_no_fin (a := a) hf
  rw [hs, h] at hb
  exact absurd hb (by decide)

/-- Before our FIN, a synchronized connection is established. -/
theorem established_of_phase_synchronized {a : Agreed} {tr : List Event}
    (h : phase a tr = .synchronized) (hf : ourFinSeq tr = none) :
    established a tr = true := by
  rw [← phase_synchronized_beq_of_no_fin hf, h]
  rfl

/-- `synAckStep` moves ISS, SND.NXT, SND.UNA and the acknowledged-SYN latch
as `sndStep` does. -/
theorem synAckStep_agrees (a : Agreed) (st st' : SndState) (pe : List Event × Event)
    (h1 : st.iss = st'.iss) (h2 : st.nxt = st'.nxt) (h3 : st.una = st'.una)
    (h4 : st.synAcked = st'.synAcked) :
    (synAckStep st pe).iss = (sndStep a st' pe).iss ∧
      (synAckStep st pe).nxt = (sndStep a st' pe).nxt ∧
      (synAckStep st pe).una = (sndStep a st' pe).una ∧
      (synAckStep st pe).synAcked = (sndStep a st' pe).synAcked := by
  have hk : ∀ seg, keepAliveForm st seg = keepAliveForm st' seg := by
    intro seg; unfold keepAliveForm; rw [h2, h3, h4]
  obtain ⟨pre, e⟩ := pe
  cases e with
  | sent t =>
    simp only [synAckStep, sndStep, hk]
    by_cases hc : (t.seg.header.flags.rst || keepAliveForm st' t.seg) = true
    · simp only [hc, ↓reduceIte]; exact ⟨h1, h2, h3, h4⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [h1]
      cases hi : st'.iss with
      | none =>
        by_cases hs : t.seg.isSyn = true
        · simp [hs, h4]
        · simp [hs, h1, h2, h3, h4]
      | some _ => simp [h2, h3, h4]
  | received r =>
    simp only [synAckStep, sndStep]
    rw [h1, h2, h3, h4]
    by_cases c1 : (r.d.action == .process && r.seg.header.flags.ack && st'.iss.isSome) = true
    · simp only [c1, ↓reduceIte]; simp
    · simp only [c1, Bool.false_eq_true, ↓reduceIte]
      split <;> exact ⟨h1, h2, h3, h4⟩
  | _ => exact ⟨h1, h2, h3, h4⟩

/-- `ourSynAcked` is the acknowledged-SYN latch of `sndState`, whatever the
agreement. -/
theorem ourSynAcked_eq (a : Agreed) (tr : List Event) :
    ourSynAcked tr = (sndState a tr).synAcked := by
  unfold ourSynAcked sndState
  have hgen : ∀ (l : List (List Event × Event)) (st st' : SndState),
      st.iss = st'.iss → st.nxt = st'.nxt → st.una = st'.una → st.synAcked = st'.synAcked →
      (l.foldl synAckStep st).synAcked = (l.foldl (sndStep a) st').synAcked := by
    intro l
    induction l with
    | nil => intro st st' _ _ _ h4; exact h4
    | cons pe rest ih =>
      intro st st' h1 h2 h3 h4
      obtain ⟨g1, g2, g3, g4⟩ := synAckStep_agrees a st st' pe h1 h2 h3 h4
      exact ih _ _ g1 g2 g3 g4
  exact hgen _ _ _ rfl rfl rfl rfl

/-- On an established log with crossed SYNs the crossed handshake is
completed by a processed ACK of our SYN (RFC 9293 §3.10.7.4). -/
theorem crossingAckSeen_of_established (a : Agreed) {tr : List Event}
    (h : established a tr = true) (hc : crossingSyns tr = true) : crossingAckSeen tr = true := by
  unfold crossingAckSeen
  rw [ourSynAcked_eq a]
  unfold established at h
  unfold crossingSyns at hc
  simp only [Bool.and_eq_true] at h hc ⊢
  refine ⟨?_, h.2⟩
  obtain ⟨s, hs, hsi⟩ := List.any_eq_true.mp hc.1
  unfold ourSyns at hs
  obtain ⟨hs_map, _⟩ := List.mem_filter.mp hs
  obtain ⟨t, ht, hseg⟩ := List.mem_map.mp hs_map
  exact List.any_eq_true.mpr ⟨t, ht, by rw [hseg]; exact hsi⟩

/-- A crossing SYN,ACK is a SYN-RECEIVED notion: on a synchronized log no
SYN,ACK crosses (RFC 9293 §3.10.7.4 fourth check, RFC 5961 §4.2). -/
theorem crossingSynAck_false_of_synchronized (a : Agreed) (p : List Event) (x : Rx)
    (h : phase a p = .synchronized) : crossingSynAck p x = false := by
  have hcase : established a p = true ∨ (ourFinSeq p).isSome = true := by
    unfold phase at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with he | ⟨_, hf⟩
      · exact Or.inl he
      · exact Or.inr hf
    · exfalso
      split at h
      · cases h
      · split at h <;> cases h
  have hg : ((ourFinSeq p).isNone && !ourSynAcked p) = false := by
    rcases hcase with he | hf
    · unfold established at he
      simp only [Bool.and_eq_true] at he
      rw [ourSynAcked_eq a, he.2]; simp
    · cases hq : ourFinSeq p with
      | none => rw [hq] at hf; cases hf
      | some _ => rfl
  unfold crossingSynAck crossingSynAckTests
  split
  · cases hA : (ourFinSeq p).isNone <;> cases hB : ourSynAcked p <;> simp_all
  · rfl

/-- The states §3.10.7.4 covers ("Other States"). -/
def synced (a : Agreed) (tr : List Event) : Bool :=
  match phase a tr with
  | .synReceived | .synchronized => true
  | _ => false

/-- Receive sequence state, including the actual retained out-of-order
positions (RFC 9293 §3.10.7.2–§3.10.7.4; RFC 7323 §5.3 R4–R5).
Positions already consumed never remain in the queue, including across
32-bit wrap. A queued segment is not subjected to PAWS a second time. -/
structure ReceiveState where
  next : UInt32
  queued : List UInt32
  fin : Option UInt32
  finDone : Bool
deriving DecidableEq, Repr

/-- Consume a contiguous prefix of received sequence positions, once each
(RFC 9293 §3.10.7.4 seventh and eighth steps). The finite queue bounds the
number of positions consumed. -/
def consumePositions : Nat → UInt32 → List UInt32 → UInt32
  | 0, n, _ => n
  | fuel + 1, n, qs =>
      if qs.contains n then consumePositions fuel (n + 1) qs else n

/- RFC 7323 §2.4, verbatim:

  1)  The receiver MUST honor, as in window, any segment that would
      have been in window for any <ACK> sent by the receiver.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  Segments are processed in sequence.  Initial tests on
     arrival are used to discard old duplicates, but further
     processing is done in SEG.SEQ order.  If a segment's
     contents straddle the boundary between old and new, only the
     new parts are processed.
-/

/- RFC 9293 §3.10.7.3, verbatim:

      -  If SND.UNA > ISS (our SYN has been ACKed), change the
         connection state to ESTABLISHED, form an ACK segment

            <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

      -  and send it.  Data or controls that were queued for
         transmission MAY be included.  Some TCP implementations
         suppress sending this segment when the received segment
         contains data that will anyways generate an acknowledgment in
         the later processing steps, saving this extra acknowledgment of
         the SYN from being sent.  If there are other controls or text
         in the segment, then continue processing at the sixth step
         under Section 3.10.7.4 where the URG bit is checked; otherwise,
         return.
-/

/-- Trim sequence positions to the current receive window or the still
unconsumed part of an earlier advertised window (RFC 9293 §3.10.7.4 first
step; RFC 7323 §2.4 rule 1). When `(peerSyn p).isNone` and we already sent a
SYN (SYN-SENT receiving a SYN,ACK with data/FIN, RFC 9293 §3.10.7.3), trim
positions past `SEG.SEQ + 1` to the unscaled window offered on our SYN
(RFC 7323 §2.2). -/
def receivePositions (a : Agreed) (p : List Event) (r : Rx) : List UInt32 :=
  ((List.range r.seg.segLen).map (fun i => r.seg.header.seq + UInt32.ofNat i)).filter
    fun y =>
      if (peerSyn p).isNone then
        y != r.seg.header.seq &&
          match (ourSyns p).getLast? with
          | some syn => inRange32 (r.seg.header.seq + 1) syn.header.window.toNat y
          | none => true
      else le32 r.d.rcvNxt y &&
        (inRange32 r.d.rcvNxt r.d.rcvWnd y ||
          (sentAcks a p).any (fun w => inRange32 w.1 w.2 y))

/- RFC 9293 §3.10.7.4, verbatim:

  Seventh, process the segment text:

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

     o  Once in the ESTABLISHED state, it is possible to deliver
        segment data to user RECEIVE buffers.  Data from segments
        can be moved into buffers until either the buffer is full or
        the segment is empty.  If the segment empties and carries a
        PUSH flag, then the user is informed, when the buffer is
        returned, that a PUSH has been received.

     o  When the TCP endpoint takes responsibility for delivering
        the data to the user, it must also acknowledge the receipt
        of the data.

     o  Once the TCP endpoint takes responsibility for the data, it
        advances RCV.NXT over the data accepted, and adjusts RCV.WND
        as appropriate to the current buffer availability.  The
        total of RCV.NXT and RCV.WND should not be reduced.

     o  A TCP implementation MAY send an ACK segment acknowledging
        RCV.NXT when a valid segment arrives that is in the window
        but not at the left window edge (MAY-13).

     o  Please note the window management suggestions in
        Section 3.8.

     o  Send an acknowledgment of the form:

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

     o  This acknowledgment should be piggybacked on a segment being
        transmitted if possible without incurring undue delay.

  -  CLOSE-WAIT STATE

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  This should not occur since a FIN has been received from the
        remote side.  Ignore the segment text.
-/

/- RFC 9293 §3.10.4, verbatim (CLOSE call, SYN-RECEIVED STATE):

  *  If no SENDs have been issued and there is no pending data to send,
     then form a FIN segment and send it, and enter FIN-WAIT-1 state;

RFC 9293 §3.10.7.4, verbatim (fifth check, FIN-WAIT-1 STATE):

  +  In addition to the processing for the ESTABLISHED state, if
     the FIN segment is now acknowledged, then enter FIN-WAIT-2
     and continue processing in that state.
-/

/- RFC 9293 §3.10.7.4, fifth check, ESTABLISHED: "If the ACK is a
duplicate (SEG.ACK =< SND.UNA), it can be ignored."
The seventh check processes the text in FIN-WAIT-1. The eighth check takes
the FIN and enters TIME-WAIT if our FIN has been acknowledged, or CLOSING
otherwise.
-/

/-- The receive state before optional out-of-order discarding. Data on a
passive SYN remains queued until the handshake completes; in-order data
and FIN advance RCV.NXT exactly (RFC 9293 §3.10.7.2–§3.10.7.4).
RCV.NXT moves once the connection is established after this arrival, or
when the arrival finds FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED (the
peer's SYN processed and our FIN sent, as `phase` reads it): there an ACK
of SEG.ACK = SND.UNA = ISS is a duplicate that is ignored, and the text and
FIN are processed (§3.10.4, §3.10.7.4 fifth, seventh and eighth checks).
After FIN, subsequent text cannot extend the stream (§3.10.7.4 seventh
step). An out-of-order FIN that the receiver discards leaves the previous
FIN and the eligible queued data in place. -/
def receiveArrival (a : Agreed) (p : List Event) (st : Option ReceiveState)
    (r : Rx) : Option ReceiveState :=
  if !r.taken then st
  else
    let old := st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
    if old.finDone then some old
    else
      let added := receivePositions a p r
      let finPosition := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
      let offersFin := r.seg.header.flags.fin && added.contains finPosition
      let candidate :=
        if offersFin then
          match old.fin with
          | some f => some (if lt32 finPosition f then finPosition else f)
          | none => some finPosition
        else old.fin
      let eligible (fin : Option UInt32) (positions : List UInt32) :=
        (old.queued ++ positions).filter fun y =>
          le32 old.next y && (match fin with | none => true | some f => le32 y f)
      let qs := eligible candidate added
      let ready := established a (p ++ [.received r]) ||
        ((peerSyn p).isSome && (ourFinSeq p).isSome)
      let next := if ready then consumePositions qs.length old.next qs else old.next
      let finDone := candidate.any (fun f => lt32 f next)
      let discard := offersFin && (candidate != old.fin) && !finDone &&
        !r.d.queued.contains finPosition
      let queue := if discard then (eligible old.fin (added.filter (· != finPosition))).filter (le32 next)
        else qs.filter (le32 next)
      let fin := if discard then old.fin.filter (le32 next) else candidate
      some { next := next, queued := queue, fin := fin, finDone := finDone }

/-- One event updates receive state. Only the explicitly retained positions
survive an arrival; a send's SACK queue records any intervening discard
(RFC 2018 §8). `ReceiveQueueOk` and `SendRules` constrain these choices. -/
def receiveStep (a : Agreed) (st : Option ReceiveState) (pe : List Event × Event) :
    Option ReceiveState :=
  match pe.2 with
  | .received r => (receiveArrival a pe.1 st r).map fun q =>
      { q with queued := r.d.queued,
               fin := q.fin.filter (fun f => q.finDone || r.d.queued.contains f) }
  | .sent t => st.map fun q =>
      { q with queued := q.queued.filter (fun y => t.loc.held y || q.fin == some y) }
  | _ => st

/-- RCV.NXT and retained receive data obtained from the actual event prefix
(RFC 9293 §3.10.7.4; RFC 7323 §5.3). -/
def receiveState (a : Agreed) (p : List Event) : Option ReceiveState :=
  (withPrefix p).foldl (receiveStep a) none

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

/-- Queue choices cannot invent bytes, retain consumed positions, or undo
the mandatory in-order advance (RFC 9293 §3.10.7.4; RFC 2018 §8). -/
def ReceiveQueueOk (a : Agreed) (p : List Event) (r : Rx) : Prop :=
  match receiveArrival a p (receiveState a p) r with
  | none => r.d.queued = []
  | some q => ∀ y ∈ r.d.queued, y ∈ q.queued

/-- The sequence number of the peer's FIN, once a segment carrying it was
taken. -/
def peerFinSeq (a : Agreed) (tr : List Event) : Option UInt32 :=
  (receiveState a tr).bind fun q => if q.finDone then q.fin else none

/-- A sent segment acknowledges the FIN at `fs`. -/
def acksFin (fs : UInt32) (t : Tx) : Bool :=
  t.seg.header.flags.ack && !t.seg.header.flags.rst && lt32 fs t.seg.header.ack

/-- The peer's FIN was taken and acknowledged ("advance RCV.NXT over the FIN,
and send an acknowledgment for the FIN", §3.10.7.4 eighth check). -/
def peerFinDone (a : Agreed) (tr : List Event) : Bool :=
  match peerFinSeq a tr with
  | some fs => (txs tr).any (acksFin fs)
  | none => false

/-- This side's FIN is acknowledged (SND.UNA past it). -/
def ourFinAcked (a : Agreed) (tr : List Event) : Bool :=
  match ourFinSeq tr with
  | some fs => lt32 fs (sndState a tr).una
  | none => false

/- RFC 9293 §3.10.4, verbatim:

   ESTABLISHED STATE

   *  Queue this until all preceding SENDs have been segmentized, then
      form a FIN segment and send it.  In any case, enter FIN-WAIT-1
      state.
-/

/-- This side closed first: it called CLOSE (`.closeRequested`) or sent FIN
before consuming the peer's FIN (RFC 9293 §3.10.4: "In any case, enter
FIN-WAIT-1 state"; §3.10.7.4 eighth step: peer FIN in FIN-WAIT-1 enters
CLOSING or TIME-WAIT). -/
def activeClose (a : Agreed) (tr : List Event) : Bool :=
  match (withPrefix tr).find? (fun pe =>
      match pe.2 with
      | .closeRequested _ => true
      | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
      | _ => false) with
  | some pe => (peerFinSeq a pe.1).isNone
  | none => false

/-- FIN-WAIT-2 starts when the peer acknowledges this side's active close
and we are still waiting for the peer's FIN (§3.10.7.4 fifth check). -/
def finWait2 (a : Agreed) (tr : List Event) : Bool :=
  activeClose a tr && ourFinAcked a tr && (peerFinSeq a tr).isNone

/- RFC 9293 §3.3.2, verbatim:

  TIME-WAIT -  represents waiting for enough time to pass to be sure
     the remote TCP peer received the acknowledgment of its connection
     termination request and to avoid new connections being impacted by
     delayed segments from previous connections.
-/

/-- TIME-WAIT: closed first, this side's FIN acknowledged, the peer's FIN
taken (§3.10.7.4 fifth and eighth checks). -/
def timeWait (a : Agreed) (tr : List Event) : Bool :=
  activeClose a tr && ourFinAcked a tr && (peerFinSeq a tr).isSome

/- RFC 9293 §3.3.2, verbatim:

  CLOSING -  represents waiting for a connection termination request
     acknowledgment from the remote TCP peer.
-/

/-- CLOSING: closed first, the peer's FIN taken, this side's FIN not yet
acknowledged. -/
def closing (a : Agreed) (tr : List Event) : Bool :=
  activeClose a tr && (peerFinSeq a tr).isSome && !ourFinAcked a tr

/- RFC 9293 §3.3.2, verbatim:

  LAST-ACK -  represents waiting for an acknowledgment of the
     connection termination request previously sent to the remote TCP
     peer (this termination request sent to the remote TCP peer already
     included an acknowledgment of the termination request sent from
     the remote TCP peer).
-/

/-- LAST-ACK: the peer's FIN taken first, then this side's FIN sent. -/
def lastAck (a : Agreed) (tr : List Event) : Bool :=
  !activeClose a tr && (ourFinSeq tr).isSome && (peerFinSeq a tr).isSome

/- RFC 9293 §3.10.7.4, verbatim:

     +  The only thing that can arrive in this state is an
        acknowledgment of our FIN.  If our FIN is now
        acknowledged, delete the TCB, enter the CLOSED state, and
        return.

  o  TIME-WAIT STATE

     +  The only thing that can arrive in this state is a
        retransmission of the remote FIN.  Acknowledge it, and
        restart the 2 MSL timeout.
-/

/-- A segment arriving in TIME-WAIT, after the log `p`, restarts the 2 MSL
timer (§3.10.7.4).

* Eighth check: a FIN that is processed, "Remain in the TIME-WAIT state.
  Restart the 2 MSL time-wait timeout."
* Fifth check: "The only thing that can arrive in this state is a
  retransmission of the remote FIN. Acknowledge it, and restart the 2 MSL
  timeout." The retransmission carries the FIN already taken, at the same
  sequence number, so it lies before RCV.NXT and the first check answers it
  with an ACK (`RxAction.replyAck`); that ACK is the acknowledgment, and
  the timer restarts. A segment PAWS rejects (RFC 7323 §5.3 R1) is an old
  duplicate, not the peer's retransmission, and a SYN is answered by the
  fourth check. -/
def restartsTimeWait (a : Agreed) (p : List Event) (r : Rx) : Bool :=
  r.seg.header.flags.fin && !r.seg.header.flags.rst &&
  (r.d.action == .process ||
    (r.d.action == .replyAck && !r.seg.header.flags.syn && r.d.verdict != .rejectSendAck &&
      peerFinSeq a p == some (finSeqOf r.seg)))

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
-/

/-- When the time-wait timer was last started: on entering TIME-WAIT, and
again on each arriving FIN, the retransmission of the peer's FIN included
(`restartsTimeWait`). -/
def twAnchor (a : Agreed) (tr : List Event) : Nat :=
  (withPrefix tr).foldl (fun acc pe =>
    if timeWait a (pe.1 ++ [pe.2]) then
      if !timeWait a pe.1 then pe.2.time
      else
        match pe.2 with
        | .received r => if restartsTimeWait a pe.1 r then r.t else acc
        | _ => acc
    else acc) 0

/-- An outstanding byte and its transmission history. Removing acknowledged
positions distinguishes later sequence cycles (RFC 9293 §3.4;
RFC 7323 §2.4 rules 3–5). -/
structure SentOctet where
  seq : UInt32
  value : UInt8
  count : Nat
  originalInWindow : Bool
  /-- End of the segment retaining this byte. A partial ACK does not
  require repackaging the retransmission queue (RFC 9293 §3.8). -/
  keepUntil : UInt32

/- RFC 2018 §8, verbatim:

  Since the data receiver may later discard data reported in a SACK
  option, the sender MUST NOT discard data before it is acknowledged by
  the Acknowledgment Number field in the TCP header.
-/

/-- Outstanding data, updated from sends and advancing ACKs. The original
window test covers the whole segment (RFC 7323 §2.4 rule 4). -/
def sentOctets (a : Agreed) (tr : List Event) : List SentOctet :=
  (withPrefix tr).foldl (fun held pe =>
    match pe.2 with
    | .sent t =>
      if t.seg.header.flags.rst || keepAliveForm (sndState a pe.1) t.seg then held else
      let inside := match peerAckWindow a pe.1 with
        | none => false
        | some (ak, w) => (List.range t.seg.data.length).all
            (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))
      (List.range t.seg.data.length).foldl (fun hs i =>
        let y := t.seg.firstDataSeq + UInt32.ofNat i
        let e := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
        if hs.any (fun h => h.seq == y) then
          hs.map (fun h => if h.seq == y then
            { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e then e else h.keepUntil }
            else h)
        else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                      count := 1, originalInWindow := inside, keepUntil := e }]) held
    | .received _ =>
      let before := sndState a pe.1
      let after := sndState a (pe.1 ++ [pe.2])
      if lt32 before.una after.una then
        held.filter (fun h => !le32 h.keepUntil after.una)
      else held
    | _ => held) []

/-- An outstanding occurrence, excluding earlier sequence cycles
(RFC 7323 §2.4). -/
def sentBefore (a : Agreed) (tr : List Event) (y : UInt32) : Bool :=
  (sentOctets a tr).any (fun h => h.seq == y)

/-- Transmission count for the outstanding occurrence (RFC 7323 §2.4). -/
def sendCount (a : Agreed) (tr : List Event) (y : UInt32) : Nat :=
  ((sentOctets a tr).find? (fun h => h.seq == y)).map (·.count) |>.getD 0

/- RFC 7323 §2.4, verbatim:

  4)  On first retransmission, or if the sequence number is out of
      window by less than 2^Rcv.Wind.Shift, then do normal
      retransmission(s) without regard to the receiver window as long
      as the original segment was in window when it was sent.
-/

/-- The original segment was wholly in window (RFC 7323 §2.4 rule 4). -/
def OrigInWindow (a : Agreed) (tr : List Event) (y : UInt32) : Prop :=
  ∃ h ∈ sentOctets a tr, h.seq = y ∧ h.originalInWindow = true

/- RFC 7323 §2.4, verbatim:

  3)  The initial transmission MUST be within the window announced by
      the most recent <ACK>.
-/

/- RFC 3168 §6.1.5, verbatim:

  This document specifies ECN-capable TCP implementations MUST NOT set
  either ECT codepoint (ECT(0) or ECT(1)) in the IP header for
  retransmitted data packets, and that the TCP data receiver SHOULD
  ignore the ECN field on arriving data packets that are outside of the
  receiver's current window.  This is for greater security against
  denial-of-service attacks, as well as for robustness of the ECN
  congestion indication with packets that are dropped later in the
  network.

  First, we note that if the TCP sender were to set an ECT codepoint on
  a retransmitted packet, then if an unnecessarily-retransmitted packet
  was later dropped in the network, the end nodes would never receive
  the indication of congestion from the router setting the CE
  codepoint.  Thus, setting an ECT codepoint on retransmitted data
  packets is not consistent with the robust delivery of the congestion
  indication even for packets that are later dropped in the network.

  In addition, an attacker capable of spoofing the IP source address of
  the TCP sender could send data packets with arbitrary sequence
  numbers, with the CE codepoint set in the IP header.  On receiving
  this spoofed data packet, the TCP data receiver would determine that
  the data does not lie in the current receive window, and return a
  duplicate acknowledgement.  We define an out-of-window packet at the
  TCP data receiver as a data packet that lies outside the receiver's
  current window.  On receiving an out-of-window packet, the TCP data
  receiver has to decide whether or not to treat the CE codepoint in
  the packet header as a valid indication of congestion, and therefore
  whether to return ECN-Echo indications to the TCP data sender.  If
  the TCP data receiver ignored the CE codepoint in an out-of-window
  packet, then the TCP data sender would not receive this possibly-
  legitimate indication of congestion from the network, resulting in a
  violation of end-to-end congestion control.  On the other hand, if
  the TCP data receiver honors the CE indication in the out-of-window
  packet, and reports the indication of congestion to the TCP data
  sender, then the malicious node that created the spoofed, out-of-
  window packet has successfully "attacked" the TCP connection by
  forcing the data sender to unnecessarily reduce (halve) its
  congestion window.  To prevent such a denial-of-service attack, we
  specify that a legitimate TCP data sender MUST NOT set an ECT
  codepoint on retransmitted data packets, and that the TCP data
  receiver SHOULD ignore the CE codepoint on out-of-window packets.

  One drawback of not setting ECT(0) or ECT(1) on retransmitted packets
  is that it denies ECN protection for retransmitted packets.  However,
-/

/-- An initial transmission in the current sequence cycle
(RFC 7323 §2.4 rule 3; RFC 3168 §6.1.2). -/
def newData (a : Agreed) (tr : List Event) (s : Segment) : Bool :=
  !s.header.flags.rst && !keepAliveForm (sndState a tr) s &&
  (List.range s.data.length).any fun i => !sentBefore a tr (s.firstDataSeq + UInt32.ofNat i)

/- RFC 9293 §3.8.6.1, verbatim:

  The sending TCP peer must regularly transmit at least one octet of
  new data (if available), or retransmit to the receiving TCP peer even
  if the send window is zero, in order to "probe" the window.  This
  retransmission is essential to guarantee that when either TCP peer
  has a zero window the reopening of the window will be reliably
  reported to the other.  This is referred to as Zero-Window Probing
  (ZWP) in other documents.

  Probing of zero (offered) windows MUST be supported (MUST-36).
-/

/- RFC 3168 §6.1.6, verbatim:

  When the TCP data receiver advertises a zero window, the TCP data
  sender sends window probes to determine if the receiver's window has
  increased.  Window probe packets do not contain any user data except
  for the sequence number, which is a byte.  If a window probe packet
  is dropped in the network, this loss is not detected by the receiver.
  Therefore, the TCP data sender MUST NOT set either an ECT codepoint
  or the CWR bit on window probe packets.
-/

/-- The engine's effective send window: SND.UNA and the distance to the
last adopted right edge (`SndState.effWnd`), zero once SND.UNA reaches or
passes that edge. A window update sets the width to SND.WND, so before our
SYN is acknowledged the peer's unscaled SYN window starts at SND.UNA; an ACK
that moves SND.UNA without an update takes the octets acknowledged off the
width, saturating at 0. The width is kept step by step, not recomputed as
SND.WL2 + SND.WND - SND.UNA in sequence space: stale ACKs can move SND.UNA
any distance past the retained edge, and past half the sequence space the
modular comparison would call that edge ahead again. None before a window
has been adopted. The literal window remains `peerAckWindow`, and the
historical bound `maxOfferedEdge`. -/
def effectiveWindow (a : Agreed) (tr : List Event) : Option (UInt32 × Nat) :=
  let st := sndState a tr
  st.wnd.map fun _ => (st.una, st.effWnd)

/-- A window probe (RFC 9293 §3.8.6.1, RFC 3168 §6.1.6): data sent while the
send window is zero. The window is the effective one (`effectiveWindow`),
the window the sender may use: an ACK that advances SND.UNA without a
window update closes it as the ACKed octets come off it, while the literal
SND.WND (`peerAckWindow`) is unchanged. §3.8.6.1 probes a zero send
window, which the sender cannot use for new data; §6.1.6 keeps ECT and CWR
off those probes. -/
def isProbe (a : Agreed) (tr : List Event) (s : Segment) : Bool :=
  !s.data.isEmpty &&
  match effectiveWindow a tr with
  | some (_, w) => w == 0
  | none => false

/- RFC 9293 §3.1, verbatim:

  Acknowledgment Number:  32 bits

    If the ACK control bit is set, this field contains the value of the
    next sequence number the sender of the segment is expecting to
    receive.  Once a connection is established, this is always sent.
-/

/-- The ACK field and receive decisions carry the actual next expected
sequence position, not an arbitrary covered prefix (RFC 9293 §3.1,
§3.10.7.4; RFC 7323 §4.3, §5.3). -/
def RcvNxtOk (a : Agreed) (tr : List Event) (n : UInt32) : Prop :=
  match receiveState a tr with
  | none => True
  | some q => n = q.next

/-- The segment that triggered the next ACK, for the SACK and D-SACK rules:
the newest segment received when the receiver took it (recording both the
accepted data span, in the window and before a FIN kept before the arrival,
for a segment that does not reach RCV.NXT up to its first octet the arrival
did not retain, and the untrimmed raw span), or an out-of-window
non-RST non-SYN data segment answered with `.replyAck` or processed on a
zero window (for RFC 2883 §4 below-cumulative-ACK D-SACK blocks), along with
pre-arrival `RCV.NXT` and whether an ACK was already sent after that arrival. -/
def sackTrigger (a : Agreed) (tr : List Event) : Option AckTrigger :=
  match (withPrefix tr).filterMap (fun pe => pe.2.rx?.map (pe.1, ·)) |>.getLast? with
  | some (p, r) =>
    let acked := (tr.drop (p.length + 1)).any fun e => match e with
      | .sent t => t.seg.header.flags.ack && !t.seg.header.flags.rst
      | _ => false
    if r.taken then
      let keptFin := (receiveState a p).bind (·.fin)
      let advanced := inRange32 r.seg.firstDataSeq r.seg.data.length r.d.rcvNxt
      let qs := ((receivePositions a p r).filter
        (fun y => inRange32 r.seg.firstDataSeq r.seg.data.length y &&
          match keptFin with
          | some f => lt32 y f
          | none => true)).takeWhile
        (fun y => advanced || r.d.queued.contains y)
      some { firstSeq := qs.headD r.seg.firstDataSeq, len := qs.length,
             advancedAck := advanced,
             rawFirstSeq := r.seg.firstDataSeq, rawLen := r.seg.data.length, taken := true,
             priorRcvNxt := r.d.rcvNxt, alreadyAcked := acked }
    else if r.d.verdict == .outsideWindow &&
        (r.d.action == .replyAck || r.d.action == .process) &&
        !r.seg.header.flags.rst && !r.seg.header.flags.syn && 0 < r.seg.data.length then
      some { firstSeq := r.seg.firstDataSeq, len := 0, advancedAck := true,
             rawFirstSeq := r.seg.firstDataSeq, rawLen := r.seg.data.length, taken := false,
             priorRcvNxt := r.d.rcvNxt, alreadyAcked := acked }
    else none
  | none => none

/-- Whether octet `y` was already queued above RCV.NXT before the most recent
received segment arrived (used by `DsackBlockOk` to verify that above-ACK
D-SACK blocks report genuinely duplicate data, RFC 2883 §4). -/
def sackPriorQueued (a : Agreed) (tr : List Event) (y : UInt32) : Bool :=
  match (withPrefix tr).filterMap (fun pe => pe.2.rx?.map (pe.1, ·)) |>.getLast? with
  | some (p, _) =>
    match receiveState a p with
    | some q => decide (y ∈ q.queued) && decide (q.fin ≠ some y)
    | none => false
  | none => false

/-- The TSvals of the last segment received (for an <RST> sent in reply,
RFC 7323 §5.2). -/
def lastRxTsVals (tr : List Event) : List UInt32 :=
  match (rxs tr).getLast? with
  | some r => r.seg.tsValues.map (·.1)
  | none => []

/-! ### The timestamp state over the log -/

/- RFC 7323 §5.2, verbatim:

  TSval timestamps sent on <SYN> and <SYN,ACK> segments are used to
  initialize PAWS.  PAWS protects against old duplicate non-<SYN>
  segments and duplicate <SYN> segments received while there is a
  synchronized connection.  Duplicate <SYN> and <SYN,ACK> segments
  received when there is no connection will be discarded by the normal
  3-way handshake and sequence number checks of TCP.
-/

/-- TS.Recent at the end of the handshake (RFC 7323 §5.2: "TSval timestamps
sent on <SYN> and <SYN,ACK> segments are used to initialize PAWS"; RFC 7323
section D: on the peer's <SYN> or <SYN,ACK> save SEG.TSval in "the variable
TS.Recent" (RFC 7323 section D), and "Last.ACK.sent is set to RCV.NXT"
(RFC 7323 section D), which is SEG.SEQ+1). -/
def tsInitFrom (x : Rx) : Option TsConn :=
  x.d.tsVal.map fun v =>
    { st := { tsRecent := v, tsRecentValid := true, lastAckSent := x.seg.header.seq + 1 },
      lastSegmentMs := x.t, lastRecordMs := x.t }

/- RFC 7323 §5.3, verbatim:

  5.3.  Basic PAWS Algorithm

     If the PAWS algorithm is used, the following processing MUST be
     performed on all incoming segments for a synchronized connection.
     Also, PAWS processing MUST take precedence over the regular TCP
     acceptability check (Section 3.3 in [RFC0793]), which is performed
     after verification of the received Timestamps option:

     R1)  If there is a Timestamps option in the arriving segment,
          SEG.TSval < TS.Recent, TS.Recent is valid (see later
          discussion), and if the RST bit is not set, then treat the
          arriving segment as not acceptable:

             Send an acknowledgment in reply as specified in Section 3.9
             of [RFC0793], page 69, and drop the segment.

             Note: it is necessary to send an <ACK> segment in order to
             retain TCP's mechanisms for detecting and recovering from
             half-open connections.  For an example, see Figure 10 of
             [RFC0793].

     R2)  If the segment is outside the window, reject it (normal TCP
          processing).

     R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
          SEG.SEQ <= Last.ACK.sent (see Section 4.3), then record its
          timestamp in TS.Recent.

     R4)  If an arriving segment is in sequence (i.e., at the left window
          edge), then accept it normally.

     R5)  Otherwise, treat the segment as a normal in-window,
          out-of-sequence TCP segment (e.g., queue it for later delivery
          to the user).

     Steps R2, R4, and R5 are the normal TCP processing steps specified by
     [RFC0793].

     It is important to note that the timestamp MUST be checked only when
     a segment first arrives at the receiver, regardless of whether it is
     in sequence or it must be queued for later delivery.

     Consider the following example.

        Suppose the segment sequence: A.1, B.1, C.1, ..., Z.1 has been
        sent, where the letter indicates the sequence number and the digit
        represents the timestamp.  Suppose also that segment B.1 has been
        lost.  The timestamp in TS.Recent is 1 (from A.1), so C.1, ...,
        Z.1 are considered acceptable and are queued.  When B is
        retransmitted as segment B.2 (using the latest timestamp), it
        fills the hole and causes all the segments through Z to be
        acknowledged and passed to the user.  The timestamps of the queued
        segments are *not* inspected again at this time, since they have
        already been accepted.  When B.2 is accepted, TS.Recent is set to
        2.

     This rule allows reasonable performance under loss.  A full window of
     data is in transit at all times, and after a loss a full window less
     one segment will show up out of sequence to be queued at the receiver
     (e.g., up to ~2^30 bytes of data); the Timestamps option must not
     result in discarding this data.

     In certain unlikely circumstances, the algorithm of rules R1-R5 could
     lead to discarding some segments unnecessarily, as shown in the
     following example:

        Suppose again that segments: A.1, B.1, C.1, ..., Z.1 have been
        sent in sequence and that segment B.1 has been lost.  Furthermore,
        suppose delivery of some of C.1, ... Z.1 is delayed until *after*
        the retransmission B.2 arrives at the receiver.  These delayed
        segments will be discarded unnecessarily when they do arrive,
        since their timestamps are now out of date.

     This case is very unlikely to occur.  If the retransmission was
     triggered by a timeout, some of the segments C.1, ... Z.1 must have
     been delayed longer than the RTO time.  This is presumably an
     unlikely event, or there would be many spurious timeouts and
     retransmissions.  If B's retransmission was triggered by the "Fast
     Retransmit" algorithm, i.e., by duplicate <ACK>s, then the queued
     segments that caused these <ACK>s must have been received already.

     Even if a segment were delayed past the RTO, the Fast Retransmit
     mechanism [Jacobson90c] will cause the delayed segments to be
     retransmitted at the same time as B.2, avoiding an extra RTT and,
     therefore, causing a very small performance penalty.

     We know of no case with a significant probability of occurrence in
     which timestamps will cause performance degradation by unnecessarily
     discarding segments.
-/

/- RFC 5961 §4.2, verbatim:

  After sending the acknowledgment, TCP MUST drop the unacceptable
  segment and stop processing further.
-/

/- RFC 5961 §5.2, verbatim:

  All incoming segments whose ACK value doesn't satisfy the
  above condition MUST be discarded and an ACK sent back.
-/

/-- What an arriving segment does to the timestamp state `c` after the log
`p`, and the verdict.

* Before the peer's SYN segment: that SYN segment, when processed,
  initializes TS.Recent and is accepted; anything else is not in window (the
  rules of RFC 9293 §3.10.7.2 and §3.10.7.3, `ActionOk`, handle it).
* On a connection that negotiated TSopt: invalidation if PAWS is used
  (§5.5), then PAWS (§5.3, rules R1-R3). If local PAWS is disabled, the
  regular window verdict is used without rejecting an older timestamp;
  the §4.3 echo update still requires an eligible, nondecreasing TSval.
  Per RFC 5961 §§4.2, 5.2 and RFC 9293 §3.10.7.4 fifth check, segments that
  are dropped or challenged before processing (`x.d.action != .process`,
  SYN, or missing ACK) do not update `TS.Recent` or `lastRecordMs`.
  The time of the last recording is retained for the 24-day rule.
* Otherwise (TSopt not negotiated, so TSopts are ignored, §3.2): the
  acceptability verdict; a handshake SYN may still initialize TS.Recent. -/
def rxEffect (a : Agreed) (c : Option TsConn) (p : List Event) (x : Rx) :
    PawsVerdict × Option TsConn :=
  let tick (c : TsConn) : TsConn := { c with lastSegmentMs := x.t }
  let byWindow : PawsVerdict := if x.d.inWindow then .accept else .outsideWindow
  if (peerSyn p).isNone then
    if x.seg.isSyn && x.d.action == .process then (.accept, tsInitFrom x)
    else (.outsideWindow, c.map tick)
  else
    match c with
    | none =>
      (byWindow, if tsOkNow a (p ++ [.received x]) && isHandshakeSyn p x &&
        (x.d.action == .process || crossingSynAck p x) && !x.seg.header.flags.rst
        then tsInitFrom x else none)
    | some c =>
      if tsOkNow a p then
        let st1 := if x.d.invalidate then { c.st with tsRecentValid := false } else c.st
        let pr := paws st1 x.seg x.d.tsVal x.d.inWindow
        let record :=
          x.d.action == .process && !x.seg.header.flags.syn && x.seg.header.flags.ack &&
          pawsRecords st1 x.seg x.d.tsVal x.d.inWindow
        ((if a.pawsEnabled then pr.1 else byWindow),
         some { st := if record then pr.2 else st1,
                lastSegmentMs := x.t,
                lastRecordMs := if record then x.t else c.lastRecordMs })
      else (byWindow, some (tick c))

/-- A sent segment records its time. An ACK of the connection's receive
sequence advances Last.ACK.sent (RFC 7323 §4.3). -/
def tsAfterSend (c : TsConn) (x : Tx) : TsConn :=
  { c with
    st := if x.seg.header.flags.ack && !x.seg.header.flags.rst then
      { c.st with lastAckSent := x.seg.header.ack }
    else c.st
    lastSegmentMs := x.t }

theorem tsAfterSend_rst (c : TsConn) (x : Tx) (reset : x.seg.header.flags.rst = true) :
    tsAfterSend c x = { c with lastSegmentMs := x.t } := by
  simp [tsAfterSend, reset]

def tsStep (a : Agreed) (c : Option TsConn) (pe : List Event × Event) : Option TsConn :=
  match pe.2 with
  | .sent x => c.map fun c => tsAfterSend c x
  | .received x => (rxEffect a c pe.1 x).2
  | _ => c

/-- The timestamp state after the log: TS.Recent is set only from TSvals of
segments that actually arrived, by the handshake and by R3. -/
def tsState (a : Agreed) (tr : List Event) : Option TsConn :=
  (withPrefix tr).foldl (tsStep a) none

/- RFC 7323 §5.5, verbatim:

  5.5.  Outdated Timestamps

     If a connection remains idle long enough for the timestamp clock of
     the other TCP to wrap its sign bit, then the value saved in TS.Recent
     will become too old; as a result, the PAWS mechanism will cause all
     subsequent segments to be rejected, freezing the connection (until
     the timestamp clock wraps its sign bit again).

     With the chosen range of timestamp clock frequencies (1 sec to 1 ms),
     the time to wrap the sign bit will be between 24.8 days and 24800
     days.  A TCP connection that is idle for more than 24 days and then
     comes to life is exceedingly unusual.  However, it is undesirable in
     principle to place any limitation on TCP connection lifetimes.

     We therefore require that an implementation of PAWS include a
     mechanism to "invalidate" the TS.Recent value when a connection is
     idle for more than 24 days.  (An alternative solution to the problem
     of outdated timestamps would be to send keep-alive segments at a very
     low rate, but still more often than the wrap-around time for
     timestamps, e.g., once a day.  This would impose negligible overhead.
     However, the TCP specification has never included keep-alives, so the
     solution based upon invalidation was chosen.)

     Note that a TCP does not know the frequency, and therefore the wrap-
     around time, of the other TCP, so it must assume the worst.  The
     validity of TS.Recent needs to be checked only if the basic PAWS
     timestamp check fails, i.e., only if SEG.TSval < TS.Recent.  If
     TS.Recent is found to be invalid, then the segment is accepted,
     regardless of the failure of the timestamp check, and rule R3 updates
     TS.Recent with the TSval from the new segment.

     To detect how long the connection has been idle, the TCP MAY update a
     clock or timestamp value associated with the connection whenever
     TS.Recent is updated, for example.  The details will be
     implementation dependent.
-/

/-- The invalidation choice (RFC 7323 §5.5), bounded on both sides:

* when the timestamp check fails, it MUST happen if the connection has
  been idle (no segment sent or received) for more than 24 days ("require that an implementation of PAWS
  include a mechanism to 'invalidate' the TS.Recent value when a connection
  is idle for more than 24 days");
* it may happen only when TS.Recent has not been recorded for more than 24
  days (§5.5 leaves the idle clock to the implementation, with "update a
  clock ... whenever TS.Recent is updated" as its example; invalidation is
  sanctioned only for an outdated TS.Recent).

Section 5.5 permits checking validity only when the timestamp test fails,
so a fresh timestamp need not trigger invalidation. RST segments do not
undergo PAWS (§5.2). Without PAWS running there is nothing to invalidate. -/
def InvalidateOk (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  match tsState a p with
  | some c =>
    if a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst then
      ((tsIdleLimitMs < x.t - c.lastSegmentMs ∧
        ∃ v, x.d.tsVal = some v ∧ lt32 v c.st.tsRecent = true) → x.d.invalidate = true) ∧
      (x.d.invalidate = true → tsIdleLimitMs < x.t - c.lastRecordMs)
    else x.d.invalidate = false
  | none => x.d.invalidate = false

/- RFC 7323 §3.2, verbatim:

  Once TSopt has been successfully negotiated, that is both <SYN> and
  <SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST>
  segment for the duration of the connection, and SHOULD be sent in an
  <RST> segment (see Section 5.2 for details).  The TCP SHOULD remember
  this state by setting a flag, referred to as Snd.TS.OK, to one.  If a

  non-<RST> segment is received without a TSopt, a TCP SHOULD silently
  drop the segment.  A TCP MUST NOT abort a TCP connection because any
  segment lacks an expected TSopt.
-/

/-- A non-<RST> segment without a Timestamps option on a synchronized
connection with Snd.TS.OK: RFC 7323 §3.2 "If a non-<RST> segment is received
without a TSopt, a TCP SHOULD silently drop the segment". -/
def missingTs (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  synced a p && tsOkNow a p && !x.seg.header.flags.rst && x.seg.tsValues.isEmpty

/-! ### The ECN state over the log -/

/- RFC 3168 §6.1.3, verbatim:

  6.1.3.  The TCP Receiver

     When TCP receives a CE data packet at the destination end-system, the
     TCP data receiver sets the ECN-Echo flag in the TCP header of the
     subsequent ACK packet.  If there is any ACK withholding implemented,
     as in current "delayed-ACK" TCP implementations where the TCP
     receiver can send an ACK for two arriving data packets, then the
     ECN-Echo flag in the ACK packet will be set to '1' if the CE
     codepoint is set in any of the data packets being acknowledged.  That
     is, if any of the received data packets are CE packets, then the
     returning ACK has the ECN-Echo flag set.

     To provide robustness against the possibility of a dropped ACK packet
     carrying an ECN-Echo flag, the TCP receiver sets the ECN-Echo flag in
     a series of ACK packets sent subsequently.  The TCP receiver uses the
     CWR flag received from the TCP sender to determine when to stop
     setting the ECN-Echo flag.

     After a TCP receiver sends an ACK packet with the ECN-Echo bit set,
     that TCP receiver continues to set the ECN-Echo flag in all the ACK
     packets it sends (whether they acknowledge CE data packets or non-CE

     data packets) until it receives a CWR packet (a packet with the CWR
     flag set).  After the receipt of the CWR packet, acknowledgments for
     subsequent non-CE data packets do not have the ECN-Echo flag set. If
     another CE packet is received by the data receiver, the receiver
     would once again send ACK packets with the ECN-Echo flag set.  While
     the receipt of a CWR packet does not guarantee that the data sender
     received the ECN-Echo message, this does suggest that the data sender
     reduced its congestion window at some point *after* it sent the data
     packet for which the CE codepoint was set.

     We have already specified that a TCP sender is not required to reduce
     its congestion window more than once per window of data.  Some care
     is required if the TCP sender is to avoid unnecessary reductions of
     the congestion window when a window of data includes both dropped
     packets and (marked) CE packets.  This is illustrated in [Floyd98].
-/

/-- ECN-Echo is on (RFC 3168 §6.1.3): a CE mark taken as congestion turns it
on, and "continues to set the ECN-Echo flag in all the ACK packets it sends
... until it receives a CWR packet"; a CE mark on the CWR packet itself keeps
it on ("acknowledgments for subsequent non-CE data packets do not have the
ECN-Echo flag set"). -/
def eceOn (tr : List Event) : Bool :=
  (rxs tr).foldl (fun on r =>
    if r.d.ceHonored then true
    else if r.seg.header.flags.cwr && r.d.action == .process then false
    else on) false

/- RFC 3168 §6.1.1, verbatim:

  * If a host has sent at least one ECN-setup SYN or ECN-setup SYN-
    ACK packet, and has received no non-ECN-setup SYN or non-ECN-
    setup SYN-ACK packet, then if that host receives TCP data
    packets with ECT and CE codepoints set in the IP header, then
    that host MUST process these packets as specified for an ECN-
    capable connection.
-/

/-- RFC 3168 §6.1.1: "If a host has sent at least one ECN-setup SYN or
ECN-setup SYN-ACK packet, and has received no non-ECN-setup SYN or
non-ECN-setup SYN-ACK packet, then if that host receives TCP data packets
with ECT and CE codepoints set in the IP header, then that host MUST process
these packets as specified for an ECN-capable connection." Only validated
handshake SYNs (`peerSyns`) determine negotiation, not rejected/spoofed SYNs. -/
def ecnRequired (tr : List Event) : Bool :=
  (txs tr).any (·.seg.isEcnSetup) && !(peerSyns tr).any (·.isNonEcnSetup)

/- RFC 3168 §6.1.1, verbatim:

  * A host MUST NOT set ECT on data packets unless it has sent at
    least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has
    received at least one ECN-setup SYN or ECN-setup SYN-ACK packet,
    and has sent no non-ECN-setup SYN or non-ECN-setup SYN-ACK
    packet.  If a host has received at least one non-ECN-setup SYN
    or non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on
    data packets.

  * If a host ever sets the ECT codepoint on a data packet, then
    that host MUST correctly set/clear the CWR TCP bit on all
    subsequent packets in the connection.

  * If a host has sent at least one ECN-setup SYN or ECN-setup SYN-
    ACK packet, and has received no non-ECN-setup SYN or non-ECN-
    setup SYN-ACK packet, then if that host receives TCP data
    packets with ECT and CE codepoints set in the IP header, then
    that host MUST process these packets as specified for an ECN-
    capable connection.

  * A host that is not willing to use ECN on a TCP connection SHOULD
    clear both the ECE and CWR flags in all non-ECN-setup SYN and/or
    SYN-ACK packets that it sends to indicate this unwillingness.
    Receivers MUST correctly handle all forms of the non-ECN-setup
    SYN and SYN-ACK packets.
-/

/-- RFC 3168 §6.1.1: "A host MUST NOT set ECT on data packets unless it has
sent at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has received
at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has sent no
non-ECN-setup SYN or non-ECN-setup SYN-ACK packet." Only validated handshake
SYNs (`peerSyns`) count toward negotiation. The same section goes on: "If a
host has received at least one non-ECN-setup SYN or non-ECN-setup SYN-ACK
packet, then it SHOULD NOT set ECT on data packets"; a received non-ECN-setup
handshake SYN or SYN,ACK also rules marking out. In a simultaneous open where
our ECN-setup SYN crosses the peer's non-ECN-setup SYN and the peer's
ECN-setup SYN,ACK follows, no data is marked. -/
def ecnMayMark (tr : List Event) : Bool :=
  (txs tr).any (·.seg.isEcnSetup) && (peerSyns tr).any (·.isEcnSetup) &&
  !(txs tr).any (·.seg.isNonEcnSetup) && !(peerSyns tr).any (·.isNonEcnSetup)

/-- ECT was set on an earlier sent segment. -/
def ectEver (tr : List Event) : Bool := (txs tr).any (·.ect)

/- RFC 3168 §6.1.2, verbatim:

  When an ECN-Capable TCP sender reduces its congestion window for any
  reason (because of a retransmit timeout, a Fast Retransmit, or in
  response to an ECN Notification), the TCP sender sets the CWR flag in
  the TCP header of the first new data packet sent after the window
  reduction.  If that data packet is dropped in the network, then the

  sending TCP will have to reduce the congestion window again and
  retransmit the dropped packet.

  We ensure that the "Congestion Window Reduced" information is
  reliably delivered to the TCP receiver.  This comes about from the
  fact that if the new data packet carrying the CWR flag is dropped,
  then the TCP sender will have to again reduce its congestion window,
  and send another new data packet with the CWR flag set.  Thus, the
  CWR bit in the TCP header SHOULD NOT be set on retransmitted packets.

  When the TCP data sender is ready to set the CWR bit after reducing
  the congestion window, it SHOULD set the CWR bit only on the first
  new data packet that it transmits.
-/

/-- A congestion window reduction has not yet been followed by a new data
segment (not a window probe), so the next one must carry CWR (RFC 3168
§6.1.2: "the TCP sender sets the CWR flag in the TCP header of the first new
data packet sent after the window reduction"). -/
def cwrPending (a : Agreed) (tr : List Event) : Bool :=
  (withPrefix tr).foldl (fun pend pe =>
    match pe.2 with
    | .cwndReduced _ => true
    | .sent t =>
      if !t.seg.header.flags.syn && newData a pe.1 t.seg && !isProbe a pe.1 t.seg then false else pend
    | _ => pend) false

/-! ## Receiving rules -/

/- RFC 9293 §3.10.7.4, verbatim:

  o  If the SYN bit is set in these synchronized states, it may
     be either a legitimate new connection attempt (e.g., in the
     case of TIME-WAIT), an error where the connection should be
     reset, or the result of an attack attempt, as described in
     RFC 5961 [9].  For the TIME-WAIT state, new connections can
     be accepted if the Timestamp Option is used and meets
     expectations (per [40]).  For all other cases, RFC 5961
     provides a mitigation with applicability to some situations,
     though there are also alternatives that offer cryptographic
     protection (see Section 7).  RFC 5961 recommends that in
     these synchronized states, if the SYN bit is set,
     irrespective of the sequence number, TCP endpoints MUST send
     a "challenge ACK" to the remote peer:

     <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

  o  After sending the acknowledgment, TCP implementations MUST
     drop the unacceptable segment and stop processing further.
     Note that RFC 5961 and Errata ID 4772 [99] contain
     additional ACK throttling notes for an implementation.

  o  For implementations that do not follow RFC 5961, the
     original behavior described in RFC 793 follows in this
     paragraph.  If the SYN is in the window it is an error: send
     a reset, any outstanding RECEIVEs and SEND should receive
     "reset" responses, all segment queues should be flushed, the
     user should also receive an unsolicited general "connection
     reset" signal, enter the CLOSED state, delete the TCB, and
     return.

  o  If the SYN is not in the window, this step would not be
     reached and an ACK would have been sent in the first step
     (sequence number check).
-/

/-- RFC 9293 §3.10.7.4, first and fourth checks: the SYN of an arriving
segment occupies its first sequence position, and it reaches the fourth
check only when that position is in the current receive window or in the
unconsumed part of a window this side announced (RFC 7323 §2.4 rule 1,
as `InWindowOk`). "If the SYN is not in the window, this step would not be
reached": the first check trims it off with the old part of the segment. -/
def synInWindow (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  inRange32 x.d.rcvNxt x.d.rcvWnd x.seg.header.seq ||
    (sentAcks a p).any fun w =>
      match remainingWindow x.d.rcvNxt w with
      | some r => inRange32 r.1 r.2 x.seg.header.seq
      | none => false

/- RFC 5961 §7, verbatim:

  7.  ACK Throttling

     In order to alleviate multiple RSTs/SYNs from triggering multiple
     challenge ACKs, an ACK throttling mechanism is suggested as follows:

     1) The system administrator can configure the number of challenge
        ACKs that can be sent out in a given interval.  For example, in
        any 5 second window, no more than 10 challenge ACKs should be
        sent.

     2) The values for both the time and number of ACKs SHOULD be tunable
        by the system administrator to accommodate different perceived
        levels of threat and/or system resources.

     It should be noted that these numbers are empirical in nature and
     have been obtained from the RST throttling mechanisms existing in
     some implementations.  Also, note that no timer is needed to
     implement the above mechanism, instead a timestamp and a counter can
     be used.

     An implementation SHOULD include an ACK throttling mechanism to be
     conservative.  While we have not encountered a case where the lack of
     ACK throttling can be exploited, as a fail-safe mechanism we
     recommend its use.  An implementation may take an excessive number of
     invocations of the throttling mechanism as an indication that network
     conditions are unusual or hostile.

     An administrator who is more concerned about protecting his bandwidth
     and CPU utilization may set smaller ACK throttling values whereas an
     administrator who is more interested in faster cleanup of stale
     connections (i.e., concerned about excess TCP state) may decide to
     set a higher value thus allowing more RST's to be processed in any
     given time period.

     The time limit SHOULD be tunable to help timeout brute force attacks
     faster than a potential legitimate flood of RSTs.
-/

/-- RFC 5961 §7 and RFC 9293 §3.10.7.4, second and fourth checks ("contain
additional considerations for ACK throttling in an implementation"): a challenge ACK is sent, or, on a stack
with the ACK throttling mechanism ("An implementation SHOULD include an ACK
throttling mechanism", RFC 5961 §7), withheld when the arrival's decision
says the mechanism withheld it (`throttled`), and the segment is dropped
either way. The mechanism is "the number of challenge ACKs that can be sent
out in a given interval" (RFC 5961 §7 item 1): a challenge ACK is withheld
only once that number went out in the interval, which the endpoint rule
`ChallengeThrottleOk` states over the log. A throttled challenge is the
silent drop. -/
def ChallengeOk (cfg : LocalConfig) (throttled : Bool) (act : RxAction) : Prop :=
  act = .replyAck ∨ (cfg.ackThrottle = true ∧ throttled = true ∧ act = .dropSilent)

/- RFC 9293 §3.10.7.4, verbatim:

  Fifth, check the ACK field:

  -  if the ACK bit is off, drop the segment and return

  -  if the ACK bit is on,

     o  RFC 5961 [9], Section 5 describes a potential blind data
        injection attack, and mitigation that implementations MAY
        choose to include (MAY-12).  TCP stacks that implement RFC
        5961 MUST add an input check that the ACK value is
        acceptable only if it is in the range of ((SND.UNA -
        MAX.SND.WND) =< SEG.ACK =< SND.NXT).  All incoming segments
        whose ACK value doesn't satisfy the above condition MUST be
        discarded and an ACK sent back.  The new state variable
        MAX.SND.WND is defined as the largest window that the local
        sender has ever received from its peer (subject to window
        scaling) or may be hard-coded to a maximum permissible
        window value.  When the ACK value is acceptable, the per-
        state processing below applies:

     o  SYN-RECEIVED STATE

        +  If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED
           state and continue processing with the variables below
           set to:

              SND.WND <- SEG.WND

              SND.WL1 <- SEG.SEQ

              SND.WL2 <- SEG.ACK

        +  If the segment acknowledgment is not acceptable, form a
           reset segment

              <SEQ=SEG.ACK><CTL=RST>

        +  and send it.

     o  ESTABLISHED STATE

        +  If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <-
           SEG.ACK.  Any segments on the retransmission queue that
           are thereby entirely acknowledged are removed.  Users
           should receive positive acknowledgments for buffers that
           have been SENT and fully acknowledged (i.e., SEND buffer
           should be returned with "ok" response).  If the ACK is a
           duplicate (SEG.ACK =< SND.UNA), it can be ignored.  If
           the ACK acks something not yet sent (SEG.ACK > SND.NXT),
           then send an ACK, drop the segment, and return.

        +  If SND.UNA =< SEG.ACK =< SND.NXT, the send window should
           be updated.  If (SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ
           and SND.WL2 =< SEG.ACK)), set SND.WND <- SEG.WND, set
           SND.WL1 <- SEG.SEQ, and set SND.WL2 <- SEG.ACK.
-/

/- RFC 5961 §5.2, verbatim:

  5.2.  Mitigation

     All TCP stacks MAY implement the following mitigation.  TCP stacks
     that implement this mitigation MUST add an additional input check to
     any incoming segment.  The ACK value is considered acceptable only if
     it is in the range of ((SND.UNA - MAX.SND.WND) <= SEG.ACK <=
     SND.NXT).  All incoming segments whose ACK value doesn't satisfy the
     above condition MUST be discarded and an ACK sent back.  It needs to
     be noted that RFC 793 on page 72 (fifth check) says: "If the ACK is a
     duplicate (SEG.ACK < SND.UNA), it can be ignored.  If the ACK
     acknowledges something not yet sent (SEG.ACK > SND.NXT) then send an
     ACK, drop the segment, and return".  The "ignored" above implies that
     the processing of the incoming data segment continues, which means
     the ACK value is treated as acceptable.  This mitigation makes the
     ACK check more stringent since any ACK < SND.UNA wouldn't be
     accepted, instead only ACKs that are in the range ((SND.UNA -
     MAX.SND.WND) <= SEG.ACK <= SND.NXT) get through.

     A new state variable MAX.SND.WND is defined as the largest window
     that the local sender has ever received from its peer.  This window
     may be scaled to a value larger than 65,535 bytes ([RFC1323]).  This
     small check will reduce the vulnerability to an attacker guessing a

     valid sequence number, since, not only one must guess the in-window
     sequence number, but also guess a proper ACK value within a scoped
     range.  This mitigation reduces, but does not eliminate, the ability
     to generate false segments.  It does however reduce the probability
     that invalid data will be injected.

     Implementations can also chose to hard code the MAX.SND.WND value to
     the maximum permissible window size, i.e., 65535 in the absence of
     window scaling.  In the presence of the window scaling option, the
     value becomes (MAX.SND.WND << Snd.Wind.Scale).

     This mitigation also helps in improving robustness on accepting
     spoofed FIN segments (FIN attacks).  Among other things, this
     mitigation requires that the attacker also needs to get the
     acknowledgment number to fall in the range mentioned above in order
     to successfully spoof a FIN segment leading to the closure of the
     connection.  Thus, this mitigation greatly improves the robustness to
     spoofed FIN segments.

     Note that the above mitigation may cause a non-amplification ACK
     exchange.  This concern is discussed in Section 10.
-/

/- RFC 1982 §3.2, verbatim:

  Note that there are some pairs of values s1 and s2 for which s1 is
  not equal to s2, but for which s1 is neither greater than, nor less
  than, s2.  An attempt to use these ordering operators on such pairs
  of values produces an undefined result.
-/

/-- RFC 9293 §3.10.7.4, fifth check: classify an ACK in sequence space.
Each comparison uses its own wire endpoint. Lifting the ACK relative to
SND.UNA before comparing it with SND.NXT changes the answer near the
half-space boundary, even when the outstanding flight is small. An ACK is
accepted in ESTABLISHED and later states only when `SEG.ACK ≤ SND.NXT` in
the defined serial half-space (`le32 ack nxt = true`), rejecting both
`SEG.ACK > SND.NXT` and the undefined antipode `SND.NXT + 2^31` (RFC 1982
§3.2). -/
def ackAction (mitigation synReceived : Bool) (una nxt : UInt32) (maxWindow : Nat)
    (ack : UInt32) : RxAction :=
  if mitigation = true ∧
      ¬(le32 (una - UInt32.ofNat maxWindow) ack = true ∧ le32 ack nxt = true) then
    .replyAck
  else if synReceived = true then
    if lt32 una ack = true ∧ le32 ack nxt = true then .process else .replyRst
  else if !le32 ack nxt then .replyAck
  else .process

/- RFC 9293 §3.10.7.4, verbatim:

  Second, check the RST bit:

  -  RFC 5961 [9], Section 3 describes a potential blind reset
     attack and optional mitigation approach.  This does not provide
     a cryptographic protection (e.g., as in IPsec or TCP-AO) but
     can be applicable in situations described in RFC 5961.  For
     stacks implementing the protection described in RFC 5961, the
     three checks below apply; otherwise, processing for these
     states is indicated further below.

     1)  If the RST bit is set and the sequence number is outside
         the current receive window, silently drop the segment.

     2)  If the RST bit is set and the sequence number exactly
         matches the next expected sequence number (RCV.NXT), then
         TCP endpoints MUST reset the connection in the manner
         prescribed below according to the connection state.

     3)  If the RST bit is set and the sequence number does not
         exactly match the next expected sequence value, yet is
         within the current receive window, TCP endpoints MUST send
         an acknowledgment (challenge ACK):

         <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

         After sending the challenge ACK, TCP endpoints MUST drop
         the unacceptable segment and stop processing the incoming
         packet further.  Note that RFC 5961 and Errata ID 4772 [99]
         contain additional considerations for ACK throttling in an
         implementation.

  -  SYN-RECEIVED STATE

     o  If the RST bit is set,

        +  If this connection was initiated with a passive OPEN
           (i.e., came from the LISTEN state), then return this
           connection to LISTEN state and return.  The user need not
           be informed.  If this connection was initiated with an
           active OPEN (i.e., came from SYN-SENT state), then the
           connection was refused; signal the user "connection
           refused".  In either case, the retransmission queue
           should be flushed.  And in the active OPEN case, enter
           the CLOSED state and delete the TCB, and return.

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

  -  CLOSE-WAIT STATE

     o  If the RST bit is set, then any outstanding RECEIVEs and
        SEND should receive "reset" responses.  All segment queues
        should be flushed.  Users should also receive an unsolicited
        general "connection reset" signal.  Enter the CLOSED state,
        delete the TCB, and return.

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  If the RST bit is set, then enter the CLOSED state, delete
        the TCB, and return.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  Fourth, check the SYN bit:

  -  SYN-RECEIVED STATE

     o  If the connection was initiated with a passive OPEN, then
        return this connection to the LISTEN state and return.
        Otherwise, handle per the directions for synchronized states
        below.

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

  -  CLOSE-WAIT STATE

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  If the SYN bit is set in these synchronized states, it may
        be either a legitimate new connection attempt (e.g., in the
        case of TIME-WAIT), an error where the connection should be
        reset, or the result of an attack attempt, as described in
        RFC 5961 [9].  For the TIME-WAIT state, new connections can
        be accepted if the Timestamp Option is used and meets
        expectations (per [40]).  For all other cases, RFC 5961
        provides a mitigation with applicability to some situations,
        though there are also alternatives that offer cryptographic
        protection (see Section 7).  RFC 5961 recommends that in
        these synchronized states, if the SYN bit is set,
        irrespective of the sequence number, TCP endpoints MUST send
        a "challenge ACK" to the remote peer:

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

     o  After sending the acknowledgment, TCP implementations MUST
        drop the unacceptable segment and stop processing further.
        Note that RFC 5961 and Errata ID 4772 [99] contain
        additional ACK throttling notes for an implementation.

     o  For implementations that do not follow RFC 5961, the
        original behavior described in RFC 793 follows in this
        paragraph.  If the SYN is in the window it is an error: send
        a reset, any outstanding RECEIVEs and SEND should receive
        "reset" responses, all segment queues should be flushed, the
        user should also receive an unsolicited general "connection
        reset" signal, enter the CLOSED state, delete the TCB, and
        return.

     o  If the SYN is not in the window, this step would not be
        reached and an ACK would have been sent in the first step
        (sequence number check).
-/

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

/- RFC 5961 §4.2, verbatim:

  4.2.  Mitigation

     [RFC0793] currently requires handling of a segment with the SYN bit
     set in the synchronized state to be as follows:

     1) If the SYN bit is set and the sequence number is outside the
        expected window, send an ACK back to the sender.

     2) If the SYN bit is set and the sequence number is acceptable, i.e.,
        (RCV.NXT <= SEG.SEQ < RCV.NXT+RCV.WND), then send a RST segment to
        the sender.

     Instead, the handling of the SYN in the synchronized state SHOULD be
     performed as follows:

     1) If the SYN bit is set, irrespective of the sequence number, TCP
        MUST send an ACK (also referred to as challenge ACK) to the remote
        peer:

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

        After sending the acknowledgment, TCP MUST drop the unacceptable
        segment and stop processing further.

     By sending an ACK, the remote peer is challenged to confirm the loss
     of the previous connection and the request to start a new connection.
     A legitimate peer, after restart, would not have a TCB in the
     synchronized state.  Thus, when the ACK arrives, the peer should send
     a RST segment back with the sequence number derived from the ACK
     field that caused the RST.

     This RST will confirm that the remote peer has indeed closed the
     previous connection.  Upon receipt of a valid RST, the local TCP
     endpoint MUST terminate its connection.  The local TCP endpoint
     should then rely on SYN retransmission from the remote end to
     re-establish the connection.

     A spoofed SYN, on the other hand, will then have generated an
     additional ACK that the peer will discard as a duplicate ACK and will
     not affect the established connection.

     Note that this mitigation does leave one corner case un-handled,
     which will prevent the reset of a connection when it should be reset
     (i.e., it is a non-spoofed SYN wherein a peer really did restart).
     This problem occurs when the restarting host chooses the exact same
     IP address and port number that it was using prior to its restart.
     By chance, the restarted host must also choose an initial sequence
     number of exactly (RCV.NXT - 1) of the remote peer that is still in
     the established state.  Such a case would cause the receiver to
     generate a "challenge" ACK as described above.  But since the ACK
     would be within the outgoing connections window, the inbound ACK
     would be acceptable, and the sender of the SYN will do nothing with
     the response ACK.  This sequence will continue as the SYN sender
     continually times out and retransmits the SYN until such time as the
     connection attempt fails.

     This corner case is a result of the [RFC0793] specification and is
     not introduced by these new requirements.

     Note that the above mitigation may cause a non-amplification ACK
     exchange.  This concern is discussed in Section 10.
-/

/- RFC 7323 §2.4, verbatim:

   1)  The receiver MUST honor, as in window, any segment that would
       have been in window for any <ACK> sent by the receiver.
-/

/- RFC 9293 §3.10.7.4 (Second, check the RST bit), verbatim:

   3)  If the RST bit is set and the sequence number does not
       exactly match the next expected sequence value, yet is
       within the current receive window, TCP endpoints MUST send
       an acknowledgment (challenge ACK):

       <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>
-/

/-- The effective receive window at an arrival `x` after log `p`: at least
`x.d.rcvWnd` and at least the remaining width at `x.d.rcvNxt` of every
previously announced `<ACK>` window in `sentAcks a p` (RFC 7323 §2.4 rule 1;
RFC 5961 §3.2). Prevents declaring a narrower `x.d.rcvWnd` at arrival to
evade RFC 5961's in-window challenge ACK requirement. -/
def effectiveRcvWnd (a : Agreed) (p : List Event) (x : Rx) : Nat :=
  (sentAcks a p).foldl (fun w sa =>
    match remainingWindow x.d.rcvNxt sa with
    | some r => if r.1 == x.d.rcvNxt then max w r.2 else w
    | none => w) x.d.rcvWnd

/-- How far below SND.UNA the RFC 5961 ACK check reaches (§3.10.7.4 fifth
check): MAX.SND.WND, or the configured cap in its place; with
`boundAckByAcknowledged` and our SYN acknowledged, at most the octets
acknowledged after the SYN, so the check never accepts an ACK of an octet
before the first one sent. -/
def ackReach (cfg : LocalConfig) (a : Agreed) (p : List Event) : Nat :=
  let st := sndState a p
  let maxWnd := cfg.maxSndWndCap.getD st.maxWnd
  if cfg.boundAckByAcknowledged && st.synAcked then min maxWnd (ackedStreamOffset a p) else maxWnd

/-- Whether a SYN-RECEIVED connection that a reset, a SYN or the R2 timeout
ends goes back (§3.10.7.4: "If this connection was initiated with a passive
OPEN (i.e., came from the LISTEN state), then return this connection to
LISTEN state"): opened passively and the user has not called CLOSE (§3.10.4,
SYN-RECEIVED: the FIN is queued), or reopened from TIME-WAIT, which goes back
to TIME-WAIT whatever the user did (§3.6.1 MAY-2 condition (2): "returns to
TIME-WAIT state if the SYN turns out to be an old duplicate"). After CLOSE
the user has let the connection go and no one is left to take one on the
port, so it is ended as an actively opened one. -/
def relistens (a : Agreed) (p : List Event) : Bool :=
  phase a p == .synReceived && passiveOpen p && (!closeRequestedIn p || reopenedLog p)

/- RFC 7323 §5.2, verbatim:

  option SHOULD be included in the <RST>.  When an <RST> segment is
  received, it MUST NOT be subjected to the PAWS check by verifying an
  acceptable value in SEG.TSval, and information from the Timestamps
  option MUST NOT be used to update connection state information.
  SEG.TSecr MAY be used to provide stricter <RST> acceptance checks.
-/

/-- RFC 7323 §5.2 permits stricter RST acceptance using TSecr. This
locally fixed policy depends only on timestamps actually sent and the
selected incoming echo. A segment without TSopt has no echo to check.
`RecvOk` binds the selected echo to an option in this RST. Section 3.2
requires ignoring an unnegotiated TSopt, except for a solicited echo while
in SYN-SENT after sending a TSopt-bearing SYN (§5.2). -/
def rstEchoAccepted (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let solicited := phase a p == .synSent &&
    (ourSyns p).any (fun s => s.isInitialSyn && !s.tsValues.isEmpty)
  if !tsOkNow a p && !solicited then true
  else
    match x.d.rstEcho with
    | none => true
    | some echo => cfg.rstEchoCheck ((txs p).flatMap fun t => t.seg.tsValues.map (·.1)) echo

/- RFC 9293 §3.10.7.3, verbatim:

  3.10.7.3.  SYN-SENT STATE

     If the state is SYN-SENT, then

        First, check the ACK bit:

        -  If the ACK bit is set,

           o  If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless
              the RST bit is set, if so drop the segment and return)

                 <SEQ=SEG.ACK><CTL=RST>

           o  and discard the segment.  Return.

           o  If SND.UNA < SEG.ACK =< SND.NXT, then the ACK is acceptable.
              Some deployed TCP code has used the check SEG.ACK == SND.NXT
              (using "==" rather than "=<"), but this is not appropriate
              when the stack is capable of sending data on the SYN because
              the TCP peer may not accept and acknowledge all of the data
              on the SYN.

        Second, check the RST bit:

        -  If the RST bit is set,

           o  A potential blind reset attack is described in RFC 5961 [9].
              The mitigation described in that document has specific
              applicability explained therein, and is not a substitute for
              cryptographic protection (e.g., IPsec or TCP-AO).  A TCP
              implementation that supports the mitigation described in RFC
              5961 SHOULD first check that the sequence number exactly
              matches RCV.NXT prior to executing the action in the next
              paragraph.

           o  If the ACK was acceptable, then signal to the user "error:
              connection reset", drop the segment, enter CLOSED state,
              delete TCB, and return.  Otherwise (no ACK), drop the
              segment and return.

        Third, check the security:

        -  If the security/compartment in the segment does not exactly
           match the security/compartment in the TCB, send a reset:

           o  If there is an ACK,

                 <SEQ=SEG.ACK><CTL=RST>

           o  Otherwise,

                 <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>

        -  If a reset was sent, discard the segment and return.

        Fourth, check the SYN bit:

        -  This step should be reached only if the ACK is ok, or there is
           no ACK, and the segment did not contain a RST.

        -  If the SYN bit is on and the security/compartment is
           acceptable, then RCV.NXT is set to SEG.SEQ+1, IRS is set to
           SEG.SEQ.  SND.UNA should be advanced to equal SEG.ACK (if there
           is an ACK), and any segments on the retransmission queue that
           are thereby acknowledged should be removed.

        -  If SND.UNA > ISS (our SYN has been ACKed), change the
           connection state to ESTABLISHED, form an ACK segment

              <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

        -  and send it.  Data or controls that were queued for
           transmission MAY be included.  Some TCP implementations
           suppress sending this segment when the received segment
           contains data that will anyways generate an acknowledgment in
           the later processing steps, saving this extra acknowledgment of
           the SYN from being sent.  If there are other controls or text
           in the segment, then continue processing at the sixth step
           under Section 3.10.7.4 where the URG bit is checked; otherwise,
           return.

        -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

              <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>

        -  and send it.  Set the variables:

              SND.WND <- SEG.WND

              SND.WL1 <- SEG.SEQ

              SND.WL2 <- SEG.ACK

           If there are other controls or text in the segment, queue them
           for processing after the ESTABLISHED state has been reached,
           return.

        -  Note that it is legal to send and receive application data on
           SYN segments (this is the "text in the segment" mentioned
           above).  There has been significant misinformation and
           misunderstanding of this topic historically.  Some firewalls
           and security devices consider this suspicious.  However, the
           capability was used in T/TCP [21] and is used in TCP Fast Open
           (TFO) [48], so is important for implementations and network
           devices to permit.

        Fifth, if neither of the SYN or RST bits is set, then drop the
        segment and return.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  First, check sequence number:

  -  SYN-RECEIVED STATE

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

  -  CLOSE-WAIT STATE

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  Segments are processed in sequence.  Initial tests on
        arrival are used to discard old duplicates, but further
        processing is done in SEG.SEQ order.  If a segment's
        contents straddle the boundary between old and new, only the
        new parts are processed.

     o  In general, the processing of received segments MUST be
        implemented to aggregate ACK segments whenever possible
        (MUST-58).  For example, if the TCP endpoint is processing a
        series of queued segments, it MUST process them all before
        sending any ACK segments (MUST-59).

     o  There are four cases for the acceptability test for an
        incoming segment:

        +=========+=========+======================================+
        | Segment | Receive | Test                                 |
        | Length  | Window  |                                      |
        +=========+=========+======================================+
        | 0       | 0       | SEG.SEQ = RCV.NXT                    |
        +---------+---------+--------------------------------------+
        | 0       | >0      | RCV.NXT =< SEG.SEQ <                 |
        |         |         | RCV.NXT+RCV.WND                      |
        +---------+---------+--------------------------------------+
        | >0      | 0       | not acceptable                       |
        +---------+---------+--------------------------------------+
        | >0      | >0      | RCV.NXT =< SEG.SEQ <                 |
        |         |         | RCV.NXT+RCV.WND                      |
        |         |         |                                      |
        |         |         | or                                   |
        |         |         |                                      |
        |         |         | RCV.NXT =< SEG.SEQ+SEG.LEN-1         |
        |         |         | < RCV.NXT+RCV.WND                    |
        +---------+---------+--------------------------------------+

                    Table 6: Segment Acceptability Tests

     o  In implementing sequence number validation as described
        here, please note Appendix A.2.

     o  If the RCV.WND is zero, no segments will be acceptable, but
        special allowance should be made to accept valid ACKs, URGs,
        and RSTs.

     o  If an incoming segment is not acceptable, an acknowledgment
        should be sent in reply (unless the RST bit is set, if so
        drop the segment and return):

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

     o  After sending the acknowledgment, drop the unacceptable
        segment and return.

     o  Note that for the TIME-WAIT state, there is an improved
        algorithm described in [40] for handling incoming SYN
        segments that utilizes timestamps rather than relying on the
        sequence number check described here.  When the improved
        algorithm is implemented, the logic above is not applicable
        for incoming SYN segments with Timestamp Options, received
        on a connection in the TIME-WAIT state.

     o  In the following it is assumed that the segment is the
        idealized segment that begins at RCV.NXT and does not exceed
        the window.  One could tailor actual segments to fit this
        assumption by trimming off any portions that lie outside the
        window (including SYN and FIN) and only processing further
        if the segment then begins at RCV.NXT.  Segments with higher
        beginning sequence numbers SHOULD be held for later
        processing (SHLD-31).
-/

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
  However, it MAY accept a new SYN from the remote TCP endpoint to
  reopen the connection directly from TIME-WAIT state (MAY-2), if it:

  (1)  assigns its initial sequence number for the new connection to be
       larger than the largest sequence number it used on the previous
       connection incarnation, and

  (2)  returns to TIME-WAIT state if the SYN turns out to be an old
       duplicate.

  When the TCP Timestamp Options are available, an improved algorithm
  is described in [40] in order to support higher connection
  establishment rates.  This algorithm for reducing TIME-WAIT is a Best
  Current Practice that SHOULD be implemented since Timestamp Options
  are commonly used, and using them to reduce TIME-WAIT provides
  benefits for busy Internet servers (SHLD-4).
-/

/- The action taken on an arriving segment is allowed.

* LISTEN, the start of a passive log (§3.10.7.2): the log starts with a
  <SYN> without ACK or RST, which is processed. (Other segments arriving in
  LISTEN start no connection, `ListenOk`.)
* SYN-SENT (§3.10.7.3): "If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset
  (unless the RST bit is set, if so drop the segment and return)"; an <RST>
  with an acceptable ACK resets the connection ("If the ACK was acceptable,
  then signal to the user 'error: connection reset', drop the segment, enter
  CLOSED state"; "Otherwise (no ACK), drop the segment"). The sequence
  number of such an <RST> is not checked: §3.5.3 "In the SYN-SENT state (a
  RST received in response to an initial SYN), the RST is acceptable if the
  ACK field acknowledges the SYN", and RFC 5961 §3.2 changes the check only
  "In all states except SYN-SENT". A SYN is processed; "if neither of the
  SYN or RST bits is set, then drop the segment" (RFC 9293 §3.10.7.3).
* SYN-RECEIVED and the synchronized states (RFC 9293 §3.10.7.4): PAWS R1 rejects with
  an ACK (RFC 7323 §5.3); a segment missing its TSopt may be dropped
  silently (RFC 7323 §3.2); "If an incoming segment is not acceptable, an
  acknowledgment should be sent in reply (unless the RST bit is set, if so
  drop the segment and return)" (RFC 9293 §3.10.7.4 first check); with RCV.WND = 0 the "special allowance
  ... to accept valid ACKs, URGs, and RSTs" (RFC 9293 §3.10.7.4 first check) lets a non-SYN segment that
  begins at RCV.NXT through to the later checks with its data dropped (a
  valid one: Table 6 accepts SEG.SEQ = RCV.NXT alone at a zero window, and
  only the segment's length fails it); a segment that passed goes
  through `SyncedActionOk`. With reset mitigation, an RST uses that
  definition's current-window validation independently of `inWindow`,
  including an exact RST at zero window (RFC 5961 section 3.2).
  With the SYN mitigation, a SYN outside a passive SYN-RECEIVED gets the
  challenge ACK "irrespective of the sequence number" (RFC 5961 section
  4.2), so out of the window too its ACK is a challenge ACK, which the
  throttle of section 7 may withhold (`ChallengeOk`).
  In TIME-WAIT a new <SYN> may reopen the
  connection (MAY-2). A <SYN> with a Timestamps option in TIME-WAIT may
  instead be handled by RFC 6191's algorithm, whatever PAWS and the
  acceptability test say of it: "When the improved
  algorithm is implemented, the logic above is not applicable for incoming
  SYN segments with Timestamp Options, received on a connection in the
  TIME-WAIT state" (RFC 9293 §3.10.7.4 first check), and RFC 6191 §2 either honors it ("creating a
  connection in the SYN-RECEIVED state") or says "Otherwise, silently drop
  the incoming SYN segment, thus leaving the previous incarnation of the
  connection in the TIME-WAIT state" (RFC 6191 §2); RFC 6191 §3 names the PAWS case: when the
  SYN's timestamp "is smaller than the last timestamp seen on the previous
  incarnation of the connection, the heuristics fail, and the result is no
  worse than the current state of affairs.  That is, the SYN segment is
  ignored". Which of the two RFC 6191 decides is `TimeWaitReuseOk`.

An RST rejected by the optional TSecr acceptance policy is silently dropped
(RFC 7323 §5.2), before the ordinary reset rules.

A segment is never the cause of an abort except as these rules say: in
particular a missing TSopt never is (RFC 7323 §3.2, "A TCP MUST NOT abort a
TCP connection because any segment lacks an expected TSopt"). -/

/- RFC 9293 §3.4, verbatim:

  A TCP receiver MUST process the RST and URG fields of all incoming
  segments, even when the receive window is zero (MUST-66).
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  If the RCV.WND is zero, no segments will be acceptable, but
     special allowance should be made to accept valid ACKs, URGs,
     and RSTs.
-/

/- RFC 6191 §2, verbatim:

  Processing of SYN segments received for connections in the TIME-WAIT
  state SHOULD occur as follows:

  o  If the previous incarnation of the connection used Timestamps,
     then:

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, and the timestamp contained in the incoming SYN
        segment is greater than the last timestamp seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), honor the connection request (creating a connection
        in the SYN-RECEIVED state).

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, the timestamp contained in the incoming SYN
        segment is equal to the last timestamp seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), and the Sequence Number of the incoming SYN segment
        is greater than the last sequence number seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), honor the connection request (creating a connection
        in the SYN-RECEIVED state).

     *  If TCP Timestamps would not be enabled for the new incarnation
        of the connection, but the Sequence Number of the incoming SYN
        segment is greater than the last sequence number seen on the
        previous incarnation of the connection (for the same direction
        of the data transfer), honor the connection request (creating a
        connection in the SYN-RECEIVED state).

     *  Otherwise, silently drop the incoming SYN segment, thus leaving
        the previous incarnation of the connection in the TIME-WAIT
        state.

  o  If the previous incarnation of the connection did not use
     Timestamps, then:

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, honor the incoming connection request (creating
        a connection in the SYN-RECEIVED state).

     *  If TCP Timestamps would not be enabled for the new incarnation
        of the connection, but the Sequence Number of the incoming SYN
        segment is greater than the last sequence number seen on the
        previous incarnation of the connection (for the same direction
        of the data transfer), honor the incoming connection request
        (creating a connection in the SYN-RECEIVED state).

     *  Otherwise, silently drop the incoming SYN segment, thus leaving
        the previous incarnation of the connection in the TIME-WAIT
        state.
-/

/- RFC 7323 §5.2, verbatim:

  The choice of incoming timestamps to be saved for this comparison
  MUST guarantee a value that is monotonically non-decreasing.  For
  example, an implementation might save the timestamp from the segment
  that last advanced the left edge of the receive window, i.e., the
  most recent in-sequence segment.  For simplicity, the value TS.Recent
  introduced in Section 4.3 is used instead, as using a common value
  for both PAWS and RTTM simplifies the implementation.
-/

/-- The saved monotonically non-decreasing timestamp on the connection
(`TS.Recent`, RFC 7323 §5.2, §4.3; RFC 6191 §2): excludes `<RST>`,
PAWS-rejected, and out-of-window segments, uses the PAWS-selected `r.d.tsVal`,
and never moves backwards on reordered segments. -/
def lastTsVal (a : Agreed) (p : List Event) : Option UInt32 :=
  (tsState a p).map (·.st.tsRecent)

/-- RFC 6191 §2 decision for an incoming SYN in TIME-WAIT: whether the
connection request is honored (`true`) or silently dropped (`false`). -/
def rfc6191Honor (tsForNew : Bool) (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  let newTs := !s.tsValues.isEmpty && tsForNew
  let synTs := s.tsValues.head?.map (·.1)
  let seqGreater := (peerFinSeq a p).any fun f => lt32 f s.header.seq
  if tsOkNow a p then
    (newTs && (match lastTsVal a p, synTs with
      | some l, some t => lt32 l t || (l == t && seqGreater)
      | _, _ => false)) || (!newTs && seqGreater)
  else newTs || seqGreater

/- RFC 9293 §3.10.7.4, verbatim:

         o  If the RCV.WND is zero, no segments will be acceptable, but
            special allowance should be made to accept valid ACKs, URGs,
            and RSTs.
-/

/-- This side's SYN segments in `p` carried the Timestamps option. -/
def ourTsOffered (p : List Event) : Bool :=
  (ourSyns p).any fun o => !o.tsValues.isEmpty

/-- Whether, in SYN-SENT, `x` carries a nonzero `TSecr` outside the `TSval`
range this end could have sent between its opening SYN and `x.t` (RFC 7323
section 4.1). Only checked when the opening SYN carried Timestamps; a zero
`TSecr` is accepted. -/
def synSentUnsentEcho (cfg : LocalConfig) (p : List Event) (x : Rx) : Bool :=
  match (txs p).find? (fun t => t.seg.isSyn) with
  | none => false
  | some firstSyn =>
    match firstSyn.seg.tsValues.head?, x.seg.tsValues.head? with
    | some (first, _), some (_, echo) =>
      echo != 0 &&
        (UInt32.ofNat (cfg.clock.ticks x.t) - UInt32.ofNat (cfg.clock.ticks firstSyn.t) <
          echo - first)
    | _, _ => false

/-- A valid timestamp echo cannot select the unsent-echo receive branch. -/
theorem synSentUnsentEcho_guard_false {cfg : LocalConfig} {p : List Event} {x : Rx} {ack : Prop}
    (echo : cfg.checkSynSentTsEcho = true → synSentUnsentEcho cfg p x = false) :
    ¬ (cfg.checkSynSentTsEcho = true ∧ ack ∧ synSentUnsentEcho cfg p x = true) := by
  rintro ⟨enabled, _, unsent⟩
  rw [echo enabled] at unsent
  cases unsent

/- RFC 1122 §4.2.2.13, verbatim:

            When a connection is closed actively, it MUST linger in
            TIME-WAIT state for a time 2xMSL (Maximum Segment
            Lifetime).  However, it MAY accept a new SYN from the
            remote TCP to reopen the connection directly from TIME-WAIT
            state, if it:

            (1)  assigns its initial sequence number for the new
                 connection to be larger than the largest sequence
                 number it used on the previous connection incarnation,
                 and

            (2)  returns to TIME-WAIT state if the SYN turns out to be
                 an old duplicate.
-/

/-- A <SYN> `s` that may reopen the connection in TIME-WAIT after `p`, for a
new incarnation whose <SYN,ACK> carries Timestamps when `tsForNew` and `s`
does (RFC 9293 §3.6.1 MAY-2, RFC 6191 §2): an initial <SYN> without RST
whose sequence number is above the peer's FIN, or one RFC 6191 §2 honors
(`rfc6191Honor`). Where it is handed to a record in LISTEN (`CloseCause.handOff`,
`HostForm.HandOffsOk`), the new incarnation is that record's, so `tsForNew` is
its offer. -/
def twSynMayReopen (tsForNew : Bool) (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  timeWait a p && s.isInitialSyn && !s.header.flags.rst &&
    ((peerFinSeq a p).any (fun fin => lt32 fin s.header.seq) || rfc6191Honor tsForNew a p s)

/-- Reopening is permitted for an eligible TIME-WAIT SYN (RFC 9293 §3.6.1
MAY-2, RFC 6191 §2). If no listener can accept it, the ordinary synchronized
receive rules apply on the TIME-WAIT connection. -/
def twReopenOk (x : Rx) : Prop :=
  x.d.action = .reopen

/- RFC 9293 §3.10.7.3 (SYN-SENT STATE), verbatim:

      Fourth, check the SYN bit:

      -  This step should be reached only if the ACK is ok, or there is
         no ACK, and the segment did not contain a RST.

      -  If the SYN bit is on and the security/compartment is
         acceptable, then RCV.NXT is set to SEG.SEQ+1, IRS is set to
         SEG.SEQ.  SND.UNA should be advanced to equal SEG.ACK (if there
         is an ACK), and any segments on the retransmission queue that
         are thereby acknowledged should be removed.

   RFC 9293 §3.7.1, verbatim:

   The maximum size of a segment that a TCP endpoint really sends, the
   "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
   (that reflects the available reassembly buffer size at the remote
   host, the EMTU_R [19]) and the largest transmission size permitted by
   the IP layer (EMTU_S [19]):

   Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize
-/

/-- Zero-window allowance for a non-RST, non-SYN segment (RFC 9293 §3.10.7.4
first check): ACK or URG at RCV.NXT, or ACK at RCV.NXT + 1. -/
def zeroWindowAllowed (x : Rx) : Bool :=
  let s := x.seg
  let f := s.header.flags
  x.d.rcvWnd == 0 && !f.syn &&
    ((s.header.seq == x.d.rcvNxt && (f.ack || f.urg)) ||
      (s.header.seq == x.d.rcvNxt + 1 && f.ack))

/-- A duplicate of the passive opening SYN can request another SYN,ACK.
The sequence equals IRS and the segment failed only the window test. -/
def passiveSynRetry (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let f := x.seg.header.flags
  relistens a p && !reopenedLog p && x.d.verdict == .outsideWindow &&
    f.syn && !f.ack && !f.fin && !f.rst && !f.psh && !f.urg && x.seg.data.isEmpty &&
    (peerSyn p).any (fun syn => syn.seg.header.seq == x.seg.header.seq)

/-- Whether an arrival `x` after the connection log `p` enters a pacing-eligible
invalid-ACK or challenge-ACK check under `LocalConfig.invalidAckPaceMs` (Linux
`tcp_invalid_ratelimit`):
- in-window non-exact `<RST>` challenge attempt (RFC 5961 §3.2),
- PAWS-rejected or out-of-window segment without zero-window allowance that
  occupies no sequence space, or any `<SYN>` in a synchronized non-TIME-WAIT
  state (Linux `syn_challenge`),
- acceptable `<SYN>` challenge attempt outside passive-open SYN-RECEIVED
  (RFC 5961 §4.2),
- unacceptable `<ACK>` outside `[SND.UNA - MAX.SND.WND, SND.NXT]` once our SYN
  was sent, occupying no sequence space (RFC 5961 §5.2).

Segments carrying payload text or `<FIN>` on the ordinary invalid-reply paths
are not eligible, so retransmitted text or `<FIN>` is always answered.
Challenge attempts are eligible before the RFC 5961 §7 count check, so an
unpaced challenge attempt refreshes the shared timestamp even if the count
limit then declines the challenge ACK. -/
def invalidAckPaceEligible (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let ph := phase a p
  let s := x.seg
  let f := s.header.flags
  if !(ph == .synReceived || ph == .synchronized) then false
  else if x.d.action == .process || x.d.action == .reopen || x.d.action == .replyRst then false
  else if f.rst then
    if !rstEchoAccepted cfg a p x then false
    else cfg.rfc5961Rst && s.header.seq != x.d.rcvNxt &&
      rstInCurrentWindow 0 (effectiveRcvWnd a p x) ((s.header.seq - x.d.rcvNxt).toNat : Int)
  else if x.d.verdict == .dropMissingTs then false
  else if passiveSynRetry a p x then !(ourSyns p).isEmpty
  else if timeWait a p && s.isInitialSyn && cfg.rfc6191 &&
      !rfc6191Honor x.d.timestampOffer a p s &&
      x.d.action == .dropSilent && !x.d.throttled then false
  else if x.d.verdict == .rejectSendAck || (!x.d.inWindow && !zeroWindowAllowed x) then
    let synced := ph == .synchronized && !timeWait a p
    (f.syn && synced) || (s.data.isEmpty && !f.syn && !f.fin)
  else if f.syn then
    let passiveRcvd := relistens a p
    !passiveRcvd && cfg.rfc5961Syn
  else if !f.ack then false
  else
    let st := sndState a p
    !(ourSyns p).isEmpty &&
      ackAction cfg.rfc5961Ack (ph == .synReceived) st.una st.nxt
        (ackReach cfg a p) s.header.ack == .replyAck &&
      s.data.isEmpty && !f.fin

/-- One step of the shared per-connection invalid/challenge ACK pacing
timestamp along a connection log. -/
def invalidAckAtStep (cfg : LocalConfig) (a : Agreed) (pace : Nat)
    (p : List Event) (atOpt : Option Nat) (e : Event) : Option Nat :=
  match e with
  | .received x =>
    if invalidAckPaceEligible cfg a p x then
      match atOpt with
      | some at_ => if at_ ≤ x.t && x.t - at_ < pace then some at_ else some x.t
      | none => some x.t
    else atOpt
  | _ => atOpt

/-- Shared per-connection timestamp (ms) of the last unpaced invalid-ACK or
challenge-ACK attempt along `p`, or `none` when pacing is off or no eligible
attempt has occurred. -/
def invalidAckAt (cfg : LocalConfig) (a : Agreed) (p : List Event) : Option Nat :=
  match cfg.invalidAckPaceMs with
  | none => none
  | some pace => (withPrefix p).foldl (fun at_ pe => invalidAckAtStep cfg a pace pe.1 at_ pe.2) none

/-- Whether an eligible invalid-ACK or challenge-ACK attempt at time `t` after
prefix `p` is held back by `cfg.invalidAckPaceMs`. Always `false` when
`cfg.invalidAckPaceMs = none`. -/
def invalidAckPaced (cfg : LocalConfig) (a : Agreed) (p : List Event) (t : Nat) : Bool :=
  match cfg.invalidAckPaceMs with
  | none => false
  | some pace =>
    match invalidAckAt cfg a p with
    | none => false
    | some at_ => decide (at_ ≤ t) && decide (t - at_ < pace)

theorem invalidAckAt_nil (cfg : LocalConfig) (a : Agreed) :
    invalidAckAt cfg a [] = none := by
  unfold invalidAckAt
  cases cfg.invalidAckPaceMs <;> rfl

theorem invalidAckAt_snoc (cfg : LocalConfig) (a : Agreed) (pace : Nat)
    (hpace : cfg.invalidAckPaceMs = some pace) (p : List Event) (e : Event) :
    invalidAckAt cfg a (p ++ [e]) =
      invalidAckAtStep cfg a pace p (invalidAckAt cfg a p) e := by
  simp [invalidAckAt, hpace, Progress.withPrefix_append, List.foldl_append]

theorem invalidAckAt_snoc_nonReceived (cfg : LocalConfig) (a : Agreed) (p : List Event) (e : Event)
    (h : ∀ x, e ≠ .received x) :
    invalidAckAt cfg a (p ++ [e]) = invalidAckAt cfg a p := by
  cases hpace : cfg.invalidAckPaceMs with
  | none => unfold invalidAckAt; rw [hpace]
  | some pace =>
    rw [invalidAckAt_snoc cfg a pace hpace]
    cases e with
    | received x => exact absurd rfl (h x)
    | _ => rfl

theorem invalidAckPaced_none {cfg : LocalConfig} (hnone : cfg.invalidAckPaceMs = none)
    (a : Agreed) (p : List Event) (t : Nat) :
    invalidAckPaced cfg a p t = false := by
  unfold invalidAckPaced
  rw [hnone]

/-- RFC 9293 §3.10.7.4, second, fourth and fifth checks (with RFC 5961
§3.2/§4.2/§5.2 when enabled): what an acceptable segment does in SYN-RECEIVED
and the synchronized states.
* Second check (`f.rst`): with RFC 5961 RST mitigation, an exact-sequence RST
  resets (returns a passive SYN-RECEIVED to LISTEN), a nonexact RST in the
  current window draws a challenge ACK (`ChallengeOk`), and any other RST is
  silently dropped; without mitigation, every RST resets (returns passive
  SYN-RECEIVED to LISTEN).
* Fourth check (`f.syn`): with RFC 5961 SYN mitigation outside a passively
  opened SYN-RECEIVED, a SYN draws a challenge ACK (`ChallengeOk`); otherwise
  a SYN in passive SYN-RECEIVED returns to LISTEN, and a SYN in the window
  resets the connection (`rstClose`).
* Fifth check, ACK (RFC 9293 §3.10.7.4 fifth check). "if the ACK bit is off, drop the segment and return".
  With the RFC 5961 ACK check: `((SND.UNA - MAX.SND.WND) =< SEG.ACK =< SND.NXT)`,
  "All incoming segments whose ACK value doesn't satisfy the above condition
  MUST be discarded and an ACK sent back" (RFC 9293 §3.10.7.4 fifth check). SYN-RECEIVED: "If SND.UNA
  < SEG.ACK =< SND.NXT, then enter ESTABLISHED state", else "form a reset
  segment <SEQ=SEG.ACK><CTL=RST> and send it". Synchronized: "If the ACK acks
  something not yet sent (SEG.ACK > SND.NXT), then send an ACK, drop the
  segment, and return"; otherwise the segment goes on (a duplicate ACK "can
  be ignored"). With `boundAckByAcknowledged`, once our SYN is acknowledged the
  backward reach SND.UNA - MAX.SND.WND stops at the first octet after the SYN:
  MAX.SND.WND is taken as at most the octets acknowledged after it. Under
  `LocalConfig.invalidAckPaceMs`, a zero-length bad-ACK answer after our SYN is
  sent is silently dropped while paced. -/
def SyncedActionOk (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (act : RxAction) : Prop :=
  let s := x.seg
  let f := s.header.flags
  let st := sndState a p
  let passiveRcvd : Bool := relistens a p
  if f.rst = true then
    if cfg.rfc5961Rst = true ∧ s.header.seq ≠ x.d.rcvNxt then
      if rstInCurrentWindow 0 (effectiveRcvWnd a p x) ((s.header.seq - x.d.rcvNxt).toNat : Int)
      then ChallengeOk cfg x.d.throttled act else act = .dropSilent
    else act = (if passiveRcvd then RxAction.toListen else RxAction.reset)
  else if f.syn = true ∧ passiveRcvd = false ∧ cfg.rfc5961Syn = true then ChallengeOk cfg x.d.throttled act
  else if f.syn = true ∧ (passiveRcvd = true ∨ synInWindow a p x = true) then
    act = (if passiveRcvd then RxAction.toListen else RxAction.rstClose)
  else if f.ack = false then act = .dropSilent
  else
    let base := ackAction cfg.rfc5961Ack (phase a p == .synReceived) st.una st.nxt
      (ackReach cfg a p) s.header.ack
    if base == .replyAck && !(ourSyns p).isEmpty && s.data.isEmpty && !f.fin &&
        invalidAckPaced cfg a p x.t then
      act = .dropSilent
    else
      act = base

def ActionOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  let s := x.seg
  let mmsS := pathLimit (cfg.pathVersion net.version) p
  let f := s.header.flags
  let st := sndState a p
  if phase a p != .start && f.rst && !rstEchoAccepted cfg a p x then x.d.action = .dropSilent
  else
    match phase a p with
    | .start =>
      if f.ack = true then
        x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyRst)
      else if f.rst = true then x.d.action = .dropSilent
      else if f.syn = true then
        -- As in SYN-SENT below (`noSendRoom`, RFC 9293 §3.7.1): an initial
        -- <SYN> leaving an effective send MSS of zero at MMS_S now (with
        -- Timestamps counted when locally offered at `x` and carried on `s`)
        -- may be answered with a reset instead of being processed.
        x.d.action = .process ∨
          (noSendRoom mmsS (tsUsedWith x.d.timestampOffer s) s = true ∧ x.d.action = .replyRst)
      else x.d.action = .dropSilent
    | .synSent =>
      let ak := s.header.ack
      if f.ack = true ∧ (le32 ak (st.iss.getD 0) = true ∨ lt32 st.nxt ak = true) then
        x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyRst)
      else if cfg.checkSynSentTsEcho = true ∧ f.ack = true ∧ synSentUnsentEcho cfg p x = true then
        x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyRst)
      else if f.rst = true then
        x.d.action = (if f.ack then RxAction.reset else RxAction.dropSilent)
      else if f.syn = true then
        -- The named exception of `noSendRoom` (RFC 9293 §3.7.1): a SYN or
        -- SYN,ACK leaving an effective send MSS of zero at MMS_S now (the
        -- path limit of the connection's IP version; Timestamps counted
        -- when both this side's SYN and `s` carry them) may be answered with
        -- a reset instead of being processed. For a SYN,ACK (its ACK is
        -- acceptable here) the abort in response is an `AbortCloseOk` cause;
        -- a <SYN> answered so leaves the connection in SYN-SENT.
        x.d.action = .process ∨
          (noSendRoom mmsS (tsUsedWith (ourTsOffered p) s) s = true ∧ x.d.action = .replyRst)
      else x.d.action = .dropSilent
    | .synReceived | .synchronized =>
      let oowPaceable : Bool :=
        (f.syn && phase a p == .synchronized && !timeWait a p) ||
          (s.data.isEmpty && !f.syn && !f.fin)
      let retry := passiveSynRetry a p x
      let oowReplyAction : RxAction :=
        if (retry && (ourSyns p).isEmpty) ||
            ((retry || oowPaceable) && invalidAckPaced cfg a p x.t)
        then .dropSilent else .replyAck
      (timeWait a p = true ∧ s.isInitialSyn = true ∧ f.rst = false ∧
        ((x.d.verdict ≠ .rejectSendAck ∧ x.d.verdict ≠ .dropMissingTs ∧
            (x.d.inWindow = true ∨ (peerFinSeq a p).any (fun fin => lt32 fin s.header.seq) = true) ∧
            twReopenOk x) ∨
         (cfg.rfc6191 = true ∧
            if rfc6191Honor x.d.timestampOffer a p s then twReopenOk x else x.d.action = .dropSilent))) ∨
      (if x.d.verdict = .rejectSendAck then x.d.action = oowReplyAction
       else if x.d.verdict = .dropMissingTs then x.d.action = .dropSilent
       else if f.rst = true ∧ cfg.rfc5961Rst = true then SyncedActionOk cfg a p x x.d.action
       else if x.d.inWindow = true then SyncedActionOk cfg a p x x.d.action
       else if x.d.rcvWnd = 0 ∧ f.syn = false ∧ s.header.seq = x.d.rcvNxt ∧ (f.rst = true ∨ f.urg = true) then
         SyncedActionOk cfg a p x x.d.action
       else
         x.d.action = (if f.rst then RxAction.dropSilent else oowReplyAction) ∨
         (f.syn = true ∧ f.rst = false ∧ cfg.rfc5961Syn = true ∧
           relistens a p = false ∧ ChallengeOk cfg x.d.throttled x.d.action) ∨
         (x.d.rcvWnd = 0 ∧ f.syn = false ∧
           (s.header.seq = x.d.rcvNxt ∨ (f.ack = true ∧ s.header.seq = x.d.rcvNxt + 1)) ∧
           SyncedActionOk cfg a p x x.d.action))

/-- `ActionOk` reads the network only for its IP version (MMS_S, `pathLimit`). -/
theorem actionOk_iff_of_version {n₁ n₂ : Network} (h : n₁.version = n₂.version)
    (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) :
    ActionOk n₁ cfg a p x ↔ ActionOk n₂ cfg a p x := by
  unfold ActionOk; rw [h]

/-- A segment `ActionOk` rejects on both IP versions it rejects on every network. -/
theorem not_actionOk_of_versions {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h4 : ¬ ActionOk (.ipv4 0 0) cfg a p x) (h6 : ¬ ActionOk (.ipv6 0 0) cfg a p x) (net : Network) :
    ¬ ActionOk net cfg a p x := by
  cases net
  · exact fun h => h4 ((actionOk_iff_of_version rfl cfg a p x).mp h)
  · exact fun h => h6 ((actionOk_iff_of_version rfl cfg a p x).mp h)

/- RFC 9293 §3.10.7.2, verbatim:

  -  Set RCV.NXT to SEG.SEQ+1, IRS is set to SEG.SEQ, and any other
     control or text should be queued for processing later.  ISS
     should be selected and a SYN segment sent of the form:

        <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/- RFC 9293 §3.10.7.3, verbatim:

  -  If SND.UNA > ISS (our SYN has been ACKed), change the
     connection state to ESTABLISHED, form an ACK segment

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

  -  and send it.  Data or controls that were queued for
     transmission MAY be included.  Some TCP implementations
     suppress sending this segment when the received segment
     contains data that will anyways generate an acknowledgment in
     the later processing steps, saving this extra acknowledgment of
     the SYN from being sent.  If there are other controls or text
     in the segment, then continue processing at the sixth step
     under Section 3.10.7.4 where the URG bit is checked; otherwise,
     return.

  -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

        <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/- RFC 9293 §3.8.6.1, verbatim:

  When the receiving TCP peer has a zero window and a segment arrives,
  it must still send an acknowledgment showing its next expected
  sequence number and current window (zero).
-/

/-- The reply an arriving segment owes, if any: the ACK or reset its action
names, on processing a SYN the <SYN,ACK> (§3.10.7.2, §3.10.7.3 "enter
SYN-RECEIVED, form a SYN,ACK segment ... and send it") or, when it
acknowledges this side's SYN, the ACK of §3.10.7.3 ("form an ACK segment
<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK> and send it"), which "Some TCP
implementations suppress ... when the received segment contains data that
will anyways generate an acknowledgment", so it is owed only for a segment
with neither data nor FIN; and on processing an outside-window zero-window
segment in a synchronized state, the mandatory ACK of §3.8.6.1. -/
def demandedReply (a : Agreed) (p : List Event) (x : Rx) : Option Reply :=
  match x.d.action with
  | .replyAck => if passiveSynRetry a p x then some .synAck else some (.ack x.d.rcvNxt)
  | .replyRst | .rstClose => some (.rst x.seg)
  | .process =>
    match phase a p with
    | .start => some .synAck
    | .synSent =>
      if x.seg.header.flags.ack then
        if x.seg.data.isEmpty && !x.seg.header.flags.fin then some .ackData else none
      else some .synAck
    | .synReceived | .synchronized =>
      if x.d.verdict == .outsideWindow then some (.ack x.d.rcvNxt) else none
  | _ => none

theorem demandedReply_ordinary {a p x} (action : x.d.action = .replyAck)
    (ordinary : passiveSynRetry a p x = false) :
    demandedReply a p x = some (.ack x.d.rcvNxt) := by
  simp [demandedReply, action, ordinary]

theorem demandedReply_retry {a p x} (action : x.d.action = .replyAck)
    (retry : passiveSynRetry a p x = true) :
    demandedReply a p x = some .synAck := by
  simp [demandedReply, action, retry]

/- RFC 9293 §3.10.7.4, verbatim:

  o  In general, the processing of received segments MUST be
     implemented to aggregate ACK segments whenever possible
     (MUST-58).  For example, if the TCP endpoint is processing a
     series of queued segments, it MUST process them all before
     sending any ACK segments (MUST-59).
-/

/- RFC 9293 §3.10.7.4, verbatim:

         o  For implementations that do not follow RFC 5961, the
            original behavior described in RFC 793 follows in this
            paragraph.  If the SYN is in the window it is an error: send
            a reset, any outstanding RECEIVEs and SEND should receive
            "reset" responses, all segment queues should be flushed, the
            user should also receive an unsolicited general "connection
            reset" signal, enter the CLOSED state, delete the TCB, and
            return.
-/

/- RFC 9293 §3.10.7.4 (Second, check the RST bit), verbatim:

   o  If the RST bit is set, then any outstanding RECEIVEs and
      SEND should receive "reset" responses.  All segment queues
      should be flushed.  Users should also receive an unsolicited
      general "connection reset" signal.  Enter the CLOSED state,
      delete the TCB, and return.
-/

/-- Remove the first queued `.rst orig` reply in `o` that segment `s` answers
under `RstFormOk` (RFC 9293 §3.10.7.4 fifth check), preserving the order of all
remaining owed replies. -/
def removeAnsweredRst (s : Segment) : List Reply → Option (List Reply)
  | [] => none
  | .rst orig :: rest =>
    if RstFormOk orig s then some rest
    else (removeAnsweredRst s rest).map (.rst orig :: ·)
  | r :: rest => (removeAnsweredRst s rest).map (r :: ·)

/-- The arrival `x`, processed after the log `p`, takes the connection out
of SYN-RECEIVED into ESTABLISHED: the log is in SYN-RECEIVED and is
established once `x` is on it, so `x` acknowledged our SYN (§3.10.7.4 fifth
check). -/
def entersEstablished (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  phase a p == .synReceived && established a (p ++ [.received x])

/-- An owed reply once our SYN is acknowledged: a <SYN,ACK> still owed is
owed as the ACK of the peer's SYN, `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`
(§3.10.7.3), with RCV.NXT as `n`; every other reply is unchanged. -/
def Reply.settled (n : UInt32) : Reply → Reply
  | .synAck => .ack n
  | r => r

/-- Settle handshake replies on establishment, preserving the order of all other replies. -/
def settleOwed (a : Agreed) (p : List Event) (x : Rx) (o : List Reply) : List Reply :=
  if entersEstablished a p x then
    if (ourSyns p).any (·.isSynAck) then o.filter (· != .synAck)
    else o.map (Reply.settled x.d.rcvNxt)
  else o

theorem map_settled_of_no_synAck (n : UInt32) :
    ∀ o : List Reply, Reply.synAck ∉ o → o.map (Reply.settled n) = o
  | [], _ => rfl
  | r :: rest, h => by
    have h1 : r ≠ .synAck := by rintro rfl; exact h (by simp)
    have h2 : Reply.synAck ∉ rest := fun m => h (by simp [m])
    rw [List.map_cons, map_settled_of_no_synAck n rest h2]
    cases r with
    | synAck => exact absurd rfl h1
    | ack _ | ackData | rst _ => rfl

/-- Outside SYN-RECEIVED nothing is settled. -/
theorem settleOwed_of_phase {a : Agreed} {p : List Event} (x : Rx) (o : List Reply)
    (h : phase a p ≠ .synReceived) : settleOwed a p x o = o := by
  have hne : (phase a p == .synReceived) = false := by
    cases hp : phase a p <;> simp_all
  simp [settleOwed, entersEstablished, hne]

/-- Before the peer's SYN is processed nothing is settled. -/
theorem settleOwed_of_peerSyn_none {a : Agreed} {p : List Event} (x : Rx) (o : List Reply)
    (h : peerSyn p = none) : settleOwed a p x o = o := by
  apply settleOwed_of_phase
  unfold phase established
  rw [h]
  simp only [Option.isSome_none, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem settleOwed_of_not_enters {a : Agreed} {p : List Event} {x : Rx} (o : List Reply)
    (h : entersEstablished a p x = false) : settleOwed a p x o = o := by
  simp [settleOwed, h]

private theorem sndState_snoc_settle (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  have aux : ∀ acc l, withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [withPrefixAux]
    | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]
  simp [sndState, withPrefix, aux]

/-- Only a processed arrival settles: our SYN's acknowledgment latch moves
only on a processed ACK. -/
theorem settleOwed_of_not_process {a : Agreed} {p : List Event} {x : Rx} (o : List Reply)
    (h : x.d.action ≠ .process) : settleOwed a p x o = o := by
  unfold settleOwed entersEstablished
  cases hph : (phase a p == .synReceived)
  · rfl
  · simp only [beq_iff_eq] at hph
    have key : established a p = false ∧ (peerSyn p).isSome = true := by
      unfold phase at hph
      cases h1 : established a p
      · cases h2 : (peerSyn p).isSome
        · simp only [h1, h2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hph
          split at hph <;> cases hph
        · exact ⟨rfl, rfl⟩
      · simp only [h1, Bool.true_or, ↓reduceIte] at hph
        cases hph
    have hsa : (sndState a p).synAcked = false := by
      have := key.1
      unfold established at this
      rw [key.2, Bool.true_and] at this
      exact this
    have hb : (x.d.action == .process) = false := by simpa using h
    have hsame : (sndState a (p ++ [.received x])).synAcked = (sndState a p).synAcked := by
      rw [sndState_snoc_settle]
      simp only [sndStep, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hest : established a (p ++ [.received x]) = false := by
      unfold established
      rw [hsame, hsa, Bool.and_false]
    simp [hest]

/-- Before our first SYN no arrival settles an owed reply: our SYN cannot be
acknowledged yet. -/
theorem settleOwed_of_ourSyns_nil {a : Agreed} {p : List Event} (x : Rx) (o : List Reply)
    (h : ourSyns p = []) : settleOwed a p x o = o := by
  apply settleOwed_of_not_enters
  have hrx : ourSyns (p ++ [.received x]) = ourSyns p := by
    unfold ourSyns txs
    rw [List.filterMap_append]
    simp [Event.tx?]
  have hsa := sndState_synAcked_false_of_ourSyns_nil a (p ++ [.received x]) (by rw [hrx]; exact h)
  simp [entersEstablished, established, hsa]

/-- With no <SYN,ACK> owed, nothing is settled. -/
theorem settleOwed_of_no_synAck (a : Agreed) (p : List Event) (x : Rx) {o : List Reply}
    (h : Reply.synAck ∉ o) : settleOwed a p x o = o := by
  unfold settleOwed
  split
  · split
    · exact List.filter_eq_self.mpr (fun q member => by
        apply bne_iff_ne.mpr
        exact fun same => h (same ▸ member))
    · exact map_settled_of_no_synAck _ o h
  · rfl

/-- What settling leaves owed: each reply was owed before, or is the ACK an
owed <SYN,ACK> became. -/
theorem mem_settleOwed {a : Agreed} {p : List Event} {x : Rx} {l : List Reply} {q : Reply}
    (h : q ∈ settleOwed a p x l) : q ∈ l ∨ (q = .ack x.d.rcvNxt ∧ Reply.synAck ∈ l) := by
  unfold settleOwed at h
  split at h
  · split at h
    · exact .inl (List.mem_filter.mp h).1
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 h
      cases q0 with
      | synAck => exact .inr ⟨rfl, hq0⟩
      | ack _ | ackData | rst _ => exact .inl hq0
  · exact .inl h

theorem mem_settleOwed_rst {a : Agreed} {p : List Event} {x : Rx} {l : List Reply} {o : Segment}
    (h : Reply.rst o ∈ settleOwed a p x l) : Reply.rst o ∈ l := by
  rcases mem_settleOwed h with h | ⟨h, _⟩
  · exact h
  · cases h

@[simp] theorem settleOwed_nil (a : Agreed) (p : List Event) (x : Rx) : settleOwed a p x [] = [] :=
  settleOwed_of_no_synAck a p x (by simp)

/-- A segment answering the first reply can also answer a later one.
An ordinary ACK continues to aggregate the queued ACKs. A SYN-ACK answering
an owed SYN-ACK also covers ordinary ACKs through its acknowledgment
number. The ACK completing an active open keeps its own sequence rule. -/
def Reply.coalesces (head : Reply) (s : Segment) (queued : Reply) : Bool :=
  match head with
  | .ack _ =>
    queued.isAck || (queued == .synAck && s.isSynAck && !s.header.flags.rst && !s.header.flags.fin)
  | .ackData => queued.isAck
  | .synAck =>
    match queued with
    | .ack n =>
      s.header.flags.syn && s.header.flags.ack && !s.header.flags.rst &&
        !s.header.flags.fin && le32 n s.header.ack
    | _ => false
  | .rst _ => false

/-- Repeated requests share the outstanding SYN,ACK, keeping older replies first. -/
def queueDemand (pending : List Reply) (r : Reply) (isRepeat : Bool) : List Reply :=
  if isRepeat && r == .synAck && pending.contains r then pending else pending ++ [r]

theorem queueDemand_repeated {pending : List Reply} {r : Reply} {isRepeat : Bool}
    (shared : isRepeat = true ∧ r = .synAck ∧ r ∈ pending) :
    queueDemand pending r isRepeat = pending := by
  obtain ⟨rfl, rfl, member⟩ := shared
  simp [queueDemand, member]

theorem queueDemand_ordinary {pending : List Reply} {r : Reply} {isRepeat : Bool}
    (fresh : ¬ (isRepeat = true ∧ r = .synAck ∧ r ∈ pending)) :
    queueDemand pending r isRepeat = pending ++ [r] := by
  simp only [queueDemand, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
    and_assoc, ite_eq_right fresh]

@[simp] theorem mem_queueDemand {pending : List Reply} {r q : Reply} {isRepeat : Bool} :
    q ∈ queueDemand pending r isRepeat ↔ q ∈ pending ∨ q = r := by
  by_cases shared : isRepeat = true ∧ r = .synAck ∧ r ∈ pending
  · rw [queueDemand_repeated shared]
    obtain ⟨_, _, member⟩ := shared
    exact ⟨Or.inl, fun h => h.elim id (fun same => same.symm ▸ member)⟩
  · simp [queueDemand_ordinary shared]

theorem queueDemand_append (pending : List Reply) (r : Reply) (isRepeat : Bool) :
    ∃ extra, queueDemand pending r isRepeat = pending ++ extra := by
  by_cases shared : isRepeat = true ∧ r = .synAck ∧ r ∈ pending
  · exact ⟨[], by rw [queueDemand_repeated shared, List.append_nil]⟩
  · exact ⟨[r], queueDemand_ordinary shared⟩

/-- A segment that only acknowledges: ACK set, no SYN, FIN or RST and no
data. A keep-alive is a probe at SND.NXT-1 (§3.8.4), not an acknowledgment
of an arrival. -/
def bareAck (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  s.header.flags.ack && !s.header.flags.syn && !s.header.flags.fin && !s.header.flags.rst &&
  s.data.isEmpty && !keepAliveForm (sndState a p) s

/-- A standalone acknowledgment at SND.MAX and RCV.NXT can answer its own
request while the retransmission of a previously sent SYN,ACK is held. The
endpoint checks the configured threshold against its timer history. -/
def retryAckForm (a : Agreed) (p : List Event) (s : Segment) : List Reply → Bool
  | .synAck :: rest =>
    bareAck a p s && (ourSyns p).any (·.isSynAck) && s.header.seq == (sndState a p).nxt &&
      (receiveState a p).any (fun q => s.header.ack == q.next) && rest.contains (.ack s.header.ack)
  | _ => false

/-- One entry's effect on the owed replies. A sent RST matching any owed
`.rst orig` via `RstFormOk` answers and removes that `.rst orig` while keeping
the order of remaining owed replies; otherwise a sent segment discharges the
first one, and an ACK also discharges every other owed ACK, since one ACK
answers them all (MUST-58, MUST-59: "it MUST process them all before sending
any ACK segments"). The bare ACK sent while a <SYN,ACK> retransmission is held
(`retryAckForm`) is at RCV.NXT, so it too discharges every owed ACK and
leaves the <SYN,ACK> owed. The reset of `rstClose` flushes the replies owed before
it: §3.10.7.4 "send a reset, ... all segment queues should be flushed, ...
enter the CLOSED state", so that reset is the one reply still owed. Likewise,
a received segment that ends the incarnation (`.reset`, `.toListen`, `.reopen`)
flushes all queued replies (§3.10.7.4: "All segment queues should be flushed",
"Enter the CLOSED state, delete the TCB, and return"), just as `.closed` does.
A processed arrival that enters ESTABLISHED from SYN-RECEIVED turns an owed
<SYN,ACK> into the ACK of the peer's SYN (`settleOwed`, §3.10.7.4 fifth
check). -/
def owedStep (a : Agreed) (o : List Reply) (pe : List Event × Event) : List Reply :=
  match pe.2 with
  | .received x =>
    if x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen then []
    else
      match demandedReply a pe.1 x with
      | some r =>
        if x.d.action == .rstClose then [r]
        else queueDemand (settleOwed a pe.1 x o) r (x.d.action == .replyAck)
      | none => settleOwed a pe.1 x o
  | .sent x =>
    if x.seg.header.flags.rst then
      match removeAnsweredRst x.seg o with
      | some o' => o'
      | none =>
        match o with
        | [] => []
        | r :: rest => if r.isAck then rest.filter (fun q => !q.isAck) else rest
    else
      match o with
      | [] => []
      | r :: rest =>
        if retryAckForm a pe.1 x.seg (r :: rest) then
          (r :: rest).filter (fun q => !q.isAck)
        else rest.filter (fun q => !(r.coalesces x.seg q))
  | .closed _ _ => []
  | .cwndReduced _ | .pathMtuReduced _ _ | .pathMtuConfirmed _ _ | .pathProbeRequested _ _ _
  | .closeRequested _ => o

theorem Replies.owedStep_received_mem {a pre rx} {old : List Reply} {q : Reply}
    (member : q ∈ owedStep a old (pre, .received rx)) :
    q ∈ settleOwed a pre rx old ∨ demandedReply a pre rx = some q := by
  unfold owedStep at member
  dsimp only at member
  split at member
  · cases member
  · cases demand : demandedReply a pre rx with
    | none => rw [demand] at member; exact .inl member
    | some reply =>
      rw [demand] at member
      change q ∈ (if rx.d.action == .rstClose then [reply] else queueDemand _ reply _) at member
      split at member
      · exact .inr (congrArg some (List.mem_singleton.mp member).symm)
      · rcases mem_queueDemand.mp member with kept | rfl
        · exact .inl kept
        · exact .inr rfl

/-- The replies owed after the log, oldest first. -/
def owedReplies (a : Agreed) (tr : List Event) : List Reply :=
  (withPrefix tr).foldl (owedStep a) []

/- RFC 9293 §3.10.7.4, verbatim:

  o  If an incoming segment is not acceptable, an acknowledgment
     should be sent in reply (unless the RST bit is set, if so
     drop the segment and return):

     <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>
-/

/- RFC 9293 §3.8.5, verbatim:

   The method employs an urgent field that is carried in all segments
   transmitted.  The URG control flag indicates that the urgent field is
   meaningful and must be added to the segment sequence number to yield
   the urgent pointer.  The absence of this flag indicates that there is
   no urgent data outstanding.
-/

/- RFC 1122 §4.2.3.2, verbatim:

   A host that is receiving a stream of TCP data segments can
   increase efficiency in both the Internet and the hosts by
   sending fewer than one ACK (acknowledgment) segment per data
   segment received; this is known as a "delayed ACK" [TCP:5].
-/

/- RFC 9293 §3.8.6.3, verbatim:

   A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
   should not be excessively delayed; in particular, the delay MUST be
   less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
   least every second full-sized segment or 2*RMSS bytes of new data
   (where RMSS is the MSS specified by the TCP endpoint receiving the
   segments to be acknowledged, or the default value if not specified)
   (SHLD-19).
-/

/-- A sent segment is the reply `r` after the log `p`, with every field the
RFC fixes. For `.ack`, any segment carrying `ACK` with `ack >= rcvNxt`
(`RcvNxtOk`) and `RST` clear delivers the owed acknowledgment. This
includes piggybacked acknowledgments, retransmissions, and keep-alive
probes (RFC 1122 §4.2.3.2, RFC 9293 §3.8.6.3). While our SYN is
unacknowledged (SYN-RECEIVED, or FIN-WAIT-1 entered by a CLOSE in
SYN-RECEIVED), a retransmitted SYN-ACK at ISS with no FIN and no text also
delivers it (RFC 9293 §3.10.4, §3.8.1, §3.10.7.4). -/
def ReplyOk (a : Agreed) (p : List Event) (s : Segment) : Reply → Prop
  | .ack rcvNxt =>
    s.header.flags.ack = true ∧
    (s.header.flags.syn = false ∨
      ((sndState a p).synAcked = false ∧ (sndState a p).iss = some s.header.seq ∧
        s.header.flags.fin = false ∧ s.data = [])) ∧
    s.header.flags.rst = false ∧ le32 rcvNxt s.header.ack = true ∧ RcvNxtOk a p s.header.ack ∧
    ((sndState a p).iss = none → s.header.flags.fin = false ∧ s.data = [])
  | .ackData =>
    s.header.flags.ack = true ∧ s.header.flags.syn = false ∧ s.header.flags.rst = false ∧
    s.header.seq = (sndState a p).nxt ∧ RcvNxtOk a p s.header.ack
  | .synAck =>
    s.header.flags.syn = true ∧ s.header.flags.ack = true ∧ s.header.flags.rst = false ∧
    s.header.flags.fin = false
  | .rst o => RstFormOk o s

/-- The last segment sent or received. -/
def lastRxTx (tr : List Event) : Option Event :=
  (tr.filter fun e => match e with
    | .sent _ | .received _ => true
    | _ => false).getLast?

/-- The last segment received owes the reset of `rstClose`, not yet sent. -/
def awaitingRstClose (tr : List Event) : Bool :=
  match lastRxTx tr with
  | some (.received r) => r.d.action == .rstClose
  | _ => false

/-- The connection is over: deleted (`Event.closed`), reset by the peer,
returned to LISTEN, reopened as a new connection, or closed after the reset
of `rstClose` went out. -/
def ended (tr : List Event) : Bool :=
  (withPrefix tr).any fun pe =>
    match pe.2 with
    | .closed _ _ => true
    | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
    | .sent _ => awaitingRstClose pe.1
    | .cwndReduced _ | .pathMtuReduced _ _ | .pathMtuConfirmed _ _ | .pathProbeRequested _ _ _
    | .closeRequested _ => false

/- RFC 9293 §3.10.5, verbatim:

  3.10.5.  ABORT Call

     CLOSED STATE (i.e., TCB does not exist)

     *  If the user should not have access to such a connection, return
        "error: connection illegal for this process".

     *  Otherwise, return "error: connection does not exist".

     LISTEN STATE

     *  Any outstanding RECEIVEs should be returned with "error:
        connection reset" responses.  Delete TCB, enter CLOSED state, and
        return.

     SYN-SENT STATE

     *  All queued SENDs and RECEIVEs should be given "connection reset"
        notification.  Delete the TCB, enter CLOSED state, and return.

     SYN-RECEIVED STATE

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     CLOSE-WAIT STATE

     *  Send a reset segment:

        <SEQ=SND.NXT><CTL=RST>

     *  All queued SENDs and RECEIVEs should be given "connection reset"
        notification; all segments queued for transmission (except for the
        RST formed above) or retransmission should be flushed.  Delete the
        TCB, enter CLOSED state, and return.

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Respond with "ok" and delete the TCB, enter CLOSED state, and
        return.
-/

/-- This side may reset the connection itself, with
`<SEQ=SND.NXT><CTL=RST>`: in SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2 and CLOSE-WAIT (§3.10.5 ABORT); in CLOSING, LAST-ACK and
TIME-WAIT ABORT deletes the connection without a reset. -/
def abortMayRst (a : Agreed) (p : List Event) : Bool :=
  synced a p && !closing a p && !lastAck a p && !timeWait a p

/-- The last entry is an <RST> this side sent of its own accord, not as an
owed reply, so the connection must now be deleted (§3.10.5: "Send a reset
segment ... Delete the TCB, enter CLOSED state, and return"). An <RST> is
the owed reply only when the oldest reply owed is a reset and the <RST> has
the form `RstFormOk` gives that reset; any other <RST> is this side's own,
also while a reply is owed, which §3.10.5 flushes ("all segments queued for
transmission (except for the RST formed above) ... should be flushed"). -/
def pendingAbort (a : Agreed) (p : List Event) : Bool :=
  match p.getLast? with
  | some (.sent t) =>
    t.seg.header.flags.rst &&
    !((owedReplies a p.dropLast).any fun q =>
      match q with
      | .rst o => decide (RstFormOk o t.seg)
      | _ => false)
  | _ => false

/- RFC 7323 §5.3, verbatim:

  R1)  If there is a Timestamps option in the arriving segment,
       SEG.TSval < TS.Recent, TS.Recent is valid (see later
       discussion), and if the RST bit is not set, then treat the
       arriving segment as not acceptable:

          Send an acknowledgment in reply as specified in Section 3.9
          of [RFC0793], page 69, and drop the segment.

          Note: it is necessary to send an <ACK> segment in order to
          retain TCP's mechanisms for detecting and recovering from
          half-open connections.  For an example, see Figure 10 of
          [RFC0793].

  R2)  If the segment is outside the window, reject it (normal TCP
       processing).

  R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
-/

/- RFC 3168 §6.1.3, verbatim:

  6.1.3.  The TCP Receiver

     When TCP receives a CE data packet at the destination end-system, the
     TCP data receiver sets the ECN-Echo flag in the TCP header of the
     subsequent ACK packet.  If there is any ACK withholding implemented,
     as in current "delayed-ACK" TCP implementations where the TCP
     receiver can send an ACK for two arriving data packets, then the
     ECN-Echo flag in the ACK packet will be set to '1' if the CE
     codepoint is set in any of the data packets being acknowledged.  That
     is, if any of the received data packets are CE packets, then the
     returning ACK has the ECN-Echo flag set.

     To provide robustness against the possibility of a dropped ACK packet
     carrying an ECN-Echo flag, the TCP receiver sets the ECN-Echo flag in
     a series of ACK packets sent subsequently.  The TCP receiver uses the
     CWR flag received from the TCP sender to determine when to stop
     setting the ECN-Echo flag.

     After a TCP receiver sends an ACK packet with the ECN-Echo bit set,
     that TCP receiver continues to set the ECN-Echo flag in all the ACK
     packets it sends (whether they acknowledge CE data packets or non-CE

     data packets) until it receives a CWR packet (a packet with the CWR
     flag set).  After the receipt of the CWR packet, acknowledgments for
     subsequent non-CE data packets do not have the ECN-Echo flag set. If
     another CE packet is received by the data receiver, the receiver
     would once again send ACK packets with the ECN-Echo flag set.  While
     the receipt of a CWR packet does not guarantee that the data sender
     received the ECN-Echo message, this does suggest that the data sender
     reduced its congestion window at some point *after* it sent the data
     packet for which the CE codepoint was set.

     We have already specified that a TCP sender is not required to reduce
     its congestion window more than once per window of data.  Some care
     is required if the TCP sender is to avoid unnecessary reductions of
     the congestion window when a window of data includes both dropped
     packets and (marked) CE packets.  This is illustrated in [Floyd98].
-/

/- RFC 5961 §3.2, verbatim:

      After sending the challenge ACK, TCP MUST drop the unacceptable
      segment and stop processing the incoming packet further.  Further
      segments destined to this connection will be processed as normal.
-/

/-- The "in window" verdict under `cfg`'s acceptability switches
(`acceptWindowOverlap`, `acceptRightEdgeEmpty`). When both switches are off,
this is `InWindowOk`. -/
abbrev InWindowOkWith (cfg : LocalConfig) (rw : RcvWindow) (s : Segment)
    (inWindow : Bool) : Prop :=
  InWindowOkFlags cfg.acceptWindowOverlap cfg.acceptRightEdgeEmpty rw s inWindow

/-- The decision on an arriving segment `x` after the log `p` is allowed.

* The octets decode as the segment (`Received`).
* The TSval used: for a handshake SYN, one of its TSvals or none if it has
  none (Appendix D, RFC 7323 §4.3); otherwise `PawsTsInput` with Snd.TS.OK.
* The verdict follows `rxEffect`, or is the silent drop of a segment
  missing its TSopt (RFC 7323 §3.2); invalidation meets `InvalidateOk`.
* An RST echo is selected from its TSopts for the optional stricter
  acceptance policy (§5.2); its TSval never controls that policy or PAWS.
* The action meets `ActionOk`; an RTT sample meets `RttmOk`. A SYN the
  address rules silence is dropped with no reply instead (§3.9.2.3,
  MUST-57, MUST-63, `discardsSyn`): a SYN IP reports as addressed to a
  broadcast or multicast address or from a source invalid as a source
  (`Arrival`), or on a connection whose local address TCP recognizes as a
  multicast or limited broadcast address (`Network.localGroup`).
* In SYN-RECEIVED and the synchronized states: the window verdict meets
  `InWindowOk` against RCV.NXT, RCV.WND and every <ACK> this side sent
  (RFC 7323 §2.4 rule 1, RFC 9293 Table 6); RCV.NXT is one the log allows
  (`RcvNxtOk`); RCV.WND is one the window field can announce (RFC 7323
  §2.3, SEG.WND = RCV.WND >> Rcv.Wind.Shift in 16 bits). Before them a
  segment is in window exactly when it is a SYN.
* ECN (RFC 3168 §6.1.1, §6.1.3, §6.1.5; RFC 5961 §§3.2, 4.2, 5.2): a CE mark
  can be honored only if present on a non-RST segment; on an accepted and
  processed (`action = .process`) data segment it MUST be honored when
  `ecnRequired`; rejected/dropped segments stop processing and do not force CE
  honoring; out-of-window segments may be ignored ("SHOULD ignore the CE
  codepoint on out-of-window packets", RFC 3168 §6.1.5). -/
def RecvOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  let sy := synced a p
  Received net x.bytes (.accept x.seg) ∧
  (if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
   else x.d.rstEcho = none) ∧
  (if isHandshakeSyn p x then OptionChoice (x.seg.tsValues.map (·.1)) x.d.tsVal
   else PawsTsInput (tsOkNow a p) x.seg x.d.tsVal) ∧
  (x.d.verdict = (rxEffect a (tsState a p) p x).1 ∨
    (x.d.verdict = .dropMissingTs ∧ missingTs a p x = true)) ∧
  InvalidateOk a p x ∧ ReceiveQueueOk a p x ∧
  RttmOk net cfg a p x ∧
  (if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
    x.d.action = .dropSilent
   else ActionOk net cfg a p x) ∧
  (x.d.ceHonored = true → x.ce = true ∧ sy = true ∧ x.seg.header.flags.rst = false) ∧
  (sy = false → x.d.inWindow = x.seg.isSyn) ∧
  (sy = true →
    InWindowOkWith cfg { rcvNxt := x.d.rcvNxt, rcvWnd := x.d.rcvWnd, sentAcks := sentAcks a p }
      x.seg x.d.inWindow ∧
    RcvNxtOk a p x.d.rcvNxt ∧
    x.d.rcvWnd < 65536 * 2 ^ rcvShiftNow a p ∧
    (x.ce = true → x.d.verdict = .accept → x.d.action = .process → x.seg.data ≠ [] →
      ecnRequired p = true → x.d.ceHonored = true))

theorem RecvOk.action {net cfg a p x} (recv : RecvOk net cfg a p x) :
    if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
      x.d.action = .dropSilent else ActionOk net cfg a p x := by
  repeat first | exact recv.1 | replace recv := recv.2

theorem RecvOk.rcvNxt {net cfg a p x} (recv : RecvOk net cfg a p x) (sync : synced a p = true) :
    RcvNxtOk a p x.d.rcvNxt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, window⟩ := recv
  exact (window sync).2.1

/-! ## Sending rules -/

/-- The peer's initial <SYN> carried an option: `p` holds for it. -/
def peerInitialSynHas (tr : List Event) (p : Segment → Bool) : Bool :=
  match peerInitialSyn tr with
  | some s => p s
  | none => false

/- RFC 7323 §2.4, verbatim:

  2.4.  Addressing Window Retraction

     When a non-zero scale factor is in use, there are instances when a
     retracted window can be offered -- see Appendix F for a detailed
     example.  The end of the window will be on a boundary based on the
     granularity of the scale factor being used.  If the sequence number
     is then updated by a number of bytes smaller than that granularity,
     the TCP will have to either advertise a new window that is beyond
     what it previously advertised (and perhaps beyond the buffer) or will
     have to advertise a smaller window, which will cause the TCP window
     to shrink.  Implementations MUST ensure that they handle a shrinking
     window, as specified in Section 4.2.2.16 of [RFC1122].

     For the receiver, this implies that:

     1)  The receiver MUST honor, as in window, any segment that would
         have been in window for any <ACK> sent by the receiver.

     2)  When window scaling is in effect, the receiver SHOULD track the
         actual maximum window sequence number (which is likely to be
         greater than the window announced by the most recent <ACK>, if
         more than one segment has arrived since the application consumed
         any data in the receive buffer).

     On the sender side:

     3)  The initial transmission MUST be within the window announced by
         the most recent <ACK>.

     4)  On first retransmission, or if the sequence number is out of
         window by less than 2^Rcv.Wind.Shift, then do normal
         retransmission(s) without regard to the receiver window as long
         as the original segment was in window when it was sent.

     5)  Subsequent retransmissions MAY only be sent if they are within
         the window announced by the most recent <ACK>.
-/

/- RFC 9293 §3.8.6.1, verbatim:

  The sending TCP peer must regularly transmit at least one octet of
  new data (if available), or retransmit to the receiving TCP peer even
  if the send window is zero, in order to "probe" the window.  This
  retransmission is essential to guarantee that when either TCP peer
  has a zero window the reopening of the window will be reliably
  reported to the other.  This is referred to as Zero-Window Probing
  (ZWP) in other documents.

  Probing of zero (offered) windows MUST be supported (MUST-36).
-/

/-- Every data octet of `s` is within the peer's window (RFC 7323 §2.4):

* an initial transmission within the window of the most recent <ACK>
  (rule 3);
* a retransmission without regard to the window if its original was in
  window when it was sent, and it is the first retransmission or out of
  window by less than 2^Rcv.Wind.Shift (rule 4). The rule is about the
  receiver's retracted window, whose end "will be on a boundary based on
  the granularity of the scale factor being used": the Rcv.Wind.Shift it
  names is the data receiver's, which this sender holds as Snd.Wind.Shift
  (§2.3: the peer's shift.cnt is stored in Snd.Wind.Shift);
* other retransmissions only within that window (rule 5);
* a zero window is probed with one octet, the one at SND.UNA: new data if
  nothing is outstanding, else a retransmission (RFC 9293 §3.8.6.1,
  MUST-36: "must regularly transmit at least one octet of new data (if
  available), or retransmit ... even if the send window is zero"). Rule 3
  keeps every other initial transmission inside the window, so the probe is
  the one octet §3.8.6.1 requires and no more.

Before a window has been set there is none, and data may go only in a SYN
segment. Reset diagnostic text is outside stream flow control (§3.5.3). -/
def DataWindowOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  if keepAliveForm (sndState a p) s then True else
  s.header.flags.rst = false →
  ∀ i < s.data.length,
    let y := s.firstDataSeq + UInt32.ofNat i
    match peerAckWindow a p with
    | none => s.header.flags.syn = true
    | some (ak, w) =>
      let off := (y - ak).toNat
      let distance := if off < w then 0
        else if lt32 y ak then (ak - y).toNat
        else off - w + 1
      off < w ∨ (w = 0 ∧ off = 0) ∨
      (sentBefore a p y = true ∧ OrigInWindow a p y ∧
        (sendCount a p y = 1 ∨ distance < 2 ^ sndShiftNow a p))

/-
RFC 9293 §3.8.6, verbatim:

  A TCP receiver SHOULD NOT shrink the window, i.e., move the right
  window edge to the left (SHLD-14).  However, a sending TCP peer MUST
  be robust against window shrinking, which may cause the "usable
  window" (see Section 3.8.6.2.1) to become negative (MUST-34).

  If this happens, the sender SHOULD NOT send new data (SHLD-15), but
  SHOULD retransmit normally the old unacknowledged data between
  SND.UNA and SND.UNA+SND.WND (SHLD-16).  The sender MAY also
  retransmit old data beyond SND.UNA+SND.WND (MAY-7), but SHOULD NOT
  time out the connection if data beyond the right window edge is not
  acknowledged (SHLD-17).  If the window shrinks to zero, the TCP
  implementation MUST probe it in the standard way (described below)
  (MUST-35).

RFC 9293 §3.8, verbatim:

  The window sent in each segment indicates the range of sequence
  numbers the sender of the window (the data receiver) is currently
  prepared to accept.
-/

/-
The window a segment offers is the range SEG.ACK to SEG.ACK + SEG.WND
(scaled by Snd.Wind.Shift, RFC 7323 §2.3). The right edge is where the peer
says its buffer ends. §3.8.6 allows the peer to move that edge left (a shrink)
and then forgives a sender whose data already sits past it. It never lets a
sender put data past an edge the peer did not offer.

`DataWindowOk` judges sends against SND.UNA + SND.WND, with SND.WND kept by
the literal update rule of §3.10.7.4: SND.WND is taken only from a segment
that passes the SND.WL1/SND.WL2 test. An ACK that advances SND.UNA on a
segment that fails that test (SEG.SEQ < SND.WL1) moves SND.UNA and keeps
SND.WND, so SND.UNA + SND.WND slides right by the octets acknowledged, to a
point no segment of the peer offered. `OfferedEdgeOk` is the rule that
catches it: every data octet sent lies before the highest right edge any
processed, acceptable ACK of the peer offered so far.

Which segments offer an edge: every processed segment with ACK whose SEG.ACK
is acceptable for a window update (SND.UNA =< SEG.ACK =< SND.NXT,
§3.10.7.4), whether or not it passes the SND.WL1/SND.WL2 test, since the
test only orders updates and does not make the peer's offer untrue; and, in a
simultaneous open, the peer's processed initial SYN, which sets SND.WND from
SND.UNA (§3.10.7.3 fourth check). The highest such edge is the largest in
sequence order (`lt32`): offered edges only move right as the peer's ACK
advances, and the rule needs no more than that maximum.

The effective send window is measured from SND.UNA to the last adopted
edge SND.WL2 + SND.WND. An accepted shrink moves this edge left, while a
stale ACK retains it. Its width is sub0(edge, SND.UNA), kept step by step
(`SndState.effWnd`, `effectiveWindow`).
Before our SYN is acknowledged, an initial SYN's header ACK is not an
acknowledgment of our sequence space: its unscaled window starts at SND.UNA. `DataWindowOk` and `peerAckWindow` keep the
literal §3.10.7.4 window as a separate check.

Exceptions, both from the RFC:

* A zero-window probe (§3.8.6.1, MUST-36) judged on the effective window: a
  segment of one octet, the octet at SND.UNA, while the effective width is 0
  (`isEffProbe`). Its timing (§3.8.6.1 SHLD-29, SHLD-30) is a SHOULD and
  needs the RTO, so it is stated at the endpoint, next to the literal
  `ProbeTimingOk`, as `ProbeTimingEffOk` (TcpProtoSpec.Endpoint).
* A keep-alive (§3.8.4) sits at SND.NXT - 1, already sent, and resets carry
  no stream data (§3.5.3); `DataWindowOk` exempts both the same way.

Retransmissions need no exception: an octet sent before was before the
highest edge then, and the highest edge never moves left. That is what makes
MAY-7 ("retransmit old data beyond SND.UNA+SND.WND") consistent with this
rule after the peer shrank its window.
-/

/-- The right edge one log entry offers, if any: SEG.ACK + SEG.WND (scaled)
of a processed ACK with SND.UNA =< SEG.ACK =< SND.NXT, or SND.UNA + SEG.WND
(unscaled) of a processed initial SYN in a simultaneous open, the same
segments and windows `sndStep` considers, before its SND.WL1/SND.WL2 test. -/
def offeredEdge (a : Agreed) (pe : List Event × Event) : Option UInt32 :=
  let st := sndState a pe.1
  match pe.2 with
  | .received r =>
    if r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome then
      let ak := r.seg.header.ack
      if le32 st.una ak && le32 ak st.nxt then
        some (ak + UInt32.ofNat (peerWindow r.seg (sndShiftNow a pe.1)))
      else none
    else if r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone then
      some (st.una + UInt32.ofNat (peerWindow r.seg 0))
    else none
  | _ => none

/-- An `if` is its `else` or its `then` branch. -/
private theorem ite_eq_else_or_then {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then x else y) = y ∨ (if c then x else y) = x := by
  by_cases h : c
  · exact Or.inr (ite_eq_left h)
  · exact Or.inl (ite_eq_right h)

/-- A usable processed ACK leaves UNA at its ACK number, whether or not
its window passes the update ordering test. Its offered edge therefore has
exactly the received width relative to post-ACK UNA. The window tuple is
either retained or replaced with that same ACK and width. -/
theorem offeredEdge_received_post_una (a : Agreed) (p : List Event) (r : Rx)
    (processed : r.d.action = .process) (ack : r.seg.header.flags.ack = true)
    (selected : (sndState a p).iss.isSome = true)
    (lower : le32 (sndState a p).una r.seg.header.ack = true)
    (upper : le32 r.seg.header.ack (sndState a p).nxt = true) :
    let before := sndState a p
    let after := sndStep a before (p, .received r)
    let width := peerWindow r.seg (sndShiftNow a p)
    after.una = r.seg.header.ack ∧
      offeredEdge a (p, .received r) = some (after.una + UInt32.ofNat width) ∧
      (after.wnd = before.wnd ∨
        after.wnd = some (r.seg.header.seq, after.una, width)) := by
  dsimp only
  have una :
      (if lt32 (sndState a p).una r.seg.header.ack &&
          le32 r.seg.header.ack (sndState a p).nxt then
        r.seg.header.ack else (sndState a p).una) = r.seg.header.ack := by
    by_cases equal : (sndState a p).una = r.seg.header.ack
    · simp [equal]
    · have forward : lt32 (sndState a p).una r.seg.header.ack = true := by
        simpa [le32, equal] using lower
      simp [forward, upper]
  have post : (sndStep a (sndState a p) (p, .received r)).una = r.seg.header.ack := by
    simpa [sndStep, processed, ack, selected] using una
  refine ⟨post, ?_, ?_⟩
  · rw [post]
    simp [offeredEdge, processed, ack, selected, lower, upper]
  · rw [post]
    simp only [sndStep, processed, beq_self_eq_true, ack, selected,
      Bool.true_and, Bool.and_true, ↓reduceIte, lower, upper]
    exact ite_eq_else_or_then _ _ _

/-- For an ordinary ACK the post-ACK offer uses the actual scaled window
field. A SYN's unscaled window is handled by the preceding general fact. -/
theorem offeredEdge_received_scaled (a : Agreed) (p : List Event) (r : Rx)
    (processed : r.d.action = .process) (ack : r.seg.header.flags.ack = true)
    (notSyn : r.seg.header.flags.syn = false)
    (selected : (sndState a p).iss.isSome = true)
    (lower : le32 (sndState a p).una r.seg.header.ack = true)
    (upper : le32 r.seg.header.ack (sndState a p).nxt = true) :
    offeredEdge a (p, .received r) =
      some ((sndStep a (sndState a p) (p, .received r)).una +
        UInt32.ofNat (r.seg.header.window.toNat * 2 ^ sndShiftNow a p)) := by
  have offered := (offeredEdge_received_post_una a p r processed ack selected lower upper).2.1
  simpa [peerWindow, Segment.isSyn, notSyn] using offered

/-- If this actual ACK changes the adopted tuple, its new edge is exactly
the same candidate already measured from post-ACK UNA. -/
theorem offeredEdge_received_adopted (a : Agreed) (p : List Event) (r : Rx)
    (processed : r.d.action = .process) (ack : r.seg.header.flags.ack = true)
    (selected : (sndState a p).iss.isSome = true)
    (lower : le32 (sndState a p).una r.seg.header.ack = true)
    (upper : le32 r.seg.header.ack (sndState a p).nxt = true)
    (changed : (sndStep a (sndState a p) (p, .received r)).wnd ≠ (sndState a p).wnd) :
    (sndStep a (sndState a p) (p, .received r)).wnd =
      some (r.seg.header.seq, (sndStep a (sndState a p) (p, .received r)).una,
        peerWindow r.seg (sndShiftNow a p)) := by
  exact (offeredEdge_received_post_una a p r processed ack selected lower upper).2.2.resolve_left changed

/-- The larger of two edges in sequence order. -/
def laterEdge (e : Option UInt32) (c : Option UInt32) : Option UInt32 :=
  match e, c with
  | none, c => c
  | some e, none => some e
  | some e, some c => some (if lt32 e c then c else e)

/-- The highest right edge the peer has offered after the log. -/
def maxOfferedEdge (a : Agreed) (tr : List Event) : Option UInt32 :=
  (withPrefix tr).foldl (fun e pe => laterEdge e (offeredEdge a pe)) none

/-- The effective send window (`effectiveWindow`) is zero: the last adopted
edge is not ahead of SND.UNA. This is the one zero-window test the engine's
observers read (zero-window probes, the zero-window regime of the
retransmission timer); `peerAckWindow` stays the literal §3.10.7.4 window. -/
def adoptedZero (a : Agreed) (tr : List Event) : Bool :=
  (effectiveWindow a tr).any fun (_, w) => w == 0

/-- A zero-window probe judged on the effective window (RFC 9293 §3.8.6.1):
one octet, the one at SND.UNA, sent while the effective width is 0. -/
def isEffProbe (a : Agreed) (tr : List Event) (s : Segment) : Bool :=
  s.data.length == 1 && s.firstDataSeq == (sndState a tr).una && adoptedZero a tr

/-- RFC 9293 §3.8, §3.8.6: every data octet of a sent segment lies before the
highest right edge the peer has offered. The one exception is a zero-window
probe on the effective window (§3.8.6.1, `isEffProbe`): one octet at
SND.UNA while the effective width is 0. Retransmissions of octets before the
edge pass as any octet before it. Keep-alives and resets are exempt as in
`DataWindowOk`. Before the peer offered any window there is no edge, and
`DataWindowOk` alone governs (data only on a SYN). -/
def OfferedEdgeOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  if keepAliveForm (sndState a p) s then True else
  s.header.flags.rst = false →
  match maxOfferedEdge a p with
  | none => True
  | some e =>
    ∀ i < s.data.length,
      lt32 (s.firstDataSeq + UInt32.ofNat i) e = true ∨ isEffProbe a p s = true

/- RFC 9293 §3.4, verbatim:

  duplicate detection in the presence of retransmission.  The numbering
  scheme of octets within a segment is as follows: the first data octet
  immediately following the header is the lowest numbered, and the
  following octets are numbered consecutively.
-/

/-- Retransmissions preserve their data, new data extends SND.NXT, and FIN
fixes the end of the byte stream (RFC 9293 §3.1, §3.4, §3.6).
Reset diagnostic text is not stream data (§3.5.3).
The outstanding queue is retired by cumulative ACKs, so a wrapped sequence
number can subsequently carry new data. -/
def SendSequenceOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  if keepAliveForm (sndState a p) s then True else
  s.header.flags.rst = false →
  (s.header.flags.syn = true → s.header.flags.fin = false) ∧
  (∀ i < s.data.length,
    let y := s.firstDataSeq + UInt32.ofNat i
    (match (sentOctets a p).find? (fun h => h.seq == y) with
     | some h => s.data.getD i 0 = h.value
     | none => (sndState a p).iss = none ∨
         inRange32 (sndState a p).nxt s.data.length y = true) ∧
    (∀ f, ourFinSeq p = some f → lt32 y f = true)) ∧
  (s.header.flags.fin = true →
    match ourFinSeq p with
    | some f => finSeqOf s = f
    | none => le32 (sndState a p).nxt (finSeqOf s) = true)

/- RFC 9293 §3.2, verbatim:

  value is limited by the IP reassembly limit.  This field may be
  sent in the initial connection request (i.e., in segments with the
  SYN control bit set) and MUST NOT be sent in other segments (MUST-
  65).  If this option is not used, any segment size is allowed.  A
-/

/- RFC 9293 §3.7.1, verbatim:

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
-/

/- RFC 7323 §2.3, verbatim:

  o  If a TCP receives a <SYN> segment containing a Window Scale
     option, it SHOULD send its own Window Scale option in the
     <SYN,ACK> segment.

  o  The Window Scale option MUST be sent with shift.cnt = R, where R
     is the value that the TCP would like to use for its receive
     window.

  o  Upon receiving a <SYN> segment with a Window Scale option
     containing shift.cnt = S, a TCP MUST set Snd.Wind.Shift to S and
     MUST set Rcv.Wind.Shift to R; otherwise, it MUST set both
     Snd.Wind.Shift and Rcv.Wind.Shift to zero.
-/

/- RFC 7323 §3.2, verbatim:

  A TCP MAY send the TSopt in an initial <SYN> segment (i.e., segment
  containing a SYN bit and no ACK bit), and MAY send a TSopt in
  <SYN,ACK> only if it received a TSopt in the initial <SYN> segment
  for the connection.
-/

/- RFC 2018 §2, verbatim:

  This two-byte option may be sent in a SYN by a TCP that has been
  extended to receive (and presumably process) the SACK option once the
  connection has opened.  It MUST NOT be sent on non-SYN segments.
-/

/- RFC 2018 §4, verbatim:

  permitted circumstances.  If the data receiver has not received a
  SACK-Permitted option for a given connection, it MUST NOT send SACK
  options on that connection.
-/

/- RFC 9293 §3.8.5, verbatim:

  The urgent pointer MUST point to the sequence number of the octet
  following the urgent data (MUST-62).
-/

/- RFC 3168 §6.1.1, verbatim:

  * If a host has received an ECN-setup SYN packet, then it MAY send
    an ECN-setup SYN-ACK packet.  Otherwise, it MUST NOT send an
-/

/- RFC 3168 §6.1.4, verbatim:

  6.1.4.  Congestion on the ACK-path

     For the current generation of TCP congestion control algorithms, pure
     acknowledgement packets (e.g., packets that do not contain any
     accompanying data) MUST be sent with the not-ECT codepoint.  Current
     TCP receivers have no mechanisms for reducing traffic on the ACK-path
     in response to congestion notification.  Mechanisms for responding to
     congestion on the ACK-path are areas for current and future research.
     (One simple possibility would be for the sender to reduce its
     congestion window when it receives a pure ACK packet with the CE
     codepoint set). For current TCP implementations, a single dropped ACK
     generally has only a very small effect on the TCP's sending rate.
-/

/- RFC 3168 §6.1.6, verbatim:

  When the TCP data receiver advertises a zero window, the TCP data
  sender sends window probes to determine if the receiver's window has
  increased.  Window probe packets do not contain any user data except
  for the sequence number, which is a byte.  If a window probe packet
  is dropped in the network, this loss is not detected by the receiver.
  Therefore, the TCP data sender MUST NOT set either an ECT codepoint
  or the CWR bit on window probe packets.
-/

/- RFC 9293 §3.10.5, verbatim:

     SYN-RECEIVED STATE

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     CLOSE-WAIT STATE

     *  Send a reset segment:

        <SEQ=SND.NXT><CTL=RST>

     *  All queued SENDs and RECEIVEs should be given "connection reset"
        notification; all segments queued for transmission (except for the
        RST formed above) or retransmission should be flushed.  Delete the
        TCB, enter CLOSED state, and return.
-/

/-- The rules a generated segment `x` must meet after the log `p`, beyond its
encoding.

* Replies (RFC 9293 §3.5.2, §3.10.7): while a reply is owed, the segment is
  that reply (`ReplyOk`), or this side's own reset: the application may
  ABORT at any time, and RFC 9293 §3.10.5 sends "<SEQ=SND.NXT><CTL=RST>" and has
  "all segments queued for transmission (except for the RST formed above)
  or retransmission ... flushed", the owed reply among them. Otherwise an
  <RST> is only this side's own reset, `<SEQ=SND.NXT><CTL=RST>`, where ABORT
  sends one (§3.10.5), and the connection is then deleted (`EventOk`); "A
  reset must not be sent if it is not clear that this is the case" (§3.5.2).
* SYN segments: every SYN carries ISS; an initial <SYN> only before the
  peer's SYN is processed; a <SYN,ACK> only in SYN-RECEIVED, with ACK =
  IRS+1 = RCV.NXT (§3.10.7.2, §3.10.7.3).
* Other non-<RST> segments only from SYN-RECEIVED on, with ACK set (§3.1,
  §3.10.7.3: "Any other control or data-bearing segment (not containing
  SYN) must have an ACK"), SEG.SEQ not past SND.NXT (§3.3.1: sequence space
  is sent in order), and an ACK field that is RCV.NXT (`RcvNxtOk`).
* MSS only in SYN segments (MUST-65), value at most MMS_R - 20 (MUST-67).
* Window Scale only in a SYN; in a <SYN,ACK> only if the peer's initial
  <SYN> carried one; shift.cnt = R and R ≤ 14 (RFC 7323 §2.2, §2.3).
* Window field: in a SYN segment not scaled (RFC 7323 §2.2), so the offered
  window capped at the largest value the 16-bit field holds; otherwise
  RCV.WND >> Rcv.Wind.Shift (RFC 7323 §2.3), which must fit the field.
* Timestamps in a <SYN,ACK> only if the peer's initial <SYN> carried one, or
  the SYNs crossed and this side's initial <SYN> carried one (RFC 7323 §3.2).
* Once Snd.TS.OK, Timestamps in every non-<RST> segment, SYN segments
  included (RFC 7323 §3.2 "the TSopt MUST be sent in every non-<RST>
  segment for the duration of the connection").
* TSval: the clock's value at the time of sending (§3.2 "the current value of
  the timestamp clock"). An <RST> may instead carry zero (§5.2) when it is
  sent once the connection is over (`ended`), as the reset that closes it
  (`awaitingRstClose`), or while the connection does not use Timestamps
  (`tsOkNow` false: before both SYNs carried one, or never); inside a
  connection using Timestamps a reset's TSval is the timestamp clock as well
  (§5.4).
* TSecr with ACK set: TS.Recent as the log leaves it (§3.2 "MUST echo a
  recently received TSval", §4.3 rule 3); an <RST> may instead echo a TSval
  of the segment it answers (§5.2). The one case with no TSval to echo is a
  <SYN,ACK> with crossing SYNs where no handshake SYN of the peer carried
  one, which §3.2 still allows to carry TSopt; its TSecr is then not
  constrained. With ACK clear, TSecr is not constrained (it SHOULD be zero,
  §3.2).
* SACK-Permitted only in a SYN (RFC 2018 §2 "MUST NOT be sent on non-SYN
  segments"); SACK only if the peer's SYN segment carried SACK-Permitted
  (RFC 2018 §4), with blocks per `SackOptionOk`, over a queue that holds only
  octets that arrived.
* URG (§3.8.5): on non-reset segments, set when urgent data is outstanding, that is SND.UP
  is ahead of SEG.SEQ ("The absence of this flag indicates that there is no
  urgent data outstanding"); then SEG.SEQ + urgent = SND.UP (MUST-62), so
  the pointer is past at least one octet. When SND.UP is 65536 or more
  octets ahead, RFC 7323 Appendix A keeps the indicated point beyond the
  current segment's data so the receiver stays in urgent mode. Its suggested
  value 65535 is permitted; other values preserving that property are also
  permitted. The field is never left unconstrained on overflow.
* Data within the peer's window (`DataWindowOk`).
* No data octet past the highest right edge the peer offered, the one octet
  at SND.UNA apart (§3.8, §3.8.6; `OfferedEdgeOk`).
* ECN (RFC 3168 §6.1.1-§6.1.6): an ECN-setup <SYN,ACK> only after an
  ECN-setup SYN was received; ECT only on a segment with data (not a SYN
  segment, §6.1.1; not a pure ACK, §6.1.4) that retransmits no octet
  (§6.1.5) and is not a window probe (§6.1.6), and only when `ecnMayMark`;
  never CWR on a window probe (§6.1.6); once ECT has been set on a data
  packet, CWR "correctly set" (§6.1.1), that is on the first new data
  segment after a congestion window reduction (§6.1.2; on other segments it
  SHOULD NOT be set, which is allowed); on non-SYN, non-<RST> <ACK>s, ECE set
  only while ECN-Echo is on, and while it is on always when `ecnRequired`
  (§6.1.3). -/
def SendRules (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  let s := x.seg
  let f := s.header.flags
  let loc := x.loc
  let st := sndState a p
  let probe := isProbe a p s
  SendSequenceOk a p s ∧
  (f.rst = true → f.fin = false ∧ f.urg = false ∧ f.psh = false) ∧
  (match owedReplies a p with
   | r :: rest => ReplyOk a p s r ∨
     (f.rst = true ∧
       (r :: rest).any (fun q => match q with
         | .rst orig => decide (RstFormOk orig s)
         | _ => false) = true) ∨
     (f.rst = true ∧ abortMayRst a p = true ∧ s.header.seq = st.nxt ∧ f.ack = false ∧ f.syn = false) ∨
     retryAckForm a p s (r :: rest) = true
   | [] =>
     f.rst = true →
       abortMayRst a p = true ∧ s.header.seq = st.nxt ∧ f.ack = false ∧ f.syn = false) ∧
  (f.syn = true → ∀ i, st.iss = some i → s.header.seq = i) ∧
  (f.syn = true → f.ack = false → phase a p = .start ∨ phase a p = .synSent) ∧
/- RFC 9293 §3.10.4 (SYN-RECEIVED STATE), verbatim:

   *  If no SENDs have been issued and there is no pending data to send,
      then form a FIN segment and send it, and enter FIN-WAIT-1 state;
      otherwise, queue for processing after entering ESTABLISHED state.
-/

/- RFC 9293 §3.10.8 (RETRANSMISSION TIMEOUT), verbatim:

   *  For any state if the retransmission timeout expires on a segment
      in the retransmission queue, send the segment at the front of the
      retransmission queue again, reinitialize the retransmission timer,
      and return.
-/

/- RFC 9293 §3.10.7.2 (LISTEN STATE, third check), verbatim:

        -  Set RCV.NXT to SEG.SEQ+1, IRS is set to SEG.SEQ, and any other
           control or text should be queued for processing later.  ISS
           should be selected and a SYN segment sent of the form:

              <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

  /- A <SYN,ACK> acknowledges RCV.NXT: the peer's ISN + 1 until RCV.NXT moves,
     which before our SYN is acknowledged happens only in FIN-WAIT-1 entered
     by a CLOSE in SYN-RECEIVED (`receiveArrival`). -/

  (f.syn = true → f.ack = true →
      (peerSyn p).isSome = true ∧ (sndState a p).synAcked = false ∧
      RcvNxtOk a p s.header.ack) ∧
  (f.syn = false → f.rst = false →
      synced a p = true ∧ f.ack = true ∧ le32 s.header.seq st.nxt = true ∧
      (s.segLen = 0 → keepAliveForm st s = false → s.header.seq = st.nxt) ∧
      RcvNxtOk a p s.header.ack) ∧
  (∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ cfg.mmsR) ∧
  (∀ c ∈ s.wsValues,
      f.syn = true ∧ (f.ack = true → peerInitialSynHas p (fun o => !o.wsValues.isEmpty) = true) ∧
      c = cfg.rcvShiftWanted ∧ cfg.rcvShiftWanted ≤ maxShift) ∧
  (if f.syn then s.header.window.toNat = min loc.rcvWnd 65535
   else s.header.window.toNat = loc.rcvWnd / 2 ^ rcvShiftNow a p ∧
        loc.rcvWnd / 2 ^ rcvShiftNow a p < 65536) ∧
  (s.isSynAck = true → s.tsValues ≠ [] →
      peerInitialSynHas p (fun o => !o.tsValues.isEmpty) = true ∨
      (crossingSyns p = true ∧
        (ourSyns p).any (fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true)) ∧
  (tsOkNow a p = true → f.rst = false → s.tsValues ≠ []) ∧
  (∀ q ∈ s.tsValues,
      (q.1 = cfg.tsValue net s.header.srcPort s.header.dstPort x.t ∨
        (f.rst = true ∧ (ended p = true ∨ awaitingRstClose p = true ∨ tsOkNow a p = false) ∧
          q.1 = 0)) ∧
      (f.ack = true →
        (match tsState a p with
         | some c => q.2 = c.st.tsRecent
         | none => s.isSynAck = true ∧ crossingSyns p = true) ∨
        (f.rst = true ∧ q.2 ∈ lastRxTsVals p))) ∧
  (s.hasSackPermitted = true → f.syn = true) ∧
  (∀ bs ∈ s.sackValues,
      synced a p = true ∧ f.ack = true ∧ f.syn = false ∧ f.rst = false ∧
      (match peerSyn p with
       | some ps => ps.seg.hasSackPermitted = true
       | none => False) ∧
      SackOptionOk { held := loc.held, trigger := sackTrigger a p, priorHeld := sackPriorQueued a p } s.header.ack bs) ∧
  (∀ y, loc.held y = true → ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y) ∧
  (f.rst = false → (f.urg = true ↔ ∃ up, loc.sndUp = some up ∧ lt32 s.header.seq up = true)) ∧
  (∀ up, loc.sndUp = some up → lt32 s.header.seq up = true →
      f.rst = false →
      if (up - s.header.seq).toNat < 65536 then s.header.urgent.toNat = (up - s.header.seq).toNat
      else s.data.length + (if f.syn then 1 else 0) < s.header.urgent.toNat) ∧
  DataWindowOk a p s ∧
  (s.isEcnSetupSynAck = true → (peerSyns p).any (·.isEcnSetupSyn) = true) ∧
  (x.ect = true →
      keepAliveForm st s = false ∧ f.syn = false ∧ s.data ≠ [] ∧
      (∀ i < s.data.length, sentBefore a p (s.firstDataSeq + UInt32.ofNat i) = false) ∧
      probe = false ∧ ecnMayMark p = true) ∧
  (f.cwr = true → probe = false) ∧
  (ectEver p = true → cwrPending a p = true → f.syn = false → newData a p s = true →
      probe = false → f.cwr = true) ∧
  (ectEver p = true → f.syn = false → cwrPending a p = false → f.cwr = false) ∧
  (f.syn = false → f.ack = true → f.rst = false →
      (f.ece = true → eceOn p = true) ∧
      (ecnRequired p = true → eceOn p = true → f.ece = true)) ∧
  OfferedEdgeOk a p s

/- RFC 9293 §3.4.1, verbatim:

  ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

  where M is the 4 microsecond timer, and F() is a pseudorandom
  function (PRF) of the connection's identifying parameters ("localip,
  localport, remoteip, remoteport") and a secret key ("secretkey")
  (SHLD-1).  F() MUST NOT be computable from the outside (MUST-9), or
-/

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

/-- A sent segment is correct after the log `p`: correctly encoded, within the
sending rules, and its data within the effective send MSS (MUST-16), with
MMS_S the IP layer's value (`mmsSFor`), so that the segment and its IP
options fit MMS_S (RFC 1122 §3.3.3: "A host that does not implement local
fragmentation MUST ensure that the transport layer (for TCP) ... obtains
MMS_S from the IP layer and does not send a datagram exceeding MMS_S in
size"). The exact
`ISN = M + F(...)` expression of RFC 9293 §3.4.1 is SHLD-1 (`IsnFormulaOk` in
`RecommendedTrace`), so TIME-WAIT reopen on fast connections (MAY-2 (1),
`ReopenIsnOk`) is not blocked by a SHOULD rule in the MUST layer while
MUST-8 (`IsnClockOk`) and MUST-9 (`IsnKeyedOk`) remain in `ValidTrace`. -/
def SendOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  let pathCfg := cfg.pathVersion net.version
  Encodes net x.seg x.bytes ∧ SendRules net cfg a p x ∧ PathMtuSendOk pathCfg a p x ∧
  x.bytes.length + x.loc.ipOptionSize ≤ maxSegmentLen net ∧
  x.bytes.length + x.loc.ipOptionSize ≤ mmsSFor pathCfg p x ∧
  SegmentSizeOk (sendMssNow net.version a p) (mmsSFor pathCfg p x) x.loc.ipOptionSize x.seg

/- RFC 9293 §3.10.5, verbatim:

  3.10.5.  ABORT Call

     CLOSED STATE (i.e., TCB does not exist)

     *  If the user should not have access to such a connection, return
        "error: connection illegal for this process".

     *  Otherwise, return "error: connection does not exist".

     LISTEN STATE

     *  Any outstanding RECEIVEs should be returned with "error:
        connection reset" responses.  Delete TCB, enter CLOSED state, and
        return.

     SYN-SENT STATE

     *  All queued SENDs and RECEIVEs should be given "connection reset"
        notification.  Delete the TCB, enter CLOSED state, and return.

     SYN-RECEIVED STATE

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     CLOSE-WAIT STATE

     *  Send a reset segment:

        <SEQ=SND.NXT><CTL=RST>

     *  All queued SENDs and RECEIVEs should be given "connection reset"
        notification; all segments queued for transmission (except for the
        RST formed above) or retransmission should be flushed.  Delete the
        TCB, enter CLOSED state, and return.

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Respond with "ok" and delete the TCB, enter CLOSED state, and
        return.
-/

/- RFC 9293 §3.10.8, verbatim:

  3.10.8.  Timeouts

     USER TIMEOUT

     *  For any state if the user timeout expires, flush all queues,
        signal the user "error: connection aborted due to user timeout" in
        general and for any outstanding calls, delete the TCB, enter the
        CLOSED state, and return.

     RETRANSMISSION TIMEOUT

     *  For any state if the retransmission timeout expires on a segment
        in the retransmission queue, send the segment at the front of the
        retransmission queue again, reinitialize the retransmission timer,
        and return.

     TIME-WAIT TIMEOUT

     *  If the time-wait timeout expires on a connection, delete the TCB,
        enter the CLOSED state, and return.
-/

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
-/

/-- Deleting the connection is allowed (§3.10.5, §3.10.7.4, §3.10.8).

* ABORT: where it sends `<SEQ=SND.NXT><CTL=RST>`, that reset was the entry
  just before.
* Timeout: not in TIME-WAIT, where nothing is outstanding and only the
  time-wait timer runs.
* LAST-ACK: once this side's FIN is acknowledged.
* Orphan FIN-WAIT-2: the active close was acknowledged, and the peer's FIN
  is still outstanding. The endpoint log ties deletion to the release and
  timer expiry.
* TIME-WAIT: "When a connection is closed actively, it MUST linger in the
  TIME-WAIT state for a time 2xMSL" (MUST-13), from the last start of the
  timer.
* The user's CLOSE: in LISTEN or SYN-SENT (§3.10.4), the phases before
  this side processed any segment (`phase` `.start` or `.synSent`); the
  endpoint log ties it to the CLOSE call (`CloseCallOk`).
* The hand-off: in TIME-WAIT, before the 2 MSL of MUST-13 run out, to hand
  a <SYN> that may reopen the connection to a record in LISTEN (RFC 9293
  §3.6.1 MAY-2, RFC 6191 §2, RFC 1122 §4.2.2.13). Of MAY-2's two
  conditions, (1), the larger ISS, holds of the listener's new connection;
  (2), returning to TIME-WAIT if the SYN turns out to be an old duplicate,
  is given up: the TIME-WAIT record has ended, and the new connection
  returns to LISTEN (§3.10.7.4), as Linux does (`tcp_timewait_state_process`,
  `TCP_TW_SYN`). The host rule `HostForm.HandOffsOk` ties the deletion to
  that SYN, the listener and the ISS. -/
def CloseOk (a : Agreed) (p : List Event) (t : Nat) : CloseCause → Prop
  | .abort => abortMayRst a p = true → pendingAbort a p = true
  | .timeout => timeWait a p = false
  | .orphanExpired => finWait2 a p = true
  | .finished => lastAck a p = true ∧ ourFinAcked a p = true
  | .timeWaitDone => timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t
  | .userClose => phase a p = .start ∨ phase a p = .synSent
  | .toListenTimeout => relistens a p = true
  | .hardIcmp _ => phase a p = .synSent ∨ phase a p = .synReceived
  | .handOff => timeWait a p = true

/- RFC 9293 §3.10.7.4, verbatim:

         o  LAST-ACK STATE

            +  The only thing that can arrive in this state is an
               acknowledgment of our FIN.  If our FIN is now
               acknowledged, delete the TCB, enter the CLOSED state, and
               return.
-/

/- RFC 9293 §3.10.8, verbatim:

   TIME-WAIT TIMEOUT

   *  If the time-wait timeout expires on a connection, delete the TCB,
      enter the CLOSED state, and return.
-/

/-- One log entry is correct after the entries before it, and the agreed
values are allowed by the log up to it. Nothing follows the end of the
connection; the reset that `rstClose` owes comes right after it; this side's
own reset is followed by deleting the connection.

Two deletions are not choices but steps of the RFC's processing, so the
entry after them is the deletion:

* LAST-ACK: once this side's FIN is acknowledged, "delete the TCB, enter
  the CLOSED state, and return" (§3.10.7.4); the next entry deletes the
  connection (`CloseCause.finished`).
* TIME-WAIT: "If the time-wait timeout expires on a connection, delete the
  TCB" (§3.10.8). The timer runs 2 MSL from its last start (`twAnchor`,
  MUST-13), so an entry at or after that time is the deletion
  (`CloseCause.timeWaitDone`). -/
def EventOk (net : Network) (cfg : LocalConfig) (a : Agreed) (pe : List Event × Event) : Prop :=
  AgreedOk net.version cfg.rcvShiftWanted (pe.1 ++ [pe.2]) a ∧
  ended pe.1 = false ∧
  (awaitingRstClose pe.1 = true → ∃ x, pe.2 = .sent x) ∧
  (pendingAbort a pe.1 = true → ∃ t, pe.2 = .closed t .abort) ∧
  (lastAck a pe.1 = true → ourFinAcked a pe.1 = true → ∃ t, pe.2 = .closed t .finished) ∧
  (timeWait a pe.1 = true → twAnchor a pe.1 + 2 * mslMs ≤ pe.2.time →
    ∃ t, pe.2 = .closed t .timeWaitDone) ∧
  match pe.2 with
  | .sent x => SendOk net cfg a pe.1 x
  | .received x => RecvOk net cfg a pe.1 x
  | .cwndReduced _ | .closeRequested _ => True
  | .pathMtuReduced _ n | .pathMtuConfirmed _ n =>
      fixedHeaderLen ≤ n ∧ n ≤ maxSegmentLen net
  | .pathProbeRequested _ seq n =>
      let pathCfg := cfg.pathVersion net.version
      seq = (sndState a pe.1).nxt ∧ pathLimit pathCfg pe.1 < n ∧
      n ≤ pathCfg.initialPathLimit ∧ n ≤ maxSegmentLen net
  | .closed t c => CloseOk a pe.1 t c

theorem EventOk.recv_ok {net cfg a p x} (event : EventOk net cfg a (p, .received x)) :
    RecvOk net cfg a p x := by
  repeat first | exact event | replace event := event.2

theorem EventOk.sent_ok {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x)) : SendOk net cfg a p x := by
  obtain ⟨_, _, _, _, _, _, send⟩ := event
  exact send

theorem EventOk.sent_rules {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x)) : SendRules net cfg a p x := by
  obtain ⟨_, rules, _⟩ := event.sent_ok
  exact rules

theorem SendRules.syn_uses_iss {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (rules : SendRules net cfg a p x)
    (syn : x.seg.header.flags.syn = true) {iss : UInt32} (selected : (sndState a p).iss = some iss) :
    x.seg.header.seq = iss := by
  obtain ⟨_, _, _, synSequence, _⟩ := rules
  exact synSequence syn iss selected

/-- A non-reset segment sends its configured timestamp value. -/
theorem EventOk.sent_timestamp {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x))
    (notReset : x.seg.header.flags.rst = false) {timestamp : UInt32 × UInt32}
    (member : timestamp ∈ x.seg.tsValues) :
    timestamp.1 = cfg.tsValue net x.seg.header.srcPort x.seg.header.dstPort x.t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, timestamps, _⟩ := event.sent_rules
  rcases (timestamps _ member).1 with clock | reset
  · exact clock
  · rw [notReset] at reset
    cases reset.1

/-- Data octets sent by time `t`. -/
def bytesSent (tr : List Event) (t : Nat) : Nat :=
  (((txs tr).filter (·.t ≤ t)).map (·.seg.data.length)).sum

/- RFC 9293 §3.8.6.3, verbatim:

  A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
  should not be excessively delayed; in particular, the delay MUST be
  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
-/

/-- The ACK delay limit: "the delay MUST be less than 0.5 seconds"
(MUST-40, §3.8.6.3), in ms. -/
def ackDelayMs : Nat := 500

/- RFC 9293 §3.10.7.4, verbatim:

  o  When the TCP endpoint takes responsibility for delivering
     the data to the user, it must also acknowledge the receipt
     of the data.
-/

/- RFC 9293 §3.8.6.3, verbatim:

  A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
  should not be excessively delayed; in particular, the delay MUST be
  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
-/

/-- An arrival that advances RCV.NXT over accepted data or FIN requires an
ACK (RFC 9293 §3.10.7.4 seventh and eighth steps). This includes overlapping
segments, hole filling, and completion of a handshake that releases queued
SYN data (§3.10.7.2–§3.10.7.3). A bare SYN uses `demandedReply`. -/
def needsAck (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  x.taken &&
  match receiveArrival a p (receiveState a p) x with
  | none => false
  | some q =>
    let before := ((receiveState a p).map (·.next)).getD (x.seg.header.seq + 1)
    lt32 before q.next

/-- The ACK covers all data and FIN made contiguous by this arrival,
including retained data released when the handshake completes (RFC 9293
§3.10.7.4 seventh and eighth steps). -/
def acksRx (a : Agreed) (p : List Event) (x : Rx) (t : Tx) : Bool :=
  t.seg.header.flags.ack && !t.seg.header.flags.rst &&
  match receiveArrival a p (receiveState a p) x with
  | none => false
  | some q => le32 q.next t.seg.header.ack

/- RFC 9293 §3.8.6.3, verbatim:

  A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
  should not be excessively delayed; in particular, the delay MUST be
  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
-/

/- RFC 5681 §4.2, verbatim:

  The delayed ACK algorithm specified in [RFC1122] SHOULD be used by a
  TCP receiver.  When using delayed ACKs, a TCP receiver MUST NOT
  excessively delay acknowledgments.  Specifically, an ACK SHOULD be
  generated for at least every second full-sized segment, and MUST be
  generated within 500 ms of the arrival of the first unacknowledged
  packet.
-/

/-- MUST-40 over the log: no entry comes 500 ms or more after a segment that
must be acknowledged unless an ACK for it went out within the 500 ms. -/
def AckDeadlinesOk (a : Agreed) (tr : List Event) : Prop :=
  ∀ i j r, i < j → tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ e, tr[j]? = some e ∧ r.t + ackDelayMs ≤ e.time) →
    ∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧ acksRx a (tr.take i) r t = true

/-- The window, in octets, a sent segment announces (RFC 7323 §2.2, §2.3). -/
def announcedWindow (a : Agreed) (p : List Event) (s : Segment) : Nat :=
  if s.isSyn then s.header.window.toNat else s.header.window.toNat * 2 ^ rcvShiftNow a p

/- RFC 5681 §4.2, verbatim:

  A TCP receiver MUST NOT generate more than one ACK for every incoming
  segment, other than to update the offered window as the receiving
  application consumes new data (see [RFC813] and page 42 of [RFC793]).
-/

/-- A sent <ACK> updates the offered window: it announces a window whose
right edge lies beyond every edge announced before. -/
def windowUpdate (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  decide (0 < announcedWindow a p s) &&
  (sentAcks a p).all fun earlier =>
    match remainingWindow s.header.ack earlier with
    | some r => r.1 == s.header.ack && decide (r.2 < announcedWindow a p s)
    | none => true

/-- The bare ACKs sent in the log that are not window updates. -/
def acksSpent (a : Agreed) (tr : List Event) : Nat :=
  ((withPrefix tr).filter fun pe =>
    match pe.2 with
    | .sent t => bareAck a pe.1 t.seg && !windowUpdate a pe.1 t.seg
    | _ => false).length

/-- Remaining non-window-update bare ACK allowance in the current arrival
burst (`avail`), and whether an ACK (bare or piggybacked) has been sent since
the last incoming segment (`sentSinceRx`). When a piggybacked data/FIN+ACK is
sent, or when a new segment arrives after an ACK was sent, unused delayed-ACK
credits from earlier arrivals are cleared so ACK credits cannot be banked
across rounds (RFC 5681 §4.2). -/
def ackAllowance (a : Agreed) (tr : List Event) : Nat × Bool :=
  (withPrefix tr).foldl (fun st pe =>
    match pe.2 with
    | .received _ => if st.2 then (1, false) else (st.1 + 1, false)
    | .sent t =>
      if bareAck a pe.1 t.seg then
        if 0 < st.1 then (st.1 - 1, true) else (0, true)
      else if t.seg.header.flags.ack && !t.seg.header.flags.rst && !t.seg.header.flags.syn &&
          !keepAliveForm (sndState a pe.1) t.seg then
        (0, true)
      else st
    | _ => st) (0, false)

/- RFC 5681 §4.2, verbatim:

  A TCP receiver MUST NOT generate more than one ACK for every incoming
  segment, other than to update the offered window as the receiving
  application consumes new data (see [RFC813] and page 42 of [RFC793]).
-/

/-- RFC 5681 §4.2: "A TCP receiver MUST NOT generate more than one ACK for
every incoming segment, other than to update the offered window as the
receiving application consumes new data". Up to every point of the log, the
bare ACKs sent that are not window updates are no more than the segments
received, and each such bare ACK spends an arrival in the current unacked
burst without banking unused delayed-ACK credits across earlier rounds. -/
def AckCountOk (a : Agreed) (tr : List Event) : Prop :=
  (∀ n, acksSpent a (tr.take n) ≤ (rxs (tr.take n)).length) ∧
  (∀ pe ∈ withPrefix tr, match pe.2 with
    | .sent t =>
      bareAck a pe.1 t.seg = true → windowUpdate a pe.1 t.seg = false →
        0 < (ackAllowance a pe.1).1
    | _ => True)

/- RFC 9293 §3.1, verbatim:

  Source Port:  16 bits

    The source port number.

  Destination Port:  16 bits

    The destination port number.
-/

/-- The port pair is fixed for one connection, reversing direction for
received segments (RFC 9293 §3.1; RFC 9293 §3.4.1: "A connection is defined by a
pair of sockets"). The network addresses are the
fixed `Network` argument; their order does not alter the checksum sum. -/
def ConnectionPortsOk (tr : List Event) : Prop :=
  let pairs := tr.filterMap fun e =>
    match e with
    | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
    | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
    | _ => none
  ∀ x ∈ pairs, ∀ y ∈ pairs, x = y

/-- A correct log: times in order, a timestamp clock that meets RFC 7323
§4.1 and §5.4 within `tolPpm` when timestamps are agreed (`a.tsOk`) and
actually sent (a connection that did not negotiate them follows none of
RFC 7323's timestamp rules), an ISN
clock and offset meeting RFC 9293 §3.4.1 when a SYN is sent (MUST-8,
`IsnClockOk`; MUST-9, `IsnKeyedOk`: F() is not the same for every secret,
and the timer is independent of the secret), the ACK deadline, at most one
ACK for each arrival (`AckCountOk`), and every entry correct after the ones
before it. The log is of this side with secret `secret`, so its
configuration is `cfgOf secret`. Unused clocks add no rule. -/
def ValidTrace {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) : Prop :=
  ConnectionPortsOk tr ∧ fixedHeaderLen ≤ (cfgOf secret).mmsR ∧ (cfgOf secret).mmsR ≤ maxSegmentLen net ∧
  (∀ cap, (cfgOf secret).maxSndWndCap = some cap →
    (sndState a tr).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift) ∧
  fixedHeaderLen ≤ ((cfgOf secret).pathVersion net.version).initialPathLimit ∧
  ((cfgOf secret).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net ∧
  TimesOk tr ∧
  (a.tsOk = true →
    (txs tr).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
    TsClockOk (cfgOf secret).clock tolPpm (bytesSent tr) mslMs) ∧
  (!(ourSyns tr).isEmpty = true → IsnClockOk (cfgOf secret).isnClock tolPpm ∧ IsnKeyedOk cfgOf) ∧
  AckDeadlinesOk a tr ∧ AckCountOk a tr ∧
  ∀ pe ∈ withPrefix tr, EventOk net (cfgOf secret) a pe

/-- A segment fit to send after the log `tr`: the log with it appended is
correct. -/
def ValidOutgoing {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) (x : Tx) : Prop :=
  ValidTrace cfgOf secret net tolPpm a (tr ++ [.sent x])

/-- A complete log, with nothing left to do: correct, no reply still owed,
no reset of this side's own still waiting for the connection to be deleted,
every segment that needed an ACK acknowledged within 500 ms or the
connection over within that time, and no deletion still to come: a
connection in LAST-ACK whose FIN is acknowledged, or in TIME-WAIT, has
been deleted ("delete the TCB, enter the CLOSED state", §3.10.7.4 LAST-ACK;
"If the time-wait timeout expires on a connection, delete the TCB",
§3.10.8). -/
def ValidFinishedTrace {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) : Prop :=
  ValidTrace cfgOf secret net tolPpm a tr ∧ owedReplies a tr = [] ∧ pendingAbort a tr = false ∧
  (∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧ acksRx a (tr.take i) r t = true) ∨
    (∃ k e, i < k ∧ tr[k]? = some e ∧ e.time < r.t + ackDelayMs ∧ ended (tr.take (k + 1)) = true)) ∧
  (((lastAck a tr && ourFinAcked a tr) || timeWait a tr) = true → ended tr = true)

/- RFC 9293 §3.10.7.2, verbatim:

      -  Set RCV.NXT to SEG.SEQ+1, IRS is set to SEG.SEQ, and any other
         control or text should be queued for processing later.  ISS
         should be selected and a SYN segment sent of the form:

            <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/- RFC 9293 §3.10.7.3, verbatim:

         o  If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless
            the RST bit is set, if so drop the segment and return)

               <SEQ=SEG.ACK><CTL=RST>

         o  and discard the segment.  Return.
      [...]
      -  If SND.UNA > ISS (our SYN has been ACKed), change the
         connection state to ESTABLISHED, form an ACK segment

            <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

      -  and send it.
      [...]
      -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

            <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>

      -  and send it.
-/

/- RFC 9293 §3.10.7.4, verbatim:

         o  If an incoming segment is not acceptable, an acknowledgment
            should be sent in reply (unless the RST bit is set, if so
            drop the segment and return):

            <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>
-/

/-- The peer completes the handshake after a SYN-ACK of ours was sent. -/
def acknowledgesRetry (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  entersEstablished a p x = true ∧ (ourSyns p).any (·.isSynAck) = true

/-- The replies of §3.10.7 (`owedReplies`) over an endless run `r` of this
side (`r n` its n-th entry): the segment processing above forms each one
"and send[s] it". An owed reply requires a later send or the end of the
connection. An already-sent handshake can also complete while its repeat is due. `EventOk` makes that segment the oldest reply owed
(`SendRules`), or this side's own reset of §3.10.5, which the deletion of
the connection must follow (`pendingAbort`). A complete log meets the same
obligation by owing nothing at its end (`ValidFinishedTrace`). A run whose
clock stops is not a run of the endpoint, so the premise asks that time
grows without bound. -/
def RepliesSent (a : Agreed) (r : Nat → Event) : Prop :=
  let pre (n : Nat) : List Event := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n, owedReplies a (pre n) ≠ [] →
    (∃ k x, n ≤ k ∧ r k = .sent x ∧
      match owedReplies a (pre k) with
      | q :: _ => ReplyOk a (pre k) x.seg q
      | [] => False) ∨
    (∃ k, n ≤ k ∧ ended (pre k) = true) ∨
    (∃ k x, n ≤ k ∧ r k = .received x ∧ (owedReplies a (pre k)).head? = some .synAck ∧
      acknowledgesRetry a (pre k) x)

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
  However, it MAY accept a new SYN from the remote TCP endpoint to
  reopen the connection directly from TIME-WAIT state (MAY-2), if it:

  (1)  assigns its initial sequence number for the new connection to be
       larger than the largest sequence number it used on the previous
       connection incarnation, and

  (2)  returns to TIME-WAIT state if the SYN turns out to be an old
       duplicate.
-/

/-- MAY-2 condition (1): a connection reopened from TIME-WAIT "assigns its
initial sequence number for the new connection to be larger than the
largest sequence number it used on the previous connection incarnation". -/
def ReopenIsnOk (a : Agreed) (old : List Event) (newIss : UInt32) : Prop :=
  lt32 ((sndState a old).nxt - 1) newIss = true

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
  However, it MAY accept a new SYN from the remote TCP endpoint to
  reopen the connection directly from TIME-WAIT state (MAY-2), if it:

  (1)  assigns its initial sequence number for the new connection to be
       larger than the largest sequence number it used on the previous
       connection incarnation, and

  (2)  returns to TIME-WAIT state if the SYN turns out to be an old
       duplicate.

  When the TCP Timestamp Options are available, an improved algorithm
  is described in [40] in order to support higher connection
  establishment rates.  This algorithm for reducing TIME-WAIT is a Best
  Current Practice that SHOULD be implemented since Timestamp Options
  are commonly used, and using them to reduce TIME-WAIT provides
  benefits for busy Internet servers (SHLD-4).
-/

/-- RFC 6191 §2: "the phrase "TCP Timestamps would be enabled for the new
incarnation for the connection" means that the incoming SYN segment contains a
TCP Timestamps option (i.e., the client has enabled TCP Timestamps), and that
the SYN/ACK segment that would be sent in response to it would also contain a
Timestamps option (i.e., the server has enabled TCP Timestamps)."

`old` ends with the SYN it reopened on. The new incarnation uses
Timestamps exactly when the SYN carries them and the local offer was enabled
at that arrival. -/
def ReopenTsForNewOk (old : List Event) (aNew : Agreed) : Prop :=
  ∀ x, old.getLast? = some (.received x) →
    aNew.tsOk = (x.d.timestampOffer && !x.seg.tsValues.isEmpty)

/-- MAY-2 over the two incarnations (RFC 9293 §3.6.1): a connection "MAY
accept a new SYN from the remote TCP endpoint to reopen the connection
directly from TIME-WAIT state (MAY-2), if it: (1) assigns its initial sequence
number for the new connection to be larger than the largest sequence number
it used on the previous connection incarnation, and (2) returns to
TIME-WAIT state if the SYN turns out to be an old duplicate."

`old` is the log of the incarnation in TIME-WAIT; its last entry is the SYN,
taken with `RxAction.reopen`. `opened` is the log of the incarnation that SYN
opens, and starts with the same arrival. `rest` is what this side then does
on the same connection once `opened` has ended.

* Both logs are correct, and `opened` starts with the SYN that ended `old`.
* (1): the ISS of `opened` meets `ReopenIsnOk` against `old`.
* (2): the SYN turns out to be an old duplicate when the peer answers the
  <SYN,ACK> with a reset and the new incarnation, in SYN-RECEIVED after its
  passive open, goes back (`RxAction.toListen`; §3.5, "Recovery from Old
  Duplicate SYN"). The connection is then in TIME-WAIT again: `rest`
  continues `old` as if the SYN had not arrived, so the 2 MSL of MUST-13
  still run from the old timer (`CloseOk`, `twAnchor`), and a
  retransmitted FIN is still acknowledged.
* RFC 6191 §2, "TCP Timestamps would be enabled for the new incarnation"
  means "that the incoming SYN segment contains a TCP Timestamps option ...
  and that the SYN/ACK segment that would be sent in response to it would
  also contain a Timestamps option". The new incarnation uses the local
  offer observed at the reopening arrival (`ReopenTsForNewOk`). -/
def ReopenOk {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (aOld : Agreed) (old : List Event) (aNew : Agreed) (opened rest : List Event) : Prop :=
  ValidTrace cfgOf secret net tolPpm aOld old ∧
  ValidTrace cfgOf secret net tolPpm aNew opened ∧
  (∃ x y tail, old.getLast? = some (.received x) ∧ x.d.action = .reopen ∧
    opened = .received y :: tail ∧ y.t = x.t ∧ y.bytes = x.bytes ∧ y.arrival = x.arrival) ∧
  (∀ iss, (sndState aNew opened).iss = some iss → ReopenIsnOk aOld old iss) ∧
  (((∃ z, opened.getLast? = some (.received z) ∧ z.d.action = .toListen) ∨
    (∃ t, opened.getLast? = some (.closed t .toListenTimeout))) →
    ValidTrace cfgOf secret net tolPpm aOld (old.dropLast ++ rest) ∧
    ∀ last, opened.getLast? = some last → ∀ e ∈ rest, last.time ≤ e.time) ∧
  ReopenTsForNewOk old aNew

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
`ISN = M + F(localip, localport, remoteip, remoteport, secretkey)`. Kept in
`RecommendedTrace` (SHLD-1) so MAY-2 TIME-WAIT reopen on fast connections
(`ReopenIsnOk`) is allowed in `ValidTrace`. -/
def IsnFormulaOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  x.seg.header.flags.syn = true → (sndState a p).iss = none →
    let chosen := x.isnChosenAt.getD x.t
    chosen ≤ x.t ∧ x.seg.header.seq =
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

/-! ## Sanity checks of the definitions against hand-built segments

A SYN from 10.0.0.1:12345 to 10.0.0.2:80, seq 1000, window 64240, with
MSS 1460, SACK-Permitted, Timestamps (1, 0), NOP and Window Scale 7. The
checksum 0x049b was computed outside Lean with the RFC 1071 algorithm. -/

def exNet : Network := .ipv4 0x0a000001#32 0x0a000002#32

private def res {ε α : Type} : Except ε α → Sum ε α
  | .error e => .inl e
  | .ok a => .inr a

private def exSyn : Bytes :=
  [48, 57, 0, 80, 0, 0, 3, 232, 0, 0, 0, 0, 160, 2, 250, 240, 4, 155, 0, 0,
   2, 4, 5, 180, 4, 2, 8, 10, 0, 0, 0, 1, 0, 0, 0, 0, 1, 3, 3, 7]

#guard computedChecksum exNet exSyn == 0x049b
#guard match decode exNet exSyn with
  | .ok s => s.options == [.mss 1460, .sackPermitted, .timestamps 1 0, .windowScale 7] &&
      s.header.flags.syn && !s.header.flags.ack && s.header.dataOffset == 10 &&
      s.header.window == 64240 && s.data == [] && s.segLen == 1
  | .error _ => false
-- One flipped data bit breaks the checksum.
#guard res (decode exNet (exSyn.set 39 6) |>.map (·.options)) = .inl .badChecksum
#guard res (parseOptions [2, 4, 5]) = .inl (.illegalOptionLength 2)
#guard res (parseOptions [2, 3, 5, 0]) = .inl (.illegalOptionLength 2)
#guard res (parseOptions [30, 0]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [30, 1]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [30]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [0, 0, 1]) = .inl .nonZeroPadding
#guard res (parseOptions [1, 1, 3, 3, 15, 0, 0, 0]) = .inr [.windowScale 15]
#guard res (parseOptions [5, 10, 0, 0, 0, 1, 0, 0, 0, 2]) = .inr [.sack [⟨1, 2⟩]]
#guard res (parseOptions [5, 2]) = .inl (.illegalOptionLength 5)
#guard res (parseOptions [5, 6, 0, 0, 0, 1]) = .inl (.illegalOptionLength 5)
#guard res (parseOptions [4, 3, 0]) = .inl (.illegalOptionLength 4)
#guard effectiveShift 15 == 14
#guard lt32 0xffffffff 1 && !lt32 1 0xffffffff && !lt32 0 0x80000000 && !lt32 0x80000000 0
#guard maxSegmentLen exNet == 65515

-- Antipodal timestamps are neither older nor newer in the modular order.
private def exTsState : TsState :=
  { tsRecent := 0, tsRecentValid := true, lastAckSent := 1000 }
private def exTsSegment : Segment :=
  { header := parseHeader exSyn, options := [], data := [] }
#guard (paws exTsState exTsSegment (some 0x80000000) true).1 == .accept
#guard (paws exTsState exTsSegment (some 0x80000000) true).2.tsRecent == 0
#guard !pawsRecords exTsState exTsSegment (some 0x80000000) true
#guard (paws { exTsState with tsRecentValid := false } exTsSegment
  (some 0x80000000) true).2.tsRecent == 0x80000000

-- An error tolerance of a whole million parts per million is not proportional.
example (c : TsClock) : ¬ TsClockProportional c 1000000 := by
  intro h
  have := h.1
  omega

-- Concrete transition examples from RFC 9293 §3.10.7.4 and RFC 7323 §5.3.
private def exAgreed : Agreed :=
  { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

private def exSegment (seq ack : UInt32) (flags : Nat) (data : Bytes := []) : Segment :=
  { header := { (parseHeader exSyn) with seq := seq, ack := ack, flags := Flags.ofNat flags, window := 10 },
    options := [], data := data }

private def exTx (s : Segment) : Tx :=
  { t := 0, bytes := [], seg := s, ect := false,
    loc := { rcvWnd := 10, ipOptionSize := 0,
             sndUp := none, held := fun _ => false } }

private def exRx (s : Segment) (n : UInt32) (queued : List UInt32 := []) : Rx :=
  { t := 0, bytes := [],
    arrival := { segment := { s with header := { s.header with srcPort := 80, dstPort := 12345 } } },
    d := { rcvNxt := n, rcvWnd := 10, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process,
           ceHonored := false, queued := queued } }

private def exOpen : List Event :=
  [.sent (exTx (exSegment 1000 0 2)),
   .received (exRx (exSegment 2000 1001 18) 0),
   .sent (exTx (exSegment 1001 2001 16))]

/-- RFC 7323 section 2.4 rule 1: the gap beyond the current right edge
    remains in window for both SYN and RST when an earlier ACK covered it. -/
example :
    let rw : RcvWindow := { rcvNxt := 100, rcvWnd := 10, sentAcks := [(100, 20)] }
    InWindowOk rw (exSegment 115 1001 2 [7]) true ∧
      InWindowOk rw (exSegment 115 0 4) true ∧
      acceptable rw.rcvNxt rw.rcvWnd (exSegment 115 1001 2 [7]) = false ∧
      acceptable rw.rcvNxt rw.rcvWnd (exSegment 115 0 4) = false := by
  simp only [InWindowOk, InWindowOkFlags, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
    true_iff, remainingWindow]
  decide +kernel

/-- RFC 9293 section 3.10.7.4 fourth check, RFC 7323 section 2.4 rule 1, and
    RFC 5961 section 3.2: an earlier window admits the passive SYN, which
    returns to LISTEN. Reset mitigation uses `effectiveRcvWnd` (at least the
    retained announced window `(100, 20)`), so a nonexact RST at 115 gets a
    challenge ACK even if `d.rcvWnd` is declared 10, while a nonexact RST at
    125 (outside `[100, 120)`) is silently dropped. -/
example {net : TcpProtoSpec.Network} (cfg : LocalConfig) :
    let synAck := exSegment 1000 100 18
    let prior := [.received (exRx (exSegment 99 0 2) 0),
      .sent (exTx { synAck with header := { synAck.header with window := 20 } })]
    let syn := { (exRx (exSegment 115 1001 2 [7]) 100) with
      d := { (exRx (exSegment 115 1001 2 [7]) 100).d with action := .toListen } }
    let rstIn := { (exRx (exSegment 115 0 4) 100) with
      d := { (exRx (exSegment 115 0 4) 100).d with action := .replyAck } }
    let rstOut := { (exRx (exSegment 125 0 4) 100) with
      d := { (exRx (exSegment 125 0 4) 100).d with action := .dropSilent } }
    ActionOk net cfg exAgreed prior syn ∧
      ActionOk net { cfg with rfc5961Rst := true, ackThrottle := false } exAgreed prior rstIn ∧
      ¬ActionOk net { cfg with rfc5961Rst := true, ackThrottle := false } exAgreed prior
        { rstIn with d := { rstIn.d with action := .dropSilent } } ∧
      ActionOk net { cfg with rfc5961Rst := true, ackThrottle := false } exAgreed prior rstOut ∧
      ¬ActionOk net cfg exAgreed prior { syn with d := { syn.d with action := .process } } := by
  cbv
  decide

/-- RFC 9293 section 3.10.7.4, first and fourth checks: in passive
    SYN-RECEIVED a repeated SYN before the window, whose text reaches into
    it, is acceptable and reaches the fourth check, which for a passive OPEN
    has no sequence condition ("return this connection to the LISTEN
    state"): the connection returns to LISTEN, and dropping it is wrong. -/
example {net : TcpProtoSpec.Network} (cfg : LocalConfig) :
    let prior := [.received (exRx (exSegment 99 0 2) 0),
      .sent (exTx (exSegment 1000 100 18))]
    let syn := { (exRx (exSegment 99 0 2 [7]) 100) with
      d := { (exRx (exSegment 99 0 2 [7]) 100).d with action := .toListen } }
    InWindowOk { rcvNxt := 100, rcvWnd := 10, sentAcks := sentAcks exAgreed prior } syn.seg true ∧
      synInWindow exAgreed prior syn = false ∧
      ActionOk net cfg exAgreed prior syn ∧
      ¬ActionOk net cfg exAgreed prior { syn with d := { syn.d with action := .dropSilent } } := by
  refine ⟨?_, by decide +kernel, ?_, ?_⟩
  · constructor
    · intro _
      left
      decide +kernel
    · intro _
      rfl
  · cbv
  · cbv
    decide

#guard established exAgreed exOpen
#guard !(sndState exAgreed [.sent (exTx (exSegment 1000 0 2))]).synAcked
-- A later valid ACK preserves establishment after crossing the half-space.
#guard
  let prior := { (sndState exAgreed exOpen) with una := 0x800003e8, nxt := 0x800003ea }
  let next := sndStep exAgreed prior
    (exOpen, .received (exRx (exSegment 2001 0x800003e9 16) 2001))
  next.una == 0x800003e9 && !lt32 1000 next.una && next.synAcked
#guard ((receiveState exAgreed exOpen).map (·.next)) == some 2001

private def exHole : List Event :=
  exOpen ++ [.received (exRx (exSegment 2003 1001 16 [3, 4]) 2001 [2003, 2004])]
#guard ((receiveState exAgreed exHole).map (·.next)) == some 2001
#guard ((receiveState exAgreed (exHole ++
  [.received (exRx (exSegment 2001 1001 16 [1, 2]) 2001)])).map (·.next)) == some 2005
#guard receivePositions exAgreed exOpen (exRx (exSegment 2009 1001 16 [1, 2, 3, 4]) 2001)
  == [2009, 2010]
#guard needsAck exAgreed exOpen (exRx (exSegment 1999 1001 16 [1, 2, 3, 4]) 2001)
#guard consumePositions 3 0xffffffff [0xffffffff, 0, 1] == 2
#guard remainingWindow 105 (100, 10) == some (105, 5)
#guard remainingWindow 110 (100, 10) == none

/-- RFC 9293 §3.10.7.3 and §3.10.7.4 fifth check, the crossing run: our
<SYN> (ISS 1000), the peer's crossing <SYN> without ACK, which owes the
<SYN,ACK>, then, before it goes out, a bare ACK of ISS+1. The connection is
ESTABLISHED and owes the ACK of the peer's SYN, no longer the <SYN,ACK>. -/
private def exCrossSynThenAck : List Event :=
  [.sent (exTx (exSegment 1000 0 2)),
   .received (exRx (exSegment 2000 0 2) 0),
   .received (exRx (exSegment 2001 1001 16) 2001)]
#guard phase exAgreed (exCrossSynThenAck.take 2) == .synReceived
#guard owedReplies exAgreed (exCrossSynThenAck.take 2) == [.synAck]
#guard established exAgreed exCrossSynThenAck
#guard owedReplies exAgreed exCrossSynThenAck == [.ack 2001]
-- Without the crossing ACK's establishment (an ACK below ISS+1), the <SYN,ACK> stays owed.
#guard owedReplies exAgreed ((exCrossSynThenAck.take 2) ++
  [.received (exRx (exSegment 2001 1000 16) 2001)]) == [.synAck]

-- A duplicate crossing SYN adds an ordinary ACK behind the owed SYN-ACK.
private def exCrossSynRepeated : List Event :=
  (exCrossSynThenAck.take 2) ++ [.received
    { exRx (exSegment 2000 0 2) 2001 with
      d := { (exRx (exSegment 2000 0 2) 2001).d with action := .replyAck } }]

#guard owedReplies exAgreed exCrossSynRepeated == [.synAck, .ack 2001]
#guard owedReplies exAgreed (exCrossSynRepeated ++
  [.sent (exTx (exSegment 1000 2001 18))]) == []

-- A SYN-ACK leaves a later ACK beyond its coverage, the reset and the
-- active open completion ACK in their original order.
#guard owedStep exAgreed
  [.synAck, .ack 2002, .rst (exSegment 2000 0 2), .ack 2000, .ackData]
  ([], .sent (exTx (exSegment 1000 2001 18))) ==
    [.ack 2002, .rst (exSegment 2000 0 2), .ackData]
#guard owedStep exAgreed [.synAck, .ack 2001]
  ([], .sent (exTx (exSegment 1000 2001 2))) == [.ack 2001]

-- A retransmitted passive SYN shares the outstanding SYN,ACK. Its send
-- also covers an ordinary ACK, whichever request arrived first.
#guard
  let syn := exRx (exSegment 2000 0 2) 2001
  let again := { syn with d := { syn.d with verdict := .outsideWindow, inWindow := false, action := .replyAck } }
  let ack := exRx (exSegment 1999 0 16) 2001
  let ack := { ack with d := { ack.d with verdict := .outsideWindow, inWindow := false, action := .replyAck } }
  let send := Event.sent (exTx (exSegment 1000 2001 18))
  let base := [Event.received syn, send]
  let ackFirst := base ++ [.received ack, .received again, .received again]
  let synFirst := base ++ [.received again, .received again, .received ack]
  let quiet := { again with d := { again.d with action := .dropSilent } }
  owedReplies exAgreed ackFirst == [.ack 2001, .synAck] &&
    owedReplies exAgreed synFirst == [.synAck, .ack 2001] &&
    (owedReplies exAgreed (ackFirst ++ [send])).isEmpty &&
    (owedReplies exAgreed (synFirst ++ [send])).isEmpty &&
    (owedReplies exAgreed (base ++ [.received quiet])).isEmpty

private def exFlight : List Event := exOpen ++ [.sent (exTx (exSegment 1001 2001 16 [1, 2, 3, 4]))]
private def exPartialAck : List Event :=
  exFlight ++ [.received (exRx (exSegment 2001 1003 16) 2001)]
#guard (sndState exAgreed exPartialAck).una == 1003
#guard (sentOctets exAgreed exPartialAck).length == 4
#guard sentBefore exAgreed exPartialAck 1001
#guard (sentOctets exAgreed (exPartialAck ++
  [.received (exRx (exSegment 2001 1005 16) 2001)])).isEmpty

/-- RFC 9293 §3.8.4: compatibility garbage does not become stream data. -/
example :
    let probe := exTx (exSegment 1000 2001 16 [99])
    keepAliveForm (sndState exAgreed exOpen) probe.seg = true ∧
      (sndState exAgreed (exOpen ++ [.sent probe])).nxt = 1001 ∧
      (sentOctets exAgreed (exOpen ++ [.sent probe])).isEmpty = true := by
  decide +kernel

/-- RFC 9293 §3.8.4: two octets and outstanding data are not keep-alives. -/
example :
    keepAliveForm (sndState exAgreed exOpen) (exSegment 1000 2001 16 [1, 2]) = false ∧
      keepAliveForm (sndState exAgreed exFlight) (exSegment 1004 2001 16 [99]) = false := by
  decide +kernel

-- Crossed SYNs can negotiate timestamps through their SYNACK exchange.
def exCrossAgreed : Agreed := { exAgreed with sendMss := 536, tsOk := true }
def exCrossOpen : List Event :=
  [.sent (exTx { (exSegment 1000 0 2) with options := [.timestamps 10 0] }),
   .received (exRx (exSegment 2000 0 2) 0),
   .sent (exTx { (exSegment 1000 2001 18) with options := [.timestamps 11 0] })]
/-- `exCrossOpen` with a TSopt on the peer's initial SYN. -/
def exCrossStampedOpen : List Event :=
  [.sent (exTx { (exSegment 1000 0 2) with options := [.timestamps 10 0] }),
   .received (exRx { (exSegment 2000 0 2) with options := [.timestamps 5 0] } 0),
   .sent (exTx { (exSegment 1000 2001 18) with options := [.timestamps 11 0] })]
def exCrossResponse : Rx :=
  let r := exRx { (exSegment 2000 1001 18) with options := [.timestamps 20 10] } 2001
  { r with d := { r.d with inWindow := false, tsVal := some 20,
                           verdict := .outsideWindow, action := .replyAck } }
#guard !tsOkNow exCrossAgreed exCrossOpen
#guard crossingSynAck exCrossOpen exCrossResponse
#guard tsOkNow exCrossAgreed (exCrossOpen ++ [.received exCrossResponse])
#guard ((tsState exCrossAgreed (exCrossOpen ++ [.received exCrossResponse])).map
  (·.st.tsRecent)) == some 20
#guard !crossingSynAck exCrossOpen
  { exCrossResponse with arrival := { exCrossResponse.arrival with segment :=
    { exCrossResponse.seg with header := { exCrossResponse.seg.header with ack := 1002 } } } }
#guard !tsOkNow exCrossAgreed (exCrossOpen ++ [.received
  { exCrossResponse with arrival := { exCrossResponse.arrival with segment :=
    { exCrossResponse.seg with header := { exCrossResponse.seg.header with ack := 1002 } } } }])

-- A permitted crossed SYNACK can complete window-scale negotiation.
private def exCrossWindowAgreed : Agreed :=
  { exAgreed with sendMss := 536, rcvShift := 3, sndShift := 7 }
private def exCrossWindowOpen : List Event :=
  [.sent (exTx (exSegment 1000 0 2)),
   .received (exRx { (exSegment 2000 0 2) with options := [.windowScale 7] } 0)]
private def exCrossWindowReply : Tx :=
  exTx { (exSegment 1000 2001 18) with options := [.windowScale 3] }
#guard rcvShiftNow exCrossWindowAgreed exCrossWindowOpen == 0
#guard sndShiftNow exCrossWindowAgreed exCrossWindowOpen == 0
#guard rcvShiftNow exCrossWindowAgreed
  (exCrossWindowOpen ++ [.sent exCrossWindowReply]) == 3
#guard sndShiftNow exCrossWindowAgreed
  (exCrossWindowOpen ++ [.sent exCrossWindowReply]) == 7
#guard !crossingOptionsSettled (exCrossWindowOpen ++ [.received
  { exCrossResponse with arrival := { exCrossResponse.arrival with segment :=
    { exCrossResponse.seg with options := [] } } }])

-- RFC 9293 §3.1 accepts arbitrary option alignment and unknown options.
#guard res (parseOptions [30, 2, 3, 3, 14, 3, 3, 0]) =
  .inr [.unknown 30 [], .windowScale 14, .windowScale 0]

-- A concrete wire SYN satisfies the complete trace contract.

/-- Injective encoding of a connection 4-tuple `(net, lp, rp)` into `Nat` for
the example keyed offset `exWireOffset` (RFC 6528 §3). -/
def connIdNat (net : Network) (lp rp : UInt16) : Nat :=
  let ports := lp.toNat + 2 ^ 16 * rp.toNat
  match net with
  | .ipv4 s d => 2 * (ports + 2 ^ 32 * (s.toNat + 2 ^ 32 * d.toNat))
  | .ipv6 s d => 1 + 2 * (ports + 2 ^ 32 * (s.toNat + 2 ^ 128 * d.toNat))

theorem connIdNat_injective {n₁ n₂ : Network} {lp₁ rp₁ lp₂ rp₂ : UInt16}
    (h : connIdNat n₁ lp₁ rp₁ = connIdNat n₂ lp₂ rp₂) :
    (n₁, lp₁, rp₁) = (n₂, lp₂, rp₂) := by
  have hlp₁ : lp₁.toNat < 2 ^ 16 := lp₁.toNat_lt
  have hrp₁ : rp₁.toNat < 2 ^ 16 := rp₁.toNat_lt
  have hlp₂ : lp₂.toNat < 2 ^ 16 := lp₂.toNat_lt
  have hrp₂ : rp₂.toNat < 2 ^ 16 := rp₂.toNat_lt
  cases n₁ with
  | ipv4 s₁ d₁ =>
    cases n₂ with
    | ipv4 s₂ d₂ =>
      simp only [connIdNat] at h
      have hs₁ : s₁.toNat < 2 ^ 32 := s₁.isLt
      have hs₂ : s₂.toNat < 2 ^ 32 := s₂.isLt
      have hlp : lp₁.toNat = lp₂.toNat := by omega
      have hrp : rp₁.toNat = rp₂.toNat := by omega
      have hs : s₁.toNat = s₂.toNat := by omega
      have hd : d₁.toNat = d₂.toNat := by omega
      have hlp' : lp₁ = lp₂ := UInt16.toNat_inj.mp hlp
      have hrp' : rp₁ = rp₂ := UInt16.toNat_inj.mp hrp
      have hs' : s₁ = s₂ := BitVec.eq_of_toNat_eq hs
      have hd' : d₁ = d₂ := BitVec.eq_of_toNat_eq hd
      subst hlp' hrp' hs' hd'
      rfl
    | ipv6 s₂ d₂ =>
      simp only [connIdNat] at h
      omega
  | ipv6 s₁ d₁ =>
    cases n₂ with
    | ipv4 s₂ d₂ =>
      simp only [connIdNat] at h
      omega
    | ipv6 s₂ d₂ =>
      simp only [connIdNat] at h
      have hs₁ : s₁.toNat < 2 ^ 128 := s₁.isLt
      have hs₂ : s₂.toNat < 2 ^ 128 := s₂.isLt
      have hlp : lp₁.toNat = lp₂.toNat := by omega
      have hrp : rp₁.toNat = rp₂.toNat := by omega
      have hs : s₁.toNat = s₂.toNat := by omega
      have hd : d₁.toNat = d₂.toNat := by omega
      have hlp' : lp₁ = lp₂ := UInt16.toNat_inj.mp hlp
      have hrp' : rp₁ = rp₂ := UInt16.toNat_inj.mp hrp
      have hs' : s₁ = s₂ := BitVec.eq_of_toNat_eq hs
      have hd' : d₁ = d₂ := BitVec.eq_of_toNat_eq hd
      subst hlp' hrp' hs' hd'
      rfl

/-- F() for the checks below: depends on both the secret and the connection
    4-tuple `(net, lp, rp)` by xoring bit 0 of the secret with bit
    `connIdNat net lp rp + 1`. Reduces definitionally to `0` at `secret = 0`. -/
@[irreducible] def exWireOffset (secret : Nat) (net : Network) (lp rp : UInt16) : Nat :=
  if secret == 0 then 0
  else if (secret.testBit 0) != (secret.testBit (connIdNat net lp rp + 1)) then 1 else 0

theorem exWireOffset_eq (secret : Nat) (net : Network) (lp rp : UInt16) :
    exWireOffset secret net lp rp =
      if (secret.testBit 0) != (secret.testBit (connIdNat net lp rp + 1)) then 1 else 0 := by
  unfold exWireOffset
  cases secret with
  | zero => simp
  | succ n => simp

theorem exWireOffset_zero (net : Network) (lp rp : UInt16) :
    exWireOffset 0 net lp rp = 0 := by
  unfold exWireOffset
  rfl

theorem exWireOffset_one (net : Network) (lp rp : UInt16) :
    exWireOffset 1 net lp rp = 1 := by
  rw [exWireOffset_eq]
  have h0 : (1 : Nat).testBit 0 = true := by decide
  have hk : (1 : Nat).testBit (connIdNat net lp rp + 1) = false := by
    apply Nat.testBit_lt_two_pow
    have : 2 ≤ 2 ^ (connIdNat net lp rp + 1) := by
      have h1 : 1 ≤ 2 ^ connIdNat net lp rp := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    omega
  simp [h0, hk]

/-- Pick the timer's origin so this example retains wire ISN 1000 for the
    secret 0. The timer still advances by 250 counts per millisecond. -/
def exWireConfig : LocalConfig :=
  { initialPathLimit := 1500, mmsR := 1500, rcvBuff := 65535, rcvShiftWanted := 7,
    clock := { ticks := fun t => t, offset := 0 },
    isnClock := fun t => t * 250 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80),
    isnOffset := exWireOffset 0,
    rfc5961Rst := false, rfc5961Syn := false, rfc5961Ack := false,
    maxSndWndCap := none }

/-- One public timer for every secret; only F() changes with the secret. -/
def exWireCfgOf (secret : Nat) : LocalConfig :=
  { exWireConfig with isnOffset := exWireOffset secret }

theorem exWireCfgOf_zero : exWireCfgOf 0 = exWireConfig := rfl

theorem exWireOffset_differ : exWireOffset 0 exNet 12345 80 ≠ exWireOffset 1 exNet 12345 80 := by
  rw [exWireOffset_zero, exWireOffset_one]
  decide

theorem isnPrfOk_exWireOffset (base : LocalConfig) :
    IsnPrfOk (fun secret => { base with isnOffset := exWireOffset secret }) := by
  refine ⟨fun s net₁ net₂ lp₁ rp₁ lp₂ rp₂ hne => ?_⟩
  let k₁ := connIdNat net₁ lp₁ rp₁ + 1
  let k₂ := connIdNat net₂ lp₂ rp₂ + 1
  have hk : k₁ ≠ k₂ := fun h => hne (connIdNat_injective (by omega))
  refine ⟨s ^^^ 2 ^ k₂, ?_, ?_⟩
  · dsimp only
    rw [exWireOffset_eq, exWireOffset_eq]
    have h0 : (s ^^^ 2 ^ k₂).testBit 0 = s.testBit 0 := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp [k₂]
    have h1 : (s ^^^ 2 ^ k₂).testBit k₁ = s.testBit k₁ := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp [Ne.symm hk]
    change (if (s ^^^ 2 ^ k₂).testBit 0 != (s ^^^ 2 ^ k₂).testBit k₁ then 1 else 0) =
      (if s.testBit 0 != s.testBit k₁ then 1 else 0)
    rw [h0, h1]
  · dsimp only
    rw [exWireOffset_eq, exWireOffset_eq]
    have h0 : (s ^^^ 2 ^ k₂).testBit 0 = s.testBit 0 := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp [k₂]
    have h2 : (s ^^^ 2 ^ k₂).testBit k₂ = !s.testBit k₂ := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp
    change (if (s ^^^ 2 ^ k₂).testBit 0 != (s ^^^ 2 ^ k₂).testBit k₂ then 1 else 0) ≠
      (if s.testBit 0 != s.testBit k₂ then 1 else 0)
    rw [h0, h2]
    cases s.testBit 0 <;> cases s.testBit k₂ <;> decide

theorem isnKeyedOk_exWireOffset (base : LocalConfig) :
    IsnKeyedOk (fun secret => { base with isnOffset := exWireOffset secret }) := by
  refine ⟨fun _ _ => rfl, ⟨0, 1, exNet, 12345, 80, exWireOffset_differ⟩, ?_⟩
  let k₁ := connIdNat exNet 12345 80 + 1
  let k₂ := connIdNat exNet 12346 80 + 1
  have hk : k₁ ≠ k₂ := fun h => (by decide : (exNet, (12345 : UInt16), (80 : UInt16)) ≠
    (exNet, 12346, 80)) (connIdNat_injective (by omega))
  refine ⟨2 ^ k₂, exNet, exNet, 12345, 80, 12346, 80, by decide, ?_⟩
  dsimp only
  rw [exWireOffset_eq, exWireOffset_eq]
  have h0 : (2 ^ k₂ : Nat).testBit 0 = false := by rw [Nat.testBit_two_pow]; simp [k₂]
  have h1 : (2 ^ k₂ : Nat).testBit k₁ = false := by rw [Nat.testBit_two_pow]; simp [Ne.symm hk]
  have h2 : (2 ^ k₂ : Nat).testBit k₂ = true := by rw [Nat.testBit_two_pow]; simp
  change (if (2 ^ k₂ : Nat).testBit 0 != (2 ^ k₂ : Nat).testBit k₁ then 1 else 0) ≠
    (if (2 ^ k₂ : Nat).testBit 0 != (2 ^ k₂ : Nat).testBit k₂ then 1 else 0)
  rw [h0, h1, h2]
  decide

theorem exWireKeyed : IsnKeyedOk exWireCfgOf :=
  isnKeyedOk_exWireOffset exWireConfig

theorem exWirePrf : IsnPrfOk exWireCfgOf :=
  isnPrfOk_exWireOffset exWireConfig

/-- RFC 9293 §3.4.1 (MUST-9): `IsnKeyedOk` rejects an F() fixed in advance:
    every secret gets the secret 0's F(). -/
example : ¬IsnKeyedOk (fun (_ : Nat) => exWireConfig) := by
  rintro ⟨_, ⟨_, _, _, _, _, hne⟩, _⟩
  exact hne rfl

theorem exWireOffset_lt (secret : Nat) : exWireOffset secret exNet 12345 80 < 2 ^ 32 := by
  rw [exWireOffset_eq]
  split <;> decide

/-- The former configuration: the timer subtracts each secret's own F(). -/
def exCancelCfgOf (secret : Nat) : LocalConfig :=
  { exWireConfig with
    isnClock := fun t => t * 250 + (2 ^ 32 + 750 - exWireOffset secret exNet 12345 80),
    isnOffset := exWireOffset secret }

/-- RFC 9293 section 3.4.1: the cancelling timer still passes the clock
    rate check and makes the ISN public for every secret and time. -/
private theorem cancellingClock_public (secret : Nat) :
    IsnClockOk (exCancelCfgOf secret).isnClock 0 ∧
    ∀ t, UInt32.ofNat ((exCancelCfgOf secret).isnClock t +
      (exCancelCfgOf secret).isnOffset exNet 12345 80) = UInt32.ofNat (t * 250 + 750) := by
  constructor
  · exact isnClockOk_exact _
  · intro t
    have bound := exWireOffset_lt secret
    change UInt32.ofNat (t * 250 + (2 ^ 32 + 750 - exWireOffset secret exNet 12345 80) +
      exWireOffset secret exNet 12345 80) = _
    rw [show t * 250 + (2 ^ 32 + 750 - exWireOffset secret exNet 12345 80) +
      exWireOffset secret exNet 12345 80 = 2 ^ 32 + (t * 250 + 750) by omega]
    simp [UInt32.ofNat_add]

/-- RFC 9293 section 3.4.1: the keyed obligation rejects that cancelling
    timer, because M must be independent of the secret. -/
private theorem cancellingClock_rejected : ¬IsnKeyedOk exCancelCfgOf := by
  intro ⟨hsame, _⟩
  have hc := congrArg (fun clk : Nat → Nat => clk 0) (hsame 0 1)
  dsimp only [exCancelCfgOf] at hc
  have h0 := exWireOffset_lt 0
  have h1 := exWireOffset_lt 1
  have heq : exWireOffset 0 exNet 12345 80 = exWireOffset 1 exNet 12345 80 := by omega
  exact exWireOffset_differ heq

def exWireSend : Tx :=
  { t := 1, bytes := exSyn,
    seg := { header := parseHeader exSyn, options := [.mss 1460, .sackPermitted, .timestamps 1 0, .windowScale 7], data := [] },
    ect := false,
    loc := { rcvWnd := 64240, ipOptionSize := 0,
             sndUp := none, held := fun _ => false } }
def exWireAgreed : Agreed :=
  { sendMss := 536, rcvShift := 0, sndShift := 0, tsOk := false }

theorem exWireIsn :
    UInt32.ofNat (exWireConfig.isnClock 1 + exWireConfig.isnOffset exNet 12345 80) = 1000 := by
  have bound := exWireOffset_lt 0
  change UInt32.ofNat (250 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80) +
    exWireOffset 0 exNet 12345 80) = 1000
  rw [show 250 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80) +
    exWireOffset 0 exNet 12345 80 = 2 ^ 32 + 1000 by omega]
  decide

/-- RFC 7323 §5.7 and RFC 9293 §3.7.2: a larger probe consumes a specific
    service request; a normal packet stays under the reduced path bound. -/
example :
    let negotiated := exCrossOpen ++ [.received exCrossResponse]
    let reduced := negotiated ++ [.pathMtuReduced 1 1000]
    let authorized := reduced ++ [.pathProbeRequested 1 1001 1500]
    let probe := { exWireSend with
      seg := exSegment 1001 2001 16, bytes := List.replicate 1200 0,
      pathProbeLimit := some 1500 }
    PathMtuSendOk exWireConfig exCrossAgreed authorized probe ∧
      ¬PathMtuSendOk exWireConfig exCrossAgreed reduced probe ∧
      ¬PathMtuSendOk exWireConfig exCrossAgreed authorized { probe with pathProbeLimit := none } ∧
      pathLimit exWireConfig authorized = 1000 := by
  simp only [PathMtuSendOk]
  decide +kernel

theorem wireSynTrace :
    ValidTrace exWireCfgOf 0 exNet 0 exWireAgreed
      [.sent exWireSend] := by
  have hprop : TsClockProportional exWireConfig.clock 0 := by
    refine ⟨by decide, 1, 1, by decide, by decide, by decide, by decide, ?_⟩
    intro t₁ t₂ h
    dsimp [exWireConfig]
    constructor <;> omega
  have hbytes (t : Nat) : bytesSent [.sent exWireSend] t = 0 := by
    simp [bytesSent, txs, Event.tx?, exWireSend, List.filter_cons]
    split <;> rfl
  have hclock : TsClockOk exWireConfig.clock 0 (bytesSent [.sent exWireSend]) mslMs := by
    refine ⟨hprop, ?_, ?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ h
      exact h
    · intro t₁ t₂ h
      dsimp [exWireConfig]
      constructor <;> omega
    · rw [hbytes]
      decide
    · intro t₁ t₂ h
      simp only [hbytes, Nat.sub_self]
      dsimp [exWireConfig]
      omega
    · intro t₁ t₂ h ht
      dsimp [exWireConfig, mslMs] at *
      omega
  have hisn : IsnClockOk exWireConfig.isnClock 0 ∧ IsnKeyedOk exWireCfgOf := by
    exact ⟨isnClockOk_exact _, exWireKeyed⟩
  have hencode : Encodes exNet exWireSend.seg exWireSend.bytes := by
    unfold Encodes
    refine ⟨?_, by decide, by decide⟩
    have h : res (decode exNet exWireSend.bytes) = Sum.inr exWireSend.seg := by decide +kernel
    cases hd : decode exNet exWireSend.bytes with
    | error e => simp [hd, res] at h
    | ok seg =>
      simp [hd, res] at h
      exact congrArg Except.ok h
  have hsend : SendOk exNet exWireConfig exWireAgreed [] exWireSend := by
    unfold SendOk
    refine ⟨hencode, ?_⟩
    simp [SendRules, SendSequenceOk, DataWindowOk, keepAliveForm,
      PathMtuSendOk, SegmentSizeOk, effSndMss, sendMssNow, mmsSFor, pathLimit,
      owedReplies, withPrefix, withPrefixAux, sndState, SndState.init,
      sentOctets, ourFinSeq, phase, established, peerSyn, txs, rxs,
      Event.tx?, Event.rx?, ourSyns, tsOkNow, handshakeSeen, peerSyns,
      tsState, synced, isProbe, effectiveWindow, peerAckWindow, ectEver, cwrPending,
      exWireSend, exWireConfig, exWireAgreed, exNet, Network.version,
      defaultSendMss, maxSegmentLen, Segment.isSyn,
      Segment.isInitialSyn, Segment.isSynAck, Segment.mssValues,
      Segment.wsValues, Segment.tsValues, Segment.sackValues,
      Segment.hasSackPermitted, Segment.isEcnSetupSynAck,
      LocalConfig.tsValue, maxShift, Flags.ofNat, Nat.testBit, parseHeader, byteAt, be16At, be32At,
      exSyn, inRange32, OfferedEdgeOk, maxOfferedEdge]
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ConnectionPortsOk]
  · simp [exWireConfig]
  · trivial
  · intro _ _
    exact hclock
  · intro _
    exact hisn
  · intro i j r hij hi
    cases i <;> simp at hi
  · refine ⟨fun n => by
      rcases n with _ | n <;>
        simp [acksSpent, withPrefix, withPrefixAux, bareAck, exWireSend, Flags.ofNat,
          Nat.testBit, parseHeader, byteAt, exSyn],
      fun pe hp => by
        simp [withPrefix, withPrefixAux] at hp
        subst pe
        simp [bareAck, exWireSend, Flags.ofNat, Nat.testBit, parseHeader, byteAt, exSyn]⟩
  · intro pe hp
    simp [withPrefix, withPrefixAux] at hp
    subst pe
    simp [EventOk, AgreedOk, peerSyn, handshakeSeen, rxs, Event.rx?,
      ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx,
      pendingAbort, lastAck, timeWait, ourFinSeq, txs, activeClose]
    exact hsend

def corruptSynTrace : List Event :=
  [.sent { exWireSend with bytes := exSyn.set 39 6 }]

/-- The named sound wire trace is accepted; checksum corruption invalidates its send. -/
example :
    ValidTrace exWireCfgOf 0 exNet 0 exWireAgreed
        [.sent exWireSend] ∧
      ¬ValidTrace exWireCfgOf 0 exNet 0 exWireAgreed
        corruptSynTrace := by
  refine ⟨wireSynTrace, ?_⟩
  intro invalid
  have event := invalid.2.2.2.2.2.2.2.2.2.2.2
    ([], Event.sent { exWireSend with bytes := exSyn.set 39 6 })
    (by simp [corruptSynTrace, withPrefix, withPrefixAux])
  have encoding := event.2.2.2.2.2.2.1
  have checksum := encoding.2.2
  have corrupted : onesEq (parseHeader (exSyn.set 39 6)).checksum.toNat
      (computedChecksum exNet (exSyn.set 39 6)) = false := by decide +kernel
  rw [corrupted] at checksum
  cases checksum

/-! ## RFC examples and rejection inputs

The SACK edges are the values in RFC 2018 section 7. These checks exercise wire
interpretation, including the recommended alignment in RFC 7323 appendix A.
-/

/-- RFC 2018 section 7: the last row of the missing-first-packet example. -/
example : res (parseOptions [5, 10, 0, 0, 21, 124, 0, 0, 35, 40]) =
    .inr [.sack [⟨5500, 9000⟩]] := by
  decide +kernel

/-- RFC 2018 section 7: the three separate blocks in the alternating-loss example. -/
example : res (parseOptions
    [5, 26, 0, 0, 31, 64, 0, 0, 33, 52, 0, 0, 27, 88, 0, 0, 29, 76,
     0, 0, 23, 112, 0, 0, 25, 100]) =
    .inr [.sack [⟨8000, 8500⟩, ⟨7000, 7500⟩, ⟨6000, 6500⟩]] := by
  decide +kernel

/-- RFC 7323 appendix A: two no-ops align the timestamp's two words. -/
example : res (parseOptions [1, 1, 8, 10, 0, 0, 0, 1, 0, 0, 0, 120]) =
    .inr [.timestamps 1 120] := by
  decide +kernel

/-- RFC 7323 section 4.3: delayed acknowledgments retain the earliest timestamp. -/
example :
    let first := (paws { tsRecent := 0, tsRecentValid := true, lastAckSent := 100 }
      (exSegment 100 0 16) (some 1) true).2
    let second := (paws first (exSegment 101 0 16) (some 2) true).2
    let third := (paws second (exSegment 102 0 16) (some 3) true).2
    [first.tsRecent, second.tsRecent, third.tsRecent] = [1, 1, 1] := by
  decide +kernel

/-- RFC 7323 section 4.3: a filled hole replaces the timestamp, while later holes do not. -/
example :
    let a := (paws { tsRecent := 0, tsRecentValid := true, lastAckSent := 100 }
      (exSegment 100 0 16) (some 1) true).2
    let c := (paws { a with lastAckSent := 101 } (exSegment 102 0 16) (some 3) true).2
    let b := (paws c (exSegment 101 0 16) (some 2) true).2
    let e := (paws { b with lastAckSent := 103 } (exSegment 104 0 16) (some 5) true).2
    let d := (paws e (exSegment 103 0 16) (some 4) true).2
    [a.tsRecent, c.tsRecent, b.tsRecent, e.tsRecent, d.tsRecent] = [1, 1, 2, 2, 4] := by
  decide +kernel

/-- Malformed MSS, SACK and timestamp lengths, padding, and checksum corruption are rejected. -/
example :
    res (parseOptions [2, 3, 5]) = .inl (.illegalOptionLength 2) ∧
    res (parseOptions [5, 6, 0, 0, 0, 1]) = .inl (.illegalOptionLength 5) ∧
    res (parseOptions [8, 9, 0, 0, 0, 1, 0, 0, 0]) = .inl (.illegalOptionLength 8) ∧
    res (parseOptions [0, 1]) = .inl .nonZeroPadding ∧
    res (decode exNet (exSyn.set 39 6)) = .inl .badChecksum := by
  decide +kernel

/-- RFC 7323 appendix F and section 2.4: the preceding scaled advertisement still covers this byte. -/
example : InWindowOk { rcvNxt := 1045, rcvWnd := 128, sentAcks := [(1040, 256)] }
    (exSegment 1295 0 16 [0]) true := by
  constructor
  · intro _
    right
    exact ⟨(1040, 256), by simp, (1045, 251), by decide +kernel, by decide +kernel⟩
  · intro _
    rfl

/-- RFC 3168 section 6.1.1, simultaneous open: our ECN-setup SYN crosses the
peer's non-ECN-setup SYN, then the peer's ECN-setup SYN,ACK arrives. Both
sides sent an ECN-setup SYN or SYN,ACK and we sent no non-ECN-setup one, but
the peer's non-ECN-setup SYN arrived, so no data is marked ("If a host has
received at least one non-ECN-setup SYN or non-ECN-setup SYN-ACK packet,
then it SHOULD NOT set ECT on data packets"). -/
example :
    let tr : List Event :=
      [.sent (exTx (exSegment 1000 0 194)),
       .received (exRx (exSegment 2000 0 2) 0),
       .received (exRx (exSegment 2000 1001 82) 2001)]
    ((txs tr).any (·.seg.isEcnSetup) && (peerSyns tr).any (·.isEcnSetup) &&
      !(txs tr).any (·.seg.isNonEcnSetup)) = true ∧
    ecnMayMark tr = false := by
  decide +kernel

end TcpProtoSpec
