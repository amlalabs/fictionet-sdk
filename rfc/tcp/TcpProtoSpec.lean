import TcpProtoSpec.Core.Checks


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
| 9293 §§3.8, 3.8.6 | Send no octet past the highest right edge the peer offered | `OfferedEdgeOk`, `maxOfferedEdge`, `effectiveWindow` |
| 9293 §3.8.6.1 | Probe a closed window, with an empty segment at SND.UNA - 1 (`DEVIATIONS.md`) | `ZeroWindowProbed`, `isWindowProbe` |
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
| 3168 §6.1.1 | Mark data only after both sides offered ECN and no non-ECN-setup SYN arrived | `ecnMayMark`, `ecnRefused`, `SendRules` |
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
