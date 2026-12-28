import TcpProtoSpec.Endpoint.ApplicationCalls
import TcpProtoSpec.Endpoint.TimeoutClose
import TcpProtoSpec.Endpoint.TimerExpiry

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.9.2.2, verbatim:

   Hard Errors
     For ICMP these include Destination Unreachable -- codes 2-4.

     These are hard error conditions, so TCP implementations SHOULD
     abort the connection (SHLD-26).
-/

/- RFC 9293 §3.8.6.1, verbatim:

   A TCP implementation MAY keep its offered receive window closed
   indefinitely (MAY-8).  As long as the receiving TCP peer continues to
   send acknowledgments in response to the probe segments, the sending
   TCP peer MUST allow the connection to stay open (MUST-37).  This
   enables TCP to function in scenarios such as the "printer ran out of
   paper" situation described in Section 4.2.2.17 of [19].  The behavior
   is subject to the implementation's resource management concerns, as
   noted in [41].

   RFC 9293 §5 (Changes from RFC 793), verbatim:

   A note based on RFC 6429 was added to explicitly clarify that system
   resource management concerns allow connection resources to be
   reclaimed.  RFC 6429 is obsoleted in the sense that the clarification
   it describes has been reflected within this base TCP specification.

   RFC 6429 §1 ([41]), verbatim:

   This guidance is not intended to preclude resource management by the
   operating system or application, which may request that connections
   be aborted regardless of whether or not they are in the persist
   condition.  The TCP implementation needs to, of course, comply by
   aborting such connections.

   RFC 6429 §4, verbatim:

   As stated in [RFC1122], a TCP implementation MUST NOT close a
   connection merely because it seems to be stuck in the ZWP or persist
   condition.  Though unstated in RFC 1122, but implicit for system
   robustness, a TCP implementation needs to allow connections in the
   ZWP or persist condition to be closed or aborted by their
   applications or other resource management routines in the operating
   system.
-/

/-- The segment `x`, received after `p`, is a cause for an abort in response
to it by the named rule of `noSendRoom` (RFC 9293 §3.7.1): in SYN-SENT, a
<SYN,ACK> without RST whose ACK satisfies `SND.UNA < SEG.ACK =< SND.NXT`
(RFC 9293 §3.10.7.3, `ActionOk`), that leaves no room for data at MMS_S now
(the path limit of the connection's IP version, as in `ActionOk`;
Timestamps counted when this side's SYN and `x` both carry them), and that
was answered with a reset. -/
def synSentNoRoomAbort (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) : Prop :=
  let f := x.seg.header.flags
  let st := sndState a p
  phase a p = .synSent ∧ f.syn = true ∧ f.ack = true ∧ f.rst = false ∧
    le32 x.seg.header.ack (st.iss.getD 0) = false ∧ lt32 st.nxt x.seg.header.ack = false ∧
    noSendRoom (pathLimit (cfg.pathVersion net.version) p) (tsUsedWith (ourTsOffered p) x.seg) x.seg =
      true ∧ x.d.action = .replyRst

instance (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) :
    Decidable (synSentNoRoomAbort net cfg a p x) := by
  unfold synSentNoRoomAbort
  infer_instance

/-- The connection is deleted for an abort (`CloseCause.abort`) only for one
of the reasons the RFC gives, as `TimeoutCloseOk` is for a timeout.

* The application's ABORT (§3.10.5).
* Octets for this connection with an illegal option length, for which TCP
  reset the connection (MUST-7: "a suggested procedure is to reset the
  connection"): their outcome is `RxOutcome.reset`, and their ports are the
  connection's, reversed in the segments this side sent.
* An ICMP hard error (§3.9.2.2: "TCP implementations SHOULD abort the
  connection (SHLD-26)").
* A half-duplex close that loses data (§3.6, SHLD-3: "If such a host issues
  a CLOSE call while received data is still pending in the TCP connection,
  or if new data is received after CLOSE is called, its TCP implementation
  SHOULD send a RST"): after a CLOSE, the peer's data taken by the deletion
  is more than RECEIVE had returned before the CLOSE.
* Resource management's request that the connection be aborted
  (`Entry.reclaimed`): "system resource management concerns allow
  connection resources to be reclaimed" (RFC 9293 §5); "The behavior is
  subject to the implementation's resource management concerns" (RFC 9293
  §3.8.6.1); resource management "may request that
  connections be aborted ... The TCP implementation needs to, of course,
  comply by aborting such connections" (RFC 6429 §1; and RFC 9293 §5 notes RFC 6429). The request is carried out as an
  ABORT (`AbortCallOk`, `CallsCarriedOutInRun`, `EndpointFinished`).
* The effective send MSS is zero (a named rule, not an RFC 9293 one; see
  `noSendRoom`): the abort is in response to (`inResponse`) a <SYN,ACK>
  that arrived in SYN-SENT with an acceptable ACK, whose MSS option leaves
  no room for data past TCPhdrsize, and that was answered with a reset
  (`synSentNoRoomAbort`). RFC 9293 §3.7.1: "The maximum
  size of a segment that a TCP endpoint really sends, the "effective send
  MSS", MUST be the smaller (MUST-16) of the send MSS ... and the largest
  transmission size permitted by the IP layer", Eff.snd.MSS =
  min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize; with Eff.snd.MSS
  zero the connection could never send data. A segment whose ACK is not
  acceptable is no cause: RFC 9293 §3.10.7.3, "If the ACK bit is set ... If
  SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless the RST bit is
  set, if so drop the segment and return) ... and discard the segment.
  Return.", the connection staying in SYN-SENT; nor is a <SYN> without ACK,
  `which a reset answers with the connection left in SYN-SENT.` When
  `keepAliveAbortCfg = some cfg` (default `none`), an abort deletion is also
  permitted in response to an independent keep-alive timer expiry
  (`keepAliveExpired te`) with pre-input no outstanding data, keep-alives enabled,
  no user timeout in force (`userTimeoutNow = none`), at least two unanswered
  keep-alive probes, at least one RTO elapsed since the last unanswered probe
  (`(tk : Rat) + rto ≤ te`), and an active `<SEQ=SND.NXT><CTL=RST>` sent in the
  same response before `.closed`. -/
def AbortCloseOk (net : Network) (lcfg : LocalConfig) (a : Agreed) (tr : List (Entry Message))
    (keepAliveAbortCfg : Option EndpointConfig := none) : Prop :=
  ∀ i (t : Nat), tr[i]? = some (.wire (.closed t .abort)) →
    (∃ j < i, ∃ t', tr[j]? = some (.user t' .abort)) ∨
    (∃ j < i, ∃ t' bs e, tr[j]? = some (.optionReset t' bs e) ∧ Received net bs (.reset e) ∧
      (∀ x ∈ txs (proj tr), x.seg.header.srcPort = (parseHeader bs).dstPort ∧
        x.seg.header.dstPort = (parseHeader bs).srcPort) ∧
      (∀ r ∈ rxs (proj tr), r.seg.header.srcPort = (parseHeader bs).srcPort ∧
        r.seg.header.dstPort = (parseHeader bs).dstPort)) ∨
    (∃ j < i, ∃ t' e, tr[j]? = some (.icmp t' e) ∧ e.hard = true ∧
      e.seqInFlight a (proj (tr.take j)) = true) ∨
    (∃ j < i, ∃ t', tr[j]? = some (.user t' .close) ∧
      (receivedStream (tr.take j)).length < rcvdData a (proj (tr.take i))) ∨
    (∃ j < i, ∃ t', tr[j]? = some (.reclaimed t')) ∨
    (∃ j, inResponse tr j i = true ∧ ∃ x m, tr[j]? = some (.received x m) ∧
      synSentNoRoomAbort net lcfg a (proj (tr.take j)) x) ∨
    (∃ cfg, keepAliveAbortCfg = some cfg ∧
      ∃ j te, inResponse tr j i = true ∧ tr[j]? = some (.keepAliveExpired te) ∧
        let q := tr.take j
        let p := proj q
        earliestOutstanding a p = none ∧
        (keepAliveNow cfg q).1 = true ∧
        userTimeoutNow q = none ∧
        2 ≤ keepAlivesUnanswered a q ∧
        (∀ tk, lastKeepAliveTime a q = some tk →
          (tk : Rat) + (rtoAfter cfg.rto a q).rto ≤ (te : Rat)) ∧
        ∃ k x m, j < k ∧ k < i ∧ inResponse tr j k = true ∧ tr[k]? = some (.sent x m) ∧
          x.seg.header.flags.rst = true ∧ x.seg.header.flags.ack = false ∧
          x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false ∧
          x.seg.header.seq = (sndState a (proj (tr.take k))).nxt)

/- RFC 9293 §3.9.1.1, verbatim:

  A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46).
-/

def Network.localAddress : Network → AddressesRoutes.Address
  | .ipv4 src _ => .v4 src
  | .ipv6 src _ => .v6 src

/- RFC 9293 §3.9.1.1, verbatim:

  The optional "local IP address" parameter MUST be supported to allow
  the specification of the local IP address (MUST-43).  This enables
  applications that need to select the local IP address used when
  multihoming is present.

  A passive OPEN call with a specified "local IP address" parameter
  will await an incoming connection request to that address.  If the
  parameter is unspecified, a passive OPEN will await an incoming
  connection request to any local IP address and then bind the local IP
  address of the connection to the particular address that is used.

  For an active OPEN call, a specified "local IP address" parameter
  will be used for opening the connection.  If the parameter is
  unspecified, the host will choose an appropriate local IP address
  (see RFC 1122, Section 3.3.4.2).

  If an application on a multihomed host does not specify the local IP
  address when actively opening a TCP connection, then the TCP
  implementation MUST ask the IP layer to select a local IP address
  before sending the (first) SYN (MUST-44).  See the function
  GET_SRCADDR() in Section 3.4 of RFC 1122.

  At all other times, a previous segment has either been sent or
  received on this connection, and TCP implementations MUST use the
  same local address that was used in those previous segments (MUST-
  45).

  A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46).
-/

/-- OPEN (RFC 9293 §3.9.1.1).

* "The optional "local IP address" parameter MUST be supported to allow the
  specification of the local IP address (MUST-43)"; "For an active OPEN
  call, a specified "local IP address" parameter will be used for opening
  the connection"; "A passive OPEN call with a specified "local IP address"
  parameter will await an incoming connection request to that address."
* "If an application on a multihomed host does not specify the local IP
  address when actively opening a TCP connection, then the TCP
  implementation MUST ask the IP layer to select a local IP address before
  sending the (first) SYN (MUST-44)."
* "A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46)": such an OPEN is never carried out, so it is not a `user`
  entry; it is answered with an error and not serviced (a `refused` entry,
  `RefusedOk`), and no initial <SYN> is sent for it: one that goes out
  after it is for an active OPEN that was carried out. -/
def OpenOk (net : Network) (tr : List (Entry Message)) : Prop :=
  (∀ (i : Nat) (t : Nat) (c : UserCall), tr[i]? = some (Entry.user t c) →
    (∀ l, ((∃ b r, c = .openActive (some l) b r) ∨ c = .openPassive (some l)) →
      net.localAddress = l ∧
      (∀ x m, Entry.sent x m ∈ tr → m.localAddress = l) ∧
      (∀ x m, Entry.received x m ∈ tr → m.localAddress = l)) ∧
    (∀ b r, c = .openActive none b r → b = false → net.remoteInvalid = false →
      ∀ (j : Nat) (x : Tx) (m : SendMore), i < j → tr[j]? = some (Entry.sent x m) →
        x.seg.header.flags.syn = true →
        (∀ (k : Nat), i < k → k < j → ∀ (y : Tx) (n : SendMore), tr[k]? = some (Entry.sent y n) →
          y.seg.header.flags.syn = false) →
        ∃ (k : Nat) (s : Nat) (addr : AddressesRoutes.Address),
          i < k ∧ k < j ∧ tr[k]? = some (Entry.sourceSelected s addr) ∧
          ∀ (n : SendMore), tr[j]? = some (Entry.sent x n) → n.localAddress = addr) ∧
    (∀ l b r, c = .openActive l b r → b = false ∧ net.remoteInvalid = false)) ∧
  (∀ (i : Nat) (t : Nat) (c : UserCall) (e : CallError), tr[i]? = some (Entry.refused t c e) →
    ∀ l b r, c = .openActive l b r → (b = true ∨ net.remoteInvalid = true) →
    ∀ (j : Nat) (x : Tx) (m : SendMore), i < j → tr[j]? = some (Entry.sent x m) →
      x.seg.isInitialSyn = true →
      ∃ (k : Nat) (t' : Nat) (l' : Option AddressesRoutes.Address) (b' : Bool) (r' : Option (List Nat)),
        k < j ∧ tr[k]? = some (Entry.user t' (.openActive l' b' r')))

/- RFC 9293 §3.9.1.2, verbatim:

  A TCP endpoint MAY implement PUSH flags on SEND calls (MAY-15).  If
  PUSH flags are not implemented, then the sending TCP peer: (1) MUST
  NOT buffer data indefinitely (MUST-60), and (2) MUST set the PSH bit
  in the last buffered segment (i.e., when there is no more queued data
  to be sent) (MUST-61).  The remaining description below assumes the
  PUSH flag is supported on SEND calls.
-/

/-- RFC 9293 §3.9.1.2: "If PUSH flags are not implemented, then the sending
TCP peer: ... (2) MUST set the PSH bit in the last buffered segment (i.e.,
when there is no more queued data to be sent) (MUST-61)." -/
def PushOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  cfg.pushFlags = false →
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      0 < newOctets a (proj pe.1) x.seg → queued a (pe.1 ++ [pe.2]) = 0 →
        x.seg.header.flags.psh = true
    | _ => True

/- RFC 9293 §3.9.2.2, verbatim:

  TCP implementations MUST act on an ICMP error message passed up from
  the IP layer, directing it to the connection that created the error
  (MUST-54).  The necessary demultiplexing information can be found in
  the IP header contained within the ICMP message.

  This applies to ICMPv6 in addition to IPv4 ICMP.

  [35] contains discussion of specific ICMP and ICMPv6 messages
  classified as either "soft" or "hard" errors that may bear different
  responses.  Treatment for classes of ICMP messages is described
  below:

  Source Quench
    TCP implementations MUST silently discard any received ICMP Source
    Quench messages (MUST-55).  See [11] for discussion.

  Soft Errors
    For IPv4 ICMP, these include: Destination Unreachable -- codes 0,
    1, 5; Time Exceeded -- codes 0, 1; and Parameter Problem.

    For ICMPv6, these include: Destination Unreachable -- codes 0, 3;
    Time Exceeded -- codes 0, 1; and Parameter Problem -- codes 0, 1,
    2.

    Since these Unreachable messages indicate soft error conditions, a
    TCP implementation MUST NOT abort the connection (MUST-56), and it
    SHOULD make the information available to the application (SHLD-25).
-/

end TcpProtoSpec
