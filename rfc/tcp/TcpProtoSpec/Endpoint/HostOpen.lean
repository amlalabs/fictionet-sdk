import TcpProtoSpec.Endpoint.ApplicationCalls

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.7.3, verbatim:

  As a result, when the effective MTU of an interface varies packet-to-
  packet, TCP implementations SHOULD use the smallest effective MTU of
  the interface to calculate the value to advertise in the MSS Option
  (SHLD-6).
-/

/- RFC 9293 §3.7.1, verbatim:

  The MSS value to be sent in an MSS Option should be equal to the
  effective MTU minus the fixed IP and TCP headers.  By ignoring both
  IP and TCP Options when calculating the value for the MSS Option, if
  there are any IP or TCP Options to be sent in a packet, then the
  sender must decrease the size of the TCP data accordingly.  RFC 6691
  [43] discusses this in greater detail.
-/

/-- The fixed IP header: 20 octets for IPv4 (RFC 791), 40 for IPv6
(RFC 8200). -/
def fixedIpHeaderLen : IpVersion → Nat
  | .v4 => 20
  | .v6 => 40

/-- SHLD-6: the MSS a SYN advertises is the smallest effective MTU the
interface reported, less the fixed IP and TCP headers (§3.7.1, "should be
equal to the effective MTU minus the fixed IP and TCP headers"). -/
def MssFromSmallestMtuOk (net : Network) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      ∀ v ∈ x.seg.mssValues,
        ∀ mtus, (pe.1.reverse.findSome? fun e => match e with
            | .interfaceMtus _ ms => some ms
            | _ => none) = some mtus →
          ∀ m, mtus.min? = some m → v = m - fixedIpHeaderLen net.version - fixedHeaderLen
    | _ => True

/-! ## Host-level OPEN rules (RFC 9293 §3.9.1.1, §3.10.1) -/

/- RFC 9293 §3.10.1, verbatim:

   *  If the caller does not have access to the local socket specified,
      return "error: connection illegal for this process".  If there is
      no room to create a new connection, return "error: insufficient
      resources".
-/

/-- Why a passive OPEN was refused (RFC 9293 §3.9.1.1 MUST-42, §3.10.1):
every refusal must be one of the concrete RFC reasons, never an unconstrained
catch-all that could bypass MUST-42. -/
inductive OpenRefusal where
  | portInUse
  | insufficientResources
  | accessDenied
deriving DecidableEq, Repr

/-- One entry of the host's log: an entry of the connection record `nm`
(carrying the local port when an OPEN names it), or a passive OPEN for
`localPort` that returned an error. -/
inductive HostEntry (Message : Type) where
  | conn (nm : Nat) (e : Entry Message) (port : Option UInt16 := none)
  | refused (t : Nat) (localPort : UInt16) (why : OpenRefusal)

/-- The log of one record. -/
def recordLog (h : List (HostEntry Message)) (nm : Nat) : List (Entry Message) :=
  h.filterMap fun e => match e with
    | .conn n x _ => if n == nm then some x else none
    | _ => none

/-- The local port of a record: from its passive/active OPEN port if recorded,
or from the segments it sent or received. -/
def recordPort (h : List (HostEntry Message)) (nm : Nat) : Option UInt16 :=
  h.findSome? fun e => match e with
    | .conn n x p =>
      if n == nm then
        match p with
        | some port => some port
        | none =>
          match x.event? with
          | some (.sent s) => some s.seg.header.srcPort
          | some (.received r) => some r.seg.header.dstPort
          | _ => none
      else none
    | _ => none

/- RFC 9293 §3.9.1.1, verbatim:

  Every passive OPEN call either creates a new connection record in
  LISTEN state, or it returns an error; it MUST NOT affect any
  previously created connection record (MUST-41).

  A TCP implementation that supports multiple concurrent connections
  MUST provide an OPEN call that will functionally allow an application
  to LISTEN on a port while a connection block with the same local port
  is in SYN-SENT or SYN-RECEIVED state (MUST-42).
-/

/-- RFC 9293 §3.9.1.1: "Every passive OPEN call either creates a new
connection record in LISTEN state, or it returns an error; it MUST NOT
affect any previously created connection record (MUST-41)": a passive OPEN
starts a record with no earlier entry.

"A TCP implementation that supports multiple concurrent connections MUST
provide an OPEN call that will functionally allow an application to LISTEN
on a port while a connection block with the same local port is in SYN-SENT
or SYN-RECEIVED state (MUST-42)": a passive OPEN on a port is not refused
for the port being in use when every record on that port is in SYN-SENT or
SYN-RECEIVED (`agreedOf` gives each record's agreed values). -/
def HostOpenOk (agreedOf : Nat → Agreed) (h : List (HostEntry Message)) : Prop :=
  (∀ (i : Nat) n t l p, h[i]? = some (HostEntry.conn n (.user t (.openPassive l)) p) →
    ∀ j : Nat, j < i → ∀ e p', h[j]? ≠ some (HostEntry.conn n e p')) ∧
  (∀ (i : Nat) t port, h[i]? = some (HostEntry.refused t port .portInUse) →
    ∃ n, recordPort (h.take i) n = some port ∧ ended (proj (recordLog (h.take i) n)) = false ∧
      phase (agreedOf n) (proj (recordLog (h.take i) n)) ≠ .synSent ∧
      phase (agreedOf n) (proj (recordLog (h.take i) n)) ≠ .synReceived ∧
      (phase (agreedOf n) (proj (recordLog (h.take i) n)) ≠ .start ∨
        listening (recordLog (h.take i) n) = true))

/- RFC 5961 §3.2, verbatim:

  3) If the RST bit is set and the sequence number does not exactly
     match the next expected sequence value, yet is within the current
     receive window (RCV.NXT < SEG.SEQ < RCV.NXT+RCV.WND), TCP MUST
     send an acknowledgment (challenge ACK):
-/

/- RFC 5961 §4.2, verbatim:

  1) If the SYN bit is set, irrespective of the sequence number, TCP
     MUST send an ACK (also referred to as challenge ACK) to the remote
     peer:
-/

/-- The arrival `x` after the log `p` was answered with a challenge ACK
(RFC 5961 §3.2 step 3, §4.2 step 1): an <RST> under the RST mitigation, or a
<SYN> under the SYN mitigation outside a passively opened SYN-RECEIVED, in
SYN-RECEIVED or a synchronized state, not rejected by PAWS, whose action is
the ACK (`ChallengeOk`). -/
def challengeAnswered (lcfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  (phase a p == .synReceived || phase a p == .synchronized) &&
  x.d.action == .replyAck && x.d.verdict != .rejectSendAck && x.d.verdict != .dropMissingTs &&
  ((x.seg.header.flags.rst && lcfg.rfc5961Rst) ||
    (x.seg.header.flags.syn && !x.seg.header.flags.rst && lcfg.rfc5961Syn &&
      !relistens a p))

/- RFC 5961 §7, verbatim:

  In order to alleviate multiple RSTs/SYNs from triggering multiple
  challenge ACKs, an ACK throttling mechanism is suggested as follows:

  1) The system administrator can configure the number of challenge
     ACKs that can be sent out in a given interval.  For example, in
     any 5 second window, no more than 10 challenge ACKs should be
     sent.
-/

/-- RFC 5961 §7: the throttling mechanism withholds a challenge ACK
(`RxDecision.throttled`, which `ChallengeOk` lets drop the segment without
the ACK) only when "the number of challenge ACKs that can be sent out in a
given interval" already went out: at least `challengeLimitNow` arrivals of
this connection were answered with a challenge ACK (`challengeAnswered`)
less than `challengeIntervalNow` ms before this arrival. Below that number
the challenge ACK of RFC 5961 §3.2 step 3 and §4.2 step 1 ("TCP MUST send an
acknowledgment") is sent.

The limit may also be the host's ("The system administrator can configure
the number of challenge ACKs that can be sent out in a given interval";
§7 item 2: "to accommodate different perceived levels of threat and/or
system resources"). A challenge ACK withheld by it carries
`RxDecision.hostThrottled`, which needs a configured host limit
(`LocalConfig.hostChallengeLimit`); the host rule
`HostCalls.HostChallengeThrottleOk` (`core/verification/rfc-form`), which
sees every connection's arrivals, allows it only once that many challenge
ACKs of the host went out within the interval. -/
def ChallengeThrottleOk (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∀ i x m, tr[i]? = some (.received x m) →
    (x.d.hostThrottled = true → x.d.throttled = true ∧ lcfg.hostChallengeLimit.isSome = true) ∧
    (x.d.throttled = true → x.d.hostThrottled = true ∨
      invalidAckPaced lcfg a (proj (tr.take i)) x.t = true ∨
      challengeLimitNow cfg (tr.take i) ≤
        ((List.range i).filter fun j =>
          match (tr[j]? : Option (Entry Message)) with
          | some (.received y _) =>
            challengeAnswered lcfg a (proj (tr.take j)) y &&
              decide (x.t < y.t + challengeIntervalNow cfg (tr.take i))
          | _ => false).length)

/-- A receive has a valid challenge decision at its place in the log. -/
def ChallengeArrivalOk (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (x : Rx) : Prop :=
  (x.d.hostThrottled = true → x.d.throttled = true ∧ lcfg.hostChallengeLimit.isSome = true) ∧
  (x.d.throttled = true → x.d.hostThrottled = true ∨
    invalidAckPaced lcfg a (proj tr) x.t = true ∨
    challengeLimitNow cfg tr ≤
      ((List.range tr.length).filter fun j =>
        match (tr[j]? : Option (Entry Message)) with
        | some (.received y _) => challengeAnswered lcfg a (proj (tr.take j)) y &&
            decide (x.t < y.t + challengeIntervalNow cfg tr)
        | _ => false).length)

/-- Appending an entry leaves previous challenge decisions valid. For a
receive, the appended entry needs its own decision at the old prefix. -/
theorem ChallengeThrottleOk.snoc
    {lcfg : LocalConfig} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {e : Entry Message}
    (h : ChallengeThrottleOk lcfg cfg a tr)
    (last : ∀ x m, e = .received x m → ChallengeArrivalOk lcfg cfg a tr x) :
    ChallengeThrottleOk lcfg cfg a (tr ++ [e]) := by
  intro i x m received
  have bound := (List.getElem?_eq_some_iff.mp received).1
  simp only [List.length_append, List.length_singleton] at bound
  have before : i ≤ tr.length := by omega
  have prefixEq : (tr ++ [e]).take i = tr.take i := List.take_append_of_le_length before
  have sameCount :
      (List.range i).filter (fun j =>
        match ((tr ++ [e])[j]? : Option (Entry Message)) with
        | some (.received y _) =>
          challengeAnswered lcfg a (proj ((tr ++ [e]).take j)) y &&
            decide (x.t < y.t + challengeIntervalNow cfg (tr.take i))
        | _ => false) =
      (List.range i).filter (fun j =>
        match (tr[j]? : Option (Entry Message)) with
        | some (.received y _) =>
          challengeAnswered lcfg a (proj (tr.take j)) y &&
            decide (x.t < y.t + challengeIntervalNow cfg (tr.take i))
        | _ => false) := by
    apply List.filter_congr
    intro j member
    have hj := Nat.lt_of_lt_of_le (List.mem_range.mp member) before
    rw [List.getElem?_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)]
  rw [prefixEq, sameCount]
  rcases Nat.lt_or_eq_of_le before with earlier | atEnd
  · rw [List.getElem?_append_left earlier] at received
    exact h i x m received
  · subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at received
    rw [List.take_length]
    exact last x m (Option.some.inj received)

/-- A non-receive entry leaves the challenge ACK count at each
previous arrival unchanged. -/
theorem ChallengeThrottleOk.snoc_nonReceive
    {lcfg : LocalConfig} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {e : Entry Message}
    (h : ChallengeThrottleOk lcfg cfg a tr) (notReceived : ∀ x m, e ≠ .received x m) :
    ChallengeThrottleOk lcfg cfg a (tr ++ [e]) :=
  h.snoc (fun x m isReceived => (notReceived x m isReceived).elim)

end TcpProtoSpec
