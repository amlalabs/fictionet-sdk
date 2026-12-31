import Dns.Spec.Resolver

section

/-!
# What a requestor must do over a run

The part of [Run.lean](Run.lean) about requestors: what one sent, received
and returned for one lookup.
-/

namespace Dns.Run

open TimersSpec

open Dns.Resolver

/-- The size of the channel a response to the query `q` goes out on (RFC
1035 4.2.1 and 4.2.2, RFC 6891 6.2.3-6.2.5): the query's UDP limit, or the
largest message a TCP frame carries. -/
def channelLimit (on : Transport) (q : Message) : Nat :=
  match on with
  | .udp => udpResponseLimit q
  | .tcp _ => tcpMessageLimit

/-- What a requestor's log of one lookup records: a message it sent or
received, with its timestamp (`ts`), transport and the endpoints it went
from and to. -/
inductive Event where
  | sent (ts : Nat) (on : Transport) (src dst : Endpoint) (b : Bytes)
  | received (ts : Nat) (on : Transport) (src dst : Endpoint) (b : Bytes)

/-- The timestamp of a log event. -/
def Event.time : Event → Nat
  | .sent t .. => t
  | .received t .. => t

/-- Whether an event is a transmission. -/
def Event.isSent : Event → Bool
  | .sent .. => true
  | .received .. => false

/-- One lookup of the question `question`, from first transmission to the
result: the whole log of what the requestor sent and received for it, in
order; which received reply it used (`used`, an index into `log`); what it
returned to its client; and its positive and negative caches before and
after (RFC 2181 5.4, RFC 2308 5), at the time `now` it used the reply. The
last fields say what a soft error may rest on (`Lookup.SoftErrorAllowed`);
their defaults are a lookup that spent work only on transmissions and had no
deadline, no server list and no EDNS requirement. -/
structure Lookup where
  question : Question
  log : List Event
  used : Option Nat
  result : Option Result
  now : Nat
  cache : List CacheEntry × List CacheEntry
  negative : List NegativeEntry × List NegativeEntry
  /-- Units of the request's work counter (RFC 1035 7.1) the lookup spent on
  actions other than transmissions: retransmission timeouts, TCP opens, a
  server's removal, a retry without OPT or over TCP, a smaller EDNS offer. -/
  otherWork : Nat := 0
  /-- The servers the client gave the lookup (its SLIST, RFC 1034 5.3.3). -/
  servers : List Endpoint := []
  /-- The client's deadline for the lookup, if it set one. -/
  deadline : Option Nat := none
  /-- When the lookup ended. -/
  ended : Nat := 0
  /-- Whether the client required EDNS, so the lookup may not go on without
  it (RFC 6891 6.2.2). -/
  ednsRequired : Bool := false

/-- What a requestor is: its receiver profile, its request limits
(`RequestLimits`), whether it treats its servers as configured sources
(`AuthoritativeSource`), the responder payload size it has learned, if any
(`UdpRequestFits`), whether it caches at all, its retransmission timing
parameters (`MinIntervalOk`, `TimeoutOk`, `BackoffOk`), and its source-port
unavailability and randomization model (`PortExclusionsUnavailable`,
`UnpredictableQueryIdentity`). -/
structure Requestor where
  opq : Bool
  limits : RequestLimits
  configured : Bool
  learnedPayload : Option Nat
  caching : Bool
  rate : TickRate := .millisecond
  minInterval : Nat := 2000
  noHistoryRtt : Nat := 5000
  maxInterval : Nat := 250000
  backoff : Nat → Nat := fun k => min (7500 * 2 ^ k) 250000
  excludedPorts : List (Fin (2 ^ 16)) := []
  unavailablePort : Fin (2 ^ 16) → Prop := fun _ => False
  idPortWeight : List Event → Fin (2 ^ 16) → Fin (2 ^ 16) → Nat :=
    fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0
  /-- The host's source addresses, when the requestor names them (RFC 1122
  3.3.4.3): a server of a family none of them has cannot be reached from this
  host. -/
  sources : Option (List Endpoint) := none

/-- The query sent at index `i` of the log, decoded, with its transport and
endpoints. -/
def Lookup.queryAt (l : Lookup) (i : Nat) : Option (Transport × Endpoint × Endpoint × Message) :=
  match l.log[i]? with
  | some (.sent _ on src dst b) =>
    match decode b with
    | .ok q => some (on, src, dst, q)
    | .error _ => none
  | _ => none

/-- The reply received at index `i` of the log, decoded by the requestor's
profile, with its transport and endpoints. -/
def Lookup.replyAt (opq : Bool) (l : Lookup) (i : Nat) :
    Option (Transport × Endpoint × Endpoint × Message) :=
  match l.log[i]? with
  | some (.received _ on src dst b) =>
    match decodeWith opq b with
    | .ok r => some (on, src, dst, r)
    | .error _ => none
  | _ => none

/-- The reply at index `i` answers the query sent at index `j`: it came
earlier, on the same transport, and matches it as RFC 5452 9.1 requires
(`ResolverResponseMatches`). -/
def Lookup.Answers (opq : Bool) (l : Lookup) (i j : Nat) (q r : Message) : Prop :=
  j < i ∧ ∃ on qs qd rs rd, l.queryAt j = some (on, qs, qd, q) ∧
    l.replyAt opq i = some (on, rs, rd, r) ∧ ResolverResponseMatches qs qd rs rd q r

/-- The channel limit of the first query sent after index `i`, if any: where
the requestor asked again (RFC 2181 9). -/
def Lookup.requeryLimit (l : Lookup) (i : Nat) : Option Nat :=
  ((List.range l.log.length).filter (i < ·)).findSome? fun k =>
    (l.queryAt k).map fun (on, _, _, q) => channelLimit on q

/-- The reply the lookup used, decoded. -/
def Lookup.usedReply (opq : Bool) (l : Lookup) : Option Message :=
  l.used.bind fun i => (l.replyAt opq i).map fun (_, _, _, r) => r

/-- The number of transmissions in the log. -/
def Lookup.transmissions (l : Lookup) : Nat := (l.log.filter Event.isSent).length

/-- How many times the log sends a query for question `qn` (matched up to ASCII
case on QNAME, RFC 1035 2.3.3) to `dst` on `on`: counts retransmissions to one
server address even when each transmission uses a fresh query ID or 0x20 case
(RFC 1035 7.1, RFC 5452 9.2). -/
def Lookup.sendsTo (l : Lookup) (on : Transport) (dst : Endpoint) (qn : Question) : Nat :=
  (l.log.filter fun
    | .sent _ on' _ dst' b' =>
      on' == on && dst' == dst &&
        match decode b' with
        | .ok q =>
          match q.question with
          | [x] => decide (Name.canon x.qname = Name.canon qn.qname ∧
              x.qtype = qn.qtype ∧ x.qclass = qn.qclass)
          | _ => false
        | .error _ => false
    | .received .. => false).length

/-- How many times the log sends a query for `qn` to `dst` over TCP, on any
connection (matched as `sendsTo` matches). -/
def Lookup.sendsTcp (l : Lookup) (dst : Endpoint) (qn : Question) : Nat :=
  (l.log.filter fun
    | .sent _ (.tcp _) _ dst' b' =>
      dst' == dst &&
        match decode b' with
        | .ok q =>
          match q.question with
          | [x] => decide (Name.canon x.qname = Name.canon qn.qname ∧
              x.qtype = qn.qtype ∧ x.qclass = qn.qclass)
          | _ => false
        | .error _ => false
    | _ => false).length

/-- Timestamps of UDP transmissions to `dst` in log order. -/
def Lookup.udpSendTimes (l : Lookup) (dst : Endpoint) : List Nat :=
  l.log.filterMap fun
    | .sent t .udp _ dst' _ => if dst' == dst then some t else none
    | _ => none

/-- Positions in the log of the UDP transmissions to `dst`, in log order: the
events whose times `udpSendTimes` lists. -/
def Lookup.udpSendsAt (l : Lookup) (dst : Endpoint) : List Nat :=
  (List.range l.log.length).filter fun i =>
    match l.log[i]? with
    | some (.sent _ .udp _ dst' _) => dst' == dst
    | _ => false

/-- Between log positions `i1` and `i2` the requestor received from `dst` a
reply that answers a query of the lookup (`Lookup.Answers`). -/
def Lookup.RepliedBetween (opq : Bool) (l : Lookup) (dst : Endpoint) (i1 i2 : Nat) : Prop :=
  ∃ i, i1 < i ∧ i < i2 ∧ (∃ t on rd b, l.log[i]? = some (.received t on dst rd b)) ∧
    ∃ j q r, l.Answers opq i j q r

/- RFC text (verbatim):
RFC 1035 7.1:
  The counter should
  be set to some initial value and decremented whenever the
  resolver performs any action (retransmission timeout,
  retransmission, etc.)  If the counter passes zero, the request
  is terminated with a temporary error.

RFC 1123 6.1.3.3:
  (2)  After a query has been retransmitted several times
       without a response, an implementation MUST give up and
       return a soft error to the application.

RFC 6891 6.2.2:
  If a requestor detects that the remote end does not support EDNS(0),
  it MAY issue queries without an OPT record.

RFC 2181 9:
  When a DNS client receives a reply with TC set, it should
  ignore that response, and query again, using a mechanism, such as a TCP
  connection, that will permit larger replies.
-/
/-- What may end a lookup that used no reply with a temporary failure (RFC
1035 7.1, RFC 1123 6.1.3.3 (2), RFC 6891 6.2.2, RFC 2181 9), and nothing
else: its work counter reached the limit; a query went to one server the most
times allowed over UDP or over TCP; the client's deadline passed before it
ended; every server the client gave it answered with an error RCODE; the
client required EDNS and a server answered an OPT query with BADVERS or
without OPT; a reply with TC set came over TCP, where no larger channel is
left; every server the client gave is removed (it answered with an error
RCODE), at its retry limit, or unreachable from this host (no source address
of its family, `Requestor.sources`). -/
def Lookup.SoftErrorAllowed (p : Requestor) (l : Lookup) : Prop :=
  l.transmissions + l.otherWork = p.limits.work ∨
  (∃ dst, l.sendsTo .udp dst l.question = 1 + p.limits.retries ∨
    l.sendsTcp dst l.question = 1 + p.limits.retries) ∨
  (∃ t, l.deadline = some t ∧ t ≤ l.ended ∧ ∀ e ∈ l.log, e.time ≤ l.ended) ∨
  (l.servers ≠ [] ∧ ∀ dst ∈ l.servers, ∃ i j q r on rd, l.Answers p.opq i j q r ∧
    l.replyAt p.opq i = some (on, dst, rd, r) ∧ r.rcode ≠ 0 ∧ r.rcode ≠ 3) ∨
  (l.ednsRequired = true ∧ ∃ i j q r, l.Answers p.opq i j q r ∧ q.opt?.isSome ∧
    (r.rcode = 16 ∨ r.opt? = none)) ∨
  (∃ i j q r c qs qd, l.Answers p.opq i j q r ∧ r.header.tc = true ∧
    l.queryAt j = some (.tcp c, qs, qd, q)) ∨
  (l.servers ≠ [] ∧ ∀ dst ∈ l.servers,
    (∃ i j q r on rd, l.Answers p.opq i j q r ∧ l.replyAt p.opq i = some (on, dst, rd, r) ∧
      r.rcode ≠ 0 ∧ r.rcode ≠ 3) ∨
    l.sendsTo .udp dst l.question = 1 + p.limits.retries ∨
    l.sendsTcp dst l.question = 1 + p.limits.retries ∨
    (∃ srcs, p.sources = some srcs ∧ ∀ src ∈ srcs, ¬ Endpoint.SameFamily src dst))

/- RFC text (verbatim):
RFC 2181 9:
  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.

RFC 2181 3:
  Anywhere that this memo suggests that some action should be carried
  out, or must be carried out, or that some behaviour is acceptable, or
  not, that is to be considered as a fundamental aspect of this
  specification, regardless of the specific words used.  If some
  behaviour or action is truly optional, that will be clearly specified
  by the text.

RFC 1035 7.1:
  The amount of work which a resolver will do in response to a
  client request must be limited to guard against errors in the
  database, such as circular CNAME references, and operational
  problems, such as network partition which prevents the
  resolver from accessing the name servers it needs.  While
  local limits on the number of times a resolver will retransmit
  a particular query to a particular name server address are
  essential, the resolver should have a global per-request
  counter to limit work on a single request.  The counter should
  be set to some initial value and decremented whenever the
  resolver performs any action (retransmission timeout,
  retransmission, etc.)  If the counter passes zero, the request
  is terminated with a temporary error.

RFC 1123 6.1.3.3:
  (1)  The resolver MUST implement retransmission controls to
       insure that it does not waste communication bandwidth,
       and MUST impose finite bounds on the resources consumed
       to respond to a single request.  See [DNS:2] pages 43-
       44 for specific recommendations.

  (2)  After a query has been retransmitted several times
       without a response, an implementation MUST give up and
       return a soft error to the application.

RFC 1034 5.2.3:
  In a less than perfect world, all resolvers will occasionally be unable
  to resolve a particular request.  This condition can be caused by a
  resolver which becomes separated from the rest of the network due to a
  link failure or gateway problem, or less often by coincident failure or
  unavailability of all servers for a particular domain.

  It is essential that this sort of condition should not be signalled as a
  name or data not present error to applications.  This sort of behavior
  is annoying to humans, and can wreak havoc when mail systems use the
  DNS.

  While in some cases it is possible to deal with such a temporary problem
  by blocking the request indefinitely, this is usually not a good choice,
  particularly when the client is a server process that could move on to
  other tasks.  The recommended solution is to always have temporary
  failure as one of the possible results of a resolver function, even
  though this may make emulation of existing HOSTS.TXT functions more
  difficult.

RFC 1034 5.2.1:
  When the resolver performs the indicated function, it usually has one of
  the following results to pass back to the client:

     - One or more RRs giving the requested data.

       In this case the resolver returns the answer in the
       appropriate format.

     - A name error (NE).

       This happens when the referenced name does not exist.  For
       example, a user may have mistyped a host name.

     - A data not found error.

       This happens when the referenced name exists, but data of the
       appropriate type does not.  For example, a host address
       function applied to a mailbox name would return this error
       since the name exists, but no address RR is present.

RFC 5452 9.1:
  A resolver implementation MUST match responses to all of the
  following attributes of the query:

  o  Source address against query destination address

  o  Destination address against query source address

  o  Destination port against query source port

  o  Query ID

  o  Query name

  o  Query class and type

  before applying DNS trustworthiness rules (see Section 5.4.1 of
  [RFC2181]).

  A mismatch and the response MUST be considered invalid.

RFC 1123 6.1.3.3:
  (5)  When a DNS server or resolver retries a UDP query, the
       retry interval SHOULD be constrained by an exponential
       backoff algorithm, and SHOULD also have upper and lower
       bounds.

RFC 6891 6.2.2:
  If a requestor detects that the remote end does not support EDNS(0),
  it MAY issue queries without an OPT record.

RFC 2308 8:
  Negative caching in resolvers is no-longer optional, if a resolver
  caches anything it must also cache negative answers.

  Non-authoritative negative answers MAY be cached.

  The SOA record from the authority section MUST be cached.  Name error
  indications must be cached against the tuple <query name, QCLASS>.
  No data indications must be cached against <query name, QTYPE,
  QCLASS> tuple.
-/
/-- The obligations on one complete lookup.
* Every query sent is one the stack may send: `Encodes` with
  `QuerySenderRules`, for this lookup's question, to the port configured
  for its server, 53 by default (`QueryAddressing`), from a port of
  `QueryPortRange`, never AXFR over UDP
  (`AxfrQueryTransportOk`), within the UDP request size
  (`UdpRequestFits`).
* RFC 1035 4.2.1 and 7.2, RFC 1123 6.1.3.3 (5): retransmission timing within
  the bounds of `MinIntervalOk`, `TimeoutOk` and `BackoffOk`; two
  consecutive UDP transmissions to one server with no reply from that
  server between them are a retransmission, at least `backoff k` apart. A
  query sent after the server replied (RFC 6891 6.2.2: again without OPT
  after the server showed it lacks EDNS) retries no unanswered query.
* RFC 5452 9.1: the reply used answers an earlier query of the lookup
  (`Lookup.Answers`); a mismatch is never used.
* RFC 2181 9 (a requirement, RFC 2181 3): a reply with TC set that answers a
  query of the lookup is not used, and the requestor queries again on a
  channel that permits larger replies (`TcReplyHandling`, with the limit of
  the next query in the log), or ends with a temporary error for a reason
  `Lookup.SoftErrorAllowed` gives (its work used up, the client's deadline,
  a truncated reply over TCP, ...).
* RFC 1035 7.1 and RFC 1123 6.1.3.3 (1): every transmission is an action
  that uses work, as is every other action (`Lookup.otherWork`), and the work
  is bounded (`RequestLimits.work`); "local
  limits on the number of times a resolver will retransmit a particular
  query to a particular name server address" (RFC 1035 7.1): each query goes to each
  address at most the original time and the retries of `RequestLimits`
  (RFC 1123 6.1.3.3 (2): "retransmitted several times").
* RFC 1123 6.1.3.3 (2) and RFC 1035 7.1: a lookup that sent a query and used
  no reply ends with a soft error (`Result.temporaryFailure`), and only for a
  reason `Lookup.SoftErrorAllowed` gives; RFC 1034 5.2.3: what it returns
  never presents that failure as absent data (`TemporaryFailureNotAbsence`).
* RFC 2181 5.4, RFC 2308 5 and 8: the used reply updates the caches
  (`CacheUpdate`, `NegativeCacheUpdate`, with `caches` true for a requestor
  that caches at all); an unused reply changes neither. A requestor that
  does not cache holds nothing. -/
def LookupOk (p : Requestor) (l : Lookup) : Prop :=
  (∀ (i : Nat) t on src dst b, l.log[i]? = some (Event.sent t on src dst b) →
    ∃ q, Encodes q b ∧ QuerySenderRules q ∧ q.question = [l.question] ∧
      QueryAddressing l.servers dst ∧ QueryPortRange src.port ∧ ¬ p.unavailablePort src.port ∧
      AxfrQueryTransportOk q on ∧
      (on = .udp → UdpRequestFits p.learnedPayload b)) ∧
  l.log.Pairwise (fun a b => a.time ≤ b.time) ∧
  MinIntervalOk p.rate p.minInterval ∧
  TimeoutOk p.minInterval p.noHistoryRtt (p.backoff 0) ∧
  BackoffOk p.minInterval p.maxInterval p.backoff ∧
  (∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 →
    (∀ i1 i2, (l.udpSendsAt dst)[k]? = some i1 → (l.udpSendsAt dst)[k + 1]? = some i2 →
      ¬ l.RepliedBetween p.opq dst i1 i2) →
    p.backoff k ≤ t2 - t1) ∧
  PortExclusionsUnavailable p.excludedPorts p.unavailablePort ∧
  UnpredictableQueryIdentity p.unavailablePort p.idPortWeight ∧
  (∀ i, l.used = some i → ∃ j q r, l.Answers p.opq i j q r) ∧
  (∀ i j q r, l.Answers p.opq i j q r → r.header.tc = true →
    ∃ on, (∃ qs qd, l.queryAt j = some (on, qs, qd, q)) ∧
      (TcReplyHandling r (channelLimit on q) (l.used == some i) (l.requeryLimit i) ∨
        (l.used ≠ some i ∧ l.result = some .temporaryFailure ∧ l.SoftErrorAllowed p))) ∧
  l.transmissions + l.otherWork ≤ p.limits.work ∧
  (∀ on dst qn, l.sendsTo on dst qn ≤ 1 + p.limits.retries) ∧
  (0 < l.transmissions ∨ l.result.isSome) ∧
  (0 < l.transmissions → l.used = none →
    l.result = some .temporaryFailure ∧ l.SoftErrorAllowed p) ∧
  (∀ i j q r, l.used = some i → l.Answers p.opq i j q r →
    ∃ res, l.result = some res ∧ GeneralLookupResultRecommended l.question r res) ∧
  (∀ res, l.result = some res → TemporaryFailureNotAbsence (l.usedReply p.opq) res) ∧
  (∀ i, l.used = some i → ∀ j q r, l.Answers p.opq i j q r →
    CacheUpdate p.configured l.now l.cache.1 r l.cache.2 ∧
    NegativeCacheUpdate p.caching l.now l.negative.1 q r l.negative.2) ∧
  (l.used = none → l.cache.2 = l.cache.1 ∧ l.negative.2 = l.negative.1) ∧
  (p.caching = false → l.cache.2 = [] ∧ l.negative.2 = [])

end Dns.Run

end
