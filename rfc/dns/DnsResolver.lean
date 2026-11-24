import DnsProtoSpec
import TimersSpec.TickRate
import TcpProtoSpec

/-!
# DNS resolver rules (RFC 1034 section 5, RFC 1035 sections 4.2.1 and 7, RFC 1123 section 6.1.3.3)

What a resolver returns to its client, how it keeps and prunes its list of
server addresses, how it uses replies to retransmitted queries, how much
work one request may take, and when it retransmits. Every rule carries the
RFC's text above it. RFC 1034 and RFC 1035 write requirements in lowercase:
their "must" is a requirement, their "should" a recommendation, stated as
a `...Recommended` predicate (the convention of `DnsProtoSpec`).
RFC 1123 uses MUST and SHOULD.

Times are ticks; `TimersSpec.TickRate` turns the RFCs' seconds into ticks.
-/

namespace Dns.Resolver

open TimersSpec

/-! ## Results (RFC 1034 5.2.1, 5.2.3) -/

/- RFC text (verbatim):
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

  It is important to note that the functions for translating between host
  names and addresses may combine the "name error" and "data not found"
  error conditions into a single type of error return, but the general
  function should not.  One reason for this is that applications may ask
  first for one type of information about a name followed by a second
  request to the same name for some other type of information; if the two
  errors are combined, then useless queries may slow the application.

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
-/
/-- What a resolver function passes back to its client (RFC 1034 5.2.1):
"One or more RRs giving the requested data", "A name error (NE)", "A data
not found error", and (5.2.3) a temporary failure. -/
inductive Result where
  | data (records : List RR)
  | nameError
  | dataNotFound
  | temporaryFailure
deriving DecidableEq, Repr

/- RFC text (verbatim):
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
-/
/-- RFC 1034 5.2.3: when the resolver could not resolve the request (no
server gave a usable answer: `final = none`), "It is essential that this
sort of condition should not be signalled as a name or data not present
error to applications." So the result is neither a name error nor a data
not found error. -/
def TemporaryFailureNotAbsence (final : Option Message) (result : Result) : Prop :=
  final = none → result ≠ .nameError ∧ result ≠ .dataNotFound

/- RFC text (verbatim):
RFC 1034 3.6.2:
  rather than pointing at USC-ISIC.ARPA.  Of course, by the robustness
  principle, domain software should not fail when presented with CNAME
  chains or loops; CNAME chains should be followed and CNAME loops
  signalled as an error.
-/
/-- RFC 1034 3.6.2 for the resolver that follows the chain: "CNAME chains
should be followed and CNAME loops signalled as an error". When the
answer `r` holds a CNAME loop from the question `qn` (`CnameLoopIn`), the
result handed to the application is no data. -/
def ResolverCnameLoopSignalledRecommended (qn : Question) (r : Message) (result : Result) :
    Prop :=
  CnameLoopIn qn r.answer → ∀ rs, result ≠ .data rs

/- RFC text (verbatim):
RFC 6724 5:
   Rule 2: Prefer appropriate scope.
   If Scope(SA) < Scope(SB): If Scope(SA) < Scope(D), then prefer SB and
   otherwise prefer SA.  Similarly, if Scope(SB) < Scope(SA): If
   Scope(SB) < Scope(D), then prefer SA and otherwise prefer SB.

      Discussion: This rule must be given high priority because it can
      affect interoperability.

RFC 1122 3.3.4.3:
                 (a)  If the remote Internet address lies on one of the
                      (sub-) nets to which the host is directly
                      connected, a corresponding source address may be
                      chosen, unless the corresponding interface is
                      known to be down.
-/
/-- The source address of a query to server `server` is the one the IP
layer selects for that destination (`select`): for IPv6 by the rules of
RFC 6724 5, whose Rule 2 on scope "must be given high priority because it
can affect interoperability" (RFC 6724 5), and for IPv4 an address on the
server's subnet (RFC 1122 3.3.4.3), when it selects one: a resolver does not
send from a link-local address to an off-link server, nor from another
subnet's address where the IP layer cannot route it. -/
def QuerySourceSelected (select : Bytes → Option Bytes) (server source : Bytes) : Prop :=
  ∀ chosen, select server = some chosen → source = chosen

/- RFC text (verbatim):
RFC 1034 5.2.1:
  3. General lookup function

     This function retrieves arbitrary information from the DNS,
     and has no counterpart in previous systems.  The caller
     supplies a QNAME, QTYPE, and QCLASS, and wants all of the
     matching RRs.  This function will often use the DNS format
     for all RR data instead of the local host's, and returns all
     RR content (e.g., TTL) instead of a processed form with local
     quoting conventions.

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

  It is important to note that the functions for translating between host
  names and addresses may combine the "name error" and "data not found"
  error conditions into a single type of error return, but the general
  function should not.  One reason for this is that applications may ask
  first for one type of information about a name followed by a second
  request to the same name for some other type of information; if the two
  errors are combined, then useless queries may slow the application.
-/
/-- RFC 1034 5.2.1: whether an RR `a` in `ans` matches the caller's
`<QNAME, QTYPE, QCLASS>` (following any CNAME chain in `ans`). -/
def QuestionMatchesRR (qn : Question) (ans : List RR) (a : RR) : Prop :=
  AnswerName qn ans qn.qclass a.name ∧
  (qn.qclass.val = RRClass.any ∨ a.rclass = qn.qclass) ∧
  QuestionSelectsType qn.qtype.val a.type.val

/-- RFC 1034 5.2.1, 5.2.3 and RFC 2308 2.2, the general lookup function for `qn`,
given the final response `r` it obtained: "the general function should not"
(RFC 1034 5.2.1) combine the name error and data not found conditions. A name error response
(NXDOMAIN, "the referenced name does not exist", RFC 1034 5.2.1) gives a name error; any error
RCODE other than NOERROR or NXDOMAIN (such as SERVFAIL, REFUSED, FORMERR,
NOTIMP) gives a temporary failure rather than signalling name or data absence
(5.2.3); a NOERROR response with matching RRs gives `.data rs` holding exactly
the matching RRs from `r.answer`; a NOERROR response with no matching RR gives
`.dataNotFound` only when it is a NODATA denial (`Denies ... (.noData qn.qtype)`,
RFC 2308 2.2), and `.temporaryFailure` otherwise (e.g. an unresolved referral
with NS in authority and no SOA, RFC 1034 5.2.3). -/
def GeneralLookupResultRecommended (qn : Question) (r : Message) (result : Result) : Prop :=
  (r.rcode = Rcode.nxDomain → result = .nameError) ∧
  (r.rcode ≠ Rcode.noError → r.rcode ≠ Rcode.nxDomain → result = .temporaryFailure) ∧
  (r.rcode = Rcode.noError →
    ((∃ a ∈ r.answer, QuestionMatchesRR qn r.answer a) →
      ∃ rs, result = .data rs ∧
        ∀ a, a ∈ rs ↔ (a ∈ r.answer ∧ QuestionMatchesRR qn r.answer a)) ∧
    ((¬ ∃ a ∈ r.answer, QuestionMatchesRR qn r.answer a) →
      ((∃ n, Denies ⟨r.header, [qn], [], [], []⟩ r n qn.qclass (.noData qn.qtype)) →
        result = .dataNotFound) ∧
      ((¬ ∃ n, Denies ⟨r.header, [qn], [], [], []⟩ r n qn.qclass (.noData qn.qtype)) →
        result = .temporaryFailure)))

/-! ## The server list (RFC 1035 7.2, 7.3) -/

/- RFC text (verbatim):
RFC 1035 7.2:
  The information establishes a partial ranking of the available name
  server addresses.  Each time an address is chosen and the state should
  be altered to prevent its selection again until all other addresses have
  been tried.  The timeout for each transmission should be 50-100% greater
  than the average predicted value to allow for variance in response.
-/
/-- RFC 1035 7.2: "Each time an address is chosen and the state should be
altered to prevent its selection again until all other addresses have been
tried." `slist` holds the addresses of SLIST, `tried` those chosen since
the last time every address had been tried. The next address is in SLIST
and not yet tried, unless all have been. -/
def NextAddressRecommended (slist tried : List Endpoint) (next : Endpoint) : Prop :=
  next ∈ slist ∧ (next ∉ tried ∨ ∀ a ∈ slist, a ∈ tried)

/- RFC text (verbatim):
RFC 1035 7.2:
  - If a resolver gets a server error or other bizarre response
    from a name server, it should remove it from SLIST, and may
    wish to schedule an immediate transmission to the next
    candidate server address.

RFC 1035 7.3:
  - A name server will occasionally not have a current copy of a
    zone which it should have according to some NS RRs.  The
    resolver should simply remove the name server from the current
    SLIST, and continue.
-/
/-- RFC 1035 7.2: "If a resolver gets a server error or other bizarre
response from a name server, it should remove it from SLIST", and RFC 1035 7.3: a
name server that does "not have a current copy of a zone which it should
have according to some NS RRs" (RFC 1035 7.3) is removed the same way: "The resolver
should simply remove the name server from the current SLIST, and continue." (RFC 1035 7.3)
`bad` says the response from `server` was such a response. Only that server
leaves; every other address stays. -/
def PruneRecommended (before : List Endpoint) (server : Endpoint) (bad : Bool)
    (after : List Endpoint) : Prop :=
  bad = true → after = before.filter (· ≠ server)

/- RFC text (verbatim):
RFC 1035 7.2:
  The resolver always starts with a list of server names to query (SLIST).
  This list will be all NS RRs which correspond to the nearest ancestor
  zone that the resolver knows about.  To avoid startup problems, the
  resolver should have a set of default servers which it will ask should
  it have no current NS RRs which are appropriate.  The resolver then adds
  to SLIST all of the known addresses for the name servers, and may start
  parallel requests to acquire the addresses of the servers when the
  resolver has the name, but no addresses, for the name servers.

RFC 1035 7.2:
  Note that whenever a delegation is followed, the resolver algorithm
  reinitializes SLIST.
-/
/-- RFC 1035 7.2: "This list will be all NS RRs which correspond to the
nearest ancestor zone that the resolver knows about", and "whenever a
delegation is followed, the resolver algorithm reinitializes SLIST". After
following a delegation (`followed`), SLIST is built anew from the
addresses of the delegation's name servers (`delegated`), keeping nothing
of the old list. -/
def DelegationReinitializesRecommended (followed : Bool) (delegated after : List Endpoint) :
    Prop :=
  followed = true → ∀ a ∈ after, a ∈ delegated

/- RFC text (verbatim):
RFC 1035 7.2:
  The resolver may encounter a situation where no addresses are
  available for any of the name servers named in SLIST, and
  where the servers in the list are precisely those which would
  normally be used to look up their own addresses.  This
  situation typically occurs when the glue address RRs have a
  smaller TTL than the NS RRs marking delegation, or when the
  resolver caches the result of a NS search.  The resolver
  should detect this condition and restart the search at the
  next ancestor zone, or alternatively at the root.
-/

/-- RFC 1035 7.2: when SLIST names name servers `servers` for the zone
`zone`, none of them has an address (`addresses n = []`), and they are
"precisely those which would normally be used to look up their own
addresses" (each is at or below `zone`, so finding its address needs the
zone's own servers), the resolver "should detect this condition and
restart the search at the next ancestor zone, or alternatively at the
root". `restartAt` is a strict ancestor of `zone` (one or more labels up,
including the root `[]` when `k = zone.length`). -/
def AncestorRestartRecommended (zone : Name) (servers : List Name)
    (addresses : Name → List Endpoint) (restartAt : Option Name) : Prop :=
  servers ≠ [] → (∀ n ∈ servers, addresses n = [] ∧ Name.AtOrBelow n zone) →
    ∃ k, 0 < k ∧ k ≤ zone.length ∧ restartAt = some (zone.drop k)

/-! ## Replies to retransmitted queries (RFC 1035 7.3) -/

/- RFC text (verbatim):
RFC 1035 7.3:
  - Check the header for reasonableness.  Discard datagrams which
    are queries when responses are expected.

RFC 1035 7.3:
  - If the resolver retransmits a particular request to a name
    server it should be able to use a response from any of the
    transmissions.  However, if it is using the response to sample
    the round trip time to access the name server, it must be able
    to determine which transmission matches the response (and keep
    transmission times for each outgoing message), or only
    calculate round trip times based on initial transmissions.
-/
/-- RFC 1035 7.3 and RFC 5452 9.1: "If the resolver retransmits a particular
request to a name server it should be able to use a response from any of the
transmissions." (RFC 1035 7.3) `sent` are the transmissions `(qSrc, qDst, q)` of one request;
a response arriving from `rSrc` to `rDst` that matches any of them under
RFC 5452 9.1 (`ResolverResponseMatches`, which checks endpoints, QR, ID and
question) is accepted. -/
def AnyTransmissionUsableRecommended (sent : List (Endpoint × Endpoint × Message))
    (rSrc rDst : Endpoint) (r : Message) (accepted : Bool) : Prop :=
  (∃ q ∈ sent, ResolverResponseMatches q.1 q.2.1 rSrc rDst q.2.2 r) → accepted = true

/- RFC text (verbatim):
RFC 1035 7.3:
  - If the resolver retransmits a particular request to a name
    server it should be able to use a response from any of the
    transmissions.  However, if it is using the response to sample
    the round trip time to access the name server, it must be able
    to determine which transmission matches the response (and keep
    transmission times for each outgoing message), or only
    calculate round trip times based on initial transmissions.
-/
/-- RFC 1035 7.3: "if it is using the response to sample the round trip
time to access the name server, it must be able to determine which
transmission matches the response (and keep transmission times for each
outgoing message), or only calculate round trip times based on initial
transmissions." `sentAt` are the send times of the request's transmissions
to the server, in order; `matched` the index of the transmission the
response is known to answer, if the resolver can tell. A sample taken at
`now` is measured from the matching transmission, or there was only the
initial one. -/
def RttSampleOk (sentAt : List Nat) (matched : Option Nat) (now : Nat) (sample : Option Nat) :
    Prop :=
  ∀ s, sample = some s →
    (∃ i t, matched = some i ∧ sentAt[i]? = some t ∧ s = now - t) ∨
    (∃ t, sentAt = [t] ∧ s = now - t)

/-! ## Work limits (RFC 1035 7.1, RFC 1123 6.1.3.3) -/

/- RFC text (verbatim):
RFC 1035 7.1:
  Some sort of parameters to limit the amount of work which will
  be performed for this request.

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
-/
/-- RFC 1035 7.1: "The amount of work which a resolver will do in response
to a client request must be limited", and RFC 1123 6.1.3.3 item 1: the
resolver "MUST impose finite bounds on the resources consumed to respond to
a single request". Item 2 asks it to give up after a query "has been
retransmitted several times": this profile reads several as at least two
retransmissions in addition to the original query. -/
structure RequestLimits where
  work : Nat
  retries : Nat
  workPositive : 0 < work
  severalRetries : 2 ≤ retries

/- RFC text (verbatim):
RFC 1035 7.1:
  Some sort of parameters to limit the amount of work which will
  be performed for this request.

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
-/
/-- RFC 1123 6.1.3.3 item 2: "After a query has been retransmitted several
times without a response, an implementation MUST give up and return a soft
error to the application" (RFC 1123 6.1.3.3), and RFC 1035 7.1: when the per-request counter
"passes zero, the request is terminated with a temporary error". A request
uses at most its limits; one that reached its retry or work limit without
an answer stops sending and returns a soft error, never an authoritative
negative answer. -/
abbrev RetryExhaustionOk (limits : RequestLimits) (usedWork retries : Nat)
    (answered continues softError : Bool) : Prop :=
  usedWork ≤ limits.work ∧ retries ≤ limits.retries ∧
    (answered = false → retries = limits.retries ∨ usedWork = limits.work →
      continues = false ∧ softError = true)

/- RFC text (verbatim):
RFC 1035 7.1:
  Note that if the resolver structure allows one request to
  start others in parallel, such as when the need to access a
  name server for one request causes a parallel resolve for the
  name server's addresses, the spawned request should be started
  with a lower counter.  This prevents circular references in
  the database from starting a chain reaction of resolver
  activity.
-/
/-- RFC 1035 7.1: "if the resolver structure allows one request to start
others in parallel ... the spawned request should be started with a lower
counter." `parent` is the work counter left to the request that spawns,
`child` the counter the spawned request starts with. -/
def SpawnedCounterRecommended (parent child : Nat) : Prop := child < parent

/-! ## Retransmission timing (RFC 1035 4.2.1 and 7.2, RFC 1123 6.1.3.3) -/

/- RFC text (verbatim):
RFC 1035 4.2.1:
  - The retransmission interval should be based on prior
    statistics if possible.  Too aggressive retransmission can
    easily slow responses for the community at large.  Depending
    on how well connected the client is to its expected servers,
    the minimum retransmission interval should be 2-5 seconds.
-/
/-- RFC 1035 section 4.2.1: "the minimum retransmission interval should be
2-5 seconds". -/
abbrev MinIntervalOk (c : TickRate) (minimum : Nat) : Prop := c.s 2 ≤ minimum ∧ minimum ≤ c.s 5

/- RFC text (verbatim):
RFC 1035 7.2:
  To complete initialization of SLIST, the resolver attaches whatever
  history information it has to the each address in SLIST.  This will
  usually consist of some sort of weighted averages for the response time
  of the address, and the batting average of the address (i.e., how often
  the address responded at all to the request).  Note that this
  information should be kept on a per address basis, rather than on a per
  name server basis, because the response time and batting average of a
  particular server may vary considerably from address to address.  Note
  also that this information is actually specific to a resolver address /
  server address pair, so a resolver with multiple addresses may wish to
  keep separate histories for each of its addresses.  Part of this step
  must deal with addresses which have no such history; in this case an
  expected round trip time of 5-10 seconds should be the worst case, with
  lower estimates for the same local network, etc.
-/
/-- RFC 1035 section 7.2: for a server address with no history, "an expected
round trip time of 5-10 seconds should be the worst case, with lower
estimates for the same local network, etc.". -/
abbrev NoHistoryRttOk (c : TickRate) (predicted : Nat) : Prop := 0 < predicted ∧ predicted ≤ c.s 10

/- RFC text (verbatim):
RFC 1035 7.2:
  The information establishes a partial ranking of the available name
  server addresses.  Each time an address is chosen and the state should
  be altered to prevent its selection again until all other addresses have
  been tried.  The timeout for each transmission should be 50-100% greater
  than the average predicted value to allow for variance in response.

RFC 1035 4.2.1:
  - The retransmission interval should be based on prior
    statistics if possible.  Too aggressive retransmission can
    easily slow responses for the community at large.  Depending
    on how well connected the client is to its expected servers,
    the minimum retransmission interval should be 2-5 seconds.
-/
/-- RFC 1035 section 7.2: "The timeout for each transmission should be
50-100% greater than the average predicted value", and no shorter than the
minimum of section 4.2.1. The lower bound rounds up to the tick. -/
abbrev TimeoutOk (minimum predicted timeout : Nat) : Prop :=
  max minimum ((3 * predicted + 1) / 2) ≤ timeout ∧ timeout ≤ max minimum (2 * predicted)

/- RFC text (verbatim):
RFC 1123 6.1.3.3:
  (5)  When a DNS server or resolver retries a UDP query, the
       retry interval SHOULD be constrained by an exponential
       backoff algorithm, and SHOULD also have upper and lower
       bounds.

       IMPLEMENTATION:
            A measured RTT and variance (if available) should
            be used to calculate an initial retransmission
            interval.  If this information is not available, a
            default of no less than 5 seconds should be used.
            Implementations may limit the retransmission
            interval, but this limit must exceed twice the
            Internet maximum segment lifetime plus service
            delay at the name server.
-/
/-- RFC 1123 section 6.1.3.3 item 5: "the retry interval SHOULD be
constrained by an exponential backoff algorithm, and SHOULD also have upper
and lower bounds". `d k` is the interval before retry `k` to one server.
The bounds: every interval lies between `lower` (positive) and `upper`.
Exponential backoff: there is one factor `num / den` above one such that
each interval is at least the previous one times that factor, or the upper
bound when that product passes it. The RFC names no factor; any factor above
one is an exponential backoff. -/
def BackoffOk (lower upper : Nat) (d : Nat → Nat) : Prop :=
  0 < lower ∧ (∀ k, lower ≤ d k ∧ d k ≤ upper) ∧
    ∃ num den, 0 < den ∧ den < num ∧ ∀ k, min (den * upper) (num * d k) ≤ den * d (k + 1)

/- RFC text (verbatim):
RFC 1123 6.1.3.3:
  (5)  When a DNS server or resolver retries a UDP query, the
       retry interval SHOULD be constrained by an exponential
       backoff algorithm, and SHOULD also have upper and lower
       bounds.

       IMPLEMENTATION:
            A measured RTT and variance (if available) should
            be used to calculate an initial retransmission
            interval.  If this information is not available, a
            default of no less than 5 seconds should be used.
            Implementations may limit the retransmission
            interval, but this limit must exceed twice the
            Internet maximum segment lifetime plus service
            delay at the name server.

RFC 9293 3.4.2:
  To be sure that a TCP implementation does not create a segment
  carrying a sequence number that may be duplicated by an old segment
  remaining in the network, the TCP endpoint must keep quiet for an MSL
  before assigning any sequence numbers upon starting up or recovering
  from a situation where memory of sequence numbers in use was lost.
  For this specification the MSL is taken to be 2 minutes.  This is an
  engineering choice, and may be changed if experience indicates it is
  desirable to do so.  Note that if a TCP endpoint is reinitialized in
  some sense, yet retains its memory of sequence numbers in use, then
  it need not wait at all; it must only be sure to use sequence numbers
  larger than those recently used.
-/
/-- RFC 1123 section 6.1.3.3 item 5, IMPLEMENTATION: a limit on the interval
"must exceed twice the Internet maximum segment lifetime plus service delay
at the name server". The maximum segment lifetime is TCP's
(`TcpProtoSpec.mslMs`, RFC 9293 3.4.2: "the MSL is taken to be 2 minutes"). -/
abbrev UpperBoundOk (c : TickRate) (serviceDelay upper : Nat) : Prop :=
  2 * c.ms TcpProtoSpec.mslMs + serviceDelay < upper

/- RFC text (verbatim):
RFC 1123 6.1.3.3:
  (5)  When a DNS server or resolver retries a UDP query, the
       retry interval SHOULD be constrained by an exponential
       backoff algorithm, and SHOULD also have upper and lower
       bounds.

       IMPLEMENTATION:
            A measured RTT and variance (if available) should
            be used to calculate an initial retransmission
            interval.  If this information is not available, a
            default of no less than 5 seconds should be used.
            Implementations may limit the retransmission
            interval, but this limit must exceed twice the
            Internet maximum segment lifetime plus service
            delay at the name server.
-/
/-- RFC 1123 section 6.1.3.3 item 5, IMPLEMENTATION: with no measured RTT
"a default of no less than 5 seconds should be used" for the first
interval. -/
abbrev DefaultIntervalOk (c : TickRate) (first : Nat) : Prop := c.s 5 ≤ first

/-! ## Examples -/

/-- Section 7.2: with a predicted 5 s, the timeout is 7.5 s to 10 s. -/
example : TimeoutOk 2000 5000 7500 ∧ TimeoutOk 2000 5000 10000 := by decide
example : ¬ TimeoutOk 2000 5000 7000 ∧ ¬ TimeoutOk 2000 5000 10001 := by decide

/-- Section 4.2.1: a 1 s minimum interval is too short. -/
example : ¬ MinIntervalOk .millisecond 1000 := by decide

/-- RFC 1123: a 4 minute limit does not exceed twice the MSL. -/
example : ¬ UpperBoundOk .millisecond 0 240000 := by decide

/-- RFC 1123 section 6.1.3.3 item 5: 2 s doubling to a 60 s cap is an
exponential backoff. -/
example : BackoffOk 2000 60000 (fun k => min (2000 * 2 ^ k) 60000) := by
  refine ⟨by decide, fun k => ?_, 2, 1, by decide, by decide, fun k => ?_⟩
  · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only
    omega
  · dsimp only
    rw [Nat.pow_succ]
    generalize 2 ^ k = p
    omega

/-- A constant interval below the upper bound is not an exponential
backoff. -/
example : ¬ BackoffOk 2000 5000 (fun _ => 2000) := by
  rintro ⟨_, _, num, den, hden, hnum, h⟩
  have := h 0
  dsimp only at this
  omega

/-- A zero lower bound is refused. -/
example : ¬ BackoffOk 0 5000 (fun _ => 0) := fun h => absurd h.1 (by decide)

example : RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false false true := by decide
example : ¬ RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false true false := by decide
example : ¬ RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false false false := by decide

/-- RFC 1035 7.2: with two of three addresses tried, the third is next;
choosing a tried one again before it is not the recommended choice. -/
example : NextAddressRecommended [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩, ⟨[192, 0, 2, 3], 53⟩]
    [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩] ⟨[192, 0, 2, 3], 53⟩ := by
  unfold NextAddressRecommended; decide
example : ¬ NextAddressRecommended [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩, ⟨[192, 0, 2, 3], 53⟩]
    [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩] ⟨[192, 0, 2, 1], 53⟩ := by
  unfold NextAddressRecommended; decide

/-- RFC 1035 7.3: a sample from a retransmitted query whose transmission is
unknown is refused; one from the only transmission is allowed. -/
example : ¬ RttSampleOk [0, 3000] none 3500 (some 500) := by
  intro h
  rcases h 500 rfl with ⟨i, t, hm, _, _⟩ | ⟨t, ht, _⟩
  · cases hm
  · cases ht
example : RttSampleOk [0] none 700 (some 700) := fun s hs => by
  cases hs
  exact .inr ⟨0, rfl, rfl⟩

end Dns.Resolver
