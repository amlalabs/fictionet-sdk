import DnsEngine.Top.Resolver.Run

/-! # What the run of a resolver shows of its lookups

`LookupsOk set run`: each lookup of the run, from the place it was asked to the
place its handle is free again (`Live`), keeps these rules.

* RFC 1034 5.2.2: "In most cases a resolver simply restarts the query at the
  new name when it encounters a CNAME." The lookup has a `Path`: the replies
  that led it on, each with the name it led to. Every query asks for the name
  the lookup has come to, and a usable reply that leads to a new name is a step
  of the path (`Usable`, `LeadsTo`).
* RFC 5452 9.1 and RFC 7766 7: each reply it uses answers a query it sent
  before, for the name it had come to (`Uses`).
* RFC 1034 5.2.1, 5.2.2 and 3.6.2, RFC 2308 2.2: a result by a reply is the one
  `rfc/dns` asks for that reply and that name (`GeneralLookupResultRecommended`,
  `ResolverCnameLoopSignalledRecommended`), and the reply does not lead on.
* RFC 1034 5.2.3 and RFC 1123 6.1.3.3: any other end is a temporary failure, and
  only for a cause of `MayFail`: its time or its work is over, every server had
  its tries for the name or failed, or a reply left nothing to try.
* RFC 1035 7.2: a server that failed is not asked again (`Fault`).
* RFC 1035 7.1: the lookup ends (`Ends`): its queries are bounded by the work of
  the settings, and its time by its deadline and by a bound from the settings,
  whatever the resolver has to give for others. -/

set_option autoImplicit false

open Dns Dns.Resolver

namespace DnsResolver

/-! ## Queries and replies -/

/-- The query asks for `target`, in any case of its letters, with the type and
class of `q`. -/
def AsksFor (s : Sent) (q : Question) (target : Name) : Prop :=
  ∃ n, s.qname = Name.flat n ∧ Name.Equiv n target ∧
    s.qtype.bv.toFin = q.qtype ∧ s.qclass.bv.toFin = q.qclass

/-- `r`, on `route`, matches the query `s`: over UDP by RFC 5452 9.1, on a
connection by RFC 7766 7, where a reply may leave out its question. -/
def Matches (s : Sent) (route : Route) (r : Message) : Prop :=
  ∃ n, s.qname = Name.flat n ∧
    let query := DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload
    match route with
    | .udp host server => ResolverResponseMatches host server server host query r
    | .tcp _ => ResponseMatches query r

/-- `r`, of so many octets, matches the query `s` on `route` as this resolver
sent it: a standard reply that repeats the letters of the name in the same case
(draft-vixie-dnsext-dns0x20) and is no longer than the query offered (RFC 6891
6.2.3, RFC 1035 4.2.2). -/
def Answers (s : Sent) (route : Route) (r : Message) (octets : Nat) : Prop :=
  Matches s route r ∧ r.header.opcode = 0 ∧ (∀ q ∈ r.question, Name.flat q.qname = s.qname) ∧
  octets ≤ match route with
    | .udp _ _ => max 512 ((s.payload.map (·.val)).getD 512)
    | .tcp _ => 65535

/-- The reply at place `j` is the first that answers the query `s`, which the
lookup with handle `h`, asked at place `a`, sent at place `p`. -/
def FirstReply (run : List Event) (h a p j : Nat) (route : Route) (s : Sent)
    (r : Message) : Prop :=
  a < p ∧ p < j ∧ run[p]? = some (.sent h route s) ∧
  (∃ octets, run[j]? = some (.received route r octets) ∧ Answers s route r octets) ∧
  ∀ k r' octets, p < k → k < j → run[k]? = some (.received route r' octets) →
    ¬ Answers s route r' octets

/-- RFC 1034 5.2.2: `r`, a reply for the name `at_`, leads a lookup of `q` on
to `target`: it holds nothing for the question and no loop, and `target` is
the end of the CNAMEs from `at_`. A reply with an SOA record says that there is
no data at that end (RFC 2308 2.2), so it leads nowhere, and neither does one
for a question of type CNAME or `*`. -/
def LeadsTo (q : Question) (at_ : Name) (r : Message) (target : Name) : Prop :=
  let here := { q with qname := at_ }
  q.qtype.val ≠ RRType.cname ∧ q.qtype.val ≠ RRType.any ∧ r.rcode = Rcode.noError ∧
  (¬ ∃ a ∈ r.answer, QuestionMatchesRR here r.answer a) ∧ ¬ CnameLoopIn here r.answer ∧
  (¬ ∃ soa ∈ r.authority, soa.type.val = RRType.soa ∧ soa.rclass = q.qclass) ∧
  (∃ chain last, (∀ a ∈ chain ++ [last], a ∈ r.answer) ∧
    CnameChainFrom q.qclass at_ (chain ++ [last]) ∧ last.rdata = .cname target) ∧
  ¬ ∃ a ∈ r.answer, a.type.val = RRType.cname ∧ a.rclass = q.qclass ∧ Name.Equiv a.name target

/-- RFC 2181 10.1: "there may be only one such canonical name for any one
alias". No name that `r` leads to from `at_` has two. -/
def OneCanonical (q : Question) (at_ : Name) (r : Message) : Prop :=
  ∀ a ∈ r.answer, ∀ b ∈ r.answer, a.type.val = RRType.cname → b.type.val = RRType.cname →
    a.rclass = q.qclass → b.rclass = q.qclass →
    AnswerName { q with qname := at_ } r.answer q.qclass a.name → Name.Equiv a.name b.name →
    ∃ t u, a.rdata = .cname t ∧ b.rdata = .cname u ∧ Name.Equiv t u

/-! ## The way of one lookup -/

/-- A reply the lookup went on from: its place in the run, and the name it led
to. -/
structure Step where
  place : Nat
  reply : Message
  target : Name

abbrev Path := List Step

/-- The last step before place `i`. -/
def Path.last (path : Path) (i : Nat) : Option Step := (path.filter (·.place < i)).getLast?

/-- The name the lookup of `q` has come to at place `i`. -/
def Path.name (path : Path) (q : Question) (i : Nat) : Name :=
  ((path.last i).map (·.target)).getD q.qname

/-- Where the lookup asked at place `a` came to that name. -/
def Path.since (path : Path) (a i : Nat) : Nat := ((path.last i).map (·.place)).getD a

/-- At place `j` the lookup uses `r`: the first answer, and a whole one, to a
query it sent since it came to its name. -/
def Uses (run : List Event) (h a : Nat) (path : Path) (j : Nat) (r : Message) : Prop :=
  Live run h a j ∧ r.header.tc = false ∧
  ∃ p route s, path.since a j < p ∧ FirstReply run h a p j route s r

/-- The steps are in order, and each comes from a reply the lookup uses, which
leads from its name to the next. -/
def PathOk (run : List Event) (h a : Nat) (q : Question) (path : Path) : Prop :=
  path.Pairwise (·.place < ·.place) ∧
  ∀ step ∈ path, Uses run h a path step.place step.reply ∧
    LeadsTo q (path.name q step.place) step.reply step.target

/-- No query of the lookup between the places `j` and `i`. -/
def NoQuery (run : List Event) (h j i : Nat) : Prop :=
  ∀ k route s, j < k → k < i → run[k]? ≠ some (.sent h route s)

/-- RFC 6891 6.1.3, 6.2.2 and 7: the whole reply `r` refuses the OPT record of the
query `s`. The server can be asked without it. -/
def RefusesEdns (s : Sent) (r : Message) : Prop :=
  s.payload ≠ none ∧ r.header.tc = false ∧ (r.rcode = Rcode.badVers ∨
    r.opt? = none ∧ (r.rcode = Rcode.formErr ∨ r.rcode = Rcode.notImp))

/-- RFC 1035 7.2: "a server error or other bizarre response". The whole reply `r`
to the query `s` of a lookup for `q` has another error code than a name error. Or
it fits no rule: a name it leads to has two canonical names or other data beside
its alias, or it holds nothing for the name asked and names other servers without
an SOA record (RFC 2308 2.2). To a question of type CNAME or `*` an alias is data
like any other. A refusal of EDNS is no fault. -/
def Fault (q : Question) (s : Sent) (r : Message) : Prop :=
  ∃ n, s.qname = Name.flat n ∧
    let here := { q with qname := n }
    let holds := fun a => QuestionMatchesRR here r.answer a
    let link := fun a : RR => a.type.val = RRType.cname ∧ a.rclass = q.qclass
    r.header.tc = false ∧ r.rcode ≠ Rcode.nxDomain ∧ ¬ RefusesEdns s r ∧
    (r.rcode ≠ Rcode.noError ∨
      (q.qtype.val ≠ RRType.cname ∧ q.qtype.val ≠ RRType.any ∧ (¬ OneCanonical q n r ∨
        ∃ a ∈ r.answer, ∃ b ∈ r.answer, holds a ∧ ¬ link a ∧ link b ∧ Name.Equiv b.name a.name)) ∨
      (¬ ∃ a ∈ r.answer, holds a ∨ link a ∧ Name.Equiv a.name n) ∧
      (¬ ∃ soa ∈ r.authority, soa.type.val = RRType.soa ∧ soa.rclass = q.qclass) ∧
      ∃ ns ∈ r.authority, ns.type.val = RRType.ns ∧ ns.rclass = q.qclass)

/-- Between the places `p` and `i` came the first answer to the query sent at `p`,
or one to another query of the lookup that is no fault. The fault of a server
leaves the last query its wait. -/
def Moved (run : List Event) (h a : Nat) (q : Question) (p i : Nat) : Prop :=
  ∃ k p' route s r, p < k ∧ k < i ∧ FirstReply run h a p' k route s r ∧ (p' = p ∨ ¬ Fault q s r)

/-- The connection of this way is lost between the places `j` and `i`. -/
def Lost (run : List Event) (route : Route) (j i : Nat) : Prop :=
  ∃ key k, route = .tcp key ∧ j < k ∧ k < i ∧ run[k]? = some (.closed key)

/-- The least wait for the reply to a query on this way. -/
def Settings.wait (set : Settings) : Route → Nat
  | .udp _ _ => set.udpWait
  | .tcp _ => set.tcpWait

/-- The query at place `k` on `route` goes to `server`: by its endpoint, or on
the connection that last got its key. -/
def GoesTo (run : List Event) (k : Nat) (server : Endpoint) : Route → Prop
  | .udp _ remote => remote = server
  | .tcp key => ∃ c, c < k ∧ run[c]? = some (.connected key server) ∧
      ∀ m other, c < m → m < k → run[m]? ≠ some (.connected key other)

/-- `server` failed: a reply of it to a query of the lookup is a fault. -/
def Failed (run : List Event) (h a : Nat) (q : Question) (i : Nat) (server : Endpoint) : Prop :=
  ∃ p j route s r, j < i ∧ FirstReply run h a p j route s r ∧ GoesTo run p server route ∧
    Fault q s r

/-- The time of the lookup is over at place `i`: its deadline came, or the time
in which its work, each unit with the longest wait, could have been spent. -/
def TimeOver (set : Settings) (run : List Event) (a : Nat) (request : Request) (i : Nat) :
    Prop :=
  request.deadline ≤ timeAt run i ∨
  timeAt run a + set.work * max set.udpMost set.tcpWait ≤ timeAt run i

/-- The reply at place `j` is one the lookup has to take. It is the first
answer to the last query, sent at place `p`, within the wait for it and the time
of the lookup, and nothing else moved the lookup in between. It is whole, its
connection was not lost, and a server is left that did not fail. -/
structure Usable (set : Settings) (run : List Event) (h a : Nat) (request : Request)
    (p j : Nat) (r : Message) : Prop where
  live : Live run h a j
  reply : ∃ route s, FirstReply run h a p j route s r ∧ ¬ Lost run route p j ∧
    timeAt run j < timeAt run p + set.wait route
  last : NoQuery run h p j
  alone : ¬ Moved run h a request.question p j
  whole : r.header.tc = false
  edns : request.needsEdns = true → r.opt? ≠ none
  inTime : ¬ TimeOver set run a request j
  serves : ∃ server ∈ request.servers, ¬ Failed run h a request.question j server

/-! ## When a lookup may fail -/

/-- Place `k` is a query of this lookup, a connection asked for to serve it, or a
smaller offer. Each costs a unit of its work. -/
def Spends (run : List Event) (h a k : Nat) : Prop :=
  a < k ∧ ((∃ route s, run[k]? = some (.sent h route s)) ∨
    (∃ server, run[k]? = some (.connect h server)) ∨ run[k]? = some (.reduced h))

/-- Place `k` is something that can cost this lookup a unit of its work: what it
`Spends`, and the first reply to one of its queries, which can make it ask again. A connection serves every lookup
that has a query for its server, but only the one it was asked for pays. One
that is lost costs nothing: the next one is asked for by a lookup that pays for
it. -/
def Costs (run : List Event) (h a k : Nat) : Prop :=
  Spends run h a k ∨ ∃ p route s r, FirstReply run h a p k route s r

/-- So many places before place `i` have the property. -/
def Many (count i : Nat) (at_ : Nat → Prop) : Prop :=
  ∃ places : List Nat, places.Nodup ∧ count ≤ places.length ∧ ∀ k ∈ places, k < i ∧ at_ k

/-- The lookup, which came to its name at place `b`, asks over TCP at place `i`:
from the start, or after a reply over UDP that was cut short (RFC 2181 9). When a
reply refused EDNS, the queries with an OPT record before it count no more. -/
def OverTcp (run : List Event) (h a : Nat) (request : Request) (b i : Nat) : Prop :=
  request.tcpFirst = true ∨
  ∃ p j host server s r, b < p ∧ j < i ∧ FirstReply run h a p j (.udp host server) s r ∧
    r.header.tc = true ∧ ¬ (s.payload ≠ none ∧ ∃ k p' route s' r', b < p' ∧ p < k ∧ k < j ∧
      FirstReply run h a p' k route s' r' ∧ RefusesEdns s' r')

/-- `server` was asked as often as set, for the name the lookup came to at place
`b`, on the way it asks now. -/
def Tried (set : Settings) (run : List Event) (h a : Nat) (request : Request) (b i : Nat)
    (server : Endpoint) : Prop :=
  Many set.sends i fun k => b < k ∧ ∃ route s, run[k]? = some (.sent h route s) ∧
    GoesTo run k server route ∧ ((∃ key, route = .tcp key) ↔ OverTcp run h a request b i)

/-- The last query before place `i` had its wait, or something moved the lookup
after it, or its connection is lost. -/
def Waited (set : Settings) (run : List Event) (h a : Nat) (q : Question) (i : Nat) : Prop :=
  ∀ p route s, a < p → p < i → run[p]? = some (.sent h route s) → NoQuery run h p i →
    timeAt run p + set.wait route ≤ timeAt run i ∨ Moved run h a q p i ∨ Lost run route p i

/-- The last thing that came to the lookup is a reply that leaves nothing to try:
one over TCP that is cut short, or one without the EDNS the program needs. -/
def Hopeless (run : List Event) (h a : Nat) (request : Request) (i : Nat) : Prop :=
  ∃ p j route s r, j < i ∧ NoQuery run h j i ∧ FirstReply run h a p j route s r ∧
    ((r.header.tc = true ∧ ∃ key, route = .tcp key) ∨
      (request.needsEdns = true ∧ (r.opt? = none ∨ r.rcode = Rcode.badVers)))

/-- The lookup, which came to its name at place `b`, may fail at place `i`. -/
def MayFail (set : Settings) (run : List Event) (h a : Nat) (request : Request) (b i : Nat) :
    Prop :=
  let q := request.question
  TimeOver set run a request i ∨ Hopeless run h a request i ∨
  (∀ server ∈ request.servers, Failed run h a q i server) ∨
  Waited set run h a q i ∧ (Many set.work i (Costs run h a) ∨
    ∀ server ∈ request.servers,
      Tried set run h a request b i server ∨ Failed run h a q i server)

/-! ## Every lookup ends -/

/-- At place `i` the resolver gives a query or asks for a connection, for any
lookup, or it has nothing to give. -/
def GoesOn (run : List Event) (i : Nat) : Prop :=
  (∃ h route s, run[i]? = some (.sent h route s)) ∨ (∃ h server, run[i]? = some (.connect h server)) ∨
    run[i]? = some .drained

/-- A lookup that is over ends before the resolver goes on, and one that has no
work left neither sends nor asks for a connection. -/
def Ends (set : Settings) (run : List Event) (h a : Nat) (request : Request) (i : Nat) : Prop :=
  (GoesOn run i → ¬ TimeOver set run a request i) ∧
  ((∃ route s, run[i]? = some (.sent h route s)) ∨
      (∃ server, run[i]? = some (.connect h server)) →
    ¬ Many set.work i (Spends run h a))

/-! ## The statement -/

/-- The lookup asked at place `a` with the handle `h`: one path for its
queries and its end. A server whose usable reply is a fault is not asked again
(RFC 1035 7.2: "it should remove it from SLIST"). -/
def LookupOk (set : Settings) (run : List Event) (h a : Nat) (request : Request) : Prop :=
  let q := request.question
  ∃ path, PathOk run h a q path ∧
    (∀ p j r target, Usable set run h a request p j r → LeadsTo q (path.name q j) r target →
      OneCanonical q (path.name q j) r → ∃ step ∈ path, step.place = j) ∧
    (∀ p j r, Usable set run h a request p j r → ∀ way s, run[p]? = some (.sent h way s) →
      Fault q s r → ∀ server, GoesTo run p server way →
      ∀ i route again, j < i → Live run h a i → run[i]? = some (.sent h route again) →
        ¬ GoesTo run i server route) ∧
    ∀ i, Live run h a i →
      (∀ route s, run[i]? = some (.sent h route s) → AsksFor s q (path.name q i)) ∧
      Ends set run h a request i ∧
      (∀ result, run[i]? = some (.ended h none result) →
        result = .temporaryFailure ∧ MayFail set run h a request (path.since a i) i) ∧
      ∀ r result, run[i]? = some (.ended h (some r) result) →
        let here := { q with qname := path.name q i }
        (∃ j, path.since a i < j ∧ j < i ∧ Uses run h a path j r) ∧
        (¬ ∃ target, LeadsTo q here.qname r target) ∧
        GeneralLookupResultRecommended here r result ∧
        ResolverCnameLoopSignalledRecommended here r result

/-- Every lookup of the run is `LookupOk`. A handle is asked for again only
when it is free, and a query or a result with a handle belongs to the lookup
that holds it. -/
def LookupsOk (set : Settings) (run : List Event) : Prop :=
  (∀ a h request, run[a]? = some (.asked h request) → LookupOk set run h a request ∧
    ∀ i again, Live run h a i → run[i]? ≠ some (.asked h again)) ∧
  ∀ i h, ((∃ route s, run[i]? = some (.sent h route s)) ∨
      ∃ used result, run[i]? = some (.ended h used result)) →
    ∃ a request, run[a]? = some (.asked h request) ∧ Live run h a i

end DnsResolver
