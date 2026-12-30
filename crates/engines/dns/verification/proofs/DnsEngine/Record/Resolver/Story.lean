import DnsEngine.Lemmas.Resolver.Story.Kept
import DnsEngine.Record.Resolver.Held
import DnsEngine.Top.Resolver.Closing
import DnsEngine.Top.Resolver.Over

/-! # A lookup in the tables and in the run

`Going` and `Done` tie what the tables have of one lookup, `x`, to the run so far. The
lookup was asked at place `a` for `request`, and `path` is its way. Times in the tables are
counted from `opened`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

section Lookup

variable (set : Settings) (opened : Nat) (run : List Event) (h a : Nat) (request : Request)
  (path : Path) (x : Held)

/-- The query in flight `flight` went out at place `p`, for the name that the lookup is at,
and has no answer yet. -/
def Flies (p : Nat) (flight : lookup.Attempt) : Prop :=
  path.since a run.length < p ∧ timeAt run p = opened + flight.sent.val ∧
  (∃ s, SentBy x.row.question flight s ∧ run[p]? = some (.sent h (wayOf flight.route) s) ∧
    ∀ k r octets, p < k → run[k]? = some (.received (wayOf flight.route) r octets) →
      ¬ Answers s (wayOf flight.route) r octets) ∧
  ∃ server, x.servers[flight.server.val]? = some server ∧
    GoesTo run p epOf(server.remote) (wayOf flight.route)

/-- The queries that `Tried` counts for `server`, over TCP or not. -/
def Asked (tcp : Prop) (server : Dns.Endpoint) (k : Nat) : Prop :=
  path.since a run.length < k ∧ ∃ route s, run[k]? = some (.sent h route s) ∧
    GoesTo run k server route ∧ ((∃ key, route = .tcp key) ↔ tcp)

/-- A reply refused the EDNS of the query at `p` since the lookup came to its name. -/
def Refused (p : Nat) (s : Sent) : Prop :=
  s.payload ≠ none ∧ ∃ k p' route s' r', path.since a run.length < p' ∧ p < k ∧ k < run.length ∧
    FirstReply run h a p' k route s' r' ∧ RefusesEdns s' r'

/-- What stays true of a lookup, whether it goes on or has ended. -/
structure Known : Prop where
  asked : run[a]? = some (.asked h request)
  live : Live run h a run.length
  after : ∀ step ∈ path, a < step.place
  old : ∀ step ∈ path, step.place < run.length

/-- What the lookup asks for. -/
structure Asking (question : Question) : Prop where
  valid : (path.name request.question run.length).Valid
  named : DnsQueryWire.nameOf question =
    Dns.Name.flat (path.name request.question run.length)
  type : DnsQueryWire.u16Fin question.qtype = request.question.qtype
  «class» : DnsQueryWire.u16Fin question.qclass = request.question.qclass

/-- What the program set for the lookup. -/
structure Bounds : Prop where
  start : opened ≤ timeAt run a
  deadline : x.row.deadline.val = min (request.deadline - opened)
    (timeAt run a - opened + set.work * max set.udpMost set.tcpWait)
  tcpFirst : x.row.tcp_first = request.tcpFirst
  needs : request.needsEdns = true ↔ x.row.mode = .Required
  edns : x.row.mode = .Required → x.row.edns = true

/-- The queries in flight of the lookup went out at the places `ps`. -/
structure Flying (ps : List Nat) : Prop where
  order : ps.Pairwise (· < ·)
  flights : List.Forall₂ (Flies opened run h a path x) ps x.attempts
  /-- A query that is in flight no more was answered, or another one was, or its connection
  is lost. -/
  gone : ∀ p route s, a < p → run[p]? = some (.sent h route s) →
    p ∈ ps ∨ Moved run h a request.question p run.length ∨ Lost run route p run.length
  ways : ∀ flight ∈ x.attempts, (∃ key, flight.route = .Tcp key) ↔ x.row.tcp = true
  offers : ∀ flight ∈ x.attempts, flight.opt.isSome = x.row.edns
  /-- Over UDP, a query for this name whose reply could still change the way is in flight. -/
  clear : x.row.tcp = false → ∀ p route s, path.since a run.length < p →
    run[p]? = some (.sent h route s) →
    p ∈ ps ∨ (∃ j r, FirstReply run h a p j route s r) ∨ Refused run h a path p s
  /-- After a refusal the lookup asks without EDNS. -/
  plain : x.row.tcp = false → ∀ p s, Refused run h a path p s → x.row.edns = false

/-- The work the lookup spent. -/
structure Working (remaining : Nat) : Prop where
  spent : 0 < remaining → ∀ places : List Nat, places.Nodup →
    (∀ k ∈ places, Spends run h a k) → places.length + remaining ≤ set.work
  costs : Many (set.work - remaining) run.length (Costs run h a)

/-- The servers of the lookup. -/
structure Serving : Prop where
  servers : ∀ server ∈ request.servers, ∃ s ∈ x.servers, epOf(s.remote) = server ∧
    (s.removed = true → Failed run h a request.question run.length server)
  /-- A server whose usable reply was a fault is removed. -/
  removed : ∀ p j r, Usable set run h a request p j r → ∀ way s, run[p]? = some (.sent h way s) →
    Fault request.question s r → ∀ server, GoesTo run p server way →
    ∃ s ∈ x.servers, epOf(s.remote) = server ∧ s.removed = true

/-- What the lookup counts for its servers was sent to them. -/
def Counted : Prop :=
  ∀ s ∈ x.servers,
    Many s.udp_sends.val run.length (Asked run h a path False epOf(s.remote)) ∧
    Many s.tcp_sends.val run.length (Asked run h a path True epOf(s.remote))

/-- The last query of the lookup has its wait until `next`. -/
def WaitsTo (next : Nat) : Prop :=
  ∀ p route s, a < p → run[p]? = some (.sent h route s) → NoQuery run h p run.length →
    timeAt run p + set.wait route ≤ next ∨
      Moved run h a request.question p run.length ∨ Lost run route p run.length

/-- The lookup can ask the server `s` over TCP. -/
def CanAsk (s : lookup.ServerRow) : Prop := s.removed = false ∧ s.tcp_sends.val < set.sends

/-- The lookup asks over TCP, and `server` comes first, or it is its turn in this round, or in the
next one when this one is over. -/
def StillAsks (server : Dns.Endpoint) : Prop :=
  x.row.tcp = true ∧ ∃ (k : Usize) (s : lookup.ServerRow), x.servers[k.val]? = some s ∧
    epOf(s.remote) = server ∧ CanAsk set s ∧
    match x.row.preferred with
    | some place => k = place
    | none => s.tried = true → ∀ s' ∈ x.servers, CanAsk set s' → s'.tried = true

/-- The lookup still asks each server that a connection was asked for, or was served since. -/
def Pending : Prop :=
  ∀ c server, a < c → run[c]? = some (.connect h server) →
    StillAsks set x server ∨ Served run h a request.question server c run.length

/-- The lookup goes on. -/
structure Going (ps : List Nat) : Prop where
  state : x.row.state = .Live
  known : Known run h a request path
  asking : Asking run request path x.row.question
  bounds : Bounds set opened run a request x
  flying : Flying opened run h a request path x ps
  working : Working set run h a x.row.remaining.val
  serving : Serving set run h a request x
  counted : Counted run h a path x
  next : WaitsTo set run h a request (opened + x.row.next.val)
  tcp : x.row.tcp = true ↔ OverTcp run h a request (path.since a run.length) run.length
  pending : Pending set run h a request x

/-- The lookup ended without a result: a cause of `MayFail` that later events leave. -/
def Lapsed : Prop :=
  TimeOver set run a request run.length ∨ Hopeless run h a request run.length ∨
  (∀ server ∈ request.servers, Failed run h a request.question run.length server) ∨
  Waited set run h a request.question run.length ∧ Many set.work run.length (Costs run h a)

/-- `result` is what the reply `r` says for the name that the lookup is at. -/
def Means (r : Dns.Message) (result : Dns.Resolver.Result) : Prop :=
  let here := { request.question with qname := path.name request.question run.length }
  (¬ ∃ target, LeadsTo request.question here.qname r target) ∧
  Dns.Resolver.GeneralLookupResultRecommended here r result ∧
  Dns.Resolver.ResolverCnameLoopSignalledRecommended here r result

/-- The causes that a reply gave. -/
def FromReply (why : Failure) : Prop := why = .NameError ∨ why = .NoData ∨ why = .AliasLoop

/-- `result` comes from the last thing that the lookup got, the reply `r` to one of its queries
for the name that it is at. -/
def Told (r : Dns.Message) (result : Dns.Resolver.Result) : Prop :=
  ∃ p j route s, path.since a run.length < j ∧ j < run.length ∧ Uses run h a path j r ∧
    FirstReply run h a p j route s r ∧ ¬ Fault request.question s r ∧
    NoQuery run h j run.length ∧ Means run request path r result

/-- A reply to the last query would be one for the name that the lookup is at, unless the lookup
does not wait for it. -/
def LastHere : Prop :=
  ∀ p route s, a < p → run[p]? = some (.sent h route s) → NoQuery run h p run.length →
    path.since a run.length < p ∨ Moved run h a request.question p run.length ∨
      Lost run route p run.length

/-- The lookup has ended because of `why`, and the program is still to be told. -/
structure Done (why : Failure) : Prop where
  state : x.row.state = .Ended why
  known : Known run h a request path
  last : LastHere run h a request path
  cause : ¬ FromReply why ∧ Lapsed set run h a request ∨
    FromReply why ∧ ∃ r, Told run h a request path r (resultOf why)

/-- The lookup keeps its rules so far, and the tables have it as `x`. -/
def Stands : Prop :=
  ∃ path, Kept set run h a request path ∧ ((∃ ps, Going set opened run h a request path x ps) ∨
    ∃ why, Done set run h a request path x why)

end Lookup

/-- The lookup that the tables have as `x` was asked at place `a`. -/
def Story (set : Settings) (opened : Nat) (run : List Event) (x : Held) (a : Nat) : Prop :=
  ∃ request, Stands set opened run x.row.handle.val a request x

end DnsResolver
