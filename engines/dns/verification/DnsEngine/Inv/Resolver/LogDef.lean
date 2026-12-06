import DnsEngine.Inv.Resolver.Slots
import DnsEngine.Effect.Queued.Uses
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.QueryOf
import DnsEngine.Effect.Table.QueueAny
import DnsEngine.Effect.Tick.CloseIfIdle
import DnsEngine.Effect.Wake.Outstanding

/-! # What a run shows of each lookup

`LEv` is what a run shows of the resolver's lookups, in order: a lookup a
`Lookup` input began (`begin`, with its request), an output the driver took
with `Drain` (`out`, with the engine's clock then), and a reply `take_reply`
took for a lookup (`reply`, with the clock and the server it came from).
The life of a lookup (`lifeOf`) is what follows its begin.

`Inv2` is what every state of a run keeps of those lives, given the events so
far: the slot table is well formed, live lookups have distinct handles and
the requests they began with, every queued query belongs to a live lookup and
asks its question at one of its servers, every event's time is at most the
clock, and, per lookup and server (RFC 1035 7.2), the UDP queries sent and
queued keep the retransmission interval `m` unless the server replied between
(`BOk`), and the server's own next-send time (`server_next`) is at least `m`
after its last query that no reply followed. RFC 1035 7.1: per lookup and
server, the UDP queries sent and queued are at most the lookup's own count of
them (`udp_sends`), which is within `retry_limit`; a lookup's queries to an
endpoint that is not one of its servers are none, and an ended lookup's are
within `retry_limit`. Each lookup's queries, sent and queued, and the work it
has left are within `work_limit`, and an ended lookup's queries are. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel


variable {B : Type} {L S A C Q P X R : Usize}

/-- What a reply's header shows, as the engine reads it: its full RCODE
(RFC 6891 6.1.3), TC (RFC 1035 4.1.1), whether it came over TCP, and whether
it carries OPT. -/
structure ReplyFacts where
  rcode : Nat
  tc : Bool
  tcp : Bool
  opt : Bool

/-- The server a reply on `route` came from. -/
noncomputable def srcOf (s : Dns L S A C Q P X) : Route → Option Dns.Endpoint
  | .Udp _ rem => some (epOf rem)
  | .Tcp key =>
    match Option.ofResult (reply.connection_remote s.connections s.connection_count key) with
    | some (some e) => some (epOf e)
    | _ => none

/-- What a reply's header shows, as the engine reads it. -/
noncomputable def factsOf (inst : message.Octets B) (route : Route)
    (msg : message.Message B R) : ReplyFacts :=
  ⟨match Option.ofResult (message.Message.full_rcode inst msg) with | some v => v.val | none => 0,
   match Option.ofResult (message.Message.truncated inst msg) with | some b => b | none => false,
   match route with | .Tcp _ => true | .Udp _ _ => false,
   match Option.ofResult (message.Message.has_opt inst msg) with | some b => b | none => false⟩

theorem ofResult_ok {α : Type} (x : α) : Option.ofResult (ok x : Result α) = some x := by
  unfold Option.ofResult
  simp

/-- What a run shows of its lookups. -/
inductive LEv (S : Usize) where
  | begin (request : Lookup S)
  | out (time : U64) (o : Output) (peer : Option Dns.Endpoint)
  | reply (handle : U64) (time : U64) (src : Option Dns.Endpoint) (facts : ReplyFacts)
  | spend (handle : U64)
  | ended (handle : U64)

/-- An event's time, if it has one. -/
def LEv.time? : LEv S → Option Nat
  | .begin _ => none
  | .out t _ _ => some t.val
  | .reply _ t _ _ => some t.val
  | .spend _ => none
  | .ended _ => none

/-- Whether an event begins the lookup with handle `h`. -/
def LEv.begins (h : U64) : LEv S → Bool
  | .begin r => decide (r.handle = h)
  | _ => false

/-- The life of the lookup with handle `h`: the events after its last begin. -/
def lifeOf (tr : List (LEv S)) (h : U64) : List (LEv S) :=
  (tr.reverse.takeWhile (fun e => !e.begins h)).reverse

/-- Whether an event ends the lookup with handle `h`. -/
def LEv.endsFor (h : U64) : LEv S → Bool
  | .ended h' => decide (h' = h)
  | _ => false

/-- Whether the run shows the end of the last lookup begun with handle `h`. -/
def endedIn (tr : List (LEv S)) (h : U64) : Bool :=
  (lifeOf tr h).any (LEv.endsFor h)

/-- The request of the last lookup begun with handle `h`. -/
def lastBegin (tr : List (LEv S)) (h : U64) : Option (Lookup S) :=
  tr.reverse.findSome? fun e => match e with
    | .begin r => if r.handle = h then some r else none
    | _ => none

/-- One step of a lookup's retransmission record for one server: a UDP query
sent at a time, or a reply from that server. -/
inductive BEv where
  | send (t : Nat)
  | reply

/-- An event of the lookup `h` for server `d`. -/
def bevOf (h : U64) (d : Dns.Endpoint) : LEv S → Option BEv
  | .out t (.Query h' (.Udp _ rem) _ _ _) _ => if h' = h ∧ epOf rem = d then some (.send t.val) else none
  | .reply h' _ src _ => if h' = h ∧ src = some d then some .reply else none
  | _ => none

/-- A queued UDP query of the lookup `h` to server `d`, as sent at `now`. -/
def qsendOf (h : U64) (d : Dns.Endpoint) (now : Nat) : Queued → Option BEv
  | .Query h' (.Udp _ rem) _ _ _ => if h' = h ∧ epOf rem = d then some (.send now) else none
  | _ => none

/-- The UDP queries to server `d` of the lookup `h` that the run shows and
that are queued, with the replies from `d` between them. -/
def recordOfServer (tr : List (LEv S)) (xs : List Queued) (now : Nat) (h : U64)
    (d : Dns.Endpoint) : List BEv :=
  (lifeOf tr h).filterMap (bevOf h d) ++ xs.filterMap (qsendOf h d now)

/-- The record after one more step. -/
def lastStep (_acc : Option Nat) : BEv → Option Nat
  | .send t => some t
  | .reply => none

/-- The time of the last query that no reply followed. -/
def lastSend (es : List BEv) : Option Nat :=
  es.foldl lastStep none

/- RFC text (verbatim):
RFC 1123 6.1.3.3:
  (5)  When a DNS server or resolver retries a UDP query, the
       retry interval SHOULD be constrained by an exponential
       backoff algorithm, and SHOULD also have upper and lower
       bounds.
-/
/-- RFC 1035 4.2.1 and 7.2, RFC 1123 6.1.3.3 (5): each query goes at least `m`
after the last one to the same server that no reply from that server
followed. -/
def BOk (m : Nat) (es : List BEv) : Prop :=
  ∀ k t, es[k]? = some (.send t) → ∀ t0, lastSend (es.take k) = some t0 → t0 + m ≤ t

/-- Whether a record entry is a query. -/
def BEv.isSend : BEv → Bool
  | .send _ => true
  | .reply => false

/-- How many queries a record holds (RFC 1035 7.1: the transmissions of a
query to one server address). -/
def sendCount (es : List BEv) : Nat := es.countP BEv.isSend

/-- Whether an event is a query of the lookup `h` the driver took. -/
def LEv.queryOf (h : U64) : LEv S → Bool
  | .out _ (.Query h' ..) _ => decide (h' = h)
  | _ => false

/-- Whether an event is a unit of the lookup `h`'s work spent on an action that
is not a transmission (RFC 1035 7.1: a retransmission timeout, a TCP open, a
server's removal, a retry without OPT or over TCP, a smaller EDNS offer, a
query lost unsent with its connection). -/
def LEv.isSpend (h : U64) : LEv S → Bool
  | .spend h' => decide (h' = h)
  | _ => false

/-- Whether an event is a unit of the lookup `h`'s work: a query the driver
took, or work spent on another action. -/
def LEv.worksFor (h : U64) (e : LEv S) : Bool :=
  e.queryOf h || e.isSpend h

/-- Whether a queued output is a query of the lookup `h`. -/
def qIs (h : U64) : Queued → Bool
  | .Query h' .. => decide (h' = h)
  | _ => false

/-- RFC 1035 7.1: the work of the lookup `h` the run shows (its transmissions
and its other actions), and its transmissions still queued. -/
def workOf (tr : List (LEv S)) (xs : List Queued) (h : U64) : Nat :=
  (lifeOf tr h).countP (LEv.worksFor h) + xs.countP (qIs h)

theorem countP_query_le_works (h : U64) (l : List (LEv S)) :
    l.countP (LEv.queryOf h) ≤ l.countP (LEv.worksFor h) :=
  List.countP_mono_left (fun e _ he => by simp [LEv.worksFor, he])

theorem countP_works_eq (h : U64) (l : List (LEv S)) :
    l.countP (LEv.worksFor h) = l.countP (LEv.queryOf h) + l.countP (LEv.isSpend h) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.countP_cons, ih]
    have : (if LEv.worksFor h e = true then 1 else 0) =
        (if LEv.queryOf h e = true then 1 else 0) + (if LEv.isSpend h e = true then 1 else 0) := by
      cases e with
      | out t o pe =>
        cases o <;> simp only [LEv.worksFor, LEv.queryOf, LEv.isSpend, Bool.or_false] <;> split <;> simp_all
      | spend h' => simp only [LEv.worksFor, LEv.queryOf, LEv.isSpend, Bool.false_or]; split <;> simp_all
      | _ => simp [LEv.worksFor, LEv.queryOf, LEv.isSpend]
    omega

/-- Whether a queued output is a query. -/
def isQuery : Queued → Bool
  | .Query .. => true
  | _ => false

theorem isQuery_of_qIs {h : U64} {x : Queued} (hq : qIs h x = true) : isQuery x = true := by
  cases x <;> simp_all [qIs, isQuery]

/-- The question a lookup's queries ask. -/
def questionOf (p : Pending S A) : Question :=
  { p.request.question with «name» := p.current }

/-- How many servers a request gives. -/
def cntOf (r : Lookup S) : Nat :=
  min r.server_count.val S.val

/-- A request's servers are distinct endpoints. -/
def ServersOk (r : Lookup S) : Prop :=
  ∀ i j (hi : i < S.val) (hj : j < S.val), i < cntOf r → j < cntOf r →
    epOf (r.servers.val[i]'(by rw [r.servers.property]; exact hi)) =
      epOf (r.servers.val[j]'(by rw [r.servers.property]; exact hj)) → i = j

/-- The server `j` of a request, as the spec's endpoint. -/
def serverOf (r : Lookup S) (j : Nat) (hj : j < S.val) : Dns.Endpoint :=
  epOf (r.servers.val[j]'(by rw [r.servers.property]; exact hj))

/-- The transmissions of a lookup in flight, oldest first. -/
def attList (p : Pending S A) : List Attempt :=
  p.attempts.val.take p.attempt_count.val

/-- Server `j` of row `p` is removed: bit `j` of its mask (`lookup::removed`). -/
def RemovedBit (p : Pending S A) (j : Nat) : Prop :=
  j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1

/-- The sends to server `j` a row counts on transport `tcp`. -/
def sentAt (p : Pending S A) (j : Nat) (tcp : Bool) : Nat :=
  if tcp then (p.tcp_sends.val.getD j 0#u32).val else (p.udp_sends.val.getD j 0#u32).val

/-- RFC 1122 3.3.4.3: server `j` of a request cannot be reached from this host:
no configured source may send to it (of its family, and the address the
request names for it when it names one; `tick::fits`). -/
def Unreach (cfg : Config P X) (r : Lookup S) (j : Nat) (hj : j < S.val) : Prop :=
  ∀ k (hk : k < P.val), k < cfg.source_count.val →
    tick.fits (cfg.sources.val[k]'(by rw [cfg.sources.property]; exact hk))
      (r.servers.val[j]'(by rw [r.servers.property]; exact hj))
      (r.sources.val[j]'(by rw [r.sources.property]; exact hj)) ≠ ok true

/-- A reply to the lookup `h` from `d` at `t`, with facts `fs`, that the run
shows, with an error RCODE (neither NOERROR nor NXDOMAIN). -/
structure ErrReply (life : List (LEv S)) (h : U64) (d : Dns.Endpoint) (t : U64)
    (fs : ReplyFacts) : Prop where
  mem : LEv.reply h t (some d) fs ∈ life
  not_ok : fs.rcode ≠ 0
  not_nx : fs.rcode ≠ 3

/-- RFC 1035 7.2: the run shows a reply to the lookup `h` from `d` with an
error RCODE (neither NOERROR nor NXDOMAIN). -/
def ErrFrom (life : List (LEv S)) (h : U64) (d : Dns.Endpoint) : Prop :=
  ∃ t fs, ErrReply life h d t fs

/-- What each live row keeps of its servers, transport and extension, given
its life `life`: a removed server answered with an error RCODE or cannot be
reached from this host, and every server that cannot be reached is removed;
a server a TCP retry waits for is eligible (RFC 2181 9, board ruling (ii));
a lookup over UDP has only UDP transmissions in flight, and every UDP
transmission goes to one of its servers; a lookup that requires EDNS keeps
it (RFC 6891 6.2.2), and one with EDNS on asked for it. -/
structure RowGood (cfg : Config P X) (life : List (LEv S)) (p : Pending S A) :
    Prop where
  removedOk : ∀ j (hj : j < S.val), j < cntOf p.request → RemovedBit p j →
    Unreach cfg p.request j hj ∨ ErrFrom life p.request.handle (serverOf p.request j hj)
  unreach : ∀ j (hj : j < S.val), j < cntOf p.request → Unreach cfg p.request j hj → RemovedBit p j
  pref : ∀ k, p.preferred = some k → k.val < cntOf p.request ∧ ¬ RemovedBit p k.val ∧
    sentAt p k.val p.tcp < cfg.retry_limit.val
  udpOnly : p.tcp = false → ∀ a ∈ attList p, ∃ loc rem, a.route = .Udp loc rem
  attServers : ∀ a ∈ attList p, ∀ loc rem, a.route = .Udp loc rem →
    ∃ j, ∃ hj : j < S.val, j < cntOf p.request ∧ epOf rem = serverOf p.request j hj
  required : p.request.edns = .Required → p.edns = true
  asked : p.edns = true → p.request.edns ≠ .Off
  cntPos : 0 < cntOf p.request

/-- Every query of the lookup `h` the run shows offered OPT. -/
def OptAll (life : List (LEv S)) (h : U64) : Prop :=
  ∀ t r id q opt pe, LEv.out t (.Query h r id q opt) pe ∈ life → opt.isSome

/-- The TCP queries of the lookup `h` to `d` the run shows (their connection's
remote end). -/
def tcpSends (life : List (LEv S)) (h : U64) (d : Dns.Endpoint) : Nat :=
  life.countP fun e => match e with
    | .out _ (.Query h' (.Tcp _) _ _ _) (some d') => decide (h' = h ∧ d' = d)
    | _ => false

/-- RFC 1035 7.1, RFC 1123 6.1.3.3 (2), RFC 6891 6.2.2, RFC 2181 9
(`Dns.Lookup.SoftErrorAllowed`): what a failure of the lookup begun with
`req` may rest on, given its life `life` and the clock `now` when the client
learns it. A timeout: the client's deadline passed. Work used up: the queries
the driver took and the other work spent reach the work limit. No servers:
the request gave servers, and each one cannot be reached from this host,
answered with an error RCODE, or had the most queries allowed over UDP or
over TCP. Truncated: a reply with TC came over TCP. No EDNS: the client
required it, every query offered OPT, and a reply came with BADVERS or
without OPT. Nothing else. -/
def FailOk (cfg : Config P X) (req : Lookup S) (life : List (LEv S))
    (why : Failure) (now : Nat) : Prop :=
  match why with
  | .Timeout => req.deadline.val ≤ now
  | .Exhausted => life.countP (LEv.worksFor req.handle) = cfg.work_limit.val
  | .NoServers => 0 < cntOf req ∧ ∀ j (hj : j < S.val), j < cntOf req →
      Unreach cfg req j hj ∨ ErrFrom life req.handle (serverOf req j hj) ∨
      sendCount (life.filterMap (bevOf req.handle (serverOf req j hj))) = cfg.retry_limit.val ∨
      cfg.retry_limit.val ≤ tcpSends life req.handle (serverOf req j hj)
  | .Truncated => ∃ t src fs, LEv.reply req.handle t src fs ∈ life ∧ fs.tc = true ∧ fs.tcp = true
  | .EdnsUnavailable => req.edns = .Required ∧ OptAll life req.handle ∧
      ∃ t src fs, LEv.reply req.handle t src fs ∈ life ∧ (fs.rcode = 16 ∨ fs.opt = false)
  | _ => False

/-- A queued failure of the lookup `h`: a request the engine refused as
invalid, or a lookup whose failure rests on an allowed reason, as the run
showed it up to its end. -/
inductive FailReason (cfg : Config P X) (tr : List (LEv S)) (h : U64) (why : Failure)
    (now : Nat) : Prop where
  /-- A request the engine refused as invalid. -/
  | bad (refused : why = .BadRequest)
  /-- A failure that rests on an allowed reason in the life of the lookup up
  to `pre`, a prefix of the run. -/
  | rests {pre : List (LEv S)} {req : Lookup S} (within : pre <+: tr)
      (begun : lastBegin pre h = some req) (ok : FailOk cfg req (lifeOf pre h) why now)

/-- The live connections, in order. -/
def connsOf (s : Dns L S A C Q P X) : List Connection :=
  s.connections.val.take s.connection_count.val

/-- A queued TCP query of the lookup `h` on a connection whose remote end is `d`. -/
noncomputable def qTcpTo (s : Dns L S A C Q P X) (h : U64) (d : Dns.Endpoint) :
    Queued → Bool
  | .Query h' (.Tcp key) _ _ _ => decide (h' = h ∧ srcOf s (.Tcp key) = some d)
  | _ => false

/-- A query question `q` matches `asked` up to RFC 1035 section 2.3.3 ASCII
case folding on its wire name: same QTYPE, QCLASS, and wire length, and every
wire octet within the length matches under `Dns.foldCase`. -/
def QuestionOfCase (asked q : Question) : Prop :=
  q.qtype = asked.qtype ∧ q.qclass = asked.qclass ∧
    q.name.len = asked.name.len ∧
    ∀ i < q.name.len.val,
      Dns.foldCase (UInt8.ofBitVec (q.name.wire.val.getD i 0#u8).bv) =
        Dns.foldCase (UInt8.ofBitVec (asked.name.wire.val.getD i 0#u8).bv)

/-- What a queued query shows of the live lookup `p` it belongs to: the
lookup's handle, its question (up to 0x20 case randomization), and, over UDP,
one of its servers. -/
structure QueryOf (p : Pending S A) (h : U64) (route : Route) (q : Question) : Prop where
  handle : p.request.handle = h
  question : QuestionOfCase (questionOf p) q
  server : ∀ loc rem, route = .Udp loc rem →
    ∃ j, ∃ hj : j < S.val, j < cntOf p.request ∧ epOf rem = serverOf p.request j hj

/-- `QueryOf` reads only the row's request and current name. -/
theorem QueryOf.of_same {p p' : Pending S A} {h : U64} {route : Route} {q : Question}
    (hq : QueryOf p h route q) (hreq : p'.request = p.request) (hcur : p'.current = p.current) :
    QueryOf p' h route q where
  handle := by rw [hreq]; exact hq.handle
  question := by
    have h := hq.question
    unfold questionOf at h ⊢
    rw [hreq, hcur]
    exact h
  server loc rem he := by
    obtain ⟨j, hj, hjc, hje⟩ := hq.server loc rem he
    exact ⟨j, hj, by rw [hreq]; exact hjc, by rw [hreq]; exact hje⟩

/-- What every state keeps of the lookups' lives, given the events `tr`. -/
structure Inv2 (m : Nat) (tr : List (LEv S))
    (s : Dns L S A C Q P X) : Prop where
  slots : SlotsOk s.lookups
  handles : (live s.lookups).Pairwise (fun a b => a.request.handle ≠ b.request.handle)
  begun : ∀ p ∈ live s.lookups, lastBegin tr p.request.handle = some p.request ∧
    endedIn tr p.request.handle = false
  servers : ∀ p ∈ live s.lookups, ServersOk p.request
  queries : ∀ xs, QueueProofs.Holds s.output xs → ∀ h route id q opt,
    Queued.Query h route id q opt ∈ xs → ∃ p ∈ live s.lookups, QueryOf p h route q
  clock : ∀ e ∈ tr, ∀ t, e.time? = some t → t ≤ s.now.val
  backoff : ∀ xs, QueueProofs.Holds s.output xs → ∀ h d,
    BOk m (recordOfServer tr xs s.now.val h d)
  armed : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
    j < cntOf p.request → ∀ t0,
      lastSend (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj)) =
        some t0 →
      t0 + m ≤ (p.server_next.val[j]'(by rw [p.server_next.property]; exact hj)).val
  counted : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
    j < cntOf p.request →
      sendCount (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj)) ≤
        (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val
  strays : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ d,
    (∀ j (hj : j < S.val), j < cntOf p.request → serverOf p.request j hj ≠ d) →
      sendCount (recordOfServer tr xs s.now.val p.request.handle d) = 0
  sendsCap : ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val), j < cntOf p.request →
    (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ≤ s.config.retry_limit.val
  capped : ∀ xs, QueueProofs.Holds s.output xs → ∀ h d, (∀ p ∈ live s.lookups, p.request.handle ≠ h) →
    sendCount (recordOfServer tr xs s.now.val h d) ≤ s.config.retry_limit.val
  worked : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups,
    workOf tr xs p.request.handle + p.remaining.val ≤ s.config.work_limit.val
  workCap : ∀ xs, QueueProofs.Holds s.output xs → ∀ h, (∀ p ∈ live s.lookups, p.request.handle ≠ h) →
    workOf tr xs h ≤ s.config.work_limit.val
  rowsGood : ∀ p ∈ live s.lookups, RowGood s.config (lifeOf tr p.request.handle) p
  countedGe : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
    j < cntOf p.request →
      (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ≤
        sendCount (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj))
  optOk : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, p.request.edns = .Required →
    OptAll (lifeOf tr p.request.handle) p.request.handle ∧
      ∀ r id q opt, Queued.Query p.request.handle r id q opt ∈ xs → opt.isSome
  fails : ∀ xs, QueueProofs.Holds s.output xs → ∀ h why, Queued.Failed h why ∈ xs →
    FailReason s.config tr h why s.now.val
  keysOk : (connsOf s).Pairwise (fun a b => a.key ≠ b.key)
  tcpGe : ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
    j < cntOf p.request →
      (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val ≤
        tcpSends (lifeOf tr p.request.handle) p.request.handle (serverOf p.request j hj) +
          xs.countP (qTcpTo s p.request.handle (serverOf p.request j hj))


end DnsResolverLog
