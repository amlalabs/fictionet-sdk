import DnsEngine.Inv.Resolver.Slots
import DnsEngine.Effect.Idle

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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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

/-- RFC 1035 7.2: the run shows a reply to the lookup `h` from `d` with an
error RCODE (neither NOERROR nor NXDOMAIN). -/
def ErrFrom (life : List (LEv S)) (h : U64) (d : Dns.Endpoint) : Prop :=
  ∃ t fs, LEv.reply h t (some d) fs ∈ life ∧ fs.rcode ≠ 0 ∧ fs.rcode ≠ 3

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
def FailReason (cfg : Config P X) (tr : List (LEv S)) (h : U64) (why : Failure)
    (now : Nat) : Prop :=
  why = .BadRequest ∨ ∃ pre, pre <+: tr ∧ ∃ req, lastBegin pre h = some req ∧
    FailOk cfg req (lifeOf pre h) why now

/-- The live connections, in order. -/
def connsOf (s : Dns L S A C Q P X) : List Connection :=
  s.connections.val.take s.connection_count.val

/-- A queued TCP query of the lookup `h` on a connection whose remote end is `d`. -/
noncomputable def qTcpTo (s : Dns L S A C Q P X) (h : U64) (d : Dns.Endpoint) :
    Queued → Bool
  | .Query h' (.Tcp key) _ _ _ => decide (h' = h ∧ srcOf s (.Tcp key) = some d)
  | _ => false

/-- What every state keeps of the lookups' lives, given the events `tr`. -/
structure Inv2 (m : Nat) (tr : List (LEv S))
    (s : Dns L S A C Q P X) : Prop where
  slots : SlotsOk s.lookups
  handles : (live s.lookups).Pairwise (fun a b => a.request.handle ≠ b.request.handle)
  begun : ∀ p ∈ live s.lookups, lastBegin tr p.request.handle = some p.request ∧
    endedIn tr p.request.handle = false
  servers : ∀ p ∈ live s.lookups, ServersOk p.request
  queries : ∀ xs, QueueProofs.Holds s.output xs → ∀ h route id q opt,
    Queued.Query h route id q opt ∈ xs → ∃ p ∈ live s.lookups, p.request.handle = h ∧
      q = questionOf p ∧ ∀ loc rem, route = .Udp loc rem →
        ∃ j, ∃ hj : j < S.val, j < cntOf p.request ∧ epOf rem = serverOf p.request j hj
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

/-! ## Facts about the records -/

theorem lastSend_append (es fs : List BEv) :
    lastSend (es ++ fs) = fs.foldl lastStep (lastSend es) := by
  unfold lastSend; rw [List.foldl_append]

theorem sendCount_append (es fs : List BEv) : sendCount (es ++ fs) = sendCount es + sendCount fs := by
  unfold sendCount; exact List.countP_append

@[simp] theorem sendCount_send (t : Nat) : sendCount [.send t] = 1 := rfl
@[simp] theorem sendCount_reply : sendCount [.reply] = 0 := rfl
@[simp] theorem sendCount_nil : sendCount [] = 0 := rfl

theorem lastSend_snoc_send (es : List BEv) (t : Nat) : lastSend (es ++ [.send t]) = some t := by
  rw [lastSend_append]; rfl

theorem lastSend_snoc_reply (es : List BEv) : lastSend (es ++ [.reply]) = none := by
  rw [lastSend_append]; rfl

/-- A record with no queries: no last query. -/
theorem lastSend_no_send : ∀ (es : List BEv), (∀ t, BEv.send t ∉ es) → ∀ acc,
    es.foldl lastStep acc = if es = [] then acc else none := by
  intro es
  induction es with
  | nil => intro _ acc; rfl
  | cons e es ih =>
    intro h acc
    cases e with
    | send t => exact absurd (List.mem_cons_self) (h t)
    | reply =>
      simp only [List.foldl_cons]
      rw [ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      split <;> simp_all [lastStep]

/-- `BOk` of a record holds of its first part. -/
theorem BOk.prefix {m : Nat} {es fs : List BEv} (h : BOk m (es ++ fs)) : BOk m es := by
  intro k t hk t0 hl
  have hlt : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
  apply h k t (by rw [List.getElem?_append_left hlt]; exact hk) t0
  rwa [List.take_append_of_le_length (by omega)]

/-- One more query keeps `BOk` when it goes at least `m` after the last query
no reply followed. -/
theorem BOk.snoc_send {m : Nat} {es : List BEv} {t : Nat} (h : BOk m es)
    (ht : ∀ t0, lastSend es = some t0 → t0 + m ≤ t) : BOk m (es ++ [.send t]) := by
  intro k t' hk t0 hl
  by_cases hlt : k < es.length
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length (by omega)] at hl
    exact h k t' hk t0 hl
  · have hke : k = es.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
    subst hke
    rw [List.getElem?_append_right (le_refl _)] at hk
    simp at hk
    subst hk
    rw [List.take_append_of_le_length (le_refl _), List.take_length] at hl
    exact ht t0 hl

/-- A reply keeps `BOk`. -/
theorem BOk.snoc_reply {m : Nat} {es : List BEv} (h : BOk m es) : BOk m (es ++ [.reply]) := by
  intro k t hk t0 hl
  by_cases hlt : k < es.length
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length (by omega)] at hl
    exact h k t hk t0 hl
  · have hke : k = es.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
    subst hke
    rw [List.getElem?_append_right (le_refl _)] at hk
    simp at hk

/-! ## Keeping `Inv2` -/

theorem qsends_filter (h : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued) :
    xs.filterMap (qsendOf h d now) = (xs.filter isQuery).filterMap (qsendOf h d now) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | Query h' r id q opt => simp only [List.filter_cons, isQuery, ↓reduceIte, List.filterMap_cons]; rw [ih]
    | _ => simp only [List.filter_cons, isQuery, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, qsendOf]; exact ih

theorem record_filter (tr : List (LEv S)) (xs ys : List Queued) (now : Nat) (h : U64)
    (d : Dns.Endpoint) (hq : ys.filter isQuery = xs.filter isQuery) :
    recordOfServer tr ys now h d = recordOfServer tr xs now h d := by
  unfold recordOfServer
  rw [qsends_filter _ _ _ ys, qsends_filter _ _ _ xs, hq]

theorem mem_filter_query {xs ys : List Queued} (hq : ys.filter isQuery = xs.filter isQuery)
    {x : Queued} (hx : x ∈ ys) (hxq : isQuery x = true) : x ∈ xs := by
  have : x ∈ ys.filter isQuery := List.mem_filter.mpr ⟨hx, hxq⟩
  rw [hq] at this
  exact (List.mem_filter.mp this).1

theorem qIs_query {h : U64} {x : Queued} (hx : qIs h x = true) : isQuery x = true := by
  cases x <;> simp_all [qIs, isQuery]

theorem countP_qIs_filter (h : U64) (xs : List Queued) :
    xs.countP (qIs h) = (xs.filter isQuery).countP (qIs h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.countP_cons, List.filter_cons, isQuery, qIs, ih]

theorem workOf_filter (tr : List (LEv S)) (xs ys : List Queued) (h : U64)
    (hq : ys.filter isQuery = xs.filter isQuery) : workOf tr ys h = workOf tr xs h := by
  unfold workOf; rw [countP_qIs_filter h ys, countP_qIs_filter h xs, hq]

theorem countP_qTcp_filter (xs ys : List Queued)
    (s : Dns L S A C Q P X) (h : U64) (d : Dns.Endpoint)
    (hq : ys.filter isQuery = xs.filter isQuery) :
    ys.countP (qTcpTo s h d) = xs.countP (qTcpTo s h d) := by
  have : ∀ zs : List Queued, zs.countP (qTcpTo s h d) = (zs.filter isQuery).countP (qTcpTo s h d) := by
    intro zs
    induction zs with
    | nil => rfl
    | cons x zs ih =>
      cases x with
      | Query h' r id q o => simp [List.countP_cons, List.filter_cons, isQuery, ih]
      | _ => simp [List.countP_cons, List.filter_cons, isQuery, qTcpTo, ih]
  rw [this ys, this xs, hq]

/-- No query is queued. -/
def NoQ (s : Dns L S A C Q P X) : Prop :=
  ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ xs, isQuery x = false

/-- Whether a queued output is a failure. -/
def isFailed : Queued → Bool
  | .Failed .. => true
  | _ => false

/-- What a step keeps of the queue: the same queries, and each failure kept or
one with an allowed reason. -/
def QKeep (tr : List (LEv S)) (s s' : Dns L S A C Q P X) : Prop :=
  ∀ ys, QueueProofs.Holds s'.output ys →
    ∃ xs, QueueProofs.Holds s.output xs ∧ ys.filter isQuery = xs.filter isQuery ∧
      ∀ hh why, Queued.Failed hh why ∈ ys → Queued.Failed hh why ∈ xs ∨
        FailReason s'.config tr hh why s'.now.val

theorem QKeep.same {tr : List (LEv S)} {s s' : Dns L S A C Q P X}
    (ho : s'.output = s.output) : QKeep tr s s' :=
  fun ys hys => ⟨ys, ho ▸ hys, rfl, fun _ _ hm => Or.inl hm⟩

/-- A state with the same live rows, clock and queued queries keeps `Inv2`. -/
theorem Inv2.frame {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hsl : SlotsOk s'.lookups)
    (hlive : live s'.lookups = live s.lookups) (hnow : s'.now = s.now)
    (hq : QKeep tr s s')
    (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
    Inv2 m tr s' := by
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hconn.1, hconn.2]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  refine {
    slots := hsl,
    handles := hlive ▸ h.handles,
    begun := hlive ▸ h.begun,
    servers := hlive ▸ h.servers,
    queries := ?_,
    clock := hnow ▸ h.clock,
    backoff := ?_,
    armed := ?_,
    counted := ?_,
    strays := ?_,
    sendsCap := ?_,
    capped := ?_,
    worked := ?_,
    workCap := ?_,
    rowsGood := ?_,
    countedGe := ?_,
    optOk := ?_,
    fails := ?_,
    keysOk := ?_,
    tcpGe := ?_ }
  · intro ys hys hh route id q opt hm
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [hlive]
    exact h.queries xs hxs hh route id q opt (mem_filter_query hf hm rfl)
  · intro ys hys hh d
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ hh d hf, hnow]
    exact h.backoff xs hxs hh d
  · intro ys hys p hp j hj hjc t0 ht0
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow] at ht0
    rw [hlive] at hp
    exact h.armed xs hxs p hp j hj hjc t0 ht0
  · intro ys hys p hp j hj hjc
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow]
    rw [hlive] at hp
    exact h.counted xs hxs p hp j hj hjc
  · intro ys hys p hp d hd
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow]
    rw [hlive] at hp
    exact h.strays xs hxs p hp d hd
  · intro p hp j hj hjc
    rw [hcfg]; rw [hlive] at hp
    exact h.sendsCap p hp j hj hjc
  · intro ys hys hh d hnl
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow, hcfg]
    rw [hlive] at hnl
    exact h.capped xs hxs hh d hnl
  · intro ys hys p hp
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [workOf_filter tr xs ys _ hf, hcfg]
    rw [hlive] at hp
    exact h.worked xs hxs p hp
  · intro ys hys hh hnl
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [workOf_filter tr xs ys _ hf, hcfg]
    rw [hlive] at hnl
    exact h.workCap xs hxs hh hnl
  · intro p hp
    rw [hcfg]; rw [hlive] at hp
    exact h.rowsGood p hp
  · intro ys hys p hp j hj hjc
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [record_filter tr xs ys _ _ _ hf, hnow]
    rw [hlive] at hp
    exact h.countedGe xs hxs p hp j hj hjc
  · intro ys hys p hp hreq
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [hlive] at hp
    obtain ⟨h1, h2⟩ := h.optOk xs hxs p hp hreq
    exact ⟨h1, fun r id q opt hm => h2 r id q opt (mem_filter_query hf hm rfl)⟩
  · intro ys hys hh why hm
    obtain ⟨xs, hxs, -, hfl⟩ := hq ys hys
    rcases hfl hh why hm with hm | hr
    · rw [hcfg, hnow]; exact h.fails xs hxs hh why hm
    · exact hr
  · unfold connsOf; rw [hconn.1, hconn.2]; exact h.keysOk
  · intro ys hys p hp j hj hjc
    obtain ⟨xs, hxs, hf, -⟩ := hq ys hys
    rw [hqt, countP_qTcp_filter xs ys _ _ _ hf]
    rw [hlive] at hp
    exact h.tcpGe xs hxs p hp j hj hjc

theorem sendCount_le_append (es fs : List BEv) : sendCount es ≤ sendCount (es ++ fs) := by
  rw [sendCount_append]; omega

/-- A live lookup's queries to any one endpoint are within `retry_limit`. -/
theorem Inv2.live_capped {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (xs : List Queued) (hxs : QueueProofs.Holds s.output xs)
    (p : Pending S A) (hp : p ∈ live s.lookups) (d : Dns.Endpoint) :
    sendCount (recordOfServer tr xs s.now.val p.request.handle d) ≤ s.config.retry_limit.val := by
  by_cases hd : ∃ j, ∃ hj : j < S.val, j < cntOf p.request ∧ serverOf p.request j hj = d
  · obtain ⟨j, hj, hjc, rfl⟩ := hd
    exact Nat.le_trans (h.counted xs hxs p hp j hj hjc) (h.sendsCap p hp j hj hjc)
  · rw [h.strays xs hxs p hp d (fun j hj hjc he => hd ⟨j, hj, hjc, he⟩)]
    exact Nat.zero_le _

/-- Rows that differ only in what `Inv2` does not read. -/
structure SameRow (p p' : Pending S A) : Prop where
  request : p'.request = p.request
  current : p'.current = p.current
  server_next : p'.server_next = p.server_next
  udp_sends : p'.udp_sends = p.udp_sends
  remaining_le : p'.remaining.val ≤ p.remaining.val

theorem set_mem_same {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x) (l : List α) (j : Nat)
    (v : α) (hv : ∀ x, l[j]? = some x → R x v) :
    (∀ y ∈ l.set j v, ∃ x ∈ l, R x y) ∧ (∀ x ∈ l, ∃ y ∈ l.set j v, R x y) := by
  constructor
  · intro y hy
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_set] at he
    split at he
    · rename_i hij
      subst hij
      have hjl : j < l.length := by simpa using hi
      exact ⟨l[j], List.getElem_mem hjl, he ▸ hv _ (List.getElem?_eq_getElem hjl)⟩
    · exact ⟨y, he ▸ List.getElem_mem _, hrefl y⟩
  · intro x hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    by_cases hij : i = j
    · subst hij
      exact ⟨v, List.mem_set (by simpa using hi) v, hv x (by rw [List.getElem?_eq_getElem hi, he])⟩
    · refine ⟨x, ?_, hrefl x⟩
      rw [← he]
      have : (l.set j v)[i]'(by simpa using hi) = l[i] := by
        rw [List.getElem_set]; simp [Ne.symm hij]
      rw [← this]
      exact List.getElem_mem _

/-- What a rewritten row keeps of what `Inv2` reads beyond `SameRow`: its
facts (`RowGood`), and, while a query is queued, its transport and a next
time that moves back only for a lookup with a TCP transmission. -/
def RowKeeps (tr : List (LEv S)) (s : Dns L S A C Q P X)
    (p p' : Pending S A) : Prop :=
  (RowGood s.config (lifeOf tr p.request.handle) p → RowGood s.config (lifeOf tr p.request.handle) p') ∧
  p'.tcp_sends = p.tcp_sends

/-- A rewritten row with the same request, servers' marks, preference,
transport, send counts and extension, and no new transmission. -/
structure Keep (p p' : Pending S A) : Prop where
  request : p'.request = p.request
  removed : p'.removed = p.removed
  preferred : p'.preferred = p.preferred
  tcp : p'.tcp = p.tcp
  tcp_sends : p'.tcp_sends = p.tcp_sends
  udp_sends : p'.udp_sends = p.udp_sends
  edns : p'.edns = p.edns
  attempts_sub : ∀ a ∈ attList p', a ∈ attList p

theorem Keep.of {p p' : Pending S A} (h0 : p'.request = p.request := by rfl)
    (h1 : p'.removed = p.removed := by rfl) (h2 : p'.preferred = p.preferred := by rfl)
    (h3 : p'.tcp = p.tcp := by rfl) (h4 : p'.tcp_sends = p.tcp_sends := by rfl)
    (h5 : p'.udp_sends = p.udp_sends := by rfl) (h6 : p'.edns = p.edns := by rfl)
    (h7 : ∀ a ∈ attList p', a ∈ attList p := by intro a ha; exact ha) : Keep p p' :=
  { request := h0, removed := h1, preferred := h2, tcp := h3,
    tcp_sends := h4, udp_sends := h5, edns := h6, attempts_sub := h7 }

theorem RowGood.keep {c : Config P X} {life : List (LEv S)} {p p' : Pending S A}
    (hk : Keep p p') (hg : RowGood c life p) : RowGood c life p' := by
  have hrb : ∀ j, RemovedBit p' j ↔ RemovedBit p j := fun j => by simp [RemovedBit, hk.removed]
  have hsa : ∀ j t, sentAt p' j t = sentAt p j t := fun j t => by simp [sentAt, hk.tcp_sends, hk.udp_sends]
  refine {
    removedOk := fun j hj hjc hr => ?_
    unreach := fun j hj hjc hu => ?_
    pref := fun k hk' => ?_
    udpOnly := fun ht a ha => hg.udpOnly (hk.tcp ▸ ht) a (hk.attempts_sub a ha)
    attServers := fun a ha loc rem hr => by rw [hk.request]; exact hg.attServers a (hk.attempts_sub a ha) loc rem hr
    required := fun hr => by rw [hk.edns]; exact hg.required (hk.request ▸ hr)
    asked := fun he => by rw [hk.request]; exact hg.asked (hk.edns ▸ he)
    cntPos := by rw [hk.request]; exact hg.cntPos
  }
  · rw [hk.request] at hjc ⊢; exact hg.removedOk j hj hjc ((hrb j).mp hr)
  · rw [hk.request] at hjc hu; exact (hrb j).mpr (hg.unreach j hj hjc hu)
  · rw [hk.preferred] at hk'
    obtain ⟨a1, a2, a3⟩ := hg.pref k hk'
    exact ⟨by rw [hk.request]; exact a1, fun hb => a2 ((hrb _).mp hb), by rw [hsa, hk.tcp]; exact a3⟩

theorem RowGood.life {c : Config P X} {life life' : List (LEv S)} {p : Pending S A}
    (hl : ∀ e ∈ life, e ∈ life') (hg : RowGood c life p) : RowGood c life' p := by
  refine { hg with removedOk := fun j hj hjc hr => ?_ }
  rcases hg.removedOk j hj hjc hr with hu | ⟨t, fs, hm, ⟨h1, h2⟩⟩
  · exact Or.inl hu
  · exact Or.inr ⟨t, fs, hl _ hm, ⟨h1, h2⟩⟩

theorem RowKeeps.of_keep {tr : List (LEv S)} {s : Dns L S A C Q P X}
    {p p' : Pending S A} (hk : Keep p p') : RowKeeps tr s p p' :=
  ⟨RowGood.keep hk, hk.tcp_sends⟩

/-- One live row replaced by one that keeps what `Inv2` reads keeps `Inv2`. -/
theorem Inv2.setRow {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hsl : SlotsOk s'.lookups) (j : Nat)
    (p' : Pending S A) (hp : ∀ p, (live s.lookups)[j]? = some p → SameRow p p' ∧ RowKeeps tr s p p')
    (hlive : live s'.lookups = (live s.lookups).set j p') (hnow : s'.now = s.now)
    (hq : s'.output = s.output) (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
    Inv2 m tr s' := by
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hconn.1, hconn.2]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  have hrefl : ∀ x : Pending S A, SameRow x x := fun x => {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }
  obtain ⟨hto, hfrom⟩ := set_mem_same hrefl (live s.lookups) j p' (fun p hp' => (hp p hp').1)
  -- the rows of `s'`: the replaced one, or an old one unchanged
  have hto2 : ∀ y ∈ live s'.lookups, (∃ x, (live s.lookups)[j]? = some x ∧ y = p') ∨ y ∈ live s.lookups := by
    intro y hy
    rw [hlive] at hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact Or.inr hy
    · by_cases hjl : j < (live s.lookups).length
      · exact Or.inl ⟨_, List.getElem?_eq_getElem hjl, rfl⟩
      · right
        rw [List.set_eq_of_length_le (by omega)] at hy
        exact hy
  refine {
    slots := hsl,
    handles := ?_,
    begun := ?_,
    servers := ?_,
    queries := ?_,
    clock := hnow ▸ h.clock,
    backoff := ?_,
    armed := ?_,
    counted := ?_,
    strays := ?_,
    sendsCap := ?_,
    capped := ?_,
    worked := ?_,
    workCap := ?_,
    rowsGood := ?_,
    countedGe := ?_,
    optOk := ?_,
    fails := ?_,
    keysOk := ?_,
    tcpGe := ?_ }
  · have hmap : (live s'.lookups).map (fun a => a.request.handle) =
        (live s.lookups).map (fun a => a.request.handle) := by
      rw [hlive]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
      split
      · rename_i hij
        subst hij
        cases hj : (live s.lookups)[j]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hj
          simp [show ¬ (j < (live s.lookups).length) by omega]
        | some x =>
          have hjl := (List.getElem?_eq_some_iff.mp hj).1
          simp [hjl, (hp x hj).1.1]
      · rfl
    have := h.handles
    rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
    rwa [hmap]
  · intro y hy
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hr.request]; exact h.begun x hx
  · intro y hy
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hr.request]; exact h.servers x hx
  · intro xs hxs hh route id q opt hm
    obtain ⟨x, hx, hxh, _hr1⟩ := h.queries xs (hq ▸ hxs) hh route id q opt hm; obtain ⟨hxq, hxr⟩ := _hr1
    obtain ⟨y, hy, hr⟩ := hfrom x hx
    refine ⟨y, hlive ▸ hy, by rw [hr.request]; exact hxh, ⟨?_, ?_⟩⟩
    · rw [hxq]; unfold questionOf; rw [hr.request, hr.current]
    · intro loc rem he
      obtain ⟨j, hj, hjc, hje⟩ := hxr loc rem he
      exact ⟨j, hj, by rw [hr.request]; exact hjc, by rw [hr.request]; exact hje⟩
  · intro xs hxs hh d
    rw [hnow]; exact h.backoff xs (hq ▸ hxs) hh d
  · intro xs hxs y hy j hj hjc t0 ht0
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hnow, hr.request] at ht0
    have := h.armed xs (hq ▸ hxs) x hx j hj hc t0 ht0
    simp only [hr.server_next]; exact this
  · intro xs hxs y hy j hj hjc
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hnow, hr.request]
    have := h.counted xs (hq ▸ hxs) x hx j hj hc
    simp only [hr.udp_sends]; exact this
  · intro xs hxs y hy d hd
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hnow, hr.request]
    exact h.strays xs (hq ▸ hxs) x hx d (by rw [← hr.request]; exact hd)
  · intro y hy j hj hjc
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hcfg]
    have := h.sendsCap x hx j hj hc
    simp only [hr.udp_sends]; exact this
  · intro xs hxs hh d hnl
    rw [hnow, hcfg]
    refine h.capped xs (hq ▸ hxs) hh d (fun x hx => ?_)
    obtain ⟨y, hy, hr⟩ := hfrom x hx
    have := hnl y (hlive ▸ hy)
    rwa [hr.request] at this
  · intro xs hxs y hy
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hcfg, hr.request]
    have := h.worked xs (hq ▸ hxs) x hx
    have := hr.remaining_le
    omega
  · intro xs hxs hh hnl
    rw [hcfg]
    refine h.workCap xs (hq ▸ hxs) hh (fun x hx => ?_)
    obtain ⟨y, hy, hr⟩ := hfrom x hx
    have := hnl y (hlive ▸ hy)
    rwa [hr.request] at this
  · intro y hy
    rw [hcfg]
    rcases hto2 y hy with ⟨x, hx, rfl⟩ | hy'
    · obtain ⟨hs, hk⟩ := hp x hx
      have := hk.1 (h.rowsGood x (List.mem_of_getElem? hx))
      rw [hs.1]; exact this
    · exact h.rowsGood y hy'
  · intro xs hxs y hy j hj hjc
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    have hc : j < cntOf x.request := by rw [← hr.request]; exact hjc
    rw [hnow, hr.request]
    have := h.countedGe xs (hq ▸ hxs) x hx j hj hc
    simp only [hr.udp_sends]; exact this
  · intro xs hxs y hy hreq
    obtain ⟨x, hx, hr⟩ := hto y (hlive ▸ hy)
    rw [hr.request] at hreq ⊢
    exact h.optOk xs (hq ▸ hxs) x hx hreq
  · intro xs hxs hh why hm
    rw [hcfg, hnow]; exact h.fails xs (hq ▸ hxs) hh why hm
  · unfold connsOf; rw [hconn.1, hconn.2]; exact h.keysOk
  · intro xs hxs y hy j hj hjc
    rw [hqt]
    rcases hto2 y hy with ⟨x, hx, hyx⟩ | hy'
    · rw [hyx] at hjc ⊢
      obtain ⟨hs, hk⟩ := hp x hx
      have hc : j < cntOf x.request := by rw [← hs.1]; exact hjc
      have := h.tcpGe xs (hq ▸ hxs) x (List.mem_of_getElem? hx) j hj hc
      rw [show serverOf p'.request j hj = serverOf x.request j hj by unfold serverOf; rw [hs.1], hs.1]
      simp only [hk.2]; exact this
    · exact h.tcpGe xs (hq ▸ hxs) y hy' j hj hjc

end DnsResolverLog
