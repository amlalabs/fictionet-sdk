import DnsEngineRust.Views
import DnsEngineRust.Slots

/-! # The engine state as a spec state

`Rel cfg st s`: the translated engine `st` stands for the spec state `s`
under the spec configuration `cfg`. The clock, the lookups (through their
stable slots), the RTT cache, the entropy draw, the connections, the
pending opens, the idle override and the output queue are read from `st`;
the queue through core's `QueueProofs.Holds`, with each queued query's
question read from the lookup in its slot. The server side (zones, held
questions and their handle counter) and a lookup's alias chain have no
Rust state yet: those fields are the spec's empty values. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q P X : Usize}

def routeView : Route → DnsEngine.Route
  | .Udp l r => .udp (epView l) (epView r)
  | .Tcp k => .tcp k.val

def connView (c : Connection) : DnsEngine.Connection :=
  { key := c.key.val, localEndpoint := epView c.local, remote := epView c.remote,
    client := c.client, activity := c.activity.val }

def openView (o : Open) : Dns.Endpoint × Dns.Endpoint × Nat :=
  (epView o.local, epView o.remote, o.deadline.val)

def rttView (r : Rtt) : Dns.Endpoint × Dns.Endpoint × Nat :=
  (epView r.local, epView r.remote, r.value.val)

def failureView : Failure → DnsEngine.Failure
  | .BadRequest => .badRequest
  | .Timeout => .timeout
  | .Exhausted => .exhausted
  | .NoServers => .noServers
  | .AliasLoop => .aliasLoop
  | .Truncated => .truncated
  | .EdnsUnavailable => .ednsUnavailable
  | .NoData => .noData
  | .NameError => .nameError
  | .Busy => .busy

def questionView (q : Question) : Dns.Question := ⟨nameView q.name, fin16 q.qtype, fin16 q.qclass⟩

def optView (o : Option U16) : Option Dns.Opt := o.map fun s => ⟨fin16 s, 0, 0, false, 0, []⟩

def ednsView : EdnsMode → DnsEngine.EdnsMode
  | .Off => .off
  | .Optional => .optional
  | .Required => .required

def lookupView (l : Lookup S) : DnsEngine.Lookup :=
  { handle := l.handle.val, question := questionView l.question,
    servers := (l.servers.val.take l.server_count.val).map epView,
    deadline := l.deadline.val, tcpFirst := l.tcp_first, edns := ednsView l.edns }

def attemptView (q : Dns.Question) (a : Attempt) : DnsEngine.Attempt :=
  ⟨routeView a.route, fin16 a.id, q, optView a.opt, a.sent.val⟩

def serverAt (servers : List Dns.Endpoint) (i : U8) : Dns.Endpoint := servers.getD i.val ⟨[], 0⟩

def sentView (servers : List Dns.Endpoint) (x : Sent) : Dns.Endpoint × Bool :=
  (serverAt servers x.server, x.tcp)

def removedView (servers : List Dns.Endpoint) (mask : Nat) : List Dns.Endpoint :=
  ((List.range servers.length).zip servers).filterMap fun (i, e) =>
    if mask.testBit i then some e else none

/-- The lookup's current question: its request's type and class with the
name it is chasing (what `Dns::question` returns for its slot). -/
def currentView (p : Pending S A) : Dns.Question :=
  { questionView p.request.question with qname := nameView p.current }

def pendView (p : Pending S A) : DnsEngine.Pending :=
  let r := lookupView p.request
  let cur := currentView p
  { request := r, current := cur,
    attempts := (p.attempts.val.take p.attempt_count.val).map (attemptView cur),
    removed := removedView r.servers p.removed.val,
    round := (p.round.val.take p.round_count.val).map (serverAt r.servers),
    sentTo := (p.sent.val.take p.sent_count.val).map (sentView r.servers),
    next := p.next.val, remaining := p.remaining.val, tcp := p.tcp, edns := p.edns,
    udpSize := fin16 p.udp_size, middleSizeTried := p.middle_size_tried,
    preferred := p.preferred.map (serverAt r.servers) }

/-- The question of the lookup in slot `slot` (`Dns::question`). -/
def slotQuestion (rows : Array (Pending S A) L) (slot : U16) : Dns.Question :=
  match rows.val[slot.val]? with
  | some p => currentView p
  | none => ⟨[], 0, 0⟩

/-- A queued query is the spec's `queryMessage` of its transmission, whose
question is the current question of the lookup in its slot; the message
does not depend on the send time. -/
def outView (rows : Array (Pending S A) L) : Queued → DnsEngine.Output
  | .Query r id slot opt =>
    .query (routeView r)
      (DnsEngine.queryMessage ⟨routeView r, fin16 id, slotQuestion rows slot, optView opt, 0⟩)
  | .Connect l r => .connect (epView l) (epView r)
  | .Close k => .close k.val
  | .Failed h w => .result h.val (.failed (failureView w))

/-- An output `Dns::step` returns, read on its own: a query carries its
question, so nothing is read from the engine. -/
def emitView : Output → DnsEngine.Output
  | .Query r id q opt =>
    .query (routeView r)
      (DnsEngine.queryMessage ⟨routeView r, fin16 id, questionView q, optView opt, 0⟩)
  | .Connect l r => .connect (epView l) (epView r)
  | .Close k => .close k.val
  | .Failed h w => .result h.val (.failed (failureView w))

/-- The (route, ID) of each transmission. -/
def attemptKey (a : DnsEngine.Attempt) : DnsEngine.Route × Fin (2^16) := (a.route, a.id)

/-- The (route, ID) of every transmission of every lookup, in order. -/
def attemptKeys (ps : List DnsEngine.Pending) : List (DnsEngine.Route × Fin (2^16)) :=
  ps.flatMap fun p => p.attempts.map attemptKey

/-- A queued query names a live lookup's slot, and that lookup holds a
transmission with the query's route and ID: the query is the message of
one of its in-flight transmissions. -/
def QueryLive (sl : slots.Slots (Pending S A) L) : Queued → Prop
  | .Query r id slot _ => slot ∈ liveSlots sl ∧ ∃ p, sl.rows.val[slot.val]? = some p ∧
      (routeView r, fin16 id) ∈ (pendView p).attempts.map attemptKey
  | _ => True

def drawView (d : U16 × U16) : Fin (2^16) × Fin (2^16) := (fin16 d.1, fin16 d.2)

/-- The engine's configuration fields are the spec configuration's. -/
structure Agrees (c : Config P X) (cfg : DnsEngine.Config) : Prop where
  work : c.work_limit.val = cfg.workLimit
  retained : c.max_retained.val = cfg.maxRetained
  lookups : c.max_lookups.val = cfg.maxLookups
  udp : c.udp_receive.val = cfg.udpReceive.val
  udpMinimum : c.udp_minimum.val = cfg.udpMinimum
  noHistory : c.no_history.val = cfg.noHistory
  retry : c.retry_limit.val = cfg.retryLimit
  tcpWait : c.tcp_wait.val = cfg.tcpWait
  serverIdle : c.server_idle.val = cfg.serverIdle
  sourceCount : c.source_count.val ≤ P.val
  sources : cfg.sources = (c.sources.val.take c.source_count.val).map epView
  excludedCount : c.excluded_count.val ≤ X.val
  excluded : cfg.excludedPorts = (c.excluded.val.take c.excluded_count.val).map fin16

/-- The sends to server `i` over TCP (`tcp`) or UDP in a send log. -/
def sendsTo (log : List Sent) (i : Nat) (tcp : Bool) : Nat :=
  (log.filter fun x => decide (x.server.val = i) && x.tcp == tcp).length

/-- The shape every live lookup row keeps: its servers are distinct, the
round and the send log name its servers by index, a round names each at
most once, the log holds at most `workLimit` sends less the work left,
every transmission was a send, and the per-server send counters are the
log's counts. -/
structure RowOk (cfg : DnsEngine.Config) (p : Pending S A) : Prop where
  servers : (lookupView p.request).servers.Nodup
  attempts : p.attempt_count.val ≤ p.sent_count.val
  work : p.sent_count.val + p.remaining.val ≤ cfg.workLimit
  roundCount : p.round_count.val ≤ S.val
  roundIndex : ∀ x ∈ p.round.val.take p.round_count.val, x.val < (lookupView p.request).servers.length
  roundNodup : (p.round.val.take p.round_count.val).Nodup
  sentIndex : ∀ x ∈ p.sent.val.take p.sent_count.val, x.server.val < (lookupView p.request).servers.length
  udpSends : ∀ i < S.val, (p.udp_sends.val.getD i 0#u32).val =
    sendsTo (p.sent.val.take p.sent_count.val) i false
  tcpSends : ∀ i < S.val, (p.tcp_sends.val.getD i 0#u32).val =
    sendsTo (p.sent.val.take p.sent_count.val) i true
  /-- A preferred server (the one a truncated reply came from) is one of
  the lookup's servers. -/
  preferredIndex : ∀ j, p.preferred = some j → j.val < (lookupView p.request).servers.length

/-- The milliseconds the clock stays below (`CLOCK_LIMIT`). -/
abbrev clockLimit : Nat := 2^62

structure Rel (cfg : DnsEngine.Config) (st : Dns L S A C Q P X) (s : DnsEngine.State) : Prop where
  agrees : Agrees st.config cfg
  capL : cfg.maxLookups ≤ L.val
  capC : cfg.maxRetained ≤ C.val
  capQ : cfg.maxRetained ≤ Q.val
  capA : cfg.workLimit ≤ A.val
  capS : S.val ≤ 64
  ports : cfg.maxLookups * cfg.workLimit + cfg.excludedPorts.length < 64512
  clock : st.now.val < clockLimit
  /-- The TCP wait is below the clock limit (`Dns::new` refuses a longer
  one), so an open's deadline and a TCP send's retry time fit a `u64`. -/
  tcpWait : st.config.tcp_wait.val < clockLimit
  now : s.now = st.now.val
  zones : s.zones = []
  asked : s.asked = []
  nextHandle : s.nextHandle = 0
  rttsOk : SlotsOk st.rtts
  rtts : s.rtts = (live st.rtts).map rttView
  /-- Every remembered RTT is below the clock limit, so the retry delay
  `p + (p + 1) / 2` of `Config::udp_delay` does not overflow. -/
  rttValues : ∀ r ∈ live st.rtts, r.value.val < clockLimit
  idle : s.serverIdleOverride = st.server_idle.map (fun x => x.val)
  draws : s.draws = (st.draw.map drawView).toList
  lookupsOk : SlotsOk st.lookups
  lookups : s.lookups = (live st.lookups).map pendView
  /-- At most `maxLookups` lookups are outstanding (the spec's `LookupRoom`;
  `reachable_lookups`). With `ports`, a UDP send always finds a free port. -/
  lookupCount : s.lookups.length ≤ cfg.maxLookups
  rows : ∀ p ∈ live st.lookups, RowOk cfg p
  handles : (s.lookups.map (·.request.handle)).Nodup
  credits : st.client_credits.val = DnsEngine.clientCredits s.lookups
  connectionCount : st.connection_count.val ≤ C.val
  connections : s.connections = (st.connections.val.take st.connection_count.val).map connView
  openingCount : st.opening_count.val ≤ C.val
  opening : s.opening = (st.opening.val.take st.opening_count.val).map openView
  output : ∃ xs, QueueProofs.Holds st.output xs ∧ s.output = xs.map (outView st.lookups.rows) ∧
    ∀ o ∈ xs, QueryLive st.lookups o
  /-- Every in-flight transmission has its own (route, ID) (`FreshAttempt`).
  With the queries' attempts, a lookup's queued queries are exactly the
  queries `clearQueries` drops for it. -/
  keys : (attemptKeys s.lookups).Nodup

def inputView : Input S → DnsEngine.Input
  | .Lookup l => .lookup (lookupView l)
  | .PartialRead k => .partialRead k.val
  | .Established c => .established (connView c)
  | .Closed k => .closed k.val
  | .ConnectFailed l r => .connectFailed (epView l) (epView r)
  | .AbortConnection k => .abortConnection k.val
  | .ServerIdlePolicy ms => .serverIdlePolicy ms.val
  | .Entropy id port => .entropy (fin16 id) (fin16 port)
  | .Drain => .drain
  | .Tick elapsed => .tick elapsed.val
  | .ReduceUdp handle size => .reduceUdp handle.val (fin16 size)

/-- The bound inside an `attemptsBound`: every transmission row a live
lookup holds is in its table. -/
theorem RowOk.attemptsBound {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p)
    (capA : cfg.workLimit ≤ A.val) : p.attempt_count.val ≤ A.val := by
  have := h.attempts; have := h.work; omega

theorem Rel.attemptsBound {cfg : DnsEngine.Config} {st : Dns L S A C Q P X} {s : DnsEngine.State}
    (h : Rel cfg st s) : ∀ p ∈ live st.lookups, p.attempt_count.val ≤ A.val :=
  fun p hp => (h.rows p hp).attemptsBound h.capA

/-! ## Facts the steps share -/

theorem take_length_le {α : Type} {n : Usize} (v : Array α n) (k : Nat) (h : k ≤ n.val) :
    (v.val.take k).length = k := by
  simp [array_length]; omega

/-- The live lookups are the spec's. -/
theorem Rel.lookups_length {cfg : DnsEngine.Config} {st : Dns L S A C Q P X} {s : DnsEngine.State}
    (h : Rel cfg st s) : st.lookups.count.val = s.lookups.length := by
  rw [h.lookups, List.length_map, h.lookupsOk.live_length]

/-- Queued outputs read the same through rows that agree on every live
slot. -/
theorem outView_congr {sl : slots.Slots (Pending S A) L} {rows : Array (Pending S A) L}
    (same : ∀ i ∈ liveSlots sl, (rows.val[i.val]?).map currentView =
      (sl.rows.val[i.val]?).map currentView)
    (xs : List Queued) (live : ∀ o ∈ xs, QueryLive sl o) :
    xs.map (outView rows) = xs.map (outView sl.rows) := by
  apply List.map_congr_left
  intro o ho
  cases o with
  | Query r id slot opt =>
    have hs := same slot (live _ ho).1
    simp only [outView, slotQuestion]
    cases h1 : rows.val[slot.val]? <;> cases h2 : sl.rows.val[slot.val]? <;>
      simp_all
  | Connect l r => rfl
  | Close k => rfl
  | Failed h w => rfl

/-- The retained credit the engine counts is the spec's `retainedCredits`. -/
theorem retained_eq {cfg : DnsEngine.Config} {st : Dns L S A C Q P X} {s : DnsEngine.State}
    (h : Rel cfg st s) (xs : List Queued) (hx : QueueProofs.Holds st.output xs) :
    DnsEngine.retainedCredits s =
      xs.length + st.connection_count.val + st.opening_count.val + st.client_credits.val := by
  obtain ⟨ys, hy, hs, _⟩ := h.output
  have := QueueProofs.holds_unique st.output xs ys hx hy
  subst this
  unfold DnsEngine.retainedCredits
  rw [hs, h.asked, h.connections, h.opening, h.credits]
  simp only [List.length_map, List.length_nil, take_length_le _ _ h.connectionCount,
    take_length_le _ _ h.openingCount]
  omega

end DnsEngineRust
