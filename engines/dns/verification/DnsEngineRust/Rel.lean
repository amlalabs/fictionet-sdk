import DnsEngineRust.Views

/-! # The engine state as a spec state

`Rel cfg st s`: the translated engine `st` stands for the spec state `s`
under the spec configuration `cfg`. Every field of `s` is read from `st`;
the output queue through core's `QueueProofs.Holds`. The engine keeps no
zones, held questions, RTT samples or aliases yet, so those fields are
empty. -/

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

/-- A queued query is the spec's `queryMessage` of its transmission; the
message does not depend on the send time. -/
def outView : Output → DnsEngine.Output
  | .Query r id q opt =>
    .query (routeView r) (DnsEngine.queryMessage ⟨routeView r, fin16 id, questionView q, optView opt, 0⟩)
  | .Connect l r => .connect (epView l) (epView r)
  | .Close k => .close k.val
  | .Failed h w => .result h.val (.failed (failureView w))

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

def pendView (p : Pending S A) : DnsEngine.Pending :=
  let r := lookupView p.request
  let cur : Dns.Question := { r.question with qname := nameView p.current }
  { request := r, current := cur,
    attempts := (p.attempts.val.take p.attempt_count.val).map (attemptView cur),
    removed := removedView r.servers p.removed.val,
    round := (p.round.val.take p.round_count.val).map (serverAt r.servers),
    sentTo := (p.sent.val.take p.sent_count.val).map (sentView r.servers),
    next := p.next.val, remaining := p.remaining.val, tcp := p.tcp, edns := p.edns,
    udpSize := fin16 p.udp_size, middleSizeTried := p.middle_size_tried,
    preferred := p.preferred.map (serverAt r.servers) }

def drawView (d : U16 × U16) : Fin (2^16) × Fin (2^16) := (fin16 d.1, fin16 d.2)

/-- The engine's configuration fields are the spec configuration's. -/
structure Agrees (c : Config P X) (cfg : DnsEngine.Config) : Prop where
  work : c.work_limit.val = cfg.workLimit
  retained : c.max_retained.val = cfg.maxRetained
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

/-- The shape every live lookup row keeps: its servers are distinct, the
round and the send log name its servers by index, a round names each at
most once, the log holds at most `workLimit` sends less the work left,
every transmission was a send, and no server was removed or preferred
(no input handled yet does either). -/
structure RowOk (cfg : DnsEngine.Config) (p : Pending S A) : Prop where
  servers : (lookupView p.request).servers.Nodup
  attempts : p.attempt_count.val ≤ p.sent_count.val
  work : p.sent_count.val + p.remaining.val ≤ cfg.workLimit
  roundCount : p.round_count.val ≤ S.val
  roundIndex : ∀ x ∈ p.round.val.take p.round_count.val, x.val < (lookupView p.request).servers.length
  roundNodup : (p.round.val.take p.round_count.val).Nodup
  sentIndex : ∀ x ∈ p.sent.val.take p.sent_count.val, x.server.val < (lookupView p.request).servers.length
  preferred : p.preferred = none
  removed : p.removed.val = 0

/-- The milliseconds the clock stays below (`CLOCK_LIMIT`). -/
abbrev clockLimit : Nat := 2^63

structure Rel (cfg : DnsEngine.Config) (st : Dns L S A C Q P X) (s : DnsEngine.State) : Prop where
  agrees : Agrees st.config cfg
  capL : cfg.maxRetained ≤ L.val
  capC : cfg.maxRetained ≤ C.val
  capQ : cfg.maxRetained ≤ Q.val
  capA : cfg.workLimit ≤ A.val
  capS : S.val ≤ 64
  ports : L.val * A.val + cfg.excludedPorts.length < 64512
  clock : st.now.val < clockLimit
  now : s.now = st.now.val
  zones : s.zones = []
  asked : s.asked = []
  rtts : s.rtts = []
  nextHandle : s.nextHandle = 0
  idle : s.serverIdleOverride = st.server_idle.map (fun x => x.val)
  draws : s.draws = (st.draw.map drawView).toList
  lookupCount : st.lookup_count.val ≤ L.val
  lookups : s.lookups = (st.lookups.val.take st.lookup_count.val).map pendView
  rows : ∀ p ∈ st.lookups.val.take st.lookup_count.val, RowOk cfg p
  handles : (s.lookups.map (·.request.handle)).Nodup
  credits : st.client_credits.val = DnsEngine.clientCredits s.lookups
  connectionCount : st.connection_count.val ≤ C.val
  connections : s.connections = (st.connections.val.take st.connection_count.val).map connView
  openingCount : st.opening_count.val ≤ C.val
  opening : s.opening = (st.opening.val.take st.opening_count.val).map openView
  output : ∃ xs, QueueProofs.Holds st.output xs ∧ s.output = xs.map outView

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

/-- The bound inside an `attemptsBound`: every transmission row a live
lookup holds is in its table. -/
theorem RowOk.attemptsBound {cfg : DnsEngine.Config} {p : Pending S A} (h : RowOk cfg p)
    (capA : cfg.workLimit ≤ A.val) : p.attempt_count.val ≤ A.val := by
  have := h.attempts; have := h.work; omega

theorem Rel.attemptsBound {cfg : DnsEngine.Config} {st : Dns L S A C Q P X} {s : DnsEngine.State}
    (h : Rel cfg st s) : ∀ p ∈ st.lookups.val.take st.lookup_count.val, p.attempt_count.val ≤ A.val :=
  fun p hp => (h.rows p hp).attemptsBound h.capA

/-! ## Facts the steps share -/

theorem take_length_le {α : Type} {n : Usize} (v : Array α n) (k : Nat) (h : k ≤ n.val) :
    (v.val.take k).length = k := by
  simp [array_length]; omega

/-- The retained credit the engine counts is the spec's `retainedCredits`. -/
theorem retained_eq {cfg : DnsEngine.Config} {st : Dns L S A C Q P X} {s : DnsEngine.State}
    (h : Rel cfg st s) (xs : List Output) (hx : QueueProofs.Holds st.output xs) :
    DnsEngine.retainedCredits s =
      xs.length + st.connection_count.val + st.opening_count.val + st.client_credits.val := by
  obtain ⟨ys, hy, hs⟩ := h.output
  have := QueueProofs.holds_unique st.output xs ys hx hy
  subst this
  unfold DnsEngine.retainedCredits
  rw [hs, h.asked, h.connections, h.opening, h.credits, h.lookups]
  simp only [List.length_map, List.length_nil, take_length_le _ _ h.connectionCount,
    take_length_le _ _ h.openingCount]
  omega

end DnsEngineRust
