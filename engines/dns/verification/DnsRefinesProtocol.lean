import DnsMemory
import DnsQueryExists
import DnsResponseQueue

/-!
The DNS engine spec refines the DNS protocol spec (one direction):
everything the engine does on the wire is something the protocol spec
allows.

* Queries (`reachable_query_allowed`, `send_mayIssue`, `send_server`): every
  emitted query meets `Dns.QuerySenderRules` and has a wire form `QueryWire`
  allows; a new query on a TCP connection reuses no in-flight ID
  (`Dns.MayIssueOnConnection`, RFC 7766 section 6.2.1); it goes to a server
  the caller configured (`Dns.QueryAddressing` when that is port 53).
* Replies (`reachable_reply_step`): a received message the engine acts on
  matches an in-flight query (`Dns.MatchOnConnection`), and the step is
  `Dns.TcpResponseStep`: that query leaves the in-flight list and none
  enters (RFC 7766 section 7). A message the engine ignores leaves the
  in-flight list as it was, and every in-flight query it matches by ID and
  question has a stated reason (`Ignorable`).
* Truncated replies (`classify_tc`): `Dns.TcReplyHandling` (RFC 2181
  section 9).
* Responses (`reachable_response_allowed`, `receive_reply_route`,
  `serverRoute_reply`, `reachable_wire_session`, `response_transportOk`): every emitted
  response has a wire form `ResponseWire` allows (`Dns.Truncation` or
  `Dns.FormErrReply`), goes out as `Dns.UdpReplyAddressing` says or on the
  query's own connection, and only while that connection is open
  (`Dns.ResponseTransportOk`, RFC 7766 sections 5 and 6.2.4).
* An incomplete read closes nothing (`partialRead_keeps`,
  `Dns.TcpCloseAllowed`, RFC 7766 section 8).
-/

namespace DnsEngine.Interface

open Dns (Message)

private theorem ifPos {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

private theorem ifNeg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

/-! ## In-flight queries -/

/-- The queries in flight on a route: every retained attempt sent on it
(a TCP connection, or a UDP endpoint pair). -/
def inFlight (s : State) (route : Route) : List Message :=
  ((s.lookups.flatMap (·.attempts)).filter (fun a => a.route == route)).map queryMessage

theorem mem_inFlight {s : State} {route : Route} {x : Message} :
    x ∈ inFlight s route ↔
      ∃ p ∈ s.lookups, ∃ a ∈ p.attempts, a.route = route ∧ x = queryMessage a := by
  simp only [inFlight, List.mem_map, List.mem_filter, List.mem_flatMap, beq_iff_eq]
  constructor
  · rintro ⟨a, ⟨⟨p, hp, ha⟩, hr⟩, rfl⟩
    exact ⟨p, hp, a, ha, hr, rfl⟩
  · rintro ⟨p, hp, a, ha, hr, rfl⟩
    exact ⟨a, ⟨⟨p, hp, ha⟩, hr⟩, rfl⟩

theorem inFlight_congr {s t : State} (h : t.lookups = s.lookups) (route : Route) :
    inFlight t route = inFlight s route := by
  simp only [inFlight, h]

/-- RFC 7766 section 6.2.1 and RFC 5452 section 9.2: two retained attempts
on the same route with the same ID are one attempt of one lookup. -/
def IdsFresh (ls : List Pending) : Prop :=
  ∀ p ∈ ls, ∀ q ∈ ls, ∀ a ∈ p.attempts, ∀ b ∈ q.attempts,
    a.route = b.route → a.id = b.id → p.request.handle = q.request.handle ∧ a = b

/-- Every attempt in `lt` is an attempt of the lookup with the same handle
in `ls`: no attempt was added. -/
def AttemptsFrom (ls lt : List Pending) : Prop :=
  ∀ q ∈ lt, ∀ b ∈ q.attempts, ∃ q' ∈ ls, q'.request.handle = q.request.handle ∧ b ∈ q'.attempts

theorem AttemptsFrom.refl (ls : List Pending) : AttemptsFrom ls ls :=
  fun q hq _ hb => ⟨q, hq, rfl, hb⟩

theorem AttemptsFrom.trans {l1 l2 l3 : List Pending} (h12 : AttemptsFrom l1 l2)
    (h23 : AttemptsFrom l2 l3) : AttemptsFrom l1 l3 := by
  intro q hq b hb
  obtain ⟨q2, hq2, hh2, hb2⟩ := h23 q hq b hb
  obtain ⟨q1, hq1, hh1, hb1⟩ := h12 q2 hq2 b hb2
  exact ⟨q1, hq1, hh1.trans hh2, hb1⟩

theorem IdsFresh.sub {ls lt : List Pending} (h : IdsFresh ls) (hf : AttemptsFrom ls lt) :
    IdsFresh lt := by
  intro p hp q hq a ha b hb hr hid
  obtain ⟨p', hp', hhp, ha'⟩ := hf p hp a ha
  obtain ⟨q', hq', hhq, hb'⟩ := hf q hq b hb
  obtain ⟨hh, hab⟩ := h p' hp' q' hq' a ha' b hb' hr hid
  exact ⟨hhp.symm.trans (hh.trans hhq), hab⟩

theorem attemptsFrom_filter (ls : List Pending) (f : Pending → Bool) :
    AttemptsFrom ls (ls.filter f) :=
  fun q hq _ hb => ⟨q, (List.mem_filter.mp hq).1, rfl, hb⟩

theorem attemptsFrom_map (ls : List Pending) (g : Pending → Pending)
    (h : ∀ x ∈ ls, ∀ b ∈ (g x).attempts,
      ∃ q' ∈ ls, q'.request.handle = (g x).request.handle ∧ b ∈ q'.attempts) :
    AttemptsFrom ls (ls.map g) := by
  intro q hq b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact h x hx b hb

theorem attemptsFrom_replace {ls : List Pending} {p : Pending} (hp : p ∈ ls) (y : Pending)
    (hy : y.request.handle = p.request.handle) (hsub : ∀ b ∈ y.attempts, b ∈ p.attempts) :
    AttemptsFrom ls (ls.map fun x => if x.request.handle = p.request.handle then y else x) := by
  apply attemptsFrom_map
  intro x hx b hb
  split at hb
  · rw [ifPos (by assumption)]
    exact ⟨p, hp, hy.symm, hsub b hb⟩
  · rw [ifNeg (by assumption)]
    exact ⟨x, hx, rfl, hb⟩

theorem attemptsFrom_append (ls : List Pending) (y : Pending) (hy : y.attempts = []) :
    AttemptsFrom ls (ls ++ [y]) := by
  intro q hq b hb
  rcases List.mem_append.mp hq with hq | hq
  · exact ⟨q, hq, rfl, hb⟩
  · rw [List.mem_singleton.mp hq, hy] at hb
    cases hb

/-- The lookup with handle `h` keeps no attempt with this route and ID. -/
def Gone (lt : List Pending) (h : Nat) (route : Route) (id : Fin (2^16)) : Prop :=
  ∀ p ∈ lt, p.request.handle = h → ∀ b ∈ p.attempts, ¬ (b.route = route ∧ b.id = id)

theorem gone_filter (ls : List Pending) (h : Nat) (route : Route) (id : Fin (2^16)) :
    Gone (ls.filter fun x => x.request.handle != h) h route id := by
  intro p hp hh
  have := (List.mem_filter.mp hp).2
  simp [hh] at this

theorem gone_replace (ls : List Pending) (p y : Pending) (hy : y.attempts = [])
    (route : Route) (id : Fin (2^16)) :
    Gone (ls.map fun x => if x.request.handle = p.request.handle then y else x)
      p.request.handle route id := by
  intro q hq hh b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
  split at hb
  · rw [hy] at hb
    cases hb
  · rename_i hne
    rw [ifNeg hne] at hh
    exact absurd hh hne

theorem gone_consume (s : State) (p : Pending) (route : Route) (m : Message) :
    Gone (consumeAttempt s p route m).lookups p.request.handle route m.header.id := by
  intro q hq hh b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
  split at hb
  · have := (List.mem_filter.mp hb).2
    intro hc
    simp [hc.1, hc.2] at this
  · rename_i hne
    rw [ifNeg hne] at hh
    exact absurd hh hne

theorem recordRtt_lookups' (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).lookups = s.lookups := by
  unfold recordRtt
  split <;> try rfl
  split <;> rfl

theorem touch_lookups (s : State) (r : Route) : (touch s r).lookups = s.lookups := by
  cases r <;> rfl

theorem attemptsFrom_recordRtt (s : State) (p : Pending) (r : Route) :
    AttemptsFrom s.lookups (recordRtt s p r).lookups := by
  rw [recordRtt_lookups']
  exact AttemptsFrom.refl _

theorem attemptsFrom_finish (s : State) (p : Pending) (r : Result) :
    AttemptsFrom s.lookups (finish s p r).lookups :=
  attemptsFrom_filter _ _

theorem attemptsFrom_removeServer {s : State} {p : Pending} (hp : p ∈ s.lookups)
    (e : Dns.Endpoint) (immediate : Bool) :
    AttemptsFrom s.lookups (removeServer s p e immediate).lookups := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact attemptsFrom_finish s p _
  · simp only [removeServer, he]
    exact attemptsFrom_replace hp _ rfl (fun _ hb => hb)

theorem attemptsFrom_consume (s : State) (p : Pending) (route : Route) (m : Message) :
    AttemptsFrom s.lookups (consumeAttempt s p route m).lookups := by
  apply attemptsFrom_map
  intro x hx b hb
  split at hb
  · rw [ifPos (by assumption)]
    exact ⟨x, hx, rfl, (List.mem_filter.mp hb).1⟩
  · rw [ifNeg (by assumption)]
    exact ⟨x, hx, rfl, hb⟩

theorem attemptsFrom_lose (s : State) (key : Nat) :
    AttemptsFrom s.lookups (loseConnection s key).lookups := by
  apply attemptsFrom_map
  intro x hx b hb
  split at hb
  · rw [ifPos (by assumption)]
    exact ⟨x, hx, rfl, (List.mem_filter.mp hb).1⟩
  · rw [ifNeg (by assumption)]
    exact ⟨x, hx, rfl, hb⟩

/-- A send adds one attempt whose ID is new on its route (`FreshAttempt`). -/
theorem idsFresh_send {ls : List Pending} (h : IdsFresh ls) {p : Pending} (hp : p ∈ ls)
    (a : Attempt) (y : Pending) (hy : y.request.handle = p.request.handle)
    (hatt : y.attempts = p.attempts ++ [a])
    (hfresh : ∀ other ∈ ls, ∀ old ∈ other.attempts, a.route = old.route → a.id ≠ old.id) :
    IdsFresh (ls.map fun x => if x.request.handle = p.request.handle then y else x) := by
  have key : ∀ x ∈ ls, ∀ c ∈ (if x.request.handle = p.request.handle then y else x).attempts,
      (∃ x0 ∈ ls, x0.request.handle =
          (if x.request.handle = p.request.handle then y else x).request.handle ∧
          c ∈ x0.attempts) ∨
        (c = a ∧ (if x.request.handle = p.request.handle then y else x).request.handle =
          p.request.handle) := by
    intro x hx c hc
    by_cases hh : x.request.handle = p.request.handle
    · rw [ifPos hh] at hc ⊢
      rw [hatt] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl ⟨p, hp, hy.symm, hc⟩
      · exact Or.inr ⟨List.mem_singleton.mp hc, hy⟩
    · rw [ifNeg hh] at hc ⊢
      exact Or.inl ⟨x, hx, rfl, hc⟩
  intro P hP Q hQ c hc d hd hr hid
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hP
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hQ
  rcases key x hx c hc with ⟨x0, hx0, hh0, hc0⟩ | ⟨rfl, hhc⟩
  · rcases key x' hx' d hd with ⟨x1, hx1, hh1, hd1⟩ | ⟨rfl, hhd⟩
    · obtain ⟨hh, hcd⟩ := h x0 hx0 x1 hx1 c hc0 d hd1 hr hid
      exact ⟨hh0.symm.trans (hh.trans hh1), hcd⟩
    · exact absurd hid.symm (hfresh x0 hx0 c hc0 hr.symm)
  · rcases key x' hx' d hd with ⟨x1, hx1, hh1, hd1⟩ | ⟨rfl, hhd⟩
    · exact absurd hid (hfresh x1 hx1 d hd1 hr)
    · exact ⟨hhc.trans hhd.symm, rfl⟩

theorem receive_idsFresh {cfg : Config} {r : Route} {m : Message} {size : Nat} {s t : State}
    (h : Receive cfg r m size s t) (hs : IdsFresh s.lookups) : IdsFresh t.lookups := by
  cases h with
  | finish p res hm =>
    exact (recordRtt_lookups' s p r ▸ hs : IdsFresh (recordRtt s p r).lookups).sub
      (attemptsFrom_finish _ p res)
  | canonical p n seen rs hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact (recordRtt_lookups' s p r ▸ hs : IdsFresh (recordRtt s p r).lookups).sub
      (attemptsFrom_replace hp _ rfl (fun _ hb => by cases hb))
  | truncated p e hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact (recordRtt_lookups' s p r ▸ hs : IdsFresh (recordRtt s p r).lookups).sub
      (attemptsFrom_replace hp _ rfl (fun _ hb => by cases hb))
  | serverFault p e imm hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact (recordRtt_lookups' s p r ▸ hs : IdsFresh (recordRtt s p r).lookups).sub
      ((attemptsFrom_removeServer hp e imm).trans (attemptsFrom_consume _ p r m))
  | ednsFallback p hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact (recordRtt_lookups' s p r ▸ hs : IdsFresh (recordRtt s p r).lookups).sub
      (attemptsFrom_replace hp _ rfl (fun _ hb => by cases hb))
  | ednsFail p hm =>
    exact (recordRtt_lookups' s p r ▸ hs : IdsFresh (recordRtt s p r).lookups).sub
      (attemptsFrom_finish _ p _)
  | _ => exact hs

theorem serviceOne_idsFresh {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : IdsFresh s.lookups) : IdsFresh t.lookups := by
  cases h with
  | send e a delay hsend =>
    show IdsFresh (touch _ a.route).lookups
    rw [touch_lookups]
    exact idsFresh_send hs hsend.1.1 a _ rfl rfl hsend.1.2.2.2.2.2.2.2.2.1.1
  | «open» l e hp =>
    refine hs.sub (attemptsFrom_map _ _ ?_)
    intro x hx b hb
    split at hb
    · rw [ifPos (by assumption)]
      exact ⟨x, hx, rfl, hb⟩
    · rw [ifNeg (by assumption)]
      exact ⟨x, hx, rfl, hb⟩
  | exhaustedServers => exact hs.sub (attemptsFrom_finish s p _)
  | resourceFailure => exact hs.sub (attemptsFrom_finish s p _)
  | busyConnection => exact hs.sub (attemptsFrom_finish s p _)
  | _ => exact hs

theorem service_idsFresh {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : IdsFresh s.lookups) : IdsFresh t.lookups := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h1 _ ih => exact ih (serviceOne_idsFresh h1 hs)

theorem advance_idsFresh (cfg : Config) (s : State) (elapsed : Nat) (hs : IdsFresh s.lookups) :
    IdsFresh (advance cfg s elapsed).lookups :=
  foldl_inv (fun t : State => IdsFresh t.lookups)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun b p h => h.sub (attemptsFrom_finish b p _)) _ _ hs

theorem closeIdle_idsFresh (cfg : Config) (s : State) (hs : IdsFresh s.lookups) :
    IdsFresh (closeIdle cfg s).lookups :=
  foldl_inv (fun t : State => IdsFresh t.lookups)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun b c h => h.sub (attemptsFrom_lose b c.key)) _ _ hs

theorem answerAll_idsFresh {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : IdsFresh s.lookups) : IdsFresh t.lookups := by
  induction h with
  | done => exact hs
  | answer s _ a _ _ _ _ ih =>
    apply ih
    rw [touch_lookups]
    exact hs

theorem transition_idsFresh {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : IdsFresh s.lookups) : IdsFresh t.lookups := by
  cases h with
  | lookup l => exact hs.sub (attemptsFrom_append _ _ rfl)
  | receive _ r _ _ _ hr => exact receive_idsFresh hr (by rw [touch_lookups]; exact hs)
  | malformed r =>
    show IdsFresh (touch s r).lookups
    rw [touch_lookups]
    exact hs
  | closed key => exact hs.sub (attemptsFrom_lose s key)
  | abortConnection key =>
    split
    · exact hs.sub (attemptsFrom_lose s key)
    · exact hs
  | answer a =>
    show IdsFresh (touch (answerQuestion cfg s a) a.route).lookups
    rw [touch_lookups]
    exact hs
  | reduceUdp p size hp => exact hs.sub (attemptsFrom_replace hp _ rfl (fun _ hb => hb))
  | tick mid final elapsed hservice hanswer =>
    exact closeIdle_idsFresh cfg final
      (answerAll_idsFresh hanswer (service_idsFresh hservice (advance_idsFresh cfg s elapsed hs)))
  | _ => exact hs

theorem reachable_idsFresh {cfg : Config} {s : State} (h : Reachable cfg s) :
    IdsFresh s.lookups := by
  induction h with
  | start => exact fun _ hp => by cases hp
  | step _ _ ht ih => exact transition_idsFresh ht ih

/-! ## Queries (RFC 1035 section 4.1.1; RFC 7766 section 6.2.1) -/

/-- RFC 7766 section 6.2.1: a query the engine sends on a route reuses the
ID of no query in flight on it. On a TCP route this is
`Dns.MayIssueOnConnection`; on UDP it is RFC 5452's collision rule. -/
theorem send_mayIssue {cfg : Config} {s : State} {p : Pending} {e : Dns.Endpoint}
    {a : Attempt} {delay : Nat} (h : SendAllowed cfg s p e a delay) :
    Dns.MayIssueOnConnection (inFlight s a.route) (queryMessage a) := by
  intro x hx
  obtain ⟨q, hq, b, hb, hr, rfl⟩ := mem_inFlight.mp hx
  exact fun hid => h.1.2.2.2.2.2.2.2.2.1.1 q hq b hb hr.symm hid.symm

/-- The server a route reaches. -/
def _root_.DnsEngine.Route.server (s : State) : Route → Option Dns.Endpoint
  | .udp _ r => some r
  | .tcp key => (s.connections.find? fun c => c.key == key).map (·.remote)

/-- RFC 1034 section 5.3.1: a query goes to a server the caller configured
for the lookup, on UDP directly and on TCP over a connection to it. -/
theorem send_server {cfg : Config} {s : State} {p : Pending} {e : Dns.Endpoint}
    {a : Attempt} {delay : Nat} (h : SendShape cfg s p e a delay) :
    e ∈ p.request.servers ∧
    match a.route with
    | .udp _ r => r = e
    | .tcp key => ∃ c ∈ s.connections, c.key = key ∧ c.remote = e := by
  obtain ⟨_, _, _, _, hnext, _, _, _, _, hroute⟩ := h
  have he : e ∈ p.request.servers :=
    (List.mem_filter.mp (List.mem_filter.mp hnext.1).1).1
  refine ⟨he, ?_⟩
  cases hr : a.route with
  | udp l r =>
    rw [hr] at hroute
    exact hroute.2.1
  | tcp key =>
    rw [hr] at hroute
    obtain ⟨_, _, c, hc, hk, _, hrem⟩ := hroute
    exact ⟨c, hc, hk, hrem⟩

/-- RFC 1035 sections 4.2.1 and 4.2.2: when the caller's servers are on port
53, every UDP query is addressed as `Dns.QueryAddressing` says. -/
theorem send_queryAddressing {cfg : Config} {s : State} {p : Pending} {e : Dns.Endpoint}
    {a : Attempt} {delay : Nat} (h : SendShape cfg s p e a delay)
    (hport : ∀ x ∈ p.request.servers, Dns.QueryAddressing x) : Dns.QueryAddressing e :=
  hport e (send_server h).1

/-- What makes every queued wire output writable. -/
structure WireReady (s : State) : Prop where
  shape : QueuedQueryShape s
  pending : PendingNamesValid s
  names : QueuedQueryNamesValid s
  responses : ResponsesWritable s
  zones : ZoneSnapshotsValid s
  standard : AskedStandard s
  questions : AskedQuestionsValid s

theorem reachable_wireReady {cfg : Config} {s : State} (h : Reachable cfg s) : WireReady s := by
  induction h with
  | start =>
    exact ⟨fun _ ho => (by cases ho), fun _ hp => (by cases hp), fun _ ho => (by cases ho),
      fun _ ho => (by cases ho), ⟨⟨by simp, List.Pairwise.nil, rfl⟩, by simp⟩,
      fun _ ha => (by cases ha), fun _ ha => (by cases ha)⟩
  | step _ hi ht ih =>
    exact ⟨transition_query_shape ht ih.shape, transition_pending_names ht hi ih.pending,
      transition_queued_query_names ht ih.pending ih.names,
      transition_responses_writable ht hi ih.responses ih.zones ih.standard ih.questions,
      transition_zoneSnapshots ht ih.zones, transition_askedStandard ht ih.standard,
      transition_askedQuestionsValid ht hi ih.questions⟩

/-- RFC 1035 section 4.1.1 and RFC 6891 section 6.1: every query the engine
emits from a reachable state meets `Dns.QuerySenderRules` and has octets the
protocol allows on its route (`QueryWire`: `Dns.Encodes` within
`Dns.UdpRequestFits` on UDP, `Dns.TcpEncodes` on TCP). -/
theorem reachable_query_allowed {cfg : Config} {s t : State} (hs : Reachable cfg s)
    {i : Input} {route : Route} {m : Message}
    (h : Transition cfg s i (some (.query route m)) t) :
    Dns.QuerySenderRules m ∧ ∃ out, QueryWire route m out := by
  have hw := reachable_wireReady hs
  have hmem := transition_emitted_query_mem h
  obtain ⟨out, hout⟩ := query_writes_exists (hw.shape _ hmem) (hw.names _ hmem)
  exact ⟨hout.1, out, hout⟩

/-! ## Responses (RFC 1035 section 4.1.1; RFC 2181 sections 4 and 9) -/

/-- Every response the engine emits from a reachable state has octets the
protocol allows: a packetization sent as `Dns.Truncation` allows for a
decoded query, or a `Dns.FormErrReply` for a malformed one (`ResponseWire`),
framed on TCP. -/
theorem reachable_response_allowed {cfg : Config} {s t : State} (hs : Reachable cfg s)
    {i : Input} {route : Route} {origin : Origin} {m : Message} {budget : Nat}
    {held : List Dns.RR}
    (h : Transition cfg s i (some (.respond route origin m budget held)) t) :
    (∃ out, Writes (.respond route origin m budget held) out) ∧ m.header.z = 0 :=
  (reachable_wireReady hs).responses _ (transition_emitted_response_mem h)

/-- The packetized message a response write sends keeps the engine's
header but TC, so its Z field is the engine's. With Z zero it meets the
server rules of RFC 4035 3.1.6 and 3.2.3 for every notion of authentic. -/
theorem responseWire_serverRules {q m : Message} {budget : Nat} {held : List Dns.RR}
    {rb : Dns.Bytes} (h : ResponseWire (.query q) m budget held rb) (hz : m.header.z = 0)
    (authentic : Dns.RR → Prop) :
    ∃ full fb sent, Packetized held m full ∧ Dns.Truncation budget q full fb sent rb ∧
      Dns.ServerResponseRules authentic q sent ∧ sent.header.z = 0 := by
  obtain ⟨full, fb, sent, hp, ht⟩ := h
  have hsz : sent.header.z = 0 := by
    have hs := congrArg Dns.Header.z ht.2.2.2.2.2.2.2.2.1.1
    have hf := congrArg Dns.Header.z hp.1
    exact hs.trans (hf.trans hz)
  exact ⟨full, fb, sent, hp, ht, ⟨ht.2.2.2.1, adResponseRule_of_z authentic hsz⟩, hsz⟩

/-- RFC 1035 4.1.1 and RFC 4035 3.1.6, 3.2.3: every response the engine
emits from a reachable state sends Z, AD and CD clear. A response to a
decoded query is, on the wire, a `Dns.ServerResponseRules` response for every
notion of authentic (this endpoint validates nothing, `authentic := fun _ =>
False` among them); a FORMERR reply to a malformed message is the engine's
message itself, which meets the AD rule the same way. -/
theorem reachable_response_serverRules {cfg : Config} {s t : State} (hs : Reachable cfg s)
    {i : Input} {route : Route} {origin : Origin} {m : Message} {budget : Nat}
    {held : List Dns.RR}
    (h : Transition cfg s i (some (.respond route origin m budget held)) t)
    (authentic : Dns.RR → Prop) :
    m.header.ad = false ∧ m.header.cd = false ∧ Dns.AdResponseRule authentic m ∧
      ∀ q, origin = .query q → ∀ rb, ResponseWire (.query q) m budget held rb →
        ∃ full fb sent, Packetized held m full ∧ Dns.Truncation budget q full fb sent rb ∧
          Dns.ServerResponseRules authentic q sent ∧ sent.header.z = 0 := by
  have hz := (reachable_response_allowed hs h).2
  exact ⟨(ad_cd_of_z hz).1, (ad_cd_of_z hz).2, adResponseRule_of_z authentic hz,
    fun q _ rb hw => responseWire_serverRules hw hz authentic⟩

/-- Every query the engine emits from a reachable state sends Z, AD and CD
clear: it is `queryMessage` of a queued attempt. -/
theorem reachable_query_z {cfg : Config} {s t : State} (hs : Reachable cfg s)
    {i : Input} {route : Route} {m : Message}
    (h : Transition cfg s i (some (.query route m)) t) : m.header.z = 0 := by
  have hw := reachable_wireReady hs
  have hmem := transition_emitted_query_mem h
  obtain ⟨a, hm, _⟩ := hw.shape _ hmem
  rw [hm]
  rfl

/-- The transport a route uses. -/
def _root_.DnsEngine.Route.transport : Route → Dns.Transport
  | .udp _ _ => .udp
  | .tcp c => .tcp c

/-- RFC 2181 sections 4.1 and 4.2, RFC 7766 section 5: the reply route the
engine chooses for a query route is the query's own transport and
connection, and on UDP it is addressed as `Dns.UdpReplyAddressing` says. -/
theorem serverRoute_reply {cfg : Config} {query reply : Route}
    (h : ServerRoute cfg query reply) :
    reply.transport = query.transport ∧
    match query, reply with
    | .udp l r, .udp src dst =>
      Dns.UdpReplyAddressing (· ∈ cfg.unicastAddresses) cfg.unicastAddresses r l src dst
    | .tcp c, .tcp d => c = d
    | _, _ => False := by
  cases query with
  | udp l r =>
    cases reply with
    | udp src dst => exact ⟨rfl, serverRoute_replyAddressing h⟩
    | tcp _ => exact h.elim
  | tcp c =>
    cases reply with
    | udp _ _ => exact h.elim
    | tcp d =>
      have hcd : c = d := h
      subst hcd
      exact ⟨rfl, rfl⟩

/-- Every response a received message queues, and every question it holds
for a later response, is on a reply route chosen for the route the message
arrived on (`ServerRoute`, so `serverRoute_reply` applies). -/
theorem receive_reply_route {cfg : Config} {route : Route} {m : Message} {size : Nat}
    {s t : State} (h : Receive cfg route m size s t) :
    (∀ reply origin msg budget held, Output.respond reply origin msg budget held ∈ t.output →
      Output.respond reply origin msg budget held ∈ s.output ∨ ServerRoute cfg route reply) ∧
    (∀ a ∈ t.asked, a ∈ s.asked ∨ ServerRoute cfg route a.route) := by
  have hrtt : ∀ p, (recordRtt s p route).output = s.output ∧
      (recordRtt s p route).asked = s.asked := by
    intro p
    unfold recordRtt
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  have hclear : ∀ (u : State) (p : Pending) (o : Output), o ∈ (clearQueries u p).output →
      o ∈ u.output := fun u p o ho => (List.mem_filter.mp ho).1
  cases h with
  | finish p res =>
    refine ⟨?_, fun a ha => Or.inl ((hrtt p).2 ▸ ha)⟩
    intro reply origin msg budget held ho
    rcases List.mem_append.mp ho with ho | ho
    · exact Or.inl ((hrtt p).1 ▸ hclear _ p _ ho)
    · cases List.mem_singleton.mp ho
  | ednsFail p =>
    refine ⟨?_, fun a ha => Or.inl ((hrtt p).2 ▸ ha)⟩
    intro reply origin msg budget held ho
    rcases List.mem_append.mp ho with ho | ho
    · exact Or.inl ((hrtt p).1 ▸ hclear _ p _ ho)
    · cases List.mem_singleton.mp ho
  | canonical p =>
    exact ⟨fun _ _ _ _ _ ho => Or.inl ((hrtt p).1 ▸ hclear _ p _ ho),
      fun a ha => Or.inl ((hrtt p).2 ▸ ha)⟩
  | truncated p =>
    exact ⟨fun _ _ _ _ _ ho => Or.inl ((hrtt p).1 ▸ hclear _ p _ ho),
      fun a ha => Or.inl ((hrtt p).2 ▸ ha)⟩
  | ednsFallback p =>
    exact ⟨fun _ _ _ _ _ ho => Or.inl ((hrtt p).1 ▸ hclear _ p _ ho),
      fun a ha => Or.inl ((hrtt p).2 ▸ ha)⟩
  | serverFault p e imm =>
    have hout : ∀ o ∈ (removeServer (recordRtt s p route) p e imm).output,
        o ∈ s.output ∨ ∃ h r, o = .result h r := by
      intro o ho
      by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
      · simp only [removeServer, he] at ho
        rcases List.mem_append.mp ho with ho | ho
        · exact Or.inl ((hrtt p).1 ▸ hclear _ p _ ho)
        · exact Or.inr ⟨_, _, List.mem_singleton.mp ho⟩
      · simp only [removeServer, he] at ho
        exact Or.inl ((hrtt p).1 ▸ ho)
    refine ⟨?_, fun a ha => Or.inl ?_⟩
    · intro reply origin msg budget held ho
      rcases hout _ ho with h | ⟨_, _, h⟩
      · exact Or.inl h
      · cases h
    · have hsame := (sameHeld_recordRtt s p route).trans
        ((sameHeld_removeServer _ p e imm).trans (sameHeld_consumeAttempt _ p route m))
      exact hsame.1 ▸ ha
  | error code reply _ _ _ _ hroute =>
    refine ⟨?_, fun a ha => Or.inl ha⟩
    intro r origin msg budget held ho
    rcases List.mem_append.mp ho with ho | ho
    · exact Or.inl ho
    · cases List.mem_singleton.mp ho
      exact Or.inr hroute
  | busy reply _ _ _ _ _ hroute =>
    refine ⟨?_, fun a ha => Or.inl ha⟩
    intro r origin msg budget held ho
    rcases List.mem_append.mp ho with ho | ho
    · exact Or.inl ho
    · cases List.mem_singleton.mp ho
      exact Or.inr hroute
  | question reply _ _ _ _ _ hroute =>
    refine ⟨fun _ _ _ _ _ ho => Or.inl ho, ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Or.inl ha
    · cases List.mem_singleton.mp ha
      exact Or.inr hroute
  | _ => exact ⟨fun _ _ _ _ _ ho => Or.inl ho, fun a ha => Or.inl ha⟩

/-! ## Replies (RFC 1035 section 7.3; RFC 7766 section 7) -/

theorem matches_responseMatches {a : Attempt} {route : Route} {m : Message}
    (h : Matches a route m) : Dns.ResponseMatches (queryMessage a) m := by
  obtain ⟨_, hid, hqr, _, hq⟩ := h
  refine ⟨hqr, hid, ?_⟩
  intro hne
  rcases hq with ⟨hnil, _⟩ | ⟨q, hq, hqm⟩
  · exact absurd hnil hne
  · rw [hq]
    exact ⟨hqm, True.intro⟩

/-- Why the engine may leave a message that matches an in-flight query by ID
and question unprocessed: the route is closed; the lookup's deadline has
passed; the message does not copy the query's OPCODE, so it is no
`Dns.ResponseTo` it (RFC 1035 section 4.1.1); on UDP it has no question
section (RFC 5452 section 9.1) or is larger than the query's offer
(RFC 6891 section 6.2.3); on TCP it is larger than a frame can carry. -/
def Ignorable (s : State) (route : Route) (m : Message) (size : Nat) (p : Pending)
    (a : Attempt) : Prop :=
  connected s route = false ∨ p.request.deadline ≤ s.now ∨
  m.header.opcode ≠ (queryMessage a).header.opcode ∨
  match route with
  | .udp _ _ => m.question = [] ∨ (a.opt.map Dns.Opt.payloadSize).getD 512 < size
  | .tcp _ => 65535 < size

theorem ignorable_of_unmatched {s : State} {route : Route} {m : Message} {size : Nat}
    (hno : ¬ ∃ p, ReplyMatches s route m p size) {p : Pending} (hp : p ∈ s.lookups)
    {a : Attempt} (ha : a ∈ p.attempts) (hr : a.route = route)
    (hm : Dns.ResponseMatches (queryMessage a) m) : Ignorable s route m size p a := by
  by_cases hc : connected s route = true
  case neg => exact Or.inl (by simpa using hc)
  by_cases hd : s.now < p.request.deadline
  case neg => exact Or.inr (Or.inl (by omega))
  by_cases ho : m.header.opcode = (queryMessage a).header.opcode
  case neg => exact Or.inr (Or.inr (Or.inl ho))
  refine Or.inr (Or.inr (Or.inr ?_))
  have hop : m.header.opcode.val = 0 := by rw [ho]; rfl
  have hquestion : m.question ≠ [] → ∃ q, m.question = [q] ∧ Dns.QuestionMatches a.question q := by
    intro hne
    have hpw : Dns.Pairwise₂ Dns.QuestionMatches [a.question] m.question := hm.2.2 hne
    cases hq : m.question with
    | nil => exact absurd hq hne
    | cons q rest =>
      rw [hq] at hpw
      cases rest with
      | nil => exact ⟨q, rfl, hpw.1⟩
      | cons _ _ => exact hpw.2.elim
  apply Classical.byContradiction
  intro hcon
  apply hno
  cases route with
  | udp l r =>
    have hcon' : ¬ (m.question = [] ∨ (a.opt.map Dns.Opt.payloadSize).getD 512 < size) := hcon
    have hne : m.question ≠ [] := fun h => hcon' (Or.inl h)
    refine ⟨p, hp, hd, hc, a, ha, ⟨hr, hm.2.1, hm.1, hop, Or.inr (hquestion hne)⟩, ?_⟩
    show size ≤ (a.opt.map Dns.Opt.payloadSize).getD 512
    exact Nat.le_of_not_lt fun h => hcon' (Or.inr h)
  | tcp c =>
    have hcon' : ¬ (65535 < size) := hcon
    refine ⟨p, hp, hd, hc, a, ha, ⟨hr, hm.2.1, hm.1, hop, ?_⟩, ?_⟩
    · by_cases hq : m.question = []
      · exact Or.inl ⟨hq, c, rfl⟩
      · exact Or.inr (hquestion hq)
    · show size ≤ 65535
      omega

/-- What the engine does with a received message `m` on `route`, against
the protocol's response step (RFC 7766 section 7):
* it processes `m` as the response to an in-flight query `q`: the step is
  `Dns.TcpResponseStep` with `q` matched and removed, and afterwards the
  in-flight queries are among the rest (the lookup may drop others it no
  longer waits for; it adds none);
* or it leaves every lookup as it was, and each in-flight query `m` matches
  by ID and question has a reason in `Ignorable`. When `m` matches none,
  that is `Dns.TcpResponseStep` with no match. -/
def ReplyStep (s : State) (route : Route) (m : Message) (size : Nat) (t : State) : Prop :=
  (∃ q, Dns.TcpResponseStep (inFlight s route) m (some q) ((inFlight s route).erase q) ∧
      ∀ x ∈ inFlight t route, x ∈ (inFlight s route).erase q) ∨
  (t.lookups = s.lookups ∧ ∀ p ∈ s.lookups, ∀ a ∈ p.attempts, a.route = route →
      Dns.ResponseMatches (queryMessage a) m → Ignorable s route m size p a)

theorem replyStep_unmatched {s t : State} {route : Route} {m : Message}
    (h : t.lookups = s.lookups) (hno : ∀ q ∈ inFlight s route, ¬ Dns.ResponseMatches q m) :
    Dns.TcpResponseStep (inFlight s route) m none (inFlight t route) :=
  Or.inr ⟨rfl, hno, inFlight_congr h route⟩

private theorem reply_processed {s t : State} {route : Route} {m : Message} {p : Pending}
    {size : Nat} (hj : IdsFresh s.lookups) (hm : ReplyMatches s route m p size)
    (hfrom : AttemptsFrom s.lookups t.lookups)
    (hgone : Gone t.lookups p.request.handle route m.header.id) :
    ReplyStep s route m size t := by
  obtain ⟨hp, _, _, a, ha, hmatch, _⟩ := hm
  have hr : a.route = route := hmatch.1
  have hid : m.header.id = a.id := hmatch.2.1
  have hmem : queryMessage a ∈ inFlight s route := mem_inFlight.mpr ⟨p, hp, a, ha, hr, rfl⟩
  refine Or.inl ⟨queryMessage a,
    Or.inl ⟨queryMessage a, rfl, ⟨hmem, matches_responseMatches hmatch⟩, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨p2, hp2, b, hb, hbr, rfl⟩ := mem_inFlight.mp hx
  obtain ⟨q', hq', hh, hb'⟩ := hfrom p2 hp2 b hb
  have hne : queryMessage b ≠ queryMessage a := by
    intro heq
    have hid2 : b.id = a.id := congrArg (fun x : Message => x.header.id) heq
    obtain ⟨hh2, _⟩ := hj q' hq' p hp b hb' a ha (hbr.trans hr.symm) hid2
    exact hgone p2 hp2 (hh.symm.trans hh2) b hb ⟨hbr, hid2.trans hid.symm⟩
  exact (List.mem_erase_of_ne hne).mpr (mem_inFlight.mpr ⟨q', hq', b, hb', hbr, rfl⟩)

theorem receive_replyStep {cfg : Config} {route : Route} {m : Message} {size : Nat}
    {s t : State} (h : Receive cfg route m size s t) (hj : IdsFresh s.lookups) :
    ReplyStep s route m size t := by
  have hqr : m.header.qr = false → ∀ p ∈ s.lookups, ∀ a ∈ p.attempts, a.route = route →
      Dns.ResponseMatches (queryMessage a) m → Ignorable s route m size p a := by
    intro hq _ _ _ _ _ hm
    rw [hm.1] at hq
    cases hq
  cases h with
  | unrelated _ hno =>
    exact Or.inr ⟨rfl, fun p hp a ha hr hm => ignorable_of_unmatched hno hp ha hr hm⟩
  | finish p res hm =>
    have hfrom : AttemptsFrom s.lookups (finish (recordRtt s p route) p res).lookups :=
      (attemptsFrom_recordRtt s p route).trans (attemptsFrom_finish _ p res)
    exact reply_processed hj hm hfrom (gone_filter _ _ _ _)
  | ednsFail p hm =>
    have hfrom : AttemptsFrom s.lookups
        (finish (recordRtt s p route) p (.failed .ednsUnavailable)).lookups :=
      (attemptsFrom_recordRtt s p route).trans (attemptsFrom_finish _ p _)
    exact reply_processed hj hm hfrom (gone_filter _ _ _ _)
  | canonical p n seen rs hm =>
    have hfrom : AttemptsFrom s.lookups
        (canonicalState (recordRtt s p route) p n seen rs).lookups := by
      have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
      exact (attemptsFrom_recordRtt s p route).trans
        (attemptsFrom_replace hp _ rfl (fun _ hb => by cases hb))
    exact reply_processed hj hm hfrom (gone_replace _ p _ rfl _ _)
  | truncated p e hm =>
    have hfrom : AttemptsFrom s.lookups (retryTcp (recordRtt s p route) p e).lookups := by
      have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
      exact (attemptsFrom_recordRtt s p route).trans
        (attemptsFrom_replace hp _ rfl (fun _ hb => by cases hb))
    exact reply_processed hj hm hfrom (gone_replace _ p _ rfl _ _)
  | ednsFallback p hm =>
    have hfrom : AttemptsFrom s.lookups (retryClassic (recordRtt s p route) p).lookups := by
      have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
      exact (attemptsFrom_recordRtt s p route).trans
        (attemptsFrom_replace hp _ rfl (fun _ hb => by cases hb))
    exact reply_processed hj hm hfrom (gone_replace _ p _ rfl _ _)
  | serverFault p e imm hm =>
    have hfrom : AttemptsFrom s.lookups
        (consumeAttempt (removeServer (recordRtt s p route) p e imm) p route m).lookups := by
      have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
      exact (attemptsFrom_recordRtt s p route).trans
        ((attemptsFrom_removeServer hp e imm).trans (attemptsFrom_consume _ p route m))
    exact reply_processed hj hm hfrom (gone_consume _ p route m)
  | notForServer hq => exact Or.inr ⟨rfl, hqr hq⟩
  | serverOversize hq => exact Or.inr ⟨rfl, hqr hq⟩
  | error code reply hq => exact Or.inr ⟨rfl, hqr hq⟩
  | question reply hq => exact Or.inr ⟨rfl, hqr hq⟩
  | busy reply hq => exact Or.inr ⟨rfl, hqr hq⟩
  | busyUdpDrop l r _ hq => exact Or.inr ⟨rfl, hqr hq⟩

/-- RFC 7766 section 7, for every reachable state: one received message is
a protocol response step (`ReplyStep`). -/
theorem reachable_reply_step {cfg : Config} {s t : State} (hs : Reachable cfg s)
    {route : Route} {m : Message} {size : Nat} {o : Option Output}
    (h : Transition cfg s (.message route m size) o t) : ReplyStep s route m size t := by
  have hj := reachable_idsFresh hs
  cases h with
  | receive _ _ _ _ hc hr =>
    have hstep := receive_replyStep hr (by rw [touch_lookups]; exact hj)
    have hfl : ∀ r, inFlight (touch s route) r = inFlight s r :=
      fun r => inFlight_congr (touch_lookups s route) r
    rcases hstep with ⟨q, hq, hrest⟩ | ⟨hl, hig⟩
    · rw [hfl] at hq hrest
      exact Or.inl ⟨q, hq, hrest⟩
    · refine Or.inr ⟨hl.trans (touch_lookups s route), ?_⟩
      intro p hp a ha hr hm
      have := hig p (by rw [touch_lookups]; exact hp) a ha hr hm
      simpa only [Ignorable, connected_touch, touch_now] using this
  | staleMessage _ _ _ hc =>
    exact Or.inr ⟨rfl, fun _ _ _ _ _ _ => Or.inl hc⟩

/-! ## Truncated replies (RFC 2181 section 9) -/

/-- The size limit of the channel a lookup's current stage sends on: TCP's
frame limit, or on UDP the stage's offer (`queryOpt`), 512 without OPT
(RFC 1035 section 4.2.1, RFC 6891 section 6.2.3). `SendShape` gives each
attempt this transport and this offer when it is sent. -/
def stageLimit (p : Pending) : Nat :=
  if p.tcp then 65535 else ((queryOpt p.udpSize p.edns).map Dns.Opt.payloadSize).getD 512

/-- RFC 4035 4.6: the engine has no secure channel and is not configured to
regard AD and CD, so it disregards them: the action it takes on a reply is
the same with AD and CD cleared (`Dns.AdCdDisregarded false`). -/
theorem classify_adCdDisregarded (cfg : Config) (now : Nat) (p : Pending) :
    Dns.AdCdDisregarded false (classify cfg now p) := by
  intro _ m
  rfl

/-- RFC 2181 section 9: a reply with TC set is never used as an answer. The
engine queries again over TCP, or, when the reply's channel already had
TCP's limit and no larger one exists, reports the size failure. -/
theorem classify_tc (cfg : Config) (now : Nat) (p : Pending) (m : Message)
    (h : m.header.tc = true) :
    (classify cfg now p m = .tcp ∨ classify cfg now p m = .finish (.failed .truncated)) ∧
    Dns.TcReplyHandling m (stageLimit p) false
      (if classify cfg now p m = .tcp then some 65535 else none) := by
  have hsize : p.udpSize.val < 65536 := p.udpSize.isLt
  by_cases hfull : (p.tcp || (p.edns && p.udpSize.val == 65535)) = true
  · have hc : classify cfg now p m = .finish (.failed .truncated) := by
      simp only [classify, h, ite_true, hfull]
    have hlimit : stageLimit p = 65535 := by
      unfold stageLimit queryOpt
      cases htcp : p.tcp
      · simp only [htcp, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hfull
        simp [hfull.1, Dns.Opt.payloadSize, hfull.2]
      · simp
    refine ⟨Or.inr hc, ?_⟩
    rw [hc, hlimit]
    refine ⟨by decide, ?_, ?_⟩
    · intro n hn
      simp at hn
    · intro _
      exact ⟨rfl, fun hlt => absurd hlt (by decide)⟩
  · have hc : classify cfg now p m = .tcp := by
      simp only [classify, h, ite_true, hfull]
      rfl
    have hlimit : stageLimit p ≤ 65535 := by
      unfold stageLimit queryOpt
      cases p.tcp <;> cases p.edns <;> simp [Dns.Opt.payloadSize] <;> omega
    refine ⟨Or.inl hc, ?_⟩
    rw [hc]
    refine ⟨hlimit, ?_, ?_⟩
    · intro n hn
      simp only [ite_true, Option.some.injEq] at hn
      rw [← hn]
      decide
    · intro _
      exact ⟨rfl, fun hlt => ⟨65535, by simp, hlt⟩⟩

/-! ## Connections (RFC 7766 sections 6.2.4 and 8) -/

/-- RFC 7766 section 8: an incomplete read changes nothing and emits
nothing, so the engine never closes a connection for it
(`Dns.TcpCloseAllowed`). -/
theorem partialRead_keeps {cfg : Config} {s t : State} {key : Nat} {o : Option Output}
    (h : Transition cfg s (.partialRead key) o t) : o = none ∧ t = s := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Every queued write on a TCP connection is on a live connection. -/
def OutputsConnected (s : State) : Prop :=
  ∀ o ∈ s.output, ∀ r, o.wire? = some r → connected s r = true

theorem uses_iff (o : Output) (key : Nat) : o.uses key = true ↔ o.wire? = some (.tcp key) := by
  cases o with
  | query r m => cases r <;> simp [Output.uses, Output.wire?]
  | respond r _ _ _ _ => cases r <;> simp [Output.uses, Output.wire?]
  | _ => simp [Output.uses, Output.wire?]

theorem OutputsConnected.sub {s t : State} (hs : OutputsConnected s)
    (hc : ∀ r, connected s r = true → connected t r = true)
    (ho : ∀ o ∈ t.output, o ∈ s.output) : OutputsConnected t :=
  fun o hmem r hr => hc r (hs o (ho o hmem) r hr)

theorem OutputsConnected.enqueue {s : State} (hs : OutputsConnected s) (o : Output)
    (ho : ∀ r, o.wire? = some r → connected s r = true) :
    OutputsConnected (enqueue s o) := by
  intro x hx r hr
  rw [connected_congr rfl]
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx r hr
  · rw [List.mem_singleton.mp hx] at hr
    exact ho r hr

theorem OutputsConnected.lose {s : State} (hs : OutputsConnected s) (key : Nat) :
    OutputsConnected (loseConnection s key) := by
  intro o ho r hr
  obtain ⟨ho, hnot⟩ := List.mem_filter.mp ho
  have hc := hs o ho r hr
  cases r with
  | udp _ _ => rfl
  | tcp c =>
    have hne : c ≠ key := by
      intro h
      subst h
      rw [(uses_iff o c).mpr hr] at hnot
      cases hnot
    simp only [connected, loseConnection, List.any_filter, List.any_eq_true, Bool.and_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hc ⊢
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨x, hx, hne, rfl⟩

theorem touch_output (s : State) (r : Route) : (touch s r).output = s.output := by
  cases r <;> rfl

theorem OutputsConnected.touch {s : State} (hs : OutputsConnected s) (r : Route) :
    OutputsConnected (touch s r) :=
  hs.sub (fun r' h => by rw [connected_touch]; exact h) (fun o h => touch_output s r ▸ h)

theorem recordRtt_output (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).output = s.output := by
  unfold recordRtt
  split <;> try rfl
  split <;> rfl

theorem OutputsConnected.record {s : State} (hs : OutputsConnected s) (p : Pending) (r : Route) :
    OutputsConnected (recordRtt s p r) :=
  hs.sub (fun r' h => by rw [(sameHeld_recordRtt s p r).2.2]; exact h)
    (fun o h => recordRtt_output s p r ▸ h)

theorem OutputsConnected.finish {s : State} (hs : OutputsConnected s) (p : Pending) (res : Result) :
    OutputsConnected (finish s p res) :=
  OutputsConnected.enqueue
    (hs.sub (t := { clearQueries s p with
        lookups := (clearQueries s p).lookups.filter fun x =>
          x.request.handle != p.request.handle })
      (fun r h => (connected_congr rfl r).trans h) (fun o h => (List.mem_filter.mp h).1)) _
    (fun r h => by cases h)

theorem OutputsConnected.removeServer {s : State} (hs : OutputsConnected s) (p : Pending)
    (e : Dns.Endpoint) (immediate : Bool) : OutputsConnected (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [DnsEngine.removeServer, he]
    exact hs.finish p _
  · simp only [DnsEngine.removeServer, he]
    exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)

theorem receive_outputsConnected {cfg : Config} {route : Route} {m : Message} {size : Nat}
    {s t : State} (h : Receive cfg route m size s t) (hc : connected s route = true)
    (hs : OutputsConnected s) : OutputsConnected t := by
  have hclear : ∀ (u : State) (p : Pending), OutputsConnected u → ∀ (v : State),
      v.output = (clearQueries u p).output → v.connections = u.connections →
      OutputsConnected v := by
    intro u p hu v ho hcon
    exact hu.sub (fun r h => (connected_congr hcon r).trans h)
      (fun o h => (List.mem_filter.mp (ho ▸ h)).1)
  have hreply : ∀ reply, ServerRoute cfg route reply → ∀ (q : Message) (plan : AnswerPlan)
      (zs : List Zone) (r : Route), (serverOutput cfg reply q plan zs).wire? = some r →
      connected s r = true := by
    intro reply hroute q plan zs r hr
    cases hr
    exact serverRoute_connected hroute hc
  cases h with
  | finish p res => exact (hs.record p route).finish p res
  | ednsFail p => exact (hs.record p route).finish p _
  | canonical p n seen rs => exact hclear _ p (hs.record p route) _ rfl rfl
  | truncated p e => exact hclear _ p (hs.record p route) _ rfl rfl
  | ednsFallback p => exact hclear _ p (hs.record p route) _ rfl rfl
  | serverFault p e imm =>
    exact ((hs.record p route).removeServer p e imm).sub
      (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | error code reply _ _ _ _ hroute => exact hs.enqueue _ (hreply reply hroute _ _ _)
  | busy reply _ _ _ _ _ hroute => exact hs.enqueue _ (hreply reply hroute _ _ _)
  | question reply => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | _ => exact hs

theorem serviceOne_outputsConnected {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : OutputsConnected s) : OutputsConnected t := by
  cases h with
  | send e a delay hsend =>
    show OutputsConnected (DnsEngine.enqueue (DnsEngine.touch _ a.route) _)
    apply OutputsConnected.enqueue
    · apply OutputsConnected.touch
      exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
    · intro r hr
      cases hr
      rw [connected_touch, connected_congr rfl]
      have hroute := hsend.1.2.2.2.2.2.2.2.2.2
      cases hk : a.route with
      | udp _ _ => rfl
      | tcp key =>
        rw [hk] at hroute
        obtain ⟨_, _, c, hc, hkey, _, _⟩ := hroute
        simp only [connected, List.any_eq_true, beq_iff_eq]
        exact ⟨c, hc, hkey⟩
  | discardDraw => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | «open» l e =>
    exact OutputsConnected.enqueue
      (hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)) _
      (fun r h => by cases h)
  | exhaustedServers => exact hs.finish p _
  | resourceFailure => exact hs.finish p _
  | busyConnection => exact hs.finish p _
  | _ => exact hs

theorem service_outputsConnected {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : OutputsConnected s) : OutputsConnected t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h1 _ ih => exact ih (serviceOne_outputsConnected h1 hs)

theorem expireAsked_outputsConnected (cfg : Config) (s : State) (hs : OutputsConnected s) :
    OutputsConnected (expireAsked cfg s) := by
  intro o ho r hr
  rw [connected_congr rfl]
  simp only [expireAsked, List.mem_append, List.mem_filterMap] at ho
  rcases ho with ho | ⟨a, _, ha⟩
  · exact hs o ho r hr
  · split at ha
    · rename_i hcon
      cases ha
      cases hr
      exact hcon
    · cases ha

theorem advance_outputsConnected (cfg : Config) (s : State) (elapsed : Nat)
    (hs : OutputsConnected s) : OutputsConnected (advance cfg s elapsed) := by
  have hfold := foldl_inv OutputsConnected
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun b p h => h.finish p _)
    ({ s with now := s.now + elapsed }.lookups.filter fun p =>
      p.request.deadline ≤ s.now + elapsed || p.remaining == 0)
    { s with now := s.now + elapsed }
    (hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h))
  exact expireAsked_outputsConnected cfg _
    (hfold.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h))

theorem closeIdle_outputsConnected (cfg : Config) (s : State) (hs : OutputsConnected s) :
    OutputsConnected (closeIdle cfg s) :=
  foldl_inv OutputsConnected
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun b c h => (h.lose c.key).enqueue _ (fun r hr => by cases hr)) _ _ hs

theorem answer_outputsConnected (cfg : Config) {s : State} (hs : OutputsConnected s) (a : Asked)
    (hc : connected s a.route = true) :
    OutputsConnected (DnsEngine.touch (answerQuestion cfg s a) a.route) := by
  show OutputsConnected (DnsEngine.touch (DnsEngine.enqueue _ _) a.route)
  apply OutputsConnected.touch
  apply OutputsConnected.enqueue
  · exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  · intro r hr
    cases hr
    exact (connected_congr rfl a.route).trans hc

theorem answerAll_outputsConnected {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : OutputsConnected s) : OutputsConnected t := by
  induction h with
  | done => exact hs
  | answer s _ a _ hc _ _ ih => exact ih (answer_outputsConnected cfg hs a hc)

theorem transition_outputsConnected {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : OutputsConnected s) : OutputsConnected t := by
  cases h with
  | expiredLookup => exact hs.enqueue _ (fun r hr => by cases hr)
  | badLookup => exact hs.enqueue _ (fun r hr => by cases hr)
  | lookup => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | receive _ r _ _ hc hr =>
    exact receive_outputsConnected hr (by rw [connected_touch]; exact hc) (hs.touch r)
  | malformed r reply f hd _ hc _ _ hroute =>
    refine (hs.touch r).enqueue _ ?_
    intro r' hr'
    cases hr'
    rw [connected_touch]
    exact serverRoute_connected hroute hc
  | established c =>
    refine hs.sub ?_ (fun o h => h)
    intro r h
    cases r with
    | udp _ _ => rfl
    | tcp k =>
      simp only [connected, DnsEngine.established, List.any_append, Bool.or_eq_true] at h ⊢
      exact Or.inl h
  | closed key => exact hs.lose key
  | connectFailed => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | abortConnection key =>
    split
    · exact (hs.lose key).enqueue _ (fun r hr => by cases hr)
    · exact hs
  | serverIdlePolicy => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | answer a _ hc => exact answer_outputsConnected cfg hs a hc
  | replaceZones => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | reduceUdp => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | entropy => exact hs.sub (fun r h => (connected_congr rfl r).trans h) (fun o h => h)
  | tick mid final elapsed hservice hanswer =>
    exact closeIdle_outputsConnected cfg final (answerAll_outputsConnected hanswer
      (service_outputsConnected hservice (advance_outputsConnected cfg s elapsed hs)))
  | drain out rest he =>
    exact hs.sub (fun r h => (connected_congr rfl r).trans h)
      (fun o h => by rw [he]; exact List.mem_cons_of_mem _ h)
  | _ => exact hs

theorem reachable_outputsConnected {cfg : Config} {s : State} (h : Reachable cfg s) :
    OutputsConnected s := by
  induction h with
  | start => exact fun _ ho => by cases ho
  | step _ _ ht ih => exact transition_outputsConnected ht ih

/-- RFC 7766 section 6.2.4: every query or response the engine emits from a
reachable state on a TCP connection goes out while that connection is
open. A closed or interrupted connection gets no pending response. -/
theorem reachable_wire_session {cfg : Config} {s t : State} (hs : Reachable cfg s)
    {i : Input} {o : Output} (h : Transition cfg s i (some o) t) {r : Route}
    (hr : o.wire? = some r) : connected s r = true := by
  have hmem : o ∈ s.output := by
    cases h with
    | drain _ rest he => rw [he]; exact List.mem_cons_self
    | busyLookup => cases hr
  exact reachable_outputsConnected hs o hmem r hr

/-- RFC 7766 sections 5 and 6.2.4: a response sent on the reply route the
engine chose for its query, while that route is open, is
`Dns.ResponseTransportOk`: the query's transport and connection, and no
session that is unavailable. -/
theorem response_transportOk {cfg : Config} {s : State} {query reply : Route}
    (hroute : ServerRoute cfg query reply) (hc : connected s reply = true) :
    Dns.ResponseTransportOk query.transport reply.transport (!connected s reply) :=
  ⟨(serverRoute_reply hroute).1, fun _ _ => by simp [hc]⟩

#print axioms reachable_idsFresh
#print axioms send_mayIssue
#print axioms send_server
#print axioms reachable_query_allowed
#print axioms reachable_response_allowed
#print axioms responseWire_serverRules
#print axioms reachable_response_serverRules
#print axioms reachable_query_z
#print axioms classify_adCdDisregarded
#print axioms serverRoute_reply
#print axioms receive_reply_route
#print axioms reachable_reply_step
#print axioms classify_tc
#print axioms partialRead_keeps
#print axioms reachable_wire_session
#print axioms response_transportOk

end DnsEngine.Interface
