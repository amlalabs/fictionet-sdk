import DnsRefinesProtocol

/-!
Every endpoint the engine hands to UDP or TCP is an actual IP endpoint.

`RoutesValid` holds in every reachable state: each queued query or response
on a UDP route has two valid endpoints (`Endpoint.Valid`: four or sixteen
address octets and a nonzero port), each queued connect names two valid
endpoints, and so does each held question's reply route. This is what lets
the layers below take every write (`DnsBelow`).

The engine picks a reply source from `Config.unicastAddresses` for a query
sent to a group address (RFC 2181 section 4.1). `UnicastValid` states what
IP supplies there: each address has four or sixteen octets.
-/

namespace DnsEngine.Interface

open Dns (Message)

/-- A UDP route has two actual IP endpoints. A TCP route is a connection
name. -/
def RouteValid : Route → Prop
  | .udp l r => Endpoint.Valid l ∧ Endpoint.Valid r
  | .tcp _ => True

/-- A UDP query goes between endpoints of one family (`SameFamily`), from
one of the configured source addresses, on a port the engine may use for
queries (`UsablePort`, RFC 5452 section 9.2). -/
def QuerySource (cfg : Config) : Route → Prop
  | .udp l r => SameFamily l r ∧ (∃ src ∈ cfg.sources, src.addr = l.addr) ∧ UsablePort cfg l.port
  | .tcp _ => True

/-- What a queued output asks of the layers below: a write on a valid
route, or a connect between two valid endpoints; a query and a connect go
between endpoints of one family, which UDP and TCP require of a send, and a
UDP query goes from a configured source on a usable port. -/
def OutputValid (cfg : Config) : Output → Prop
  | .query r _ => RouteValid r ∧ QuerySource cfg r
  | .respond r _ _ _ _ => RouteValid r
  | .connect l r => Endpoint.Valid l ∧ Endpoint.Valid r ∧ SameFamily l r
  | _ => True

/-- IP's unicast addresses have four or sixteen octets. -/
def UnicastValid (cfg : Config) : Prop :=
  ∀ a ∈ cfg.unicastAddresses, a.length = 4 ∨ a.length = 16

def ServersValid (ls : List Pending) : Prop :=
  ∀ p ∈ ls, ∀ e ∈ p.request.servers, Endpoint.Valid e

structure RoutesValid (cfg : Config) (s : State) : Prop where
  outputs : ∀ o ∈ s.output, OutputValid cfg o
  asked : ∀ a ∈ s.asked, RouteValid a.route
  servers : ServersValid s.lookups

theorem serverRoute_valid {cfg : Config} (hu : UnicastValid cfg) {query reply : Route}
    (h : ServerRoute cfg query reply) (hq : RouteValid query) : RouteValid reply := by
  cases query with
  | udp l r =>
    cases reply with
    | udp src dst =>
      obtain ⟨hdst, hport, hsrc⟩ := h
      obtain ⟨hl, hr⟩ := hq
      refine ⟨?_, hdst ▸ hr⟩
      rcases hsrc with ⟨rfl, _⟩ | ⟨_, hmem⟩
      · exact hl
      · exact ⟨hu _ hmem, hport ▸ hl.2⟩
    | tcp _ => exact h.elim
  | tcp c =>
    cases reply with
    | udp _ _ => exact h.elim
    | tcp d => exact True.intro

theorem ServersValid.filter {ls : List Pending} (h : ServersValid ls) (f : Pending → Bool) :
    ServersValid (ls.filter f) :=
  fun p hp => h p (List.mem_filter.mp hp).1

theorem ServersValid.map {ls : List Pending} (h : ServersValid ls) (g : Pending → Pending)
    (hg : ∀ x ∈ ls, ∃ x' ∈ ls, (g x).request = x'.request) : ServersValid (ls.map g) := by
  intro p hp e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨x', hx', hreq⟩ := hg x hx
  rw [hreq] at he
  exact h x' hx' e he

theorem ServersValid.replace {ls : List Pending} (h : ServersValid ls) {p : Pending}
    (hp : p ∈ ls) (y : Pending) (hy : y.request = p.request) :
    ServersValid (ls.map fun x => if x.request.handle = p.request.handle then y else x) := by
  apply h.map
  intro x hx
  by_cases hh : x.request.handle = p.request.handle
  · exact ⟨p, hp, by simp [hh, hy]⟩
  · exact ⟨x, hx, by simp [hh]⟩

theorem RoutesValid.enqueue {cfg : Config} {s : State} (hs : RoutesValid cfg s) (o : Output) (ho : OutputValid cfg o) :
    RoutesValid cfg (enqueue s o) := by
  refine ⟨?_, hs.asked, hs.servers⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs.outputs x hx
  · rw [List.mem_singleton.mp hx]
    exact ho

theorem RoutesValid.touch {cfg : Config} {s : State} (hs : RoutesValid cfg s) (r : Route) :
    RoutesValid cfg (touch s r) :=
  ⟨touch_output s r ▸ hs.outputs, touch_asked s r ▸ hs.asked, touch_lookups s r ▸ hs.servers⟩

theorem RoutesValid.record {cfg : Config} {s : State} (hs : RoutesValid cfg s) (p : Pending) (r : Route) :
    RoutesValid cfg (recordRtt s p r) :=
  ⟨recordRtt_output s p r ▸ hs.outputs, (sameHeld_recordRtt s p r).1 ▸ hs.asked,
    recordRtt_lookups' s p r ▸ hs.servers⟩

theorem RoutesValid.finish {cfg : Config} {s : State} (hs : RoutesValid cfg s) (p : Pending) (res : Result) :
    RoutesValid cfg (finish s p res) := by
  refine ⟨?_, hs.asked, hs.servers.filter _⟩
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hs.outputs o (List.mem_filter.mp ho).1
  · rw [List.mem_singleton.mp ho]
    exact True.intro

/-- A step that keeps or drops queued outputs, keeps the held questions and
replaces one lookup by a record with the same request. -/
theorem RoutesValid.replace {cfg : Config} {s : State} (hs : RoutesValid cfg s) {p : Pending} (hp : p ∈ s.lookups)
    (v : State) (y : Pending) (ho : ∀ o ∈ v.output, o ∈ s.output) (ha : v.asked = s.asked)
    (hl : v.lookups = s.lookups.map fun x => if x.request.handle = p.request.handle then y else x)
    (hy : y.request = p.request) : RoutesValid cfg v :=
  ⟨fun o h => hs.outputs o (ho o h), ha ▸ hs.asked, hl ▸ hs.servers.replace hp y hy⟩

theorem RoutesValid.removeServer {cfg : Config} {s : State} (hs : RoutesValid cfg s) {p : Pending}
    (hp : p ∈ s.lookups) (e : Dns.Endpoint) (immediate : Bool) :
    RoutesValid cfg (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [DnsEngine.removeServer, he]
    exact hs.finish p _
  · simp only [DnsEngine.removeServer, he]
    exact hs.replace hp _ _ (fun _ h => h) rfl rfl rfl

theorem RoutesValid.consume {cfg : Config} {s : State} (hs : RoutesValid cfg s) (p : Pending) (route : Route)
    (m : Message) : RoutesValid cfg (consumeAttempt s p route m) := by
  refine ⟨hs.outputs, hs.asked, hs.servers.map _ ?_⟩
  intro x hx
  refine ⟨x, hx, ?_⟩
  split <;> rfl

theorem RoutesValid.lose {cfg : Config} {s : State} (hs : RoutesValid cfg s) (key : Nat) :
    RoutesValid cfg (loseConnection s key) := by
  refine ⟨fun o h => hs.outputs o (List.mem_filter.mp h).1,
    fun a h => hs.asked a (List.mem_filter.mp h).1, hs.servers.map _ ?_⟩
  intro x hx
  refine ⟨x, hx, ?_⟩
  split <;> rfl

theorem RoutesValid.answer (cfg : Config) {s : State} (hs : RoutesValid cfg s) {a : Asked}
    (ha : a ∈ s.asked) : RoutesValid cfg (DnsEngine.touch (answerQuestion cfg s a) a.route) := by
  show RoutesValid cfg (DnsEngine.touch (DnsEngine.enqueue _ _) a.route)
  apply RoutesValid.touch
  apply RoutesValid.enqueue
  · exact ⟨hs.outputs, fun x h => hs.asked x (List.mem_filter.mp h).1, hs.servers⟩
  · exact hs.asked a ha

theorem receive_routesValid {cfg : Config} (hu : UnicastValid cfg) {route : Route} {m : Message}
    {size : Nat} {s t : State} (h : Receive cfg route m size s t) (hq : RouteValid route)
    (hs : RoutesValid cfg s) : RoutesValid cfg t := by
  cases h with
  | finish p res => exact (hs.record p route).finish p res
  | ednsFail p => exact (hs.record p route).finish p _
  | canonical p n seen rs hm =>
    have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact (hs.record p route).replace hp _ _ (fun _ h => (List.mem_filter.mp h).1) rfl rfl rfl
  | truncated p e hm =>
    have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact (hs.record p route).replace hp _ _ (fun _ h => (List.mem_filter.mp h).1) rfl rfl rfl
  | ednsFallback p hm =>
    have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact (hs.record p route).replace hp _ _ (fun _ h => (List.mem_filter.mp h).1) rfl rfl rfl
  | serverFault p e imm hm =>
    have hp : p ∈ (recordRtt s p route).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact ((hs.record p route).removeServer hp e imm).consume p route m
  | error code reply _ _ _ _ hroute => exact hs.enqueue _ (serverRoute_valid hu hroute hq)
  | busy reply _ _ _ _ _ hroute => exact hs.enqueue _ (serverRoute_valid hu hroute hq)
  | question reply _ _ _ _ _ hroute =>
    refine ⟨hs.outputs, ?_, hs.servers⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hs.asked a ha
    · rw [List.mem_singleton.mp ha]
      exact serverRoute_valid hu hroute hq
  | _ => exact hs

theorem nextServer_valid {cfg : Config} {s : State} {p : Pending} {e : Dns.Endpoint}
    (hs : RoutesValid cfg s) (hp : p ∈ s.lookups) (h : NextServer cfg p e) : Endpoint.Valid e :=
  hs.servers p hp e (List.mem_filter.mp (List.mem_filter.mp h.1).1).1

theorem serviceOne_routesValid {cfg : Config} (hc : cfg.Valid) {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : RoutesValid cfg s) : RoutesValid cfg t := by
  cases h with
  | send e a delay hsend =>
    obtain ⟨hp, _, _, _, hnext, _, _, _, _, hroute⟩ := hsend.1
    show RoutesValid cfg (DnsEngine.enqueue (DnsEngine.touch _ a.route) _)
    apply RoutesValid.enqueue
    · apply RoutesValid.touch
      exact hs.replace hp _ _ (fun _ h => h) rfl rfl rfl
    · show RouteValid a.route ∧ QuerySource cfg a.route
      cases hk : a.route with
      | tcp _ => exact ⟨True.intro, True.intro⟩
      | udp l r =>
        rw [hk] at hroute
        obtain ⟨_, hre, ⟨src, hsrc, haddr⟩, hfam, hport, _⟩ := hroute
        refine ⟨⟨⟨haddr ▸ (hc.2.1 src hsrc).1.1, ?_⟩, hre ▸ nextServer_valid hs hp hnext⟩,
          hfam, ⟨src, hsrc, haddr⟩, hport⟩
        rcases hport.1 with h53 | h1024 <;> omega
  | discardDraw => exact ⟨hs.outputs, hs.asked, hs.servers⟩
  | «open» l e hp _ _ hnext hl hfam =>
    show RoutesValid cfg (DnsEngine.enqueue _ _)
    apply RoutesValid.enqueue
    · refine ⟨hs.outputs, hs.asked, hs.servers.map _ ?_⟩
      intro x hx
      refine ⟨x, hx, ?_⟩
      split <;> rfl
    · exact ⟨(hc.2.1 l hl).1, nextServer_valid hs hp hnext, hfam⟩
  | exhaustedServers => exact hs.finish p _
  | resourceFailure => exact hs.finish p _
  | busyConnection => exact hs.finish p _
  | _ => exact hs

theorem service_routesValid {cfg : Config} (hc : cfg.Valid) {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : RoutesValid cfg s) : RoutesValid cfg t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h1 _ ih => exact ih (serviceOne_routesValid hc h1 hs)

theorem expireAsked_routesValid (cfg : Config) (s : State) (hs : RoutesValid cfg s) :
    RoutesValid cfg (expireAsked cfg s) := by
  refine ⟨?_, fun a h => hs.asked a (List.mem_filter.mp h).1, hs.servers⟩
  intro o ho
  simp only [expireAsked, List.mem_append, List.mem_filterMap] at ho
  rcases ho with ho | ⟨a, ha, hsome⟩
  · exact hs.outputs o ho
  · split at hsome
    · cases hsome
      exact hs.asked a (List.mem_filter.mp ha).1
    · cases hsome

theorem advance_routesValid (cfg : Config) (s : State) (elapsed : Nat) (hs : RoutesValid cfg s) :
    RoutesValid cfg (advance cfg s elapsed) := by
  have hfold := foldl_inv (RoutesValid cfg)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ p h => h.finish p _)
    ({ s with now := s.now + elapsed }.lookups.filter fun p =>
      p.request.deadline ≤ s.now + elapsed || p.remaining == 0)
    { s with now := s.now + elapsed } ⟨hs.outputs, hs.asked, hs.servers⟩
  exact expireAsked_routesValid cfg _ ⟨hfold.outputs, hfold.asked, hfold.servers⟩

theorem closeIdle_routesValid (cfg : Config) (s : State) (hs : RoutesValid cfg s) :
    RoutesValid cfg (closeIdle cfg s) :=
  foldl_inv (RoutesValid cfg)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ c h => (h.lose c.key).enqueue _ True.intro) _ _ hs

theorem answerAll_routesValid {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : RoutesValid cfg s) : RoutesValid cfg t := by
  induction h with
  | done => exact hs
  | answer s _ a ha _ _ _ ih => exact ih (hs.answer cfg ha)

theorem inputBelow_routeValid {cfg : Config} {s : State} {r : Route} :
    (∀ m size, InputBelow cfg s (.message r m size) → RouteValid r) ∧
    (∀ f, InputBelow cfg s (.malformed r f) → RouteValid r) := by
  cases r with
  | udp l r => exact ⟨fun _ _ h => ⟨h.1.1, h.1.2.1⟩, fun _ h => ⟨h.1.1, h.1.2.1⟩⟩
  | tcp _ => exact ⟨fun _ _ _ => True.intro, fun _ _ => True.intro⟩

theorem transition_routesValid {cfg : Config} (hc : cfg.Valid) (hu : UnicastValid cfg)
    {s t : State} {i : Input} {o : Option Output} (h : Transition cfg s i o t)
    (hi : InputBelow cfg s i) (hs : RoutesValid cfg s) : RoutesValid cfg t := by
  cases h with
  | lookup l hv =>
    refine ⟨hs.outputs, hs.asked, ?_⟩
    intro p hp e he
    rcases List.mem_append.mp hp with hp | hp
    · exact hs.servers p hp e he
    · rw [List.mem_singleton.mp hp] at he
      exact hv.2.2.2.1 e he
  | expiredLookup => exact hs.enqueue _ True.intro
  | badLookup => exact hs.enqueue _ True.intro
  | receive _ r m size _ hr =>
    exact receive_routesValid hu hr (inputBelow_routeValid.1 m size hi) (hs.touch r)
  | malformed r reply f hd _ _ _ _ hroute =>
    exact (hs.touch r).enqueue _ (serverRoute_valid hu hroute (inputBelow_routeValid.2 f hi))
  | established => exact ⟨hs.outputs, hs.asked, hs.servers⟩
  | closed key => exact hs.lose key
  | connectFailed => exact ⟨hs.outputs, hs.asked, hs.servers⟩
  | abortConnection key =>
    split
    · exact (hs.lose key).enqueue _ True.intro
    · exact hs
  | serverIdlePolicy => exact ⟨hs.outputs, hs.asked, hs.servers⟩
  | answer a ha => exact hs.answer cfg ha
  | replaceZones => exact ⟨hs.outputs, hs.asked, hs.servers⟩
  | reduceUdp p size hp => exact hs.replace hp _ _ (fun _ h => h) rfl rfl rfl
  | entropy => exact ⟨hs.outputs, hs.asked, hs.servers⟩
  | tick mid final elapsed hservice hanswer =>
    exact closeIdle_routesValid cfg final (answerAll_routesValid hanswer
      (service_routesValid hc hservice (advance_routesValid cfg s elapsed hs)))
  | drain out rest he =>
    exact ⟨fun x hx => hs.outputs x (by rw [he]; exact List.mem_cons_of_mem _ hx), hs.asked,
      hs.servers⟩
  | _ => exact hs

/-- Every reachable state hands the layers below only actual IP endpoints. -/
theorem reachable_routesValid {cfg : Config} (hc : cfg.Valid) (hu : UnicastValid cfg)
    {s : State} (h : Reachable cfg s) : RoutesValid cfg s := by
  induction h with
  | start =>
    exact ⟨fun _ ho => (by cases ho), fun _ ha => (by cases ha), fun _ hp => (by cases hp)⟩
  | step _ hi ht ih => exact transition_routesValid hc hu ht hi ih

/-- Every output the engine emits from a reachable state is one the layers
below can carry: its endpoints are actual IP endpoints. -/
theorem reachable_emitted_valid {cfg : Config} (hc : cfg.Valid) (hu : UnicastValid cfg)
    {s t : State} (hs : Reachable cfg s) {i : Input} {o : Output}
    (h : Transition cfg s i (some o) t) : OutputValid cfg o := by
  cases h with
  | drain _ rest he =>
    exact (reachable_routesValid hc hu hs).outputs o (by rw [he]; exact List.mem_cons_self)
  | busyLookup => exact True.intro

#print axioms reachable_routesValid
#print axioms reachable_emitted_valid

end DnsEngine.Interface
