import DnsEngineRust.ConnectionKeys
import DnsAttemptsCurrent

/-!
# A reply's server is one of its lookup's servers, spec side

`retryTcp` and `removeServer` take the replying server `e` from
`remoteFor s route` (RFC 2181 section 4, RFC 7766 section 7: from the
packet or the connection, never from record content). The Rust keeps a
lookup's servers by position, so the reply step needs `e` to be one of
them. `reachable_remoteServed`: in a reachable state, a message that
matches a transmission of `p` (`ReplyMatches`) on `route` has
`remoteFor s route` among `p.request.servers`.

The invariant (`Served`): every UDP transmission is addressed to one of its
lookup's servers, and every TCP transmission's key names a connection whose
remote is one. A send takes its server from `NextServer` (`send_server`);
every other step keeps the request of each row, keeps or drops
transmissions, and keeps each connection's key and remote, except
`loseConnection`, which drops the transmissions on the key with the
connection. With unique keys (`reachable_keysNodup`) the connection
`remoteFor` finds is that one. This file imports no translation.
-/

set_option linter.unusedSimpArgs false

namespace DnsEngine.Interface

/-- The route reaches one of `servers`: directly on UDP, over a
connection with that key on TCP. -/
def ConnServes (cs : List Connection) (servers : List Dns.Endpoint) : Route → Prop
  | .udp _ r => r ∈ servers
  | .tcp k => ∃ c ∈ cs, c.key = k ∧ c.remote ∈ servers

def RowServed (cs : List Connection) (p : Pending) : Prop :=
  ∀ a ∈ p.attempts, ConnServes cs p.request.servers a.route

def Served (s : State) : Prop := ∀ p ∈ s.lookups, RowServed s.connections p

/-- Every connection's key and remote are still those of a connection. -/
def ConnsKept (cs cs' : List Connection) : Prop :=
  ∀ c ∈ cs, ∃ c' ∈ cs', c'.key = c.key ∧ c'.remote = c.remote

/-- Every transmission of the new rows is one of an old row with the
same request. -/
def RowsFrom (ls lt : List Pending) : Prop :=
  ∀ q ∈ lt, ∀ a ∈ q.attempts, ∃ p ∈ ls, q.request = p.request ∧ a ∈ p.attempts

theorem connsKept_refl (cs : List Connection) : ConnsKept cs cs :=
  fun c hc => ⟨c, hc, rfl, rfl⟩

theorem connServes_mono {cs cs' : List Connection} (hk : ConnsKept cs cs')
    {sv : List Dns.Endpoint} {r : Route} (h : ConnServes cs sv r) : ConnServes cs' sv r := by
  cases r with
  | udp l r => exact h
  | tcp k =>
    obtain ⟨c, hc, hkey, hrem⟩ := h
    obtain ⟨c', hc', hk', hr'⟩ := hk c hc
    exact ⟨c', hc', hk'.trans hkey, hr' ▸ hrem⟩

theorem served_of {s t : State} (hs : Served s) (hr : RowsFrom s.lookups t.lookups)
    (hk : ConnsKept s.connections t.connections) : Served t := by
  intro q hq a ha
  obtain ⟨p, hp, hreq, ha'⟩ := hr q hq a ha
  rw [hreq]
  exact connServes_mono hk (hs p hp a ha')

theorem rowsFrom_refl (ls : List Pending) : RowsFrom ls ls :=
  fun q hq _ ha => ⟨q, hq, rfl, ha⟩

theorem rowsFrom_trans {l1 l2 l3 : List Pending} (h12 : RowsFrom l1 l2) (h23 : RowsFrom l2 l3) :
    RowsFrom l1 l3 := by
  intro q hq a ha
  obtain ⟨p, hp, hreq, ha'⟩ := h23 q hq a ha
  obtain ⟨p', hp', hreq', ha''⟩ := h12 p hp a ha'
  exact ⟨p', hp', hreq.trans hreq', ha''⟩

theorem rowsFrom_filter (ls : List Pending) (f : Pending → Bool) : RowsFrom ls (ls.filter f) :=
  fun q hq _ ha => ⟨q, (List.mem_filter.mp hq).1, rfl, ha⟩

theorem rowsFrom_map (ls : List Pending) (g : Pending → Pending)
    (h : ∀ x ∈ ls, (g x).request = x.request ∧ ∀ a ∈ (g x).attempts, a ∈ x.attempts) :
    RowsFrom ls (ls.map g) := by
  intro q hq a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact ⟨x, hx, (h x hx).1, (h x hx).2 a ha⟩

theorem rowsFrom_replace {ls : List Pending} {p : Pending} (hp : p ∈ ls) (y : Pending)
    (hy : y.request = p.request) (hsub : ∀ a ∈ y.attempts, a ∈ p.attempts) :
    RowsFrom ls (ls.map fun x => if x.request.handle = p.request.handle then y else x) := by
  intro q hq a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  split at ha
  · rename_i hxp
    simp only [hxp, ite_true]
    exact ⟨p, hp, hy, hsub a ha⟩
  · rename_i hxp
    simp only [hxp, ite_false]
    exact ⟨x, hx, rfl, ha⟩

theorem rowsFrom_append (ls : List Pending) (y : Pending) (hy : y.attempts = []) :
    RowsFrom ls (ls ++ [y]) := by
  intro q hq a ha
  rcases List.mem_append.mp hq with hq | hq
  · exact ⟨q, hq, rfl, ha⟩
  · rw [List.mem_singleton.mp hq, hy] at ha
    cases ha

/-! ## The operations -/

theorem served_lookups {s t : State} (hs : Served s) (hr : RowsFrom s.lookups t.lookups)
    (hc : t.connections = s.connections) : Served t :=
  served_of hs hr (by rw [hc]; exact connsKept_refl _)

theorem touch_connsKept (s : State) (r : Route) : ConnsKept s.connections (touch s r).connections := by
  cases r with
  | udp l r => exact connsKept_refl _
  | tcp k =>
    intro c hc
    refine ⟨if c.key = k then { c with activity := s.now } else c, ?_, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨c, hc, by simp⟩
    · split <;> rfl
    · split <;> rfl

theorem served_touch {s : State} (hs : Served s) (r : Route) : Served (touch s r) :=
  served_of hs (by rw [touch_lookups]; exact rowsFrom_refl _) (touch_connsKept s r)

theorem served_enqueue {s : State} (hs : Served s) (o : Output) : Served (enqueue s o) := hs

theorem recordRtt_connections (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).connections = s.connections := by
  unfold recordRtt
  split <;> try rfl
  split <;> rfl

theorem served_recordRtt {s : State} (hs : Served s) (p : Pending) (r : Route) :
    Served (recordRtt s p r) :=
  served_lookups hs (by rw [recordRtt_lookups']; exact rowsFrom_refl _) (recordRtt_connections s p r)

theorem served_finish {s : State} (hs : Served s) (p : Pending) (r : Result) :
    Served (finish s p r) :=
  served_lookups hs (rowsFrom_filter _ _) rfl

theorem served_removeServer {s : State} {p : Pending} (hs : Served s) (hp : p ∈ s.lookups)
    (e : Dns.Endpoint) (immediate : Bool) : Served (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact served_finish hs p _
  · simp only [removeServer, he]
    exact served_lookups hs (rowsFrom_replace hp _ rfl (fun _ ha => ha)) rfl

theorem served_consume {s : State} (hs : Served s) (p : Pending) (route : Route) (m : Dns.Message) :
    Served (consumeAttempt s p route m) := by
  refine served_lookups hs ?_ (by rfl)
  apply rowsFrom_map
  intro x _
  split
  · exact ⟨rfl, fun a ha => (List.mem_filter.mp ha).1⟩
  · exact ⟨rfl, fun _ ha => ha⟩

/-- `loseConnection` drops the connections with the key and the
transmissions on it; every transmission left is on another key, whose
connection is kept. -/
theorem served_lose {s : State} (hs : Served s) (key : Nat) : Served (loseConnection s key) := by
  intro q hq a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  have keep : ∀ a ∈ x.attempts, (a.route != .tcp key) = true →
      ConnServes (loseConnection s key).connections x.request.servers a.route := by
    intro a ha hne
    have h := hs x hx a ha
    cases hr : a.route with
    | udp l r => rw [hr] at h; exact h
    | tcp k =>
      rw [hr] at h hne
      obtain ⟨c, hc, hkey, hrem⟩ := h
      have hk : k ≠ key := by
        intro e; subst e; simp at hne
      refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hkey, hrem⟩
      simp [hkey, hk]
  split at ha
  · rename_i hany
    simp only [hany, ↓reduceIte]
    obtain ⟨ha, hne⟩ := List.mem_filter.mp ha
    exact keep a ha hne
  · rename_i hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    have hne : (a.route != .tcp key) = true := by
      cases hb : (a.route != Route.tcp key) with
      | true => rfl
      | false => exact absurd (List.any_eq_true.mpr ⟨a, ha, by simpa using hb⟩) hany
    exact keep a ha hne

theorem served_send {cfg : Config} {s : State} {p : Pending} {e : Dns.Endpoint} {a : Attempt}
    {delay : Nat} (hs : Served s) (h : SendShape cfg s p e a delay) :
    Served (sentState cfg s p a e delay) := by
  apply served_enqueue
  apply served_touch
  obtain ⟨he, hroute⟩ := send_server h
  intro q hq b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  split at hb
  · rename_i hxp
    simp only [hxp, ite_true] at hb ⊢
    rcases List.mem_append.mp hb with hb | hb
    · exact hs p h.1 b hb
    · rw [List.mem_singleton.mp hb]
      show ConnServes s.connections p.request.servers a.route
      cases hr : a.route with
      | udp l r => rw [hr] at hroute; show r ∈ _; rw [hroute]; exact he
      | tcp k =>
        rw [hr] at hroute
        obtain ⟨c, hc, hk, hrem⟩ := hroute
        exact ⟨c, hc, hk, hrem ▸ he⟩
  · rename_i hxp
    simp only [hxp] at hb ⊢
    exact hs x hx b hb

theorem receive_served {cfg : Config} {r : Route} {m : Dns.Message} {size : Nat} {s t : State}
    (h : Receive cfg r m size s t) (hs : Served s) : Served t := by
  cases h with
  | finish p res hm => exact served_finish (served_recordRtt hs p r) p res
  | canonical p n seen rs hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact served_lookups (served_recordRtt hs p r)
      (rowsFrom_replace hp _ rfl (fun _ hb => by cases hb)) rfl
  | truncated p e hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact served_lookups (served_recordRtt hs p r)
      (rowsFrom_replace hp _ rfl (fun _ hb => by cases hb)) rfl
  | serverFault p e imm hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact served_consume (served_removeServer (served_recordRtt hs p r) hp e imm) p r m
  | ednsFallback p hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact served_lookups (served_recordRtt hs p r)
      (rowsFrom_replace hp _ rfl (fun _ hb => by cases hb)) rfl
  | ednsFail p hm => exact served_finish (served_recordRtt hs p r) p _
  | error => exact served_enqueue hs _
  | busy => exact served_enqueue hs _
  | question => exact hs
  | _ => exact hs

theorem serviceOne_served {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : Served s) : Served t := by
  cases h with
  | send e a delay hsend => exact served_send hs hsend.1
  | «open» l e hp =>
    apply served_enqueue
    refine served_lookups hs ?_ (by rfl)
    apply rowsFrom_map
    intro x _
    split
    · exact ⟨rfl, fun _ ha => ha⟩
    · exact ⟨rfl, fun _ ha => ha⟩
  | discardDraw => exact hs
  | exhaustedServers => exact served_finish hs p _
  | resourceFailure => exact served_finish hs p _
  | busyConnection => exact served_finish hs p _
  | _ => exact hs

theorem service_served {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : Served s) : Served t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h1 _ ih => exact ih (serviceOne_served h1 hs)

theorem advance_served (cfg : Config) (s : State) (elapsed : Nat) (hs : Served s) :
    Served (advance cfg s elapsed) := by
  have hf := foldl_inv (fun t : State => Served t)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ p h => served_finish h p _)
    ((s.lookups.filter fun p => p.request.deadline ≤ s.now + elapsed || p.remaining == 0))
    { s with now := s.now + elapsed } hs
  exact hf

theorem closeIdle_served (cfg : Config) (s : State) (hs : Served s) : Served (closeIdle cfg s) :=
  foldl_inv (fun t : State => Served t)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ c h => served_enqueue (served_lose h c.key) _) _ _ hs

theorem answerAll_served {cfg : Config} {s t : State} (h : AnswerAll cfg s t) (hs : Served s) :
    Served t := by
  induction h with
  | done => exact hs
  | answer s _ a _ _ _ _ ih => exact ih (served_touch (show Served (answerQuestion cfg s a) from hs) a.route)

theorem transition_served {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : Served s) : Served t := by
  cases h with
  | lookup l => exact served_lookups hs (rowsFrom_append _ _ rfl) rfl
  | expiredLookup => exact served_enqueue hs _
  | badLookup => exact served_enqueue hs _
  | receive _ r _ _ _ hr => exact receive_served hr (served_touch hs r)
  | malformed r => exact served_enqueue (served_touch hs r) _
  | established c hc =>
    exact served_of hs (rowsFrom_refl _) (fun x hx => ⟨x, List.mem_append_left _ hx, rfl, rfl⟩)
  | closed key => exact served_lose hs key
  | abortConnection key =>
    split
    · exact served_enqueue (served_lose hs key) _
    · exact hs
  | answer a => exact served_touch (show Served (answerQuestion cfg s a) from hs) a.route
  | reduceUdp p size hp => exact served_lookups hs (rowsFrom_replace hp _ rfl (fun _ ha => ha)) rfl
  | tick mid final elapsed hservice hanswer =>
    exact closeIdle_served cfg final
      (answerAll_served hanswer (service_served hservice (advance_served cfg s elapsed hs)))
  | _ => exact hs

theorem reachable_served {cfg : Config} {s : State} (h : Reachable cfg s) : Served s := by
  induction h with
  | start => exact fun _ hp => by cases hp
  | step _ _ ht ih => exact transition_served ht ih

/-- With distinct keys, a key names one connection. -/
theorem key_unique : ∀ {cs : List Connection}, (cs.map (·.key)).Nodup →
    ∀ {x y : Connection}, x ∈ cs → y ∈ cs → x.key = y.key → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | c :: cs, hn, x, y, hx, hy, hk => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hc, hn⟩ := hn
    rcases List.mem_cons.mp hx with ex | hx <;> rcases List.mem_cons.mp hy with ey | hy
    · rw [ex, ey]
    · rw [ex] at hk
      exact absurd (List.mem_map.mpr ⟨y, hy, hk.symm⟩) hc
    · rw [ey] at hk
      exact absurd (List.mem_map.mpr ⟨x, hx, hk⟩) hc
    · exact key_unique hn hx hy hk

/-- The server a matched reply comes from is one of its lookup's servers. -/
theorem reachable_remoteServed {cfg : Config} {s : State} (h : Reachable cfg s) {route : Route}
    {m : Dns.Message} {p : Pending} {size : Nat} (hm : ReplyMatches s route m p size)
    {e : Dns.Endpoint} (he : remoteFor s route = some e) : e ∈ p.request.servers := by
  obtain ⟨hp, -, -, a, ha, hmatch, -⟩ := hm
  have hserve := reachable_served h p hp a ha
  rw [hmatch.1] at hserve
  cases route with
  | udp l r =>
    simp only [remoteFor, Option.some.injEq] at he
    subst he
    exact hserve
  | tcp k =>
    obtain ⟨c, hc, hkey, hrem⟩ := hserve
    simp only [remoteFor, Option.map_eq_some_iff] at he
    obtain ⟨c0, hfind, rfl⟩ := he
    have hc0 := List.mem_of_find?_eq_some hfind
    have hk0 : c0.key = k := by simpa using List.find?_some hfind
    have heq : c0 = c := key_unique (reachable_keysNodup h) hc0 hc (hk0.trans hkey.symm)
    rw [heq]
    exact hrem

end DnsEngine.Interface

#print axioms DnsEngine.Interface.reachable_served
#print axioms DnsEngine.Interface.reachable_remoteServed
