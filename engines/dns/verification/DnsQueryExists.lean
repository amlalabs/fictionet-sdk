import DnsPendingNames
import DnsOptPacket

/-!
Every query the engine can queue has an actual permitted encoding. This
uses its originating attempt and freshly constructed OPT, rather than an
assumed encoding witness. Literal queries have one valid name and no RRs,
so even with OPT they fit in 282 octets. TCP adds the real length prefix.
-/

namespace DnsEngine.Interface

set_option maxRecDepth 4096

def QueryAttemptShape : Output → Prop
  | .query _ m => ∃ a : Attempt, m = queryMessage a ∧
      (a.opt = none ∨ ∃ size, a.opt = queryOpt size true)
  | _ => True

def QueuedQueryShape (s : State) : Prop := ∀ o ∈ s.output, QueryAttemptShape o

private theorem shape_filter {s : State} (hs : QueuedQueryShape s)
    (f : Output → Bool) : QueuedQueryShape { s with output := s.output.filter f } := by
  intro o ho
  exact hs o (List.mem_filter.mp ho).1

private theorem shape_enqueue {s : State} (hs : QueuedQueryShape s)
    (o : Output) (ho : QueryAttemptShape o) : QueuedQueryShape (enqueue s o) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · cases List.mem_singleton.mp hx
    exact ho

private theorem shape_touch {s : State} (hs : QueuedQueryShape s) (r : Route) :
    QueuedQueryShape (touch s r) := by cases r <;> exact hs

private theorem shape_recordRtt {s : State} (hs : QueuedQueryShape s)
    (p : Pending) (r : Route) : QueuedQueryShape (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem shape_clear {s : State} (hs : QueuedQueryShape s)
    (p : Pending) : QueuedQueryShape (clearQueries s p) := shape_filter hs _

private theorem shape_finish {s : State} (hs : QueuedQueryShape s)
    (p : Pending) (r : Result) : QueuedQueryShape (finish s p r) :=
  shape_enqueue (shape_clear hs p) _ True.intro

theorem send_query_shape {cfg : Config} {s : State} {p : Pending} {a : Attempt}
    {e : Dns.Endpoint} {d : Nat} (ha : SendAllowed cfg s p e a d) :
    QueryAttemptShape (.query a.route (queryMessage a)) := by
  refine ⟨a, rfl, ?_⟩
  have he : a.opt = queryOpt p.udpSize p.edns := ha.1.2.2.2.2.2.2.2.1
  cases hp : p.edns with
  | false => exact Or.inl (by rw [he, hp]; rfl)
  | true => exact Or.inr ⟨p.udpSize, by rw [he, hp]⟩

private theorem shape_sent {cfg : Config} {s : State} {p : Pending} {a : Attempt}
    {e : Dns.Endpoint} {d : Nat} (hs : QueuedQueryShape s)
    (ha : SendAllowed cfg s p e a d) : QueuedQueryShape (sentState cfg s p a e d) := by
  unfold sentState
  apply shape_enqueue
  · apply shape_touch
    exact hs
  · exact send_query_shape ha

private theorem shape_removeServer {s : State} (hs : QueuedQueryShape s)
    (p : Pending) (e : Dns.Endpoint) (immediate : Bool) :
    QueuedQueryShape (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact shape_finish hs _ _
  · simp only [removeServer, he]
    exact hs

private theorem shape_lose {s : State} (hs : QueuedQueryShape s) (key : Nat) :
    QueuedQueryShape (loseConnection s key) := shape_filter hs _

private theorem shape_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : QueuedQueryShape s) : QueuedQueryShape t := by
  cases h <;> try exact hs
  · rename_i ha
    exact shape_sent hs ha
  · exact shape_enqueue hs _ True.intro
  · exact shape_finish hs _ _
  · exact shape_finish hs _ _
  · exact shape_finish hs _ _

private theorem shape_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : QueuedQueryShape s) : QueuedQueryShape t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (shape_serviceOne h hs)

private theorem shape_expireAsked (cfg : Config) (s : State) (hs : QueuedQueryShape s) :
    QueuedQueryShape (expireAsked cfg s) := by
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hs o ho
  · obtain ⟨a, _, he⟩ := List.mem_filterMap.mp ho
    split at he
    · cases he
      exact True.intro
    · cases he

private theorem shape_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hs : QueuedQueryShape s) : QueuedQueryShape (advance cfg s elapsed) := by
  unfold advance
  apply shape_expireAsked
  exact foldl_inv QueuedQueryShape
    (fun acc p => finish acc p (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => shape_finish h _ _) _ _ hs

private theorem shape_answer {cfg : Config} {s t : State}
    (h : AnswerAll cfg s t) (hs : QueuedQueryShape s) : QueuedQueryShape t := by
  induction h with
  | done => exact hs
  | answer _ _ a _ _ _ _ ih =>
    apply ih
    apply shape_touch
    exact shape_enqueue hs _ True.intro

private theorem shape_closeIdle (cfg : Config) (s : State) (hs : QueuedQueryShape s) :
    QueuedQueryShape (closeIdle cfg s) := by
  exact foldl_inv QueuedQueryShape
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => shape_enqueue (shape_lose h _) _ True.intro) _ _ hs

private theorem shape_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t)
    (hs : QueuedQueryShape s) : QueuedQueryShape t := by
  cases h <;> try exact hs
  · exact shape_finish (shape_recordRtt hs _ _) _ _
  · exact shape_clear (shape_recordRtt hs _ _) _
  · exact shape_clear (shape_recordRtt hs _ _) _
  · exact shape_removeServer (shape_recordRtt hs _ _) _ _ _
  · exact shape_clear (shape_recordRtt hs _ _) _
  · exact shape_finish (shape_recordRtt hs _ _) _ _
  · exact shape_enqueue hs _ True.intro
  · exact shape_enqueue hs _ True.intro

theorem transition_query_shape {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : QueuedQueryShape s) : QueuedQueryShape t := by
  cases h with
  | expiredLookup => exact shape_enqueue hs _ True.intro
  | badLookup => exact shape_enqueue hs _ True.intro
  | receive _ r _ _ _ hr => exact shape_receive hr (shape_touch hs r)
  | malformed r => exact shape_enqueue (shape_touch hs r) _ True.intro
  | closed key => exact shape_lose hs key
  | abortConnection key =>
    split
    · exact shape_enqueue (shape_lose hs key) _ True.intro
    · exact hs
  | answer a =>
    apply shape_touch
    exact shape_enqueue hs _ True.intro
  | tick mid final elapsed hservice hanswer =>
    exact shape_closeIdle cfg final
      (shape_answer hanswer (shape_service hservice (shape_advance cfg s elapsed hs)))
  | drain out rest he =>
    intro o ho
    exact hs o (by rw [he]; exact List.mem_cons_of_mem _ ho)
  | _ => exact hs

theorem Obligations.queued_query_shape {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : QueuedQueryShape (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro o ho
    cases ho
  | step st i hr hi ih => exact transition_query_shape (h.refines cfg hc st i hr hi) ih

theorem query_encoding_exists (a : Attempt) (hn : a.question.qname.Valid)
    (hopt : a.opt = none ∨ ∃ size, a.opt = queryOpt size true) :
    ∃ b, Dns.Encodes (queryMessage a) b ∧ b.length ≤ 282 := by
  have hs := queryMessage_querySenderRules a hopt
  have hqs : ∀ q ∈ [a.question], q.qname.Valid := by
    intro q hq
    cases List.mem_singleton.mp hq
    exact hn
  have ho : ∀ o, a.opt = some o → o.options = [] := by
    intro o he
    rcases hopt with hnone | ⟨size, hsome⟩
    · rw [hnone] at he
      cases he
    · rw [hsome] at he
      cases he
      rfl
  have he := optMessage_encodes (queryMessage a).header [a.question] [] [] [] a.opt hqs
    (by intro r hr; cases hr) ho (by change 1 < 65536; decide) (by decide) (by decide)
    (by cases a.opt <;> simp) hs.1
  exact ⟨_, he, flatOptMessage_minimum_bound _ _ _ hqs (by change 1 ≤ 1; decide)⟩

theorem query_writes_exists {route : Route} {m : Dns.Message}
    (hshape : QueryAttemptShape (.query route m))
    (hn : ∀ q ∈ m.question, q.qname.Valid) : ∃ out, Writes (.query route m) out := by
  obtain ⟨a, rfl, hopt⟩ := hshape
  obtain ⟨b, he, hb⟩ := query_encoding_exists a (hn _ List.mem_cons_self) hopt
  have hs := queryMessage_querySenderRules a hopt
  cases route with
  | udp l r => exact ⟨b, hs, he, Or.inl (by omega)⟩
  | tcp key => exact ⟨Dns.tcpFrame b, hs, b, he, by omega, rfl⟩

theorem Obligations.queued_query_writes_exists {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {route : Route} {m : Dns.Message}
    (hm : Output.query route m ∈ (impl.view st).output) : ∃ out, Writes (.query route m) out :=
  query_writes_exists (h.queued_query_shape hc hr _ hm) (h.queued_query_names hc hr _ hm)

theorem transition_emitted_query_mem {cfg : Config} {s t : State} {i : Input}
    {route : Route} {m : Dns.Message} (h : Transition cfg s i (some (.query route m)) t) :
    Output.query route m ∈ s.output := by
  cases h
  rename_i rest he
  rw [he]
  exact List.mem_cons_self

theorem Obligations.emitted_query_writes_exists {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    {route : Route} {m : Dns.Message} (hout : (impl.step st i).1 = some (.query route m)) :
    ∃ out, Writes (.query route m) out := by
  have ht := h.refines cfg hc st i hr hi
  rw [hout] at ht
  exact h.queued_query_writes_exists hc hr (transition_emitted_query_mem ht)

theorem Obligations.emitted_query_written {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    {route : Route} {m : Dns.Message} (hout : (impl.step st i).1 = some (.query route m)) :
    (host.write (.query route m)).isSome :=
  h.writeComplete _ (h.emitted_query_writes_exists hc hr hi hout)

#print axioms send_query_shape
#print axioms transition_query_shape
#print axioms Obligations.queued_query_shape
#print axioms query_encoding_exists
#print axioms query_writes_exists
#print axioms Obligations.queued_query_writes_exists
#print axioms transition_emitted_query_mem
#print axioms Obligations.emitted_query_writes_exists
#print axioms Obligations.emitted_query_written

end DnsEngine.Interface
