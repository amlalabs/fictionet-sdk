import DnsRefinesProtocol

/-!
# Every transmission of a lookup asks its current question

Brief correction 7 (RFC 1034 section 5.3.3, RFC 1035 section 7.3): in every
reachable state, each transmission a lookup holds asks the lookup's current
question (`reachable_attemptsCurrent`). A send records the current question
(`SendShape`); every step that changes the question (`canonicalState` on a
CNAME, and `retryTcp` and `retryClassic`, which keep it) clears the
transmissions; every other step keeps the question and only drops
transmissions. The engine's view (`attemptView`) gives each transmission
the lookup's current question, which this keeps right on the reply side.
This file imports no translation.
-/

namespace DnsEngine.Interface

open Dns (Message)

/-- Every transmission of `p` asks `p.current`. -/
def RowCurrent (p : Pending) : Prop := ∀ a ∈ p.attempts, a.question = p.current

/-- Every lookup of the list asks its current question in each transmission. -/
def AttemptsCurrent (ls : List Pending) : Prop := ∀ p ∈ ls, RowCurrent p

theorem rowCurrent_nil {y : Pending} (hy : y.attempts = []) : RowCurrent y := by
  intro a ha
  rw [hy] at ha
  cases ha

theorem current_filter {ls : List Pending} (h : AttemptsCurrent ls) (f : Pending → Bool) :
    AttemptsCurrent (ls.filter f) :=
  fun q hq => h q (List.mem_filter.mp hq).1

theorem current_map {ls : List Pending} (h : AttemptsCurrent ls) (g : Pending → Pending)
    (hg : ∀ x ∈ ls, RowCurrent x → RowCurrent (g x)) : AttemptsCurrent (ls.map g) := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact hg x hx (h x hx)

theorem current_replace {ls : List Pending} {p : Pending} (h : AttemptsCurrent ls) (hp : p ∈ ls)
    (y : Pending) (hy : RowCurrent p → RowCurrent y) :
    AttemptsCurrent (ls.map fun x => if x.request.handle = p.request.handle then y else x) := by
  apply current_map h
  intro x _ hx
  split
  · exact hy (h p hp)
  · exact hx

theorem current_append {ls : List Pending} (h : AttemptsCurrent ls) (y : Pending)
    (hy : y.attempts = []) : AttemptsCurrent (ls ++ [y]) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · rw [List.mem_singleton.mp hq]
    exact rowCurrent_nil hy

theorem current_finish (s : State) (p : Pending) (r : Result) (hs : AttemptsCurrent s.lookups) :
    AttemptsCurrent (finish s p r).lookups :=
  current_filter hs _

theorem current_removeServer {s : State} {p : Pending} (hs : AttemptsCurrent s.lookups)
    (hp : p ∈ s.lookups) (e : Dns.Endpoint) (immediate : Bool) :
    AttemptsCurrent (removeServer s p e immediate).lookups := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact current_finish s p _ hs
  · simp only [removeServer, he]
    exact current_replace hs hp _ (fun h => h)

theorem current_consume (s : State) (p : Pending) (route : Route) (m : Message)
    (hs : AttemptsCurrent s.lookups) : AttemptsCurrent (consumeAttempt s p route m).lookups := by
  apply current_map hs
  intro x _ hx
  split
  · intro a ha
    exact hx a (List.mem_filter.mp ha).1
  · exact hx

theorem current_lose (s : State) (key : Nat) (hs : AttemptsCurrent s.lookups) :
    AttemptsCurrent (loseConnection s key).lookups := by
  apply current_map hs
  intro x _ hx
  split
  · intro a ha
    exact hx a (List.mem_filter.mp ha).1
  · exact hx

theorem current_send {cfg : Config} {s : State} {p : Pending} {e : Dns.Endpoint} {a : Attempt}
    {delay : Nat} (hs : AttemptsCurrent s.lookups) (h : SendShape cfg s p e a delay) :
    AttemptsCurrent (sentState cfg s p a e delay).lookups := by
  show AttemptsCurrent (touch _ a.route).lookups
  rw [touch_lookups]
  apply current_replace hs h.1
  intro hp b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hp b hb
  · rw [List.mem_singleton.mp hb]
    exact h.2.2.2.2.2.2.1

theorem receive_current {cfg : Config} {r : Route} {m : Message} {size : Nat} {s t : State}
    (h : Receive cfg r m size s t) (hs : AttemptsCurrent s.lookups) : AttemptsCurrent t.lookups := by
  cases h with
  | finish p res hm =>
    exact current_finish _ p res (by rw [recordRtt_lookups']; exact hs)
  | canonical p n seen rs hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact current_replace (by rw [recordRtt_lookups']; exact hs) hp _ (fun _ => rowCurrent_nil rfl)
  | truncated p e hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact current_replace (by rw [recordRtt_lookups']; exact hs) hp _ (fun _ => rowCurrent_nil rfl)
  | serverFault p e imm hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact current_consume _ p r m (current_removeServer (by rw [recordRtt_lookups']; exact hs) hp e imm)
  | ednsFallback p hm =>
    have hp : p ∈ (recordRtt s p r).lookups := by rw [recordRtt_lookups']; exact hm.1
    exact current_replace (by rw [recordRtt_lookups']; exact hs) hp _ (fun _ => rowCurrent_nil rfl)
  | ednsFail p hm =>
    exact current_finish _ p _ (by rw [recordRtt_lookups']; exact hs)
  | _ => exact hs

theorem serviceOne_current {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : AttemptsCurrent s.lookups) : AttemptsCurrent t.lookups := by
  cases h with
  | send e a delay hsend => exact current_send hs hsend.1
  | «open» l e hp =>
    apply current_map hs
    intro x _ hx
    split
    · exact hx
    · exact hx
  | exhaustedServers => exact current_finish s p _ hs
  | resourceFailure => exact current_finish s p _ hs
  | busyConnection => exact current_finish s p _ hs
  | _ => exact hs

theorem service_current {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : AttemptsCurrent s.lookups) : AttemptsCurrent t.lookups := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h1 _ ih => exact ih (serviceOne_current h1 hs)

theorem advance_current (cfg : Config) (s : State) (elapsed : Nat) (hs : AttemptsCurrent s.lookups) :
    AttemptsCurrent (advance cfg s elapsed).lookups :=
  foldl_inv (fun t : State => AttemptsCurrent t.lookups)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun b p h => current_finish b p _ h) _ _ hs

theorem closeIdle_current (cfg : Config) (s : State) (hs : AttemptsCurrent s.lookups) :
    AttemptsCurrent (closeIdle cfg s).lookups :=
  foldl_inv (fun t : State => AttemptsCurrent t.lookups)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun b c h => current_lose b c.key h) _ _ hs

theorem answerAll_current {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : AttemptsCurrent s.lookups) : AttemptsCurrent t.lookups := by
  induction h with
  | done => exact hs
  | answer s _ a _ _ _ _ ih =>
    apply ih
    rw [touch_lookups]
    exact hs

theorem transition_current {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : AttemptsCurrent s.lookups) : AttemptsCurrent t.lookups := by
  cases h with
  | lookup l => exact current_append hs _ rfl
  | receive _ r _ _ _ hr => exact receive_current hr (by rw [touch_lookups]; exact hs)
  | malformed r =>
    show AttemptsCurrent (touch s r).lookups
    rw [touch_lookups]
    exact hs
  | closed key => exact current_lose s key hs
  | abortConnection key =>
    split
    · exact current_lose s key hs
    · exact hs
  | answer a =>
    show AttemptsCurrent (touch (answerQuestion cfg s a) a.route).lookups
    rw [touch_lookups]
    exact hs
  | reduceUdp p size hp => exact current_replace hs hp _ (fun h => h)
  | tick mid final elapsed hservice hanswer =>
    exact closeIdle_current cfg final
      (answerAll_current hanswer (service_current hservice (advance_current cfg s elapsed hs)))
  | _ => exact hs

/-- Brief correction 7: in every reachable state, every transmission of
every lookup asks the lookup's current question. -/
theorem reachable_attemptsCurrent {cfg : Config} {s : State} (h : Reachable cfg s) :
    ∀ p ∈ s.lookups, ∀ a ∈ p.attempts, a.question = p.current := by
  induction h with
  | start => exact fun _ hp => by cases hp
  | step _ _ ht ih => exact transition_current ht ih

end DnsEngine.Interface

#print axioms DnsEngine.Interface.reachable_attemptsCurrent
