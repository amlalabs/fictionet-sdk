import DnsEngineSpec

namespace DnsEngine.Interface

/-- RFC 1035 section 7.2: removing a failed server is a set operation on
this request's configured peers. Repeated errors cannot grow that set. -/
theorem removeServer_removed_bound (s : State) (p : Pending) (e : Dns.Endpoint)
    (immediate : Bool) (q : Pending) (hq : q ∈ (removeServer s p e immediate).lookups)
    (hk : q.request.handle = p.request.handle) : q.removed.length ≤ p.request.servers.length := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he] at hq
    have hne := (List.mem_filter.mp hq).2
    simp [hk] at hne
  · simp only [removeServer, he] at hq
    obtain ⟨old, _, hq⟩ := List.mem_map.mp hq
    split at hq
    · cases hq
      exact List.length_filter_le _ _
    · rename_i hne
      cases hq
      exact (hne hk).elim

def RemovedBound (s : State) : Prop :=
  ∀ p ∈ s.lookups, p.removed.length ≤ p.request.servers.length

private theorem removedBound_map {s : State} (f : Pending → Pending)
    (hf : ∀ p ∈ s.lookups, (f p).removed.length ≤ (f p).request.servers.length) :
    RemovedBound { s with lookups := s.lookups.map f } := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hf q hq

private theorem removedBound_filter {s : State} (hs : RemovedBound s) (f : Pending → Bool) :
    RemovedBound { s with lookups := s.lookups.filter f } := by
  intro p hp
  exact hs p (List.mem_filter.mp hp).1

private theorem removedBound_finish {s : State} (hs : RemovedBound s) (p : Pending) (r : Result) :
    RemovedBound (finish s p r) := removedBound_filter hs _

private theorem removedBound_recordRtt {s : State} (hs : RemovedBound s) (p : Pending) (r : Route) :
    RemovedBound (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem removedBound_touch {s : State} (hs : RemovedBound s) (r : Route) :
    RemovedBound (touch s r) := by cases r <;> exact hs

private theorem removedBound_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : RemovedBound s) : RemovedBound t := by
  cases h with
  | send e a d ha =>
    unfold sentState
    apply removedBound_touch
    apply removedBound_map
    intro x hx
    split
    · exact hs p ha.1.1
    · exact hs x hx
  | «open» l e hp =>
    apply removedBound_map
    intro x hx
    split <;> exact hs x hx
  | exhaustedServers hp => exact removedBound_finish hs _ _
  | resourceFailure hp => exact removedBound_finish hs _ _
  | busyConnection e hp => exact removedBound_finish hs _ _
  | _ => exact hs

private theorem removedBound_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : RemovedBound s) : RemovedBound t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (removedBound_serviceOne h hs)

private theorem removedBound_removeServer {s : State} (hs : RemovedBound s)
    (p : Pending) (e : Dns.Endpoint) (immediate : Bool) : RemovedBound (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact removedBound_finish hs _ _
  · simp only [removeServer, he]
    apply removedBound_map
    intro x hx
    split
    · exact List.length_filter_le _ _
    · exact hs x hx

private theorem removedBound_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) (hs : RemovedBound s) :
    RemovedBound t := by
  cases h with
  | finish p result => exact removedBound_finish (removedBound_recordRtt hs p r) p result
  | canonical p n seen rs =>
    apply removedBound_map
    intro x hx
    split
    · exact Nat.zero_le _
    · exact removedBound_recordRtt hs p r x hx
  | truncated p e hp =>
    apply removedBound_map
    intro x hx
    split
    · exact hs p hp.1
    · exact removedBound_recordRtt hs p r x hx
  | ednsFallback p hp =>
    apply removedBound_map
    intro x hx
    split
    · exact hs p hp.1
    · exact removedBound_recordRtt hs p r x hx
  | serverFault p e immediate =>
    have hrem := removedBound_removeServer (removedBound_recordRtt hs p r) p e immediate
    apply removedBound_map
    intro x hx
    split
    · exact hrem x hx
    · exact hrem x hx
  | ednsFail p => exact removedBound_finish (removedBound_recordRtt hs p r) p _
  | _ => exact hs

private theorem removedBound_lose {s : State} (hs : RemovedBound s) (key : Nat) :
    RemovedBound (loseConnection s key) := by
  apply removedBound_map
  intro x hx
  split <;> exact hs x hx

private theorem removedBound_closeIdle (cfg : Config) (s : State) (hs : RemovedBound s) :
    RemovedBound (closeIdle cfg s) :=
  foldl_inv RemovedBound
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => removedBound_lose h _) _ _ hs

private theorem removedBound_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hs : RemovedBound s) : RemovedBound (advance cfg s elapsed) :=
  foldl_inv RemovedBound
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => removedBound_finish h _ _) _ _ hs

private theorem removedBound_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : RemovedBound s) : RemovedBound t := by
  induction h with
  | done => exact hs
  | answer _ _ a _ _ _ _ ih =>
    apply ih
    apply removedBound_touch
    exact hs

theorem transition_removedBound {cfg : Config} {s t : State} {i : Input}
    {o : Option Output} (h : Transition cfg s i o t) (hs : RemovedBound s) : RemovedBound t := by
  cases h with
  | lookup l =>
    intro p hp
    simp only [beginLookup, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hs p hp
    · exact Nat.zero_le _
  | receive _ r _ _ _ hr => exact removedBound_receive hr (removedBound_touch hs r)
  | malformed r => exact removedBound_touch hs r
  | closed key => exact removedBound_lose hs key
  | abortConnection key =>
    split
    · exact removedBound_lose hs key
    · exact hs
  | answer a => exact removedBound_touch (show RemovedBound (answerQuestion cfg s a) from hs) a.route
  | reduceUdp p size hp =>
    apply removedBound_map
    intro x hx
    split
    · exact hs p hp
    · exact hs x hx
  | tick mid final elapsed hservice hanswer =>
    exact removedBound_closeIdle cfg final
      (removedBound_answer hanswer
        (removedBound_service hservice (removedBound_advance cfg s elapsed hs)))
  | _ => exact hs

theorem Obligations.removed_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : RemovedBound (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro p hp
    cases hp
  | step st i hr hi ih => exact transition_removedBound (h.refines cfg hc st i hr hi) ih

private def firstPeer : Dns.Endpoint := ⟨[192, 0, 2, 1], 53⟩
private def secondPeer : Dns.Endpoint := ⟨[192, 0, 2, 2], 53⟩
private def localPeer : Dns.Endpoint := ⟨[192, 0, 2, 3], 53000⟩
private def failedQuestion : Dns.Question := ⟨[], 1, 1⟩
private def failedAttempt : Attempt := ⟨.udp localPeer firstPeer, 42, failedQuestion, none, 0⟩
private def failedPending : Pending :=
  { request := ⟨1, failedQuestion, [firstPeer, secondPeer], 10000, false, .off⟩
    current := failedQuestion, attempts := [failedAttempt], removed := [firstPeer],
    next := 0, remaining := 0, tcp := false, edns := false, udpSize := 512 }
private def failedState : State :=
  { lookups := [failedPending], rtts := [(localPeer, firstPeer, 0)] }
private def failedConfig : Config :=
  { listeners := [], sources := [localPeer], unicastAddresses := [localPeer.addr] }
private def errorReply : Dns.Message :=
  ⟨⟨42, true, 0, false, false, false, false, 0, 2⟩, [failedQuestion], [], [], []⟩

private def answeredState : State :=
  { failedState with lookups := [{ failedPending with attempts := [] }] }

/-- A genuine matched SERVFAIL is processable after work has reached zero.
It marks the same server without retaining another copy, and takes the
query it answers out of the in-flight attempts (RFC 7766 section 7). -/
theorem duplicateError_step :
    Transition failedConfig failedState
      (.message (.udp localPeer firstPeer) errorReply 17) none answeredState := by
  apply Transition.receive _ _ _ _ _ rfl
  have ht := Receive.serverFault (cfg := failedConfig) (route := .udp localPeer firstPeer)
    (m := errorReply) (size := 17) failedState failedPending firstPeer true
    ⟨by decide, by decide, rfl, failedAttempt, by decide,
      ⟨rfl, rfl, rfl, rfl, Or.inr ⟨failedQuestion, rfl, ⟨rfl, rfl, rfl⟩⟩⟩, by decide⟩
    (by decide) rfl
  have heq : consumeAttempt
      (removeServer (recordRtt failedState failedPending (.udp localPeer firstPeer))
        failedPending firstPeer true) failedPending (.udp localPeer firstPeer) errorReply =
      answeredState := by decide
  rw [heq] at ht
  exact ht

/-- A repeated copy of the answered SERVFAIL matches no in-flight attempt:
it changes nothing and spends no work. -/
theorem repeatedError_ignored :
    Transition failedConfig answeredState
      (.message (.udp localPeer firstPeer) errorReply 17) none answeredState := by
  apply Transition.receive _ _ _ _ _ rfl
  refine Receive.unrelated _ rfl ?_
  rintro ⟨p, hp, _, _, a, ha, _⟩
  change p ∈ [{ failedPending with attempts := [] }] at hp
  rw [List.mem_singleton.mp hp] at ha
  cases ha

private theorem Run.removedBound {cfg : Config} {s t : State} {is : List Input}
    {os : List (Option Output)} (h : Run cfg s is os t) (hs : RemovedBound s) : RemovedBound t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ _ _ ht _ ih => exact ih (transition_removedBound ht hs)

/-- Previously each repeated error prepended the same peer again, even
with zero work left. That arbitrarily growing retained list is rejected
by the repaired transition relation, rather than being hidden by a tick. -/
theorem repeatedErrorGrowth_rejected (n : Nat) (hn : 2 ≤ n) :
    ¬ Run failedConfig failedState
      (List.replicate n (.message (.udp localPeer firstPeer) errorReply 17))
      (List.replicate n none)
      { failedState with lookups := [{ failedPending with removed := List.replicate (n + 1) firstPeer }] } := by
  intro h
  have hs : RemovedBound failedState := by
    intro p hp
    simp only [failedState, List.mem_singleton] at hp
    subst hp
    decide
  have hb := h.removedBound hs
  have hlen := hb { failedPending with removed := List.replicate (n + 1) firstPeer }
    (List.mem_singleton.mpr rfl)
  change (List.replicate (n + 1) firstPeer).length ≤ 2 at hlen
  rw [List.length_replicate] at hlen
  omega

#print axioms removeServer_removed_bound
#print axioms transition_removedBound
#print axioms Obligations.removed_bound
#print axioms duplicateError_step
#print axioms repeatedError_ignored
#print axioms repeatedErrorGrowth_rejected

end DnsEngine.Interface
