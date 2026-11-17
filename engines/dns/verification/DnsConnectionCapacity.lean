import DnsEngineSpec

namespace DnsEngine.Interface

def ConnectionsValid (s : State) : Prop :=
  ∀ c ∈ s.connections, Endpoint.Valid c.localEndpoint ∧ Endpoint.Valid c.remote

private theorem connections_touch {s : State} (hs : ConnectionsValid s) (r : Route) :
    ConnectionsValid (touch s r) := by
  cases r with
  | udp => exact hs
  | tcp key =>
    intro c hc
    obtain ⟨old, ho, hc⟩ := List.mem_map.mp hc
    have hv := hs old ho
    split at hc <;> cases hc <;> exact hv

private theorem connections_lose {s : State} (hs : ConnectionsValid s) (key : Nat) :
    ConnectionsValid (loseConnection s key) := by
  intro c hc
  exact hs c (List.mem_filter.mp hc).1

private theorem connections_recordRtt {s : State} (hs : ConnectionsValid s) (p : Pending) (r : Route) :
    ConnectionsValid (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem connections_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : ConnectionsValid s) : ConnectionsValid t := by
  cases h with
  | send e a d =>
    unfold sentState
    apply connections_touch
    exact hs
  | _ => exact hs

private theorem connections_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : ConnectionsValid s) : ConnectionsValid t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (connections_serviceOne h hs)

private theorem connections_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) (hs : ConnectionsValid s) :
    ConnectionsValid t := by
  cases h with
  | finish p | canonical p | truncated p | ednsFallback p | ednsFail p => exact connections_recordRtt hs p r
  | serverFault p e =>
    by_cases he : ((liveServers p).filter (· != e)).isEmpty = true <;>
      simp only [removeServer, he] <;> exact connections_recordRtt hs p r
  | _ => exact hs

private theorem connections_closeIdle (cfg : Config) (s : State) (hs : ConnectionsValid s) :
    ConnectionsValid (closeIdle cfg s) :=
  foldl_inv ConnectionsValid
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => connections_lose h _) _ _ hs

private theorem connections_advance (cfg : Config) (s : State) (elapsed : Nat) (hs : ConnectionsValid s) :
    ConnectionsValid (advance cfg s elapsed) :=
  foldl_inv ConnectionsValid
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => h) _ _ hs

private theorem connections_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : ConnectionsValid s) : ConnectionsValid t := by
  induction h with
  | done => exact hs
  | answer s _ a _ _ _ _ ih =>
    exact ih (connections_touch (show ConnectionsValid (answerQuestion cfg s a) from hs) a.route)

theorem transition_connectionsValid {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : ConnectionsValid s) : ConnectionsValid t := by
  cases h with
  | receive _ r _ _ _ hr => exact connections_receive hr (connections_touch hs r)
  | malformed r => exact connections_touch hs r
  | closed key => exact connections_lose hs key
  | abortConnection key => split <;> first | exact connections_lose hs key | exact hs
  | answer a => exact connections_touch (show ConnectionsValid (answerQuestion cfg s a) from hs) a.route
  | established c hc =>
    intro x hx
    simp only [established, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hs x hx
    · exact hc.2.2.2.2
  | tick mid final elapsed hservice hanswer =>
    exact connections_closeIdle cfg final
      (connections_answer hanswer (connections_service hservice (connections_advance cfg s elapsed hs)))
  | _ => exact hs

theorem Obligations.connections_valid {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : ConnectionsValid (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro c hc
    cases hc
  | step st i hr hi ih => exact transition_connectionsValid (h.refines cfg hc st i hr hi) ih

theorem connection_address_bound {s : State} (hs : ConnectionsValid s) (c : Connection)
    (hc : c ∈ s.connections) : c.localEndpoint.addr.length ≤ 16 ∧ c.remote.addr.length ≤ 16 := by
  obtain ⟨hl, hr⟩ := hs c hc
  obtain hl | hl := hl.1 <;> obtain hr | hr := hr.1 <;> omega

private def providerLocal : Dns.Endpoint := ⟨[192, 0, 2, 1], 53⟩
private def providerConfig : Config :=
  { listeners := [providerLocal], sources := [], unicastAddresses := [providerLocal.addr] }
private def oversizedConnection (n : Nat) : Connection :=
  ⟨1, providerLocal, ⟨List.replicate (n + 17) 0, 53000⟩, false, 0, none⟩

/-- The former provider interface checked a fresh listener connection but
placed no bound at all on its peer address. Its old facts held for every
length below; the corrected provider contract rejects that behavior. -/
theorem oversizedConnection_old_shape (n : Nat) :
    (∀ old ∈ ({} : State).connections, old.key ≠ (oversizedConnection n).key) ∧
    (oversizedConnection n).activity = 0 ∧ (oversizedConnection n).negotiatedIdle = none ∧
    ((oversizedConnection n).client = false ∧ (oversizedConnection n).localEndpoint ∈ providerConfig.listeners) := by
  refine ⟨?_, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩
  intro c hc
  cases hc

theorem oversizedConnection_rejected (n : Nat) :
    ¬ InputBelow providerConfig {} (.established (oversizedConnection n)) := by
  intro h
  have hr := h.1.2.2.2.2.2.1
  change (List.replicate (n + 17) (0 : UInt8)).length = 4 ∨
    (List.replicate (n + 17) (0 : UInt8)).length = 16 at hr
  rw [List.length_replicate] at hr
  omega

#print axioms transition_connectionsValid
#print axioms Obligations.connections_valid
#print axioms connection_address_bound
#print axioms oversizedConnection_old_shape
#print axioms oversizedConnection_rejected

end DnsEngine.Interface
