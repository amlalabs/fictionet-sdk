import DnsCapacity
import DnsClientCapacity
import DnsAliasCapacity
import DnsRetainedServers
import DnsState

/-!
Memory bound for the DNS engine spec.

`Reachable cfg s` is every state the spec reaches from its empty start by
`Transition` steps whose inputs the layers below can supply (`InputBelow`).
A peer chooses the octets, their order and their timing without limit.
What `InputBelow` asks is the engine's own admission: the driver polls for
a message only while `ServerRoom` holds and confirms a connection only
while `CreditRoom` holds, so a refused message stays with TCP or in UDP's
receive buffer (RFC 7766 section 6.2.1.1), and the codec hands over only
what it decoded from at most 65535 received octets.

`reachable_memory` bounds every field of `State` and of each `Pending` by
the configuration. Zone data, a lookup's server list and its question come
from trusted world code and are not peer-grown.
-/

namespace DnsEngine.Interface

/-- The states the engine spec reaches from its start through inputs the
layers below can supply. -/
inductive Reachable (cfg : Config) : State → Prop
  | start : Reachable cfg {}
  | step {s t : State} {i : Input} {o : Option Output} : Reachable cfg s →
      InputBelow cfg s i → Transition cfg s i o t → Reachable cfg t

/-- A run from the start whose inputs the layers below can supply ends in a
reachable state. -/
theorem Run.reachable {cfg : Config} {s t : State} {is : List Input}
    {os : List (Option Output)} (h : Run cfg s is os t) (hs : Reachable cfg s)
    (hb : ∀ (pre : List Input) (i : Input) (post : List Input) (mid : State)
      (pos : List (Option Output)), is = pre ++ i :: post → Run cfg s pre pos mid →
      InputBelow cfg mid i) : Reachable cfg t := by
  induction h with
  | nil => exact hs
  | @cons s mid final i is o os step _ ih =>
    have hi : InputBelow cfg s i := hb [] i is s [] rfl (Admission.Run.nil s)
    refine ih (Reachable.step hs hi step) ?_
    intro pre j post m pos he hr
    exact hb (i :: pre) j post m (o :: pos) (by rw [he]; rfl) (Admission.Run.cons step hr)

/-- Every state of an implementation that meets the obligations shows a
reachable spec state. -/
theorem Obligations.reachable {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : Reachable cfg (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    exact Reachable.start
  | step st i hr hi ih => exact Reachable.step ih hi (h.refines cfg hc st i hr hi)

/-- RFC 7766 section 6.2.1.1: the held server questions number at most
`maxPending`, and each was decoded from at most 65535 received octets. -/
def AskedBounded (cfg : Config) (s : State) : Prop :=
  s.asked.length ≤ cfg.maxPending ∧ ∀ a ∈ s.asked, ∃ size, MessageBelow a.query size

theorem AskedBounded.sub {cfg : Config} {s t : State} (hs : AskedBounded cfg s)
    (h : t.asked.Sublist s.asked) : AskedBounded cfg t :=
  ⟨Nat.le_trans h.length_le hs.1, fun a ha => hs.2 a (h.subset ha)⟩

theorem AskedBounded.held {cfg : Config} {s t : State} (h : SameHeld s t)
    (hs : AskedBounded cfg s) : AskedBounded cfg t :=
  hs.sub (by rw [h.1]; exact List.Sublist.refl _)

theorem receive_askedBounded {cfg : Config} {r : Route} {m : Dns.Message} {size : Nat}
    {s t : State} (h : Receive cfg r m size s t) (hm : MessageBelow m size)
    (hs : AskedBounded cfg s) : AskedBounded cfg t := by
  cases h with
  | question reply _ _ _ _ hroom =>
    refine ⟨?_, ?_⟩
    · simp only [keepQuestion, List.length_append, List.length_cons, List.length_nil]
      omega
    · intro a ha
      simp only [keepQuestion, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hs.2 a ha
      · exact ⟨size, hm⟩
  | finish p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_finish _ p _))
  | canonical p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | truncated p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | ednsFallback p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | ednsFail p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_finish _ p _))
  | serverFault p e imm =>
    exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_removeServer _ p e imm))
  | _ => exact hs

theorem transition_askedBounded {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hs : AskedBounded cfg s) :
    AskedBounded cfg t := by
  cases h with
  | receive _ r m size _ hr =>
    have hm : MessageBelow m size := by
      cases r with
      | udp => exact hi.2.2
      | tcp => exact hi.2
    exact receive_askedBounded hr hm (hs.held (sameHeld_touch s r))
  | malformed r => exact hs.held ((sameHeld_touch s r).trans (sameHeld_of rfl rfl rfl))
  | closed => exact hs.sub List.filter_sublist
  | abortConnection =>
    split
    · exact hs.sub List.filter_sublist
    · exact hs
  | answer =>
    refine hs.sub ?_
    rw [touch_asked]
    exact List.filter_sublist
  | tick _ _ _ _ ha =>
    refine hs.sub ?_
    rw [closeIdle_noAsked (answerAll_done ha)]
    exact List.nil_sublist _
  | _ => exact hs

/-- What bounds the engine's memory. Each field is an invariant of every
reachable state (`reachable_memory`). -/
structure MemoryBounded (cfg : Config) (s : State) : Prop where
  /-- Queued outputs, held questions, connections, pending opens and the
  outputs live lookups have reserved. -/
  retained : retainedCredits s ≤ cfg.maxRetained
  /-- Held questions plus queued replies. -/
  server : serverRetained s ≤ cfg.maxQueued
  /-- Held questions and the octets each was decoded from. -/
  asked : AskedBounded cfg s
  /-- The entropy slot and the RTT cache. -/
  histories : HistoriesBounded s
  /-- Each lookup's attempts, sent-server history and server round. -/
  traces : TracesBounded cfg s
  /-- Each lookup's retained CNAME records and visited names. -/
  aliases : AliasesBounded cfg s
  /-- Each lookup's failed-server set. -/
  removed : RemovedBound s
  /-- Lookup results waiting in the output queue. -/
  results : ResultsBounded cfg s
  /-- One lookup per handle. -/
  unique : UniqueHandles s.lookups
  /-- Outstanding lookups (RFC 5452 section 9.2). -/
  lookups : s.lookups.length ≤ cfg.maxLookups

theorem memoryBounded_start (cfg : Config) : MemoryBounded cfg {} where
  lookups := Nat.zero_le _
  retained := Nat.zero_le _
  server := Nat.zero_le _
  asked := ⟨Nat.zero_le _, fun _ ha => by cases ha⟩
  histories := ⟨by decide, by decide⟩
  traces := fun _ hp => by cases hp
  aliases := fun _ hp => by cases hp
  removed := fun _ hp => by cases hp
  results := fun _ ho => by cases ho
  unique := fun _ hp => by cases hp

/-- One step on an input the layers below can supply keeps every bound. -/
theorem transition_memoryBounded {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hs : MemoryBounded cfg s) :
    MemoryBounded cfg t where
  retained := transition_retainedCredits h hi hs.unique hs.retained
  server := transition_serverRetained h hi hs.server
  asked := transition_askedBounded h hi hs.asked
  histories := transition_historiesBounded h hi hs.histories
  traces := transition_tracesBounded h hs.traces
  aliases := transition_aliasesBounded h hi hs.aliases
  removed := transition_removedBound h hs.removed
  results := transition_resultsBounded h hi hs.results hs.aliases
  unique := transition_uniqueHandles h hs.unique
  lookups := transition_lookupsBounded h hs.lookups

/-- Memory bound: every reachable state of the engine spec is bounded, for
every configuration and every input sequence the layers below can supply. -/
theorem reachable_memory {cfg : Config} {s : State} (h : Reachable cfg s) :
    MemoryBounded cfg s := by
  induction h with
  | start => exact memoryBounded_start cfg
  | step _ hi ht ih => exact transition_memoryBounded ht hi ih

/-- RFC 5452 section 9.2: a reachable state holds at most `maxLookups`
outstanding lookups. -/
theorem reachable_lookups {cfg : Config} {s : State} (h : Reachable cfg s) :
    s.lookups.length ≤ cfg.maxLookups :=
  (reachable_memory h).lookups

/-- The bound field by field. Top level: lookups within `maxLookups`;
lookups, held questions,
connections, pending opens and queued outputs within `maxRetained`; held
questions within `maxPending`; held questions plus queued replies within
`maxQueued`; one entropy draw; 1024 RTT entries. Per lookup: attempts,
sent-server history and round within `workLimit`; failed servers within
the caller's server list; CNAME records and visited names within
`workLimit * (receivedRecordLimit + 1)`. Per held question: decoded from at
most 65535 octets. Per queued result: its records within
`receivedRecordLimit` and its alias chain within the lookup's bound. -/
theorem MemoryBounded.fields {cfg : Config} {s : State} (h : MemoryBounded cfg s) :
    s.lookups.length ≤ cfg.maxLookups ∧
    s.lookups.length ≤ cfg.maxRetained ∧
    s.asked.length ≤ cfg.maxPending ∧
    s.asked.length + (s.output.filter Output.isResponse).length ≤ cfg.maxQueued ∧
    s.connections.length ≤ cfg.maxRetained ∧
    s.opening.length ≤ cfg.maxRetained ∧
    s.output.length ≤ cfg.maxRetained ∧
    s.draws.length ≤ 1 ∧
    s.rtts.length ≤ 1024 ∧
    (∀ p ∈ s.lookups,
      p.attempts.length ≤ cfg.workLimit ∧ p.sentTo.length ≤ cfg.workLimit ∧
      p.round.length ≤ cfg.workLimit ∧ p.remaining ≤ cfg.workLimit ∧
      p.removed.length ≤ p.request.servers.length ∧
      p.aliases.length ≤ cfg.workLimit * (receivedRecordLimit + 1) ∧
      p.seen.length ≤ cfg.workLimit * (receivedRecordLimit + 1)) ∧
    (∀ a ∈ s.asked, ∃ size, MessageBelow a.query size) ∧
    (∀ o ∈ s.output, OutputResultSize cfg o) := by
  obtain ⟨ho, ha, hc, hop, hl⟩ := retained_lists_bound h.retained
  refine ⟨h.lookups, hl, h.asked.1, h.server, hc, hop, ho, h.histories.1, h.histories.2, ?_, h.asked.2,
    h.results⟩
  intro p hp
  obtain ⟨hat, hst, hrd⟩ := h.traces p hp
  obtain ⟨hal, hseen, _⟩ := h.aliases p hp
  exact ⟨by omega, by omega, by omega, by omega, h.removed p hp, hal, by omega⟩

/-- The same bound for a run: from the start, any inputs the layers below
can supply end in a bounded state. -/
theorem run_memory_bound {cfg : Config} {t : State} {is : List Input}
    {os : List (Option Output)} (h : Run cfg {} is os t)
    (hb : ∀ (pre : List Input) (i : Input) (post : List Input) (mid : State)
      (pos : List (Option Output)), is = pre ++ i :: post → Run cfg {} pre pos mid →
      InputBelow cfg mid i) : MemoryBounded cfg t :=
  reachable_memory (h.reachable Reachable.start hb)

/-- Every state of an implementation that meets the obligations is bounded. -/
theorem Obligations.memory_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : MemoryBounded cfg (impl.view st) :=
  reachable_memory (h.reachable hc hr)

#print axioms reachable_memory
#print axioms reachable_lookups
#print axioms MemoryBounded.fields
#print axioms run_memory_bound
#print axioms Obligations.memory_bound

end DnsEngine.Interface
