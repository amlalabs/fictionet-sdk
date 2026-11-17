import DhcpEngineSpec.Capacity
import DhcpEngineSpec.ClientOfferBytes
import DhcpEngineSpec.ClientOutputBound
import DhcpEngineSpec.TranslatedCodec

/-! # DHCP engine spec: memory bounds and server progress

Two of the checks every engine spec must pass, stated over every run.

* Memory: `server_memory_bound` and `client_memory_bound` bound every
  list the engines keep, for any sequence of actions, by the configuration
  and the trusted restored database.
* Progress: `server_settles` shows that from every reachable server state
  the output drains, a pending durable write completes, and the result has
  empty output, ready storage and room for the next input; a tick is
  always allowed. `server_drain_enabled` and `server_tick_enabled` are the
  single steps.

These are specification checks, not proofs about an implementation. -/

namespace DhcpEngineSpec.SpecDone

open Dhcp (IPv4)

/-! ## Memory -/

/-- Every list the server keeps is bounded on every run. Committed records
and quarantine marks may start at the trusted restored database and then
grow by at most one per configured address; offers, pending probes and
queued output stay within the configuration. -/
theorem server_memory_bound {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c r now committed unavailable actions observations s) :
    s.bindings.length ≤ committed.length + (c.pools.flatMap (·.addresses)).length ∧
    s.unavailable.length ≤ unavailable.length + (c.pools.flatMap (·.addresses)).length + committed.length ∧
    s.offers.length ≤ c.offerCapacity ∧
    s.checks.length ≤ (c.pools.flatMap (·.addresses)).length ∧
    s.outputs.length + s.afterStored.length ≤ c.outputCapacity :=
  ⟨(Capacity.records_bounded run).1, Capacity.unavailable_bounded run,
    (Capacity.records_bounded run).2, Probes.pending_bounded run, Capacity.output_bounded run⟩

/-- Every list the client keeps is bounded on every run: collected offers
by the offer table, and queued output, with the slots reserved for T1, T2
and expiry, by the output capacity. -/
theorem client_memory_bound {c : ClientConfig} {r : Entropy} {actions : List ClientAction}
    {observations : List ClientObservation} {s : ClientState}
    (run : ClientRun c r actions observations s) :
    s.offers.length ≤ c.offerCapacity ∧ s.outputs.length ≤ c.outputCapacity := by
  refine ⟨ClientCapacity.offers_bounded run, ?_⟩
  have := ClientOutputBound.output_bounded run
  unfold ClientOutputBound.charge at this
  omega

/-- In a run whose receive actions come from UDP payloads, the offer
table has a byte bound in addition to the list and queue bounds. -/
theorem client_memory_bound_datagrams {c : ClientConfig} {r : Entropy}
    {actions : List ClientAction} {observations : List ClientObservation} {s : ClientState}
    (run : ClientRun c r actions observations s)
    (fromWire : ∀ m, .receive m ∈ actions →
      ∃ b w, Interface.Deliverable b w ∧ Interface.ofWire w = some m) :
    s.offers.length ≤ c.offerCapacity ∧ s.outputs.length ≤ c.outputCapacity ∧
      ClientOfferBytes.offerBytes s ≤ c.offerCapacity * ClientOfferBytes.maxOfferBytes :=
  ⟨(client_memory_bound run).1, (client_memory_bound run).2,
    ClientOfferBytes.offers_bounded run fromWire⟩

/-- The same bound applies when packets enter the specification model
through the translated Rust decoder. -/
theorem client_memory_bound_translated {c : ClientConfig} {r : Entropy}
    {actions : List ClientAction} {observations : List ClientObservation} {s : ClientState}
    (run : ClientRun c r actions observations s)
    (fromWire : ∀ m, .receive m ∈ actions → ∃ b, TranslatedCodec.receive b = some m) :
    s.offers.length ≤ c.offerCapacity ∧ s.outputs.length ≤ c.outputCapacity ∧
      ClientOfferBytes.offerBytes s ≤ c.offerCapacity * ClientOfferBytes.maxOfferBytes := by
  apply client_memory_bound_datagrams run
  intro m hm
  obtain ⟨b, hb⟩ := fromWire m hm
  obtain ⟨w, hw, hp⟩ := TranslatedCodec.receive_obligations.1 b m hb
  exact ⟨b, w, hw, hp⟩

#print axioms server_memory_bound
#print axioms client_memory_bound
#print axioms client_memory_bound_datagrams
#print axioms client_memory_bound_translated

/-! ## Server progress -/

/-- No durable write is among these outputs. -/
def NoPersist (os : List ServerOutput) : Prop :=
  ∀ o ∈ os, ∀ bs unavailable, o ≠ .persist bs unavailable

/-- Where the durable write is. Queued: it is the last output. Waiting or
ready: no write is queued, and ready storage holds nothing back. Effects
held behind a write are never writes. -/
def Storage (s : ServerState) : Prop :=
  NoPersist s.afterStored ∧
  match s.storage with
  | .queued => ∃ pre bs unavailable, s.outputs = pre ++ [.persist bs unavailable] ∧ NoPersist pre
  | .waiting => NoPersist s.outputs
  | .ready => NoPersist s.outputs ∧ s.afterStored = []

theorem noPersist_append {a b : List ServerOutput} (ha : NoPersist a) (hb : NoPersist b) :
    NoPersist (a ++ b) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · exact ha o h
  · exact hb o h

theorem noPersist_nil : NoPersist [] := fun _ h => absurd h (by simp)

/-- A step from ready storage that queues one write with one held effect. -/
theorem queued_storage {s : ServerState} {bs : List Binding} {unavailable : List IPv4}
    {held : ServerOutput} (h : NoPersist s.outputs)
    (hheld : ∀ bs unavailable, held ≠ .persist bs unavailable) {t : ServerState}
    (hs : t.storage = .queued) (ha : t.afterStored = [held])
    (ho : t.outputs = s.outputs ++ [.persist bs unavailable]) : Storage t := by
  refine ⟨?_, ?_⟩
  · rw [ha]
    intro o ho
    rw [List.mem_singleton.mp ho]
    exact hheld
  · rw [hs]
    exact ⟨_, _, _, ho, h⟩

/-- A step from ready storage that only appends an output that is no write. -/
theorem ready_storage {s : ServerState} {extra : List ServerOutput} (h : NoPersist s.outputs)
    (hextra : NoPersist extra) {t : ServerState} (hs : t.storage = .ready)
    (ha : t.afterStored = []) (ho : t.outputs = s.outputs ++ extra) : Storage t := by
  refine ⟨by rw [ha]; exact noPersist_nil, ?_⟩
  rw [hs]
  exact ⟨by rw [ho]; exact noPersist_append h hextra, ha⟩

theorem noPersist_one {o : ServerOutput} (h : ∀ bs unavailable, o ≠ .persist bs unavailable) :
    NoPersist [o] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

theorem receive_storage {c : ServerConfig} {r : Entropy} {s t : ServerState} {packet : Received}
    (step : ServerReceive c r s packet t) (hs : s.storage = .ready) (h : NoPersist s.outputs)
    (ha : s.afterStored = []) : Storage t := by
  cases step <;> first
    | (refine ready_storage (extra := []) h noPersist_nil hs ha ?_; exact (List.append_nil _).symm)
    | (refine ready_storage h (noPersist_one ?_) hs ha rfl; intro _ _ e; cases e)
    | (refine queued_storage h ?_ rfl rfl rfl; intro _ _ e; cases e)

theorem probe_storage {c : ServerConfig} {r : Entropy} {s t : ServerState} {a : IPv4}
    {result : ProbeResult} (step : ServerProbe c r s a result t) (hs : s.storage = .ready)
    (h : NoPersist s.outputs) (ha : s.afterStored = []) : Storage t := by
  cases step <;> first
    | (refine ready_storage (extra := []) h noPersist_nil hs ha ?_; exact (List.append_nil _).symm)
    | (refine ready_storage h (noPersist_one ?_) hs ha rfl; intro _ _ e; cases e)
    | (refine queued_storage h ?_ rfl rfl rfl; intro _ _ e; cases e)

theorem tick_storage {s : ServerState} (h : Storage s) (ms : Nat) : Storage (serverTick s ms) := h

/-- Every transition keeps the durable write in its place. -/
theorem transition_storage {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {a : ServerAction} {o : ServerObservation} (step : ServerTransition c r s a o t)
    (h : Storage s) : Storage t := by
  cases step with
  | tick => exact tick_storage h _
  | receive received ready _ =>
    have h' := h.2
    rw [ready] at h'
    exact receive_storage received ready h'.1 h'.2
  | probe ready _ probed =>
    have h' := h.2
    rw [ready] at h'
    exact probe_storage probed ready h'.1 h'.2
  | busyReceive => exact h
  | busyProbe => exact h
  | fullReceive => exact h
  | fullProbe => exact h
  | stored waiting =>
    have h' := h.2
    rw [waiting] at h'
    exact ⟨noPersist_nil, noPersist_append h' h.1, rfl⟩
  | drainEmpty => exact h
  | drain o rest outputs plain =>
    refine ⟨h.1, ?_⟩
    have h' := h.2
    show match s.storage with
      | .queued => ∃ pre bs unavailable, rest = pre ++ [.persist bs unavailable] ∧ NoPersist pre
      | .waiting => NoPersist rest
      | .ready => NoPersist rest ∧ s.afterStored = []
    have tail : NoPersist (o :: rest) → NoPersist rest :=
      fun all x hx => all x (List.mem_cons_of_mem _ hx)
    cases hs : s.storage with
    | queued =>
      rw [hs] at h'
      obtain ⟨pre, bs, unavailable, eq, clean⟩ := h'
      rw [outputs] at eq
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        exact absurd eq.1 (plain bs unavailable)
      | cons first pre =>
        simp only [List.cons_append, List.cons.injEq] at eq
        exact ⟨pre, bs, unavailable, eq.2, fun x hx => clean x (List.mem_cons_of_mem _ hx)⟩
    | waiting =>
      rw [hs] at h'
      rw [outputs] at h'
      exact tail h'
    | ready =>
      rw [hs] at h'
      rw [outputs] at h'
      exact ⟨tail h'.1, h'.2⟩
  | drainStore bs unavailable rest outputs queued =>
    refine ⟨h.1, ?_⟩
    have h' := h.2
    rw [queued] at h'
    obtain ⟨pre, bs', unavailable', eq, clean⟩ := h'
    rw [outputs] at eq
    show NoPersist rest
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      rw [eq.2]
      exact noPersist_nil
    | cons first pre =>
      simp only [List.cons_append, List.cons.injEq] at eq
      exact absurd eq.1.symm (clean first (List.mem_cons_self ..) bs unavailable)

/-- Every reachable server state keeps the durable write in its place. -/
theorem run_storage {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c r now committed unavailable actions observations s) : Storage s := by
  induction run with
  | nil => exact ⟨noPersist_nil, noPersist_nil, rfl⟩
  | append _ step ih => exact transition_storage step ih

theorem run_sound {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c r now committed unavailable actions observations s) : c.Sound := by
  induction run with
  | nil sound _ => exact sound
  | append _ _ ih => exact ih

/-- A tick is allowed in every state. -/
theorem server_tick_enabled (c : ServerConfig) (r : Entropy) (s : ServerState) (ms : Nat) :
    ∃ t, ServerTransition c r s (.tick ms) .consumed t := ⟨_, .tick s ms⟩

/-- A drain is allowed in every state that keeps the durable write in its
place, so in every reachable state: no output is ever stuck at the head. -/
theorem server_drain_enabled (c : ServerConfig) (r : Entropy) {s : ServerState}
    (h : Storage s) : ∃ o t, ServerTransition c r s .drain o t := by
  cases outputs : s.outputs with
  | nil => exact ⟨_, _, .drainEmpty s outputs⟩
  | cons o rest =>
    by_cases plain : ∀ bs unavailable, o ≠ .persist bs unavailable
    · exact ⟨_, _, .drain s o rest outputs plain⟩
    · have write : ∃ bs unavailable, o = .persist bs unavailable := by
        by_contra none
        exact plain fun bs unavailable e => none ⟨bs, unavailable, e⟩
      obtain ⟨bs, unavailable, rfl⟩ := write
      have queued : s.storage = .queued := by
        have h' := h.2
        cases hs : s.storage with
        | queued => rfl
        | waiting =>
          rw [hs, outputs] at h'
          exact absurd rfl (h' _ (List.mem_cons_self ..) bs unavailable)
        | ready =>
          rw [hs, outputs] at h'
          exact absurd rfl (h'.1 _ (List.mem_cons_self ..) bs unavailable)
      exact ⟨_, _, .drainStore s bs unavailable rest outputs queued⟩

/-- Draining output and completing the durable write, in any number. -/
inductive Settles (c : ServerConfig) (r : Entropy) : ServerState → ServerState → Prop where
  | done (s : ServerState) : Settles c r s s
  | drain {s t u : ServerState} {o : ServerOutput} :
      ServerTransition c r s .drain (.output (some o)) t → Settles c r t u → Settles c r s u
  | stored {s t u : ServerState} :
      ServerTransition c r s .stored .consumed t → Settles c r t u → Settles c r s u

theorem Settles.trans {c : ServerConfig} {r : Entropy} {s t u : ServerState}
    (a : Settles c r s t) (b : Settles c r t u) : Settles c r s u := by
  induction a with
  | done => exact b
  | drain step _ ih => exact .drain step (ih b)
  | stored step _ ih => exact .stored step (ih b)

/-- All output drains. Storage that was ready stays ready; a queued write
is handed over and awaits completion. -/
theorem drains (c : ServerConfig) (r : Entropy) :
    ∀ (n : Nat) (s : ServerState), s.outputs.length ≤ n → Storage s →
      ∃ t, Settles c r s t ∧ t.outputs = [] ∧ Storage t ∧ t.afterStored = s.afterStored ∧
        (s.storage = .ready → t.storage = .ready) := by
  intro n
  induction n with
  | zero =>
    intro s short h
    exact ⟨s, .done s, List.eq_nil_of_length_eq_zero (by omega), h, rfl, id⟩
  | succ n ih =>
    intro s short h
    cases outputs : s.outputs with
    | nil => exact ⟨s, .done s, outputs, h, rfl, id⟩
    | cons o rest =>
      have shorter : rest.length ≤ n := by
        rw [outputs] at short
        simp only [List.length_cons] at short
        omega
      by_cases plain : ∀ bs unavailable, o ≠ .persist bs unavailable
      · have step : ServerTransition c r s .drain (.output (some o)) { s with outputs := rest } :=
          .drain s o rest outputs plain
        obtain ⟨t, run, empty, inv, held, ready⟩ :=
          ih { s with outputs := rest } shorter (transition_storage step h)
        exact ⟨t, .drain step run, empty, inv, held, ready⟩
      · have write : ∃ bs unavailable, o = .persist bs unavailable := by
          by_contra none
          exact plain fun bs unavailable e => none ⟨bs, unavailable, e⟩
        obtain ⟨bs, unavailable, rfl⟩ := write
        have queued : s.storage = .queued := by
          have h' := h.2
          cases hs : s.storage with
          | queued => rfl
          | waiting =>
            rw [hs, outputs] at h'
            exact absurd rfl (h' _ (List.mem_cons_self ..) bs unavailable)
          | ready =>
            rw [hs, outputs] at h'
            exact absurd rfl (h'.1 _ (List.mem_cons_self ..) bs unavailable)
        have step : ServerTransition c r s .drain (.output (some (.persist bs unavailable)))
            { s with outputs := rest, storage := .waiting } :=
          .drainStore s bs unavailable rest outputs queued
        obtain ⟨t, run, empty, inv, held, _⟩ :=
          ih { s with outputs := rest, storage := .waiting } shorter (transition_storage step h)
        exact ⟨t, .drain step run, empty, inv, held, fun ready => by rw [queued] at ready; cases ready⟩

/-- No deadlock on the server: from every reachable state, draining the
output and completing the durable write reach a state with no output, no
held effect and ready storage. There the next input has room (it is not
refused as busy or full) and a tick is allowed. -/
theorem server_settles {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c r now committed unavailable actions observations s) :
    ∃ t, Settles c r s t ∧ t.outputs = [] ∧ t.afterStored = [] ∧ t.storage = .ready ∧
      ServerRoom c t ∧ ∀ ms, ∃ u, ServerTransition c r t (.tick ms) .consumed u := by
  have sound := run_sound run
  have room : ∀ t : ServerState, t.outputs = [] → t.afterStored = [] → ServerRoom c t := by
    intro t empty none
    show t.outputs.length + t.afterStored.length + 2 ≤ c.outputCapacity
    rw [empty, none]
    exact sound.1
  obtain ⟨t, first, empty, inv, _, _⟩ := drains c r _ s (le_refl _) (run_storage run)
  cases hs : t.storage with
  | ready =>
    have h' := inv.2
    rw [hs] at h'
    exact ⟨t, first, empty, h'.2, hs, room t empty h'.2, fun ms => server_tick_enabled c r t ms⟩
  | queued =>
    have h' := inv.2
    rw [hs, empty] at h'
    obtain ⟨pre, bs, unavailable', eq, _⟩ := h'
    exact absurd (congrArg List.length eq) (by simp)
  | waiting =>
    have step : ServerTransition c r t .stored .consumed
        { t with storage := .ready, outputs := t.outputs ++ t.afterStored, afterStored := [] } :=
      .stored t hs
    obtain ⟨u, second, empty', inv', held, ready⟩ :=
      drains c r _ _ (le_refl _) (transition_storage step inv)
    have hready := ready rfl
    exact ⟨u, first.trans (.stored step second), empty', held, hready, room u empty' held,
      fun ms => server_tick_enabled c r u ms⟩

#print axioms run_storage
#print axioms server_drain_enabled
#print axioms server_settles

end DhcpEngineSpec.SpecDone
