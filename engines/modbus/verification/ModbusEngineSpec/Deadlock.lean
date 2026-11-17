import ModbusEngineSpec.Satisfiable
import ModbusEngineSpec.Bounds

/-! # No deadlock

From every state reached from `initial`, the engine can go on. Either no
admitted work holds a place (`held s = 0`), so every input that fits is
taken, or a named step is enabled and moves the work it names
(`no_deadlock`):

* the output queue is not empty, and TCP management's drain takes its
  head [TCP 4.4.1.1, 4.4.2.5];
* a step of the engine's own is due: queue a ready reply, answer a
  failing request, retry, continue a stream [TCP 4.4.1.1, 4.4.2.5;
  APP 6.21];
* a service is executing with nothing wrong, and the backend's result is
  taken [TCP 4.4.2.3-4];
* a request is being sent, and TCP management's send result is taken
  [TCP 4.4.1.1];
* a request awaits its response, and the clock reaches its deadline
  [TCP 4.4.1.1, 4.4.1.4].

Nothing else can hold a place: a queued request is in the output queue,
and an idle stream that cannot continue has a transaction ahead of it.
These are spec-only facts: no translation is imported. -/

namespace Spec.Deadlock

open Spec Spec.Reach Spec.Capacity Spec.Interface Spec.Satisfiable Spec.Bounds

variable {c : Config} {s t : State}

/-! ## The device data stays well formed -/

theorem data_tick (s : State) (d : Nat) : (tick s d).data = s.data :=
  fold_proj (·.data) (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ _

theorem data_accept (s : State) (p : Pending) (unit : Byte) (r : Response) :
    (acceptResponse s p unit r).data = s.data := by
  unfold acceptResponse
  dsimp only
  repeat' first | rfl | (split <;> try dsimp only)

theorem data_drain (s : State) : (drainTcp s).2.data = s.data := by
  cases hq : s.tcp with
  | nil => simp [drainTcp, hq]
  | cons out rest =>
    cases out with
    | request key attempt cn r adu => simp [drainTcp, hq]
    | response slot cn adu =>
      cases slot with
      | none => simp [drainTcp, hq]
      | some key => simp [drainTcp, hq]

theorem data_step {i : Input} {o : Observation} (ht : Transition c s i o t)
    (h : s.data.WellFormed c.caps.supportsIdentification) :
    t.data.WellFormed c.caps.supportsIdentification := by
  cases ht
  all_goals first
    | exact h
    | assumption
    | (rw [data_tick]; exact h)
    | (rw [data_accept]; exact h)
    | (rw [data_drain]; exact h)

theorem data_reach {data : DataModel} (wf : data.WellFormed c.caps.supportsIdentification)
    (h : Steps c (initial data) s) : s.data.WellFormed c.caps.supportsIdentification := by
  induction h with
  | refl => exact wf
  | tail _ step ih => obtain ⟨_, _, hs⟩ := step; exact data_step hs ih

/-! ## What holds a place -/

/-- Work that waits for a neighbor: the backend, TCP management, or the
peer and the response timer. -/
inductive Waits (s : State) : Prop where
  | backend (x : Slot) (q : Request) (member : x ∈ s.slots) (executing : x.phase = .executing q)
      (ok : ¬Bad s q)
  | send (p : Pending) (member : p ∈ s.pending) (sending : p.phase = .sending)
  | reply (p : Pending) (deadline : Nat) (member : p ∈ s.pending)
      (awaiting : p.phase = .awaiting deadline)

/-- Every reachable state holds no work, has output to drain, has a step
of the engine's own due, or waits for a neighbor. -/
theorem classify (inv : Inv c s) :
    held s = 0 ∨ s.tcp ≠ [] ∨ (∃ w, Cand c s w) ∨ Waits s := by
  by_cases hq : s.tcp = []
  swap
  · exact Or.inr (Or.inl hq)
  by_cases hs : s.slots = []
  · by_cases hp : s.pending = []
    · by_cases hi : s.streams.filter (fun st => !st.pending) = []
      · left; simp [held, hq, hs, hp, hi]
      · obtain ⟨st, hst⟩ := List.exists_mem_of_ne_nil _ hi
        have hst' := List.mem_filter.mp hst
        refine Or.inr (Or.inr (Or.inl ⟨.stream st.key, st, hst'.1, rfl, by simpa using hst'.2, ?_⟩))
        rw [hp]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one c.limits.1
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hp
      cases hph : p.phase with
      | queued =>
        obtain ⟨r, adu, hm⟩ := inv.reqQueued p hp hph
        rw [hq] at hm
        cases hm
      | sending => exact Or.inr (Or.inr (Or.inr (.send p hp hph)))
      | awaiting d => exact Or.inr (Or.inr (Or.inr (.reply p d hp hph)))
      | retryReady => exact Or.inr (Or.inr (Or.inl ⟨.retry p.key, p, hp, rfl, hph⟩))
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hs
    cases hph : x.phase with
    | ready r =>
      exact Or.inr (Or.inr (Or.inl ⟨.reply x.key, x, hx, rfl, ⟨r, hph⟩, by rw [hq]; simp⟩))
    | executing q =>
      by_cases bad : Bad s q
      · exact Or.inr (Or.inr (Or.inl ⟨.error x.key, x, hx, rfl, q, hph, bad⟩))
      · exact Or.inr (Or.inr (Or.inr (.backend x q hx hph bad)))

/-! ## Each of them moves -/

/-- TCP management's drain takes the head of a queue that is not empty. -/
theorem drain_moves (hq : s.tcp ≠ []) :
    ∃ out t, Transition c s .drainTcp (.tcp (some out)) t ∧ t.tcp.length < s.tcp.length := by
  cases hq' : s.tcp with
  | nil => exact absurd hq' hq
  | cons out rest =>
    refine ⟨out, (drainTcp s).2, ?_, ?_⟩
    · have h := Transition.drainTcp (c := c) s
      have e : (drainTcp s).1 = some out := by simp [drainTcp, hq']
      rw [e] at h
      exact h
    · rw [drainTcp_tcp, hq']; simp

/-- A due step of the engine's own is enabled, and once taken is no
longer due. -/
theorem work_moves (inv : Inv c s) {w : Work} (hw : Cand c s w) :
    ∃ o t, Transition c s (inputOf s w) o t ∧ ¬Cand c t w := by
  obtain ⟨o, t, ht⟩ := (cand_enabled inv hw).2
  exact ⟨o, t, ht, served hw ht⟩

theorem confined_refl (caps : Capabilities) (q : Request) (m : DataModel) : Confined caps q m m :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The backend's result for an executing service is taken. A failure
that changes nothing is always one; a success is taken whenever it is
the service's execution (`Transition.success`). The reply is then ready. -/
theorem backend_moves (inv : Inv c s) (wf : s.data.WellFormed c.caps.supportsIdentification)
    {x : Slot} {q : Request} (member : x ∈ s.slots) (executing : x.phase = .executing q)
    (ok : ¬Bad s q) :
    ∃ o t, Transition c s (.failure x.key s.data) o t ∧
      ∀ y ∈ t.slots, y.key = x.key → ∃ r, y.phase = .ready r := by
  obtain ⟨stateOk, address, value⟩ := Classical.not_not.mp ok
  have effect : FailureEffect c.caps q s.data s.data := by
    unfold FailureEffect
    split <;> first | trivial | exact confined_refl _ _ _
  refine ⟨_, _, Transition.failure s x q s.data ⟨member, executing, inv.slotOpen x member⟩
    address value stateOk effect wf, ?_⟩
  intro y hy hk
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
  split
  · exact ⟨_, rfl⟩
  · rename_i ne; simp [ne] at hk

/-- TCP management's send result is taken, and starts the response timer. -/
theorem send_moves {p : Pending} (member : p ∈ s.pending) (sending : p.phase = .sending) :
    ∃ o t, Transition c s (.sendResult p.key p.attempt true) o t ∧
      ∀ y ∈ t.pending, y.key = p.key → y.phase = .awaiting (s.now + c.timeoutMs) := by
  refine ⟨_, _, Transition.sendOk s p member sending, ?_⟩
  intro y hy hk
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
  split
  · rfl
  · rename_i ne; simp [ne] at hk

/-- When the clock reaches a response deadline the transaction no longer
waits: it is ready to retry, or it has failed and is gone. -/
theorem tick_expires (inv : Inv c s) {p : Pending} (member : p ∈ s.pending) {deadline : Nat}
    (awaiting : p.phase = .awaiting deadline) (d : Nat) (due : deadline ≤ s.now + d) :
    ∀ y ∈ (tick s d).pending, y.key = p.key → y.phase = .retryReady := by
  unfold tick
  have fold : ∀ (ps : List Pending) (base : State), (ps.map Pending.key).Nodup →
      (∀ q ∈ ps, ∀ x ∈ base.pending, x.key = q.key → x.phase = q.phase) →
      (p ∈ ps ∨ (p.key ∉ ps.map Pending.key ∧
        ∀ y ∈ base.pending, y.key = p.key → y.phase = .retryReady)) →
      ∀ y ∈ (ps.foldl (expireOne (s.now + d)) base).pending, y.key = p.key →
        y.phase = .retryReady := by
    intro ps
    induction ps with
    | nil =>
      intro base _ _ h
      rcases h with h | h
      · cases h
      · exact h.2
    | cons q ps ih =>
      intro base nodup same h
      rw [List.map_cons, List.nodup_cons] at nodup
      rw [List.foldl_cons]
      have keep : ∀ x ∈ (expireOne (s.now + d) base q).pending, x.key ≠ q.key →
          x ∈ base.pending := by
        intro x hx ne
        unfold expireOne at hx
        split at hx
        · split at hx
          · split at hx
            · exact (List.mem_filter.mp hx).1
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
              by_cases e : z.key = q.key
              · simp [e] at ne
              · simpa [e] using hz
          · exact hx
        · exact hx
      apply ih _ nodup.2
      · intro r hr x hx e
        have ne : x.key ≠ q.key := by
          rw [e]; intro e'; exact nodup.1 (e' ▸ List.mem_map_of_mem hr)
        exact same r (List.mem_cons_of_mem _ hr) x (keep x hx ne) e
      · rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · right
            refine ⟨nodup.1, ?_⟩
            intro y hy hk
            unfold expireOne at hy
            simp only [awaiting, due, ite_true] at hy
            split at hy
            · have := (List.mem_filter.mp hy).2
              simp [hk] at this
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
              by_cases e : z.key = p.key
              · simp [e]
              · simp [e] at hk
          · exact Or.inl h
        · right
          have ne : p.key ≠ q.key := fun e => h.1 (by rw [List.map_cons, e]; exact List.mem_cons_self)
          refine ⟨fun hm => h.1 (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hm), ?_⟩
          intro y hy hk
          exact h.2 y (keep y hy (by rw [hk]; exact ne)) hk
  exact fold _ _ inv.pendingKeys
    (fun q hq x hx e => by rw [pending_unique inv hx hq e]) (Or.inl member)

/-- The clock is always taken, and at its deadline an awaited response is
waited for no longer [TCP 4.4.1.1, 4.4.1.4]. -/
theorem timer_moves (inv : Inv c s) {p : Pending} (member : p ∈ s.pending) {deadline : Nat}
    (awaiting : p.phase = .awaiting deadline) :
    ∃ o t, Transition c s (.tick (deadline - s.now)) o t ∧
      ∀ y ∈ t.pending, y.key = p.key → y.phase = .retryReady :=
  ⟨_, _, Transition.tick s _, tick_expires inv member awaiting _ (by omega)⟩

/-! ## No deadlock -/

/-- A step that moves the work it names. -/
def Moves (c : Config) (s : State) (i : Input) (t : State) : Prop :=
  (i = .drainTcp ∧ t.tcp.length < s.tcp.length) ∨
  (∃ w, Cand c s w ∧ i = inputOf s w ∧ ¬Cand c t w) ∨
  (∃ x ∈ s.slots, (∃ q, x.phase = .executing q) ∧ i = .failure x.key s.data ∧
    ∀ y ∈ t.slots, y.key = x.key → ∃ r, y.phase = .ready r) ∨
  (∃ p ∈ s.pending, p.phase = .sending ∧ i = .sendResult p.key p.attempt true ∧
    ∀ y ∈ t.pending, y.key = p.key → y.phase = .awaiting (s.now + c.timeoutMs)) ∨
  (∃ p ∈ s.pending, ∃ deadline, p.phase = .awaiting deadline ∧ i = .tick (deadline - s.now) ∧
    ∀ y ∈ t.pending, y.key = p.key → y.phase = .retryReady)

/-- From every reachable state the engine can go on: no admitted work
holds a place, or a drain, a step of the engine's own, a backend result,
a send result or the clock is taken and moves the work it names
[TCP 4.4 figures 11-17]. -/
theorem no_deadlock {data : DataModel} (wf : data.WellFormed c.caps.supportsIdentification)
    (h : Steps c (initial data) s) :
    held s = 0 ∨ ∃ i o t, Transition c s i o t ∧ Moves c s i t := by
  have inv := inv_reach h
  rcases classify inv with idle | hq | ⟨w, hw⟩ | waits
  · exact Or.inl idle
  · obtain ⟨out, t, ht, lt⟩ := drain_moves (c := c) hq
    exact Or.inr ⟨_, _, t, ht, Or.inl ⟨rfl, lt⟩⟩
  · obtain ⟨o, t, ht, done⟩ := work_moves inv hw
    exact Or.inr ⟨_, o, t, ht, Or.inr (Or.inl ⟨w, hw, rfl, done⟩)⟩
  · cases waits with
    | backend x q member executing ok =>
      obtain ⟨o, t, ht, ready⟩ := backend_moves inv (data_reach wf h) member executing ok
      exact Or.inr ⟨_, o, t, ht, Or.inr (Or.inr (Or.inl ⟨x, member, ⟨q, executing⟩, rfl, ready⟩))⟩
    | send p member sending =>
      obtain ⟨o, t, ht, timed⟩ := send_moves (c := c) member sending
      exact Or.inr ⟨_, o, t, ht, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, member, sending, rfl, timed⟩)))⟩
    | reply p deadline member awaiting =>
      obtain ⟨o, t, ht, expired⟩ := timer_moves inv member awaiting
      exact Or.inr ⟨_, o, t, ht,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨p, member, deadline, awaiting, rfl, expired⟩)))⟩

/-- With no work holding a place, every request the codec can deliver on
a server connection is taken, and every response is [TCP 4.1, 4.3.2,
4.4.1.3, 4.4.2.2]. -/
theorem idle_accepts (idle : held s = 0) (conn : Nat) :
    (∀ (a : Modbus.Adu), a.WellFormed →
      Enabled c s (.indication conn (envelopeOf a (indicationOf a.pdu)))) ∧
    (∀ env, Enabled c s (.response conn env)) := by
  have room : TcpRoom c s := by unfold TcpRoom; rw [idle]; exact c.tcpPositive
  refine ⟨fun a ha => ?_, fun env => response_enabled c s conn env⟩
  have hin := indicationWith_sound ha
  refine ServerInbound.enabled c s conn hin room (fun fc probes hpdu => ?_)
  obtain ⟨ind, hind, -, -, -, hpdu'⟩ := hin
  rw [hpdu'] at hpdu
  subst hpdu
  obtain ⟨p, hp, hf⟩ := addressErrorsFail a.pdu fc probes hind
  exact ⟨p, hp, hf _⟩

#print axioms no_deadlock
#print axioms idle_accepts

end Spec.Deadlock
