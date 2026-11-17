import ModbusEngineSpec.Agreement

/-! # Memory under peer input

Automatic stream continuations are internal work, not new trusted demands.
They are included in the bound. Client reads stop while the application
has confirmations to consume (`ReadRoom`); TCP retains the unread suffix
[TCP 4.1, 4.3.2, 4.4.1.3]. No queue entry is discarded to enforce a bound.

Trusted application demands can themselves produce confirmations, including
local refusals, without a peer. A peer-driven run begins after any finite
trusted setup and includes reads, timers, closes, service completions, all
internal work and drains. Its bound retains the setup's application debt.
-/

namespace Spec.PeerMemory

open Spec.Interface Spec.Reach Spec.Capacity Spec.Bounds

variable {c : Config} {s t : State}

def idle (s : State) : Nat := (s.streams.filter (fun st => !st.pending)).length

/-- One terminal confirmation per ordinary transaction or idle stream.
A response can additionally yield its stream completion. -/
def load (s : State) : Nat := s.confirmations.length + s.pending.length + idle s

def trustedDemand : Input → Bool
  | .submit .. | .startStream .. => true
  | _ => false

/-- The lower byte-stream interface checks this admission condition before
each client ADU. Other inputs include internal continuation, not a demand. -/
def Admitted (s : State) (i : Input) : Prop :=
  trustedDemand i = false ∧
    ∀ conn env, i = .response conn env → s.confirmations = []

theorem idle_filter (s : State) (pred : StreamSession → Bool) :
    idle { s with streams := s.streams.filter pred } ≤ idle s := by
  exact List.Sublist.length_le (List.Sublist.filter _ List.filter_sublist)

theorem load_fail {p : Pending} (member : p ∈ s.pending) (why : Failure) :
    load (failPending s p why) ≤ load s := by
  have fewer : (s.pending.filter (fun x => x.key != p.key)).length < s.pending.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p, member, by simp⟩
  have streams := idle_filter s (fun st => some st.key != p.stream)
  simp only [idle] at streams
  simp only [load, idle, failPending, retire, List.length_append, List.length_cons, List.length_nil]
  omega

theorem load_close (s : State) (conn : Nat) : load (close s conn) = load s := by
  have hp := length_part Pending.connection conn s.pending
  have hi : (s.streams.filter (fun x => x.connection == conn && !x.pending)).length +
      ((s.streams.filter (fun x => x.connection != conn)).filter
        (fun x => !x.pending)).length =
      (s.streams.filter (fun x => !x.pending)).length := by
    simpa only [List.filter_filter, Bool.and_comm] using
      (length_part StreamSession.connection conn (s.streams.filter (fun x => !x.pending)))
  simp only [load, idle, close, List.length_append, List.length_map]
  omega

theorem load_tick (inv : Inv c s) (d : Nat) : load (tick s d) ≤ load s := by
  unfold tick
  have fold : ∀ (ps : List Pending) (base : State), (ps.map Pending.key).Nodup →
      (∀ q ∈ ps, ∃ x ∈ base.pending, x.key = q.key) →
      load (ps.foldl (expireOne (s.now + d)) base) ≤ load base := by
    intro ps
    induction ps with
    | nil => intro base _ _; exact Nat.le_refl _
    | cons p ps ih =>
      intro base nodup members
      rw [List.foldl_cons]
      rw [List.map_cons, List.nodup_cons] at nodup
      obtain ⟨x, hx, hk⟩ := members p List.mem_cons_self
      have rest : ∀ q ∈ ps, ∃ x ∈ base.pending, x.key = q.key ∧ x.key ≠ p.key := by
        intro q hq
        obtain ⟨x, hx, hk⟩ := members q (List.mem_cons_of_mem _ hq)
        refine ⟨x, hx, hk, fun e => nodup.1 ?_⟩
        rw [← e, hk]; exact List.mem_map_of_mem hq
      refine (ih _ nodup.2 ?_).trans ?_
      · intro q hq
        obtain ⟨x, hx, hk, ne⟩ := rest q hq
        unfold expireOne
        split
        · split
          · split
            · exact ⟨x, List.mem_filter.mpr ⟨hx, by simpa using ne⟩, hk⟩
            · exact ⟨_, List.mem_map_of_mem hx, by split <;> exact hk⟩
          · exact ⟨x, hx, hk⟩
        · exact ⟨x, hx, hk⟩
      · unfold expireOne
        split
        · split
          · split
            · have fewer : (base.pending.filter (fun y => y.key != p.key)).length < base.pending.length :=
                List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp [hk]⟩
              have streams := idle_filter base (fun st => some st.key != p.stream)
              simp only [idle] at streams
              simp only [load, idle, failPending, retire, List.length_append,
                List.length_cons, List.length_nil]
              omega
            · simp [load, idle]
          · exact Nat.le_refl _
        · exact Nat.le_refl _
  exact fold _ _ inv.pendingKeys (fun q hq => ⟨q, hq, rfl⟩)

theorem load_drainTcp (s : State) : load (drainTcp s).2 = load s := by
  cases hq : s.tcp with
  | nil => simp [drainTcp, hq]
  | cons out rest =>
    cases out with
    | request key attempt conn remote env => simp [drainTcp, hq, load, idle]
    | response slot conn env =>
      cases slot with
      | none => simp [drainTcp, hq, load, idle]
      | some key => simp [drainTcp, hq, load, idle]

theorem idle_continue {st : StreamSession} (member : st ∈ s.streams)
    (waiting : st.pending = false) :
    (s.streams.map (fun x => if x.key = st.key then { x with pending := true } else x)
      |>.filter (fun x => !x.pending)).length < idle s := by
  have eq : ∀ xs : List StreamSession,
      ((xs.map (fun x => if x.key = st.key then { x with pending := true } else x)).filter
        (fun x => !x.pending)).length =
      ((xs.filter (fun x => !x.pending)).filter (fun x => x.key != st.key)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases key : x.key = st.key <;> cases hp : x.pending <;>
        simp [key, hp, ih]
  rw [eq]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨st, List.mem_filter.mpr ⟨member, by simp [waiting]⟩, by simp⟩

theorem response_confirmations {conn : Nat} {env : Envelope (Except ResponseError Response)}
    {o : Observation} (ht : Transition c s (.response conn env) o t)
    (empty : s.confirmations = []) : t.confirmations.length ≤ 2 := by
  cases ht with
  | response =>
    unfold acceptResponse
    dsimp only
    repeat' first | (simp [retire, empty]) | (split <;> try dsimp only)
  | _ => simp [failPending, retire, empty]

theorem load_nonresponse {i : Input} {o : Observation} (ht : Transition c s i o t)
    (inv : Inv c s) (untrusted : trustedDemand i = false)
    (other : ∀ conn env, i ≠ .response conn env) : load t ≤ load s := by
  cases ht
  case close => exact (load_close _ _).le
  case unusableClose => exact (load_close _ _).le
  case sendFailed p member sending => exact load_fail member _
  case tick => exact load_tick inv _
  case drainTcp => exact (load_drainTcp _).le
  case continueStream st tid member waiting live room fresh =>
    have fewer := idle_continue member waiting
    simp only [idle] at fewer
    simp only [load, idle, submit, List.length_append, List.length_cons,
      List.length_nil]
    omega
  all_goals first
    | contradiction
    | exact False.elim (other _ _ rfl)
    | exact Nat.le_refl _
    | (simp only [load, idle, retryPending, List.length_map, List.length_tail]; omega)

theorem load_step {data : DataModel} (reach : Steps c (initial data) s)
    {i : Input} {o : Observation} (ht : Transition c s i o t) (admit : Admitted s i) :
    load t ≤ max (load s) (2 + c.clientLimit + c.tcpLimit) := by
  by_cases response : ∃ conn env, i = .response conn env
  · obtain ⟨conn, env, rfl⟩ := response
    have confirms := response_confirmations ht (admit.2 conn env rfl)
    have next := reach.tail ⟨_, _, ht⟩
    have pending := (inv_reach next).clients
    have streams := streams_bounded next
    have idleBound := List.length_filter_le (fun st : StreamSession => !st.pending) t.streams
    simp only [load, idle]
    omega
  · exact (load_nonresponse ht (inv_reach reach) admit.1
      (by simpa using response)).trans (Nat.le_max_left _ _)

/-- Unlike the old `Bounds.Quiet`, this includes every automatic stream
continuation. The only excluded inputs are new trusted application demands;
responses obey the actual TCP read admission rule. -/
inductive Steps (c : Config) : State → State → Prop where
  | refl (s : State) : Steps c s s
  | tail {s t u : State} {i : Input} {o : Observation} (before : Steps c s t)
      (step : Transition c t i o u) (admitted : Admitted t i) : Steps c s u

theorem Steps.toCapacity (run : Steps c s t) : Capacity.Steps c s t := by
  induction run with
  | refl => exact .refl
  | tail _ step _ ih => exact ih.tail ⟨_, _, step⟩

theorem Steps.trans {u : State} (before : Steps c s t) (after : Steps c t u) : Steps c s u := by
  induction after with
  | refl => exact before
  | tail _ step admitted ih => exact ih.tail step admitted

theorem confirmations_bounded {data : DataModel} (reach : Capacity.Steps c (initial data) s)
    (run : Steps c s t) : t.confirmations.length ≤ max (load s) (2 + c.clientLimit + c.tcpLimit) := by
  have bound : load t ≤ max (load s) (2 + c.clientLimit + c.tcpLimit) := by
    induction run with
    | refl => exact Nat.le_max_left _ _
    | @tail t u i o before step admitted ih =>
      have reachable := reach.trans before.toCapacity
      exact (load_step reachable step admitted).trans
        (max_le ih (Nat.le_max_right _ _))
  have : t.confirmations.length ≤ load t := by simp only [load]; omega
  exact this.trans bound

theorem inbound_admitted {σ : Type} {e : Engine σ} (role : Role) (conn : Nat) (s : σ)
    (a : Modbus.Adu) (room : ReadRoom c role (e.view s)) :
    Admitted (e.view s) (e.inbound role conn s a) := by
  cases role with
  | server => exact ⟨rfl, by intro conn env h; cases h⟩
  | client => exact ⟨rfl, fun _ _ _ => room.2⟩

/-- Each ADU a driver admits is a step of the bounded peer execution,
including when many ADUs arrived in a single TCP segment. -/
theorem feed_steps {σ : Type} {e : Engine σ} (h : EngineObligations c e)
    (role : Role) (conn : Nat) (adus : List Modbus.Adu) (s : σ)
    (reach : e.Reachable c s) (wf : ∀ a ∈ adus, a.WellFormed)
    (room : e.FeedRoom c role conn s adus) :
    Steps c (e.view s) (e.view (e.feed role conn s adus)) := by
  induction adus generalizing s with
  | nil => exact .refl _
  | cons a adus ih =>
    have enabled := e.inbound_enabled h role conn s a (wf a List.mem_cons_self) room.1
    have first := h.step s _ reach enabled
    exact (Steps.tail (.refl _) first (inbound_admitted role conn s a room.1)).trans
      (ih _ (.step _ _ reach enabled) (fun a ha => wf a (List.mem_cons_of_mem _ ha)) room.2)

theorem read_steps {σ : Type} {e : Engine σ} (h : EngineObligations c e)
    {role : Role} {conn : Nat} {s t : σ} {b b' : RecvBuffer} {more : Bytes}
    (reach : e.Reachable c s) (read : e.Read c role conn s b more t b') :
    Steps c (e.view s) (e.view t) := by
  cases read with
  | stopped => exact .refl _
  | blocked => exact .refl _
  | needMore _ _ adus _ _ room _ decoded =>
    exact feed_steps h role conn adus s reach (Modbus.Interface.readStream_bytes decoded).1 room
  | error _ _ adus _ hd i _ room errorRoom decoded input =>
    have wf : ∀ a ∈ adus, a.WellFormed := fun a ha =>
      Modbus.Interface.readStream_wellFormed (by rw [decoded]; exact ha)
    have feeds := feed_steps h role conn adus s reach wf room
    cases input with
    | serverUnusable =>
      exact feeds.tail
        (h.step _ _ (e.feed_reachable h _ _ _ _ reach wf room)
          (FrameErrorInput.serverUnusable.enabled c _ errorRoom _ rfl))
        ⟨rfl, by intro conn env hi; cases hi⟩
    | clientClose =>
      exact feeds.tail
        (h.step _ _ (e.feed_reachable h _ _ _ _ reach wf room)
          (FrameErrorInput.clientClose.enabled (hd := hd) c _ errorRoom _ rfl))
        ⟨rfl, by intro conn env hi; cases hi⟩
    | clientDiscard => exact feeds

theorem reachable_steps {σ : Type} {e : Engine σ} (h : EngineObligations c e)
    {s : σ} (reach : e.Reachable c s) :
    ∃ data, Capacity.Steps c (initial data) (e.view s) := by
  induction reach with
  | start data wf => rw [h.start data wf]; exact ⟨data, .refl⟩
  | step s i reach enabled ih =>
    obtain ⟨data, run⟩ := ih
    exact ⟨data, run.tail ⟨_, _, h.step _ _ reach enabled⟩⟩

/-- The application queue bound applies to the real byte read relation,
with no admission or decoder premise left for its caller. -/
theorem read_confirmations_bounded {σ : Type} {e : Engine σ} (h : EngineObligations c e)
    {role : Role} {conn : Nat} {s t : σ} {b b' : RecvBuffer} {more : Bytes}
    (reach : e.Reachable c s) (read : e.Read c role conn s b more t b') :
    (e.view t).confirmations.length ≤ max (load (e.view s)) (2 + c.clientLimit + c.tcpLimit) := by
  obtain ⟨data, run⟩ := reachable_steps h reach
  exact confirmations_bounded run (read_steps h reach read)

/-- Every untrusted execution includes continuation and bounds every
engine queue. Object data has a byte bound as well as an object count.
The receive buffer's independent byte bound is `Agreement.read_memory_bounded`. -/
theorem memory_under_peer_input {data : DataModel}
    (reach : Capacity.Steps c (initial data) s) (run : Steps c s t) :
    t.connections.length ≤ c.transport.connectionLimit ∧
    t.pending.length ≤ c.clientLimit ∧ t.slots.length ≤ c.serverLimit ∧
    t.tcp.length ≤ c.tcpLimit ∧ t.backend.length ≤ c.serverLimit ∧
    t.streams.length ≤ c.tcpLimit ∧
    t.confirmations.length ≤ max (load s) (2 + c.clientLimit + c.tcpLimit) ∧
    ∀ st ∈ t.streams, st.objects.length ≤ 256 ∧
      (st.objects.map (fun o => o.2.length)).sum ≤ 256 * 244 := by
  have reachable := reach.trans run.toCapacity
  obtain ⟨connections, pending, slots, tcp, backend, streams, objects⟩ :=
    Bounds.memory_bounded reachable
  exact ⟨connections, pending, slots, tcp, backend, streams,
    confirmations_bounded reach run,
    fun st hst => ⟨objects st hst, stream_payload_bounded reachable st hst⟩⟩

/-- A stalled application queue is drainable even when no transport work
holds a place. Otherwise the existing progress proof supplies a moving
transition, or the engine is idle and ready for input that fits. -/
theorem no_deadlock {data : DataModel} (wf : data.WellFormed c.caps.supportsIdentification)
    (reach : Capacity.Steps c (initial data) s) :
    (held s = 0 ∧ s.confirmations = []) ∨
      (∃ i o t, Transition c s i o t ∧ Deadlock.Moves c s i t) ∨
      (∃ out t, Transition c s .drainConfirmation (.confirmation (some out)) t ∧
        t.confirmations.length < s.confirmations.length) := by
  by_cases empty : s.confirmations = []
  · rcases Deadlock.no_deadlock wf reach with idle | moves
    · exact Or.inl ⟨idle, empty⟩
    · exact Or.inr (Or.inl moves)
  · cases hq : s.confirmations with
    | nil => exact False.elim (empty hq)
    | cons out rest =>
      refine Or.inr (Or.inr ⟨out, { s with confirmations := rest }, ?_, ?_⟩)
      · simpa only [hq, List.head?_cons, List.tail_cons] using Transition.drainConfirmation (c := c) s
      · simp

example (key : Nat) (tid : Fin 65536) : trustedDemand (.continueStream key tid) = false := rfl

example {s : State} (blocked : s.confirmations ≠ []) : ¬ReadRoom c .client s :=
  fun room => blocked room.2

-- APP 6.21: this object's nine header bytes and 245 data bytes do not fit.
example : ¬PageOk ⟨0, 0, 0, Wire.byte 0, .direct, .basic, 0, [], false⟩
    ⟨.basic, 1, true, 1, [(0, List.replicate 245 (Wire.byte 0))]⟩ := by
  intro h
  have bound : (List.replicate 245 (Wire.byte 0)).length ≤ 244 :=
    h.2.2.1 _ List.mem_cons_self
  rw [List.length_replicate] at bound
  omega

#print axioms confirmations_bounded
#print axioms inbound_admitted
#print axioms read_steps
#print axioms read_confirmations_bounded
#print axioms memory_under_peer_input
#print axioms no_deadlock

end Spec.PeerMemory
