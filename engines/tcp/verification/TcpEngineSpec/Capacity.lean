import TcpEngineSpec

/-!
Output memory and progress of one TCP engine (`EngineStep`, `Run`).

Memory. Every state of a `Run` holds at most `ipCapacity` IP requests and
deferred segments together, and at most `userCapacity` application results,
whatever the peer, the application and the clock do (`run_fits`). The
capacities never change (`run_capacity`). An input whose result does not
fit is not taken; that is the only refusal.

Progress. Draining is always possible and empties both queues
(`drain_all`). An event is taken exactly when its result fits, and on a
drained engine that is a count of the step's own output
(`drained_event_iff`). The timer relation is never stuck: with the clock
allowed to reach the target, a tick either ends, or fires the next due
timer, or stops at a timer whose output has no place (`timer_enabled`).
-/

namespace TcpSpec

/-! ## What `enqueue` keeps and adds -/

theorem foldl_keeps {α β : Type} (P : β → Prop) (f : β → α → β)
    (step : ∀ b a, P b → P (f b a)) (l : List α) (init : β) (start : P init) :
    P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact start
  | cons a rest ih => exact ih (f init a) (step init a start)

/-- An effect that goes to the IP queue; the others go to the application. -/
def Effect.toIp : Effect → Bool
  | .segment _ | .negativeAdvice | .pathDiscovery | .pathAck _ => true
  | _ => false

/-- The IP requests among a step's effects. -/
def ipCount (effects : List Effect) : Nat :=
  (effects.map (fun e => if e.toIp then 1 else 0)).sum

/-- The application results among a step's effects. -/
def userCount (effects : List Effect) : Nat :=
  (effects.map (fun e => if e.toIp then 0 else 1)).sum

theorem foldl_count {α β : Type} (measure : β → Nat) (weight : α → Nat) (f : β → α → β)
    (step : ∀ b a, measure (f b a) = measure b + weight a) (l : List α) (init : β) :
    measure (l.foldl f init) = measure init + (l.map weight).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, step, List.map_cons, List.sum_cons]
    omega

/-- Queueing a result changes no capacity. -/
theorem enqueue_capacity (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).ipCapacity = before.ipCapacity ∧
      (enqueue before result).userCapacity = before.userCapacity ∧
      (enqueue before result).batchReserve = before.batchReserve := by
  unfold enqueue
  dsimp only
  apply foldl_keeps (fun out : Engine => out.ipCapacity = before.ipCapacity ∧
    out.userCapacity = before.userCapacity ∧ out.batchReserve = before.batchReserve)
  · intro out effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl, rfl⟩

/-- 1 when queueing `effect` onto `out` puts a bare ACK in place of the
newest IP request (`replacesQueuedAck`), else 0. -/
def replaces (before : Engine) (t : Tcb) (out : Engine) : Effect → Nat
  | .segment p => if replacesQueuedAck t out.ipQueue (outgoingOf before t p).segment then 1 else 0
  | _ => 0

/-- How many of `effects`, queued in order onto `out`, replace a queued bare
ACK. -/
def replacements (before : Engine) (t : Tcb) : Engine → List Effect → Nat
  | _, [] => 0
  | out, effect :: rest =>
    replaces before t out effect + replacements before t (enqueueEffect before t out effect) rest

/-- How many effects of `result` replace a queued bare ACK as `enqueue`
queues them: `replacements` from the engine `enqueue` folds from, with
`enqueue`'s TCB (its lets, word for word). -/
def enqueueReplaced (before : Engine) (result : Tcb × List Effect) : Nat :=
  let saved := if before.tcb.state = .timeWait ∧ result.1.state = .synReceived then
    some before.tcb else before.previousTimeWait
  let result := if before.tcb.state = .synReceived ∧ result.1.state = .listen then
    match saved with
    | some old =>
      (enterTimeWait { old with now := result.1.now, deferredSegments := [] }, result.2)
    | none => result
    else result
  let saved := if result.1.state = .synReceived then saved else none
  replacements before result.1 { before with tcb := result.1, previousTimeWait := saved } result.2

/-- A replacement needs a request to replace. -/
theorem replacesQueuedAck_nonempty {t : Tcb} {queue : List IpOutput} {p : Segment}
    (h : replacesQueuedAck t queue p = true) : queue ≠ [] := by
  intro empty
  subst empty
  simp [replacesQueuedAck] at h

/-- One effect: it adds one request to the IP queue, less one when it
replaces the newest, or one result to the application queue. -/
theorem enqueueEffect_lengths (before : Engine) (t : Tcb) (out : Engine) (effect : Effect) :
    (enqueueEffect before t out effect).ipQueue.length + replaces before t out effect =
        out.ipQueue.length + (if effect.toIp then 1 else 0) ∧
      (enqueueEffect before t out effect).userQueue.length =
        out.userQueue.length + (if effect.toIp then 0 else 1) := by
  cases effect with
  | segment p =>
    by_cases h : replacesQueuedAck t out.ipQueue (outgoingOf before t p).segment = true
    · have pos : 0 < out.ipQueue.length :=
        List.length_pos_iff.mpr (replacesQueuedAck_nonempty h)
      refine ⟨?_, rfl⟩
      simp only [enqueueEffect, replaces, Effect.toIp, h, ite_true, List.length_append,
        List.length_dropLast, List.length_singleton]
      omega
    · refine ⟨?_, rfl⟩
      simp only [enqueueEffect, replaces, Effect.toIp, h, Bool.false_eq_true, ite_false,
        ite_true, List.length_append, List.length_singleton, Nat.add_zero]
  | _ => simp [enqueueEffect, replaces, Effect.toIp]

/-- Queueing effects in order: each goes to exactly one queue, and the IP
queue grows by its requests less the replaced bare ACKs. -/
theorem foldl_enqueue_lengths (before : Engine) (t : Tcb) (effects : List Effect) (out : Engine) :
    (effects.foldl (enqueueEffect before t) out).ipQueue.length +
          replacements before t out effects = out.ipQueue.length + ipCount effects ∧
      (effects.foldl (enqueueEffect before t) out).userQueue.length =
        out.userQueue.length + userCount effects := by
  induction effects generalizing out with
  | nil => simp [replacements, ipCount, userCount]
  | cons effect rest ih =>
    have one := enqueueEffect_lengths before t out effect
    have more := ih (enqueueEffect before t out effect)
    simp only [List.foldl_cons, replacements, ipCount, userCount, List.map_cons,
      List.sum_cons] at more ⊢
    constructor <;> omega

/-- Queueing a result appends each effect to exactly one queue; the IP
queue grows by the result's requests less the bare ACKs that replace the
newest request (`enqueueReplaced`). -/
theorem enqueue_lengths (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).ipQueue.length + enqueueReplaced before result =
        before.ipQueue.length + ipCount result.2 ∧
      (enqueue before result).userQueue.length = before.userQueue.length + userCount result.2 := by
  unfold enqueue enqueueReplaced
  dsimp only
  generalize (if before.tcb.state = .timeWait ∧ result.1.state = .synReceived then
    some before.tcb else before.previousTimeWait) = saved
  cases saved <;> dsimp only <;> repeat' split
  all_goals exact foldl_enqueue_lengths before _ result.2 _

/-- The IP queue grows by at most the result's requests. -/
theorem enqueue_ip_le (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).ipQueue.length ≤ before.ipQueue.length + ipCount result.2 := by
  have := (enqueue_lengths before result).1
  omega

/-! ## Memory: the output queues and the deferred segments -/

/-- Advancing the clock moves no output. -/
theorem advance_fits (s : Engine) (target : Tick) (fits : s.Fits) :
    ({ s with tcb := advance s.tcb target } : Engine).Fits := fits

/-- A tick leaves the engine within its capacities. -/
theorem timerAdvance_fits {s last : Engine} {target : Tick} (timers : TimerAdvance s target last)
    (fits : s.Fits) : last.Fits := by
  cases timers with
  | done s _ _ => exact advance_fits s target fits
  | service _ _ _ _ _ _ _ _ room => exact room
  | blocked s _ _ _ _ => exact advance_fits s target fits

/-- A tick changes no capacity. -/
theorem timerAdvance_capacity {s last : Engine} {target : Tick}
    (timers : TimerAdvance s target last) :
    last.ipCapacity = s.ipCapacity ∧ last.userCapacity = s.userCapacity ∧
      last.batchReserve = s.batchReserve := by
  cases timers with
  | done _ _ _ => exact ⟨rfl, rfl, rfl⟩
  | service s next _ _ _ _ _ result _ =>
    rw [result]
    exact enqueue_capacity s _
  | blocked _ _ _ _ _ => exact ⟨rfl, rfl, rfl⟩

/-- Check 1 for the output side, one step: whatever the input, the engine
    stays within its capacities. Nothing is assumed about the peer. -/
theorem engineStep_fits {src : IssSource} {s next : Engine} {input : Input}
    {observation : Observation} (step : EngineStep src s input observation next)
    (fits : s.Fits) : next.Fits := by
  cases step
  case event room => exact room
  case tick timers => exact timerAdvance_fits timers fits
  case drainIp =>
    refine ⟨?_, fits.2⟩
    have := fits.1
    simp only [List.length_drop]
    omega
  case drainUser =>
    refine ⟨fits.1, ?_⟩
    have := fits.2
    simp only [List.length_drop]
    omega

/-- One step changes no capacity. -/
theorem engineStep_capacity {src : IssSource} {s next : Engine} {input : Input}
    {observation : Observation} (step : EngineStep src s input observation next) :
    next.ipCapacity = s.ipCapacity ∧ next.userCapacity = s.userCapacity ∧
      next.batchReserve = s.batchReserve := by
  cases step
  case event => exact enqueue_capacity s _
  case tick timers => exact timerAdvance_capacity timers
  case drainIp => exact ⟨rfl, rfl, rfl⟩
  case drainUser => exact ⟨rfl, rfl, rfl⟩

/-- The capacities of a run are those it started with. -/
theorem run_capacity {src : IssSource} (r : Run src) (n : Nat) :
    (r.state n).ipCapacity = (r.state 0).ipCapacity ∧
      (r.state n).userCapacity = (r.state 0).userCapacity ∧
      (r.state n).batchReserve = (r.state 0).batchReserve := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have kept := engineStep_capacity (r.follows n)
    exact ⟨kept.1.trans ih.1, kept.2.1.trans ih.2.1, kept.2.2.trans ih.2.2⟩

/-- A run starts within its capacities: the queues are empty, a fresh TCB
    has deferred nothing and no batch is pending. -/
theorem run_start_fits {src : IssSource} (r : Run src) : (r.state 0).Fits := by
  obtain ⟨⟨config, recovery, fresh⟩, _, ip, user, _⟩ := r.initial
  have deferred : (r.state 0).tcb.deferredSegments = [] := by rw [fresh]; rfl
  have batch : (r.state 0).tcb.batchPending = false := by rw [fresh]; rfl
  simp [Engine.Fits, ip, user, deferred, batch]

/-- Check 1 for the output side: in every state of every run, under any
    input sequence, the IP queue and the segments deferred within a batch
    stay within `ipCapacity`, and the application queue within
    `userCapacity`, the capacities the run started with. -/
theorem run_fits {src : IssSource} (r : Run src) (n : Nat) : (r.state n).Fits := by
  induction n with
  | zero => exact run_start_fits r
  | succ n ih => exact engineStep_fits (r.follows n) ih

theorem run_output_bound {src : IssSource} (r : Run src) (n : Nat) :
    (r.state n).ipQueue.length ≤ (r.state 0).ipCapacity ∧
      (r.state n).tcb.deferredSegments.length ≤ (r.state 0).ipCapacity ∧
      (r.state n).userQueue.length ≤ (r.state 0).userCapacity := by
  have fits := run_fits r n
  have kept := run_capacity r n
  unfold Engine.Fits at fits
  rw [kept.1, kept.2.1] at fits
  exact ⟨by omega, by omega, fits.2⟩

/-! ## Progress: draining -/

/-- A finite stretch of the public transition relation. -/
inductive Steps (src : IssSource) : Engine → List Input → List Observation → Engine → Prop where
  | nil (s : Engine) : Steps src s [] [] s
  | cons {s next last : Engine} {input : Input} {observation : Observation}
      {inputs : List Input} {observations : List Observation}
      (head : EngineStep src s input observation next)
      (tail : Steps src next inputs observations last) :
      Steps src s (input :: inputs) (observation :: observations) last

theorem Steps.append {src : IssSource} {s middle last : Engine} {xs ys : List Input}
    {os ps : List Observation} (first : Steps src s xs os middle)
    (second : Steps src middle ys ps last) : Steps src s (xs ++ ys) (os ++ ps) last := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head (ih second)

/-- Draining hands the whole IP queue to IP, in order, and always finishes. -/
theorem drain_ip (src : IssSource) (s : Engine) (queue : List IpOutput) :
    Steps src { s with ipQueue := queue } (List.replicate queue.length .drainIp)
      (queue.map (fun output => .ip (some output))) { s with ipQueue := [] } := by
  induction queue with
  | nil => exact .nil _
  | cons output rest ih => exact .cons (.drainIp _) ih

/-- Draining hands the whole application queue over, in order, and always finishes. -/
theorem drain_user (src : IssSource) (s : Engine) (queue : List Effect) :
    Steps src { s with userQueue := queue } (List.replicate queue.length .drainUser)
      (queue.map (fun output => .user (some output))) { s with userQueue := [] } := by
  induction queue with
  | nil => exact .nil _
  | cons output rest ih => exact .cons (.drainUser _) ih

/-- From any state both queues can be drained completely; the neighbors see
    every queued output once, in order, and nothing else changes. -/
theorem drain_all (src : IssSource) (s : Engine) :
    Steps src s
      (List.replicate s.ipQueue.length .drainIp ++ List.replicate s.userQueue.length .drainUser)
      (s.ipQueue.map (fun output => .ip (some output)) ++
        s.userQueue.map (fun output => .user (some output)))
      { s with ipQueue := [], userQueue := [] } :=
  (drain_ip src s s.ipQueue).append (drain_user src { s with ipQueue := [] } s.userQueue)

/-! ## Progress: events -/

/-- An event is taken exactly when its result fits. On a drained engine the
    result's queues hold only this step's own output, so the test is on
    that output, the segments still deferred and the batch reserve. -/
theorem drained_event_iff (src : IssSource) (s : Engine) (e : Event) (c : Choice)
    (choice : Allowed s.tcb c) (iss : e.freshIss (src.forPair s.pair) s.tcb.now)
    (batch : s.tcb.batchPending = false ∨ ∃ a iss, e = .segment a iss)
    (ip : s.ipQueue = []) (user : s.userQueue = []) :
    EngineStep src s (.event e) .none (enqueue s (step s.tcb c s.tcb.now e)) ↔
      ipCount (step s.tcb c s.tcb.now e).2 +
          (enqueue s (step s.tcb c s.tcb.now e)).tcb.deferredSegments.length +
          (if (enqueue s (step s.tcb c s.tcb.now e)).tcb.batchPending then s.batchReserve else 0) ≤
          s.ipCapacity + enqueueReplaced s (step s.tcb c s.tcb.now e) ∧
        userCount (step s.tcb c s.tcb.now e).2 ≤ s.userCapacity := by
  have lengths := enqueue_lengths s (step s.tcb c s.tcb.now e)
  have kept := enqueue_capacity s (step s.tcb c s.tcb.now e)
  rw [ip, user] at lengths
  have same : (enqueue s (step s.tcb c s.tcb.now e)).Fits ↔
      ipCount (step s.tcb c s.tcb.now e).2 +
          (enqueue s (step s.tcb c s.tcb.now e)).tcb.deferredSegments.length +
          (if (enqueue s (step s.tcb c s.tcb.now e)).tcb.batchPending then s.batchReserve else 0) ≤
          s.ipCapacity + enqueueReplaced s (step s.tcb c s.tcb.now e) ∧
        userCount (step s.tcb c s.tcb.now e).2 ≤ s.userCapacity := by
    unfold Engine.Fits
    rw [lengths.2, kept.1, kept.2.1, kept.2.2]
    simp only [List.length_nil, Nat.zero_add] at lengths ⊢
    have ip := lengths.1
    constructor
    · rintro ⟨a, b⟩
      exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩
      exact ⟨by omega, b⟩
  constructor
  · intro taken
    have fits : ∀ next, EngineStep src s (.event e) .none next → next.Fits := by
      intro next taken
      cases taken
      case event room => exact room
    exact same.mp (fits _ taken)
  · intro room
    exact .event s e c choice iss (Or.inl batch) (same.mpr room)

/-! ## Progress: timers -/

theorem nextDeadline_fold (ds : List Tick) (acc : Option Tick) :
    ∃ m, ds.foldl (fun acc d => some (min (acc.getD d) d)) acc = (if ds = [] then acc else some m) ∧
      (ds ≠ [] → (∀ d ∈ ds, m ≤ d) ∧ (∀ a, acc = some a → m ≤ a) ∧
        (m ∈ ds ∨ acc = some m)) := by
  induction ds generalizing acc with
  | nil => exact ⟨0, rfl, fun h => absurd rfl h⟩
  | cons d rest ih =>
    obtain ⟨m, eq, facts⟩ := ih (some (min (acc.getD d) d))
    by_cases empty : rest = []
    · subst empty
      refine ⟨min (acc.getD d) d, by simp, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro x hx
        rw [List.mem_singleton.mp hx]
        exact min_le_right _ _
      · intro a ha
        rw [ha]
        exact min_le_left _ _
      · cases acc with
        | none => left; simp
        | some a =>
          by_cases order : a ≤ d
          · right; simp [min_eq_left order]
          · left; simp [min_eq_right (le_of_not_ge order)]
    · obtain ⟨below, start, origin⟩ := facts empty
      have first := start _ rfl
      refine ⟨m, by simp [eq, empty], fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact first.trans (min_le_right _ _)
        · exact below x hx
      · intro a ha
        rw [ha] at first
        exact first.trans (min_le_left _ _)
      · rcases origin with inRest | isStart
        · exact Or.inl (List.mem_cons_of_mem _ inRest)
        · have value : m = min (acc.getD d) d := (Option.some.inj isStart).symm
          cases acc with
          | none => left; simp [value]
          | some a =>
            by_cases order : a ≤ d
            · right; simp [value, min_eq_left order]
            · left; simp [value, min_eq_right (le_of_not_ge order)]

/-- The next deadline is the earliest one, when there is any. -/
theorem nextDeadline_earliest (t : Tcb) (d : Tick) (member : d ∈ deadlines t) :
    ∃ m, nextDeadline t = some m ∧ m ≤ d ∧ m ∈ deadlines t := by
  obtain ⟨m, eq, facts⟩ := nextDeadline_fold (deadlines t) none
  have nonempty : deadlines t ≠ [] := List.ne_nil_of_mem member
  obtain ⟨below, _, origin⟩ := facts nonempty
  refine ⟨m, ?_, below d member, ?_⟩
  · unfold nextDeadline
    rw [eq]
    simp [nonempty]
  · rcases origin with h | h
    · exact h
    · cases h

/-- Every supplied forward time has a complete, finite timer step. The
service branch is one actual poll, rather than a premise asking for a
recursive run whose termination has not been established. -/
theorem timer_enabled (s : Engine) (target : Tick) (forward : s.tcb.now ≤ target) :
    ∃ next, TimerAdvance s target next := by
  by_cases clear : ∀ d ∈ deadlines s.tcb, target < d
  · exact ⟨_, .done s target forward clear⟩
  · obtain ⟨d, member, due⟩ : ∃ d, d ∈ deadlines s.tcb ∧ d ≤ target := by
      by_contra none
      exact clear (fun d member => lt_of_not_ge (fun le => none ⟨d, member, le⟩))
    obtain ⟨deadline, earliest, below, _⟩ := nextDeadline_earliest s.tcb d member
    have elapsed : max s.tcb.now deadline ≤ target := max_le forward (below.trans due)
    by_cases room : ∃ c, Allowed s.tcb c ∧
        (enqueue s (step s.tcb c target .poll)).Fits
    · obtain ⟨c, choice, fits⟩ := room
      exact ⟨_, .service s _ target deadline c earliest elapsed choice rfl fits⟩
    · exact ⟨_, .blocked s target deadline earliest elapsed
        (fun c choice fits => room ⟨c, choice, fits⟩)⟩

#print axioms run_output_bound
#print axioms drain_all
#print axioms timer_enabled

end TcpSpec
