import TcpEngineSpec.Machine
import TcpEngineSpec.Capacity
import TcpEngineSpec.Timers
import TcpEngineSpec.ReceiveReach

/-!
The engine's room rule (owner decision 3, option A): the reserve the Rust
engine keeps free in its output queues, stated over the spec.

RFC 9293 section 3.9.2 leaves the queueing of requests toward IP to the
implementation, and RFC 1122 section 1.2.2 expects resource limits to be
handled without failure. The reserve is the engine's choice within that;
the protocol spec does not change.

An input is admitted with room for a step's timer polls and then for its
own result (`Engine.Room`). The engine's own work, one poll, send or
delivery, runs with room for its one result (`Engine.WorkRoom`). Both stop
at one limit (`Engine.Spent`): a machine that does no more work of its own
also takes no more input, and says it is spent. These are the Rust
`output_room`, `work_room` and `Tcb::spent` (`engines/tcp/src/lib.rs`,
`src/control.rs`).

Here: the definitions, the constants the Rust uses (`engineReserve`), and
freedom from deadlock (`room_blocked`, `work_blocked`, `drained_room`), and
the reserve for own work (`work_bound`, `work_fits`). The reserve for one
input is `effects_bound` and `room_fits` (Effects.lean); the clock keeps the
room it read (`clock_keeps_room`, ShellClock.lean).
-/

namespace TcpSpec

/-- The machine limit (decision 1): no clock, position or counter of a live
connection reaches it. The Rust `control::HORIZON = LIMIT - 4 * CYCLE`. -/
def horizon : Nat := 2 ^ 62 - 2 ^ 34

/-- The positions remain within the stated number of sequence cycles of the margin. -/
def Tcb.Within (n : Nat) (t : Tcb) : Prop :=
  t.sndNext < ((horizon - 2 ^ 32 : Nat) : Int) + (n : Int) * 2 ^ 32 ∧
    t.rcvNext + 2 ^ 32 < ((horizon - 2 ^ 32 : Nat) : Int) + (n : Int) * 2 ^ 32

/-- The elementary position facts needed to bound an event's movement. -/
structure PositionLimits (t : Tcb) : Prop where
  base : 0 ≤ t.rcvNext
  peerWindow : t.sndWindow ≤ largestWindow

/-- A position or counter has come within a sequence cycle of `horizon`, or
`probeInterval` within a factor of two: the machine takes no more input and
does no more work of its own. The margin is room for the step that crosses
the limit, whose polls, first input and settle each move a position or
counter by less than a cycle and at most double `probeInterval`. The
receive position is the spec's plus `2^32`, as the Rust stores it. The
clock is not here: it stops below `horizon`. The last clause is the head
entry's transmission count: a retransmission needs no time, so no clock
bounds it, and the machine stops it the same way (T0 03:40). The octets
counted toward the next window increase (`bytesAcked`) grow with every ACK
and need no time either, so they are tested too (T0 07:44, ruling 5 (a)).
So are the threshold and the octets sent by limited transmit: no bound on
them is kept by every step from a state with `Tcb.Wf` and `Tcb.Carried`
(`WordsCounterexample.lean`), so the machine tests them the same way
(ruling 5 (b)). The Rust `TcpConnection::spent`: `Tcb::spent` (the TCB's words,
`Engine.WordsSpent`) or the head of the retransmission queue
(`Engine.HeadSpent`). -/
def Engine.Spent (e : Engine) : Prop :=
  ((horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.sndNext ∨
    ((horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.rcvNext + 2 ^ 32 ∨
    horizon - 2 ^ 32 ≤ e.tcb.delivered ∨ horizon - 2 ^ 32 ≤ e.tcb.congestion.cwnd ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.duplicateAcks ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.bytesAcked ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.ssthresh ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.limitedSent ∨ horizon / 2 ≤ e.tcb.probeInterval ∨
    e.tcb.outstanding.head?.any (fun s => decide (horizon - 2 ^ 32 ≤ s.transmissions)) = true

/-- The TCB's words `Engine.Spent` tests: the Rust `Tcb::spent`. -/
def Engine.WordsSpent (e : Engine) : Prop :=
  ((horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.sndNext ∨
    ((horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.rcvNext + 2 ^ 32 ∨
    horizon - 2 ^ 32 ≤ e.tcb.delivered ∨ horizon - 2 ^ 32 ≤ e.tcb.congestion.cwnd ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.duplicateAcks ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.bytesAcked ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.ssthresh ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.limitedSent ∨ horizon / 2 ≤ e.tcb.probeInterval

/-- The head entry's transmission count `Engine.Spent` tests. -/
def Engine.HeadSpent (e : Engine) : Prop :=
  e.tcb.outstanding.head?.any (fun s => decide (horizon - 2 ^ 32 ≤ s.transmissions)) = true

theorem Engine.spent_iff (e : Engine) : e.Spent ↔ e.WordsSpent ∨ e.HeadSpent := by
  simp only [Engine.Spent, Engine.WordsSpent, Engine.HeadSpent, or_assoc]

/-- `n` places free toward IP and `m` toward the application, beyond what a
pending batch holds and is promised. The batch reserve is always counted,
as the Rust counts it. -/
def Engine.Free (n m : Nat) (e : Engine) : Prop :=
  e.ipQueue.length + e.tcb.deferredSegments.length + e.batchReserve + n ≤ e.ipCapacity ∧
    e.userQueue.length + m ≤ e.userCapacity

/-- What the engine keeps free. `ip` and `user`: the most one input can
queue. `workIp` and `workUser`: the most one poll, send or delivery can
queue. `polls`: the most polls one step runs (the loop bound of `time`). -/
structure Reserve where
  ip : Nat
  user : Nat
  workIp : Nat
  workUser : Nat
  polls : Nat

/-- The Rust constants: `IP_RESERVE`, `USER_RESERVE`, `IP_WORK`,
`USER_WORK` and `POLLS`. -/
def engineReserve : Reserve := { ip := 8, user := 8, workIp := 4, workUser := 4, polls := 4 }

/-- The engine's own work runs with room for its one result, and short of
the limit. -/
def Engine.WorkRoom (k : Reserve) (e : Engine) : Prop :=
  ¬ e.Spent ∧ e.Free k.workIp k.workUser

/-- An input is admitted with room for a step's polls and then its own
result. -/
def Engine.Room (k : Reserve) (e : Engine) : Prop :=
  e.Free (k.ip + k.polls * k.workIp) (k.user + k.polls * k.workUser)

/-- The capacities hold the batch reserve and the room for input: a
drained engine admits input. The Rust `valid` requires it. -/
def Engine.Sized (k : Reserve) (e : Engine) : Prop :=
  e.batchReserve + k.ip + k.polls * k.workIp ≤ e.ipCapacity ∧
    k.user + k.polls * k.workUser ≤ e.userCapacity

theorem Engine.Free.mono {n m n' m' : Nat} {e : Engine} (free : e.Free n m) (ip : n' ≤ n)
    (user : m' ≤ m) : e.Free n' m' := by
  unfold Engine.Free at *
  omega

/-- Room for input leaves room for an input's own result. -/
theorem Engine.Room.free {k : Reserve} {e : Engine} (room : e.Room k) : e.Free k.ip k.user :=
  room.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Room for input leaves room for the engine's own work whenever a poll is
counted in it. -/
theorem Engine.Room.work {k : Reserve} {e : Engine} (room : e.Room k) (polls : 0 < k.polls) :
    e.Free k.workIp k.workUser := by
  apply room.mono
  · have := Nat.le_mul_of_pos_left k.workIp polls
    omega
  · have := Nat.le_mul_of_pos_left k.workUser polls
    omega

/-- Free of deadlock, part 1: with no batch pending, no room for input
means an output a neighbor can pull. -/
theorem room_blocked {k : Reserve} (e : Engine) (sized : e.Sized k)
    (rest : e.tcb.batchPending = false ∧ e.tcb.deferredSegments = [])
    (full : ¬ e.Room k) : e.ipQueue ≠ [] ∨ e.userQueue ≠ [] := by
  by_contra both
  simp only [ne_eq, not_or, Decidable.not_not] at both
  apply full
  unfold Engine.Room Engine.Free
  unfold Engine.Sized at sized
  simp only [both.1, both.2, rest.2, List.length_nil]
  omega

/-- Free of deadlock, part 1 for the engine's own work: with no batch
pending, work that cannot run has a cause a neighbor sees, an output it can
pull or a spent machine. So a timer never waits for good in a machine that
still takes input. -/
theorem work_blocked {k : Reserve} (e : Engine) (sized : e.Sized k) (polls : 0 < k.polls)
    (rest : e.tcb.batchPending = false ∧ e.tcb.deferredSegments = [])
    (full : ¬ e.WorkRoom k) : e.ipQueue ≠ [] ∨ e.userQueue ≠ [] ∨ e.Spent := by
  by_cases spent : e.Spent
  · exact Or.inr (Or.inr spent)
  · have noRoom : ¬ e.Room k := fun room => full ⟨spent, room.work polls⟩
    rcases room_blocked e sized rest noRoom with ip | user
    · exact Or.inl ip
    · exact Or.inr (Or.inl user)

/-- Free of deadlock, part 2: pulling every output restores room for
input. -/
theorem drained_room {k : Reserve} (e : Engine) (sized : e.Sized k)
    (rest : e.tcb.batchPending = false ∧ e.tcb.deferredSegments = []) :
    ({ e with ipQueue := [], userQueue := [] } : Engine).Room k := by
  unfold Engine.Room Engine.Free
  unfold Engine.Sized at sized
  simp only [rest.2, List.length_nil]
  omega

/-- The capacities at `Sized`'s least values admit input when drained. -/
example (pair : SocketPair) :
    (Engine.mk pair {} [] [] none (16 + 24) 24 16).Room engineReserve := by
  simp [Engine.Room, Engine.Free, engineReserve]

/-- One place short of `Sized` toward IP and a drained engine admits no
input: the bound is the least. -/
example (pair : SocketPair) :
    ¬ (Engine.mk pair {} [] [] none (16 + 23) 24 16).Room engineReserve := by
  simp [Engine.Room, Engine.Free, engineReserve]

/-- A machine at the limit has room in its queues and still does no work
of its own: `WorkRoom` reads the limit. -/
example (pair : SocketPair) :
    ¬ (Engine.mk pair { delivered := horizon - 2 ^ 32 } [] [] none 40 24 16).WorkRoom
      engineReserve := by
  intro room
  exact room.1 (Or.inr (Or.inr (Or.inl (Nat.le_refl _))))

/-! ## The engine's own work fits its reserve -/

theorem userCount_le_length (effects : List Effect) : userCount effects ≤ effects.length := by
  have := effect_counts effects
  omega

/-- What `finalize` adds to an event's effects: at most one request for IP
(negative advice, RFC 9293 section 3.8.3) and one result for the
application (a delivery problem). Decorating and coalescing ACKs never adds
a request. -/
theorem finalize_counts (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    ipCount (finalize before c refresh after effects).2 ≤ ipCount effects + 1 ∧
      userCount (finalize before c refresh after effects).2 ≤ userCount effects + 1 := by
  obtain ⟨x, a, b, eq, ha, hb⟩ : ∃ x a b, (finalize before c refresh after effects).2 =
      (finishEffects before x (effects ++ a ++ b)).2 ∧
      (a = [] ∨ a = [.negativeAdvice]) ∧ (b = [] ∨ b = [.deliveryProblem]) := by
    unfold finalize
    dsimp only
    exact ⟨_, _, _, rfl, by split <;> simp, by split <;> simp⟩
  rw [eq]
  have user := finishEffects_userCount before x (effects ++ a ++ b)
  have length := finishEffects_length before x (effects ++ a ++ b)
  have total := effect_counts (finishEffects before x (effects ++ a ++ b)).2
  have total' := effect_counts (effects ++ a ++ b)
  have ia : ipCount a ≤ 1 ∧ userCount a = 0 := by
    rcases ha with rfl | rfl <;> decide
  have ib : ipCount b = 0 ∧ userCount b ≤ 1 := by
    rcases hb with rfl | rfl <;> decide
  rw [ipCount_append, ipCount_append] at total'
  rw [userCount_append, userCount_append] at total' user
  omega

/-- Consuming queues perhaps an urgent report and perhaps a window update
(RFC 9293 sections 3.8.5 and 3.8.6.2.2). -/
theorem consume_counts (t : Tcb) (count : Nat) :
    ipCount (consume t count).2 ≤ 1 ∧ userCount (consume t count).2 ≤ 1 := by
  unfold consume
  dsimp only
  repeat' split
  all_goals simp [ipCount, userCount, Effect.toIp, acknowledgment]

/-- A delivery queues at most the end of the stream (RFC 9293 section
3.10.3). -/
theorem deliver_counts (t : Tcb) : ipCount (deliver t).2 = 0 ∧ userCount (deliver t).2 ≤ 1 := by
  unfold deliver
  split
  all_goals simp [ipCount, userCount, Effect.toIp]

/-- The effects of a step are its event's, with what `finalize` adds. -/
theorem step_counts (t : Tcb) (c : Choice) (time : Tick) (e : Event) :
    ipCount (step t c time e).2 ≤ ipCount (if quietBlocked (advance t time) e
        then (advance t time, [], false) else stepCore (advance t time) c e).2.1 + 1 ∧
      userCount (step t c time e).2 ≤ userCount (if quietBlocked (advance t time) e
        then (advance t time, [], false) else stepCore (advance t time) c e).2.1 + 1 :=
  finalize_counts _ _ _ _ _

/-- The engine's own work, one poll, send or delivery, queues at most
`workIp` requests for IP and `workUser` results for the application. -/
theorem work_bound (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (own : e = .poll ∨ (∃ n, e = .dispatch n) ∨ e = .deliver) :
    ipCount (step t c time e).2 ≤ engineReserve.workIp ∧
      userCount (step t c time e).2 ≤ engineReserve.workUser := by
  have counts := step_counts t c time e
  simp only [engineReserve]
  rcases own with rfl | ⟨n, rfl⟩ | rfl
  · have blocked : quietBlocked (advance t time) .poll = false := rfl
    have core : (stepCore (advance t time) c .poll).2.1 = (poll (advance t time) c).2 := rfl
    simp only [blocked, Bool.false_eq_true, ↓reduceIte, core] at counts
    have size := poll_effects (advance t time) c
    have ip := ipCount_le_length (poll (advance t time) c).2
    have user := userCount_le_length (poll (advance t time) c).2
    omega
  · have core : (stepCore (advance t time) c (.dispatch n)).2.1 =
        (dispatch (advance t time) c n).2 := rfl
    have size := dispatch_effects (advance t time) c n
    have ip := ipCount_le_length (dispatch (advance t time) c n).2
    have user := userCount_le_length (dispatch (advance t time) c n).2
    have nil : ipCount ([] : List Effect) = 0 ∧ userCount ([] : List Effect) = 0 := ⟨rfl, rfl⟩
    cases blocked : quietBlocked (advance t time) (.dispatch n)
    · simp only [blocked, Bool.false_eq_true, ↓reduceIte, core] at counts
      omega
    · simp only [blocked, ↓reduceIte, nil.1, nil.2] at counts
      omega
  · have blocked : quietBlocked (advance t time) .deliver = false := rfl
    have core : (stepCore (advance t time) c .deliver).2.1 = (deliver (advance t time)).2 := rfl
    simp only [blocked, Bool.false_eq_true, ↓reduceIte, core] at counts
    have size := deliver_counts (advance t time)
    omega

/-- `u` holds no more deferred segments than `t`, and a batch pending in
`u` was pending in `t`: the engine's own work never defers a segment or
starts a batch (RFC 9293 section 3.10.7.4 defers only for arrivals).
Also the frame every event's core keeps: the clock (only `step`'s
`advance` moves it) and the timer slack that `Allowed` reads. -/
def Tcb.Calm (t u : Tcb) : Prop :=
  u.deferredSegments.length ≤ t.deferredSegments.length ∧
    (u.batchPending = true → t.batchPending = true) ∧
    u.now = t.now ∧ u.timerSlack = t.timerSlack

theorem Tcb.Calm.same {t u : Tcb} (d : u.deferredSegments = t.deferredSegments)
    (b : u.batchPending = t.batchPending) (n : u.now = t.now := by rfl)
    (s : u.timerSlack = t.timerSlack := by rfl) : Tcb.Calm t u :=
  ⟨by rw [d], by rw [b]; exact id, n, s⟩

theorem flush_calm (t : Tcb) (s : State) : Tcb.Calm t (flush t s) :=
  ⟨by simp [flush], by simp [flush], rfl, rfl⟩

theorem sendFin_calm (t : Tcb) : Tcb.Calm t (sendFin t).1 := by
  unfold sendFin
  split <;> exact Tcb.Calm.same rfl rfl

theorem dispatch_calm (t : Tcb) (c : Choice) (n : Nat) : Tcb.Calm t (dispatch t c n).1 := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_calm _

theorem retransmitHead_calm (t : Tcb) : Tcb.Calm t (retransmitHead t).1 := by
  unfold retransmitHead
  split
  · exact Tcb.Calm.same rfl rfl
  · dsimp only
    repeat' first | exact Tcb.Calm.same rfl rfl | split

theorem consume_calm (t : Tcb) (count : Nat) : Tcb.Calm t (consume t count).1 := by
  unfold consume
  dsimp only
  repeat' first | exact Tcb.Calm.same rfl rfl | split

theorem deliver_calm (t : Tcb) : Tcb.Calm t (deliver t).1 := by
  unfold deliver
  repeat' first | exact Tcb.Calm.same rfl rfl | split

theorem calm_ite {t : Tcb} {p : Prop} [Decidable p] {a b : Tcb × List Effect}
    (ha : Tcb.Calm t a.1) (hb : Tcb.Calm t b.1) : Tcb.Calm t (if p then a else b).1 := by
  split
  · exact ha
  · exact hb

theorem poll_calm (t : Tcb) (c : Choice) : Tcb.Calm t (poll t c).1 := by
  have probe : Tcb.Calm t (zeroWindowProbe t).1 := by
    unfold zeroWindowProbe
    split <;> exact Tcb.Calm.same rfl rfl
  have keep : Tcb.Calm t (sendKeepAlive t c).1 := by
    unfold sendKeepAlive
    split
    · exact flush_calm _ _
    · exact Tcb.Calm.same rfl rfl
  unfold poll
  refine calm_ite (flush_calm _ _) (calm_ite (flush_calm _ _) (calm_ite (flush_calm _ _)
    (calm_ite (flush_calm _ _) (calm_ite ?_ (calm_ite (Tcb.Calm.same rfl rfl)
    (calm_ite probe (calm_ite ?_ (calm_ite keep (Tcb.Calm.same rfl rfl)))))))))
  · dsimp only
    exact retransmitHead_calm _
  · dsimp only
    exact dispatch_calm _ _ _

/-- The engine's own work at any time defers nothing and starts no batch. -/
theorem step_own_calm (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (own : e = .poll ∨ (∃ n, e = .dispatch n) ∨ e = .deliver) :
    (step t c time e).1.deferredSegments.length ≤ t.deferredSegments.length ∧
      ((step t c time e).1.batchPending = true → t.batchPending = true) := by
  have core : Tcb.Calm (advance t time) (if quietBlocked (advance t time) e
      then (advance t time, [], false) else stepCore (advance t time) c e).1 := by
    split
    · exact Tcb.Calm.same rfl rfl
    · rcases own with rfl | ⟨n, rfl⟩ | rfl
      · exact poll_calm _ _
      · exact dispatch_calm _ _ _
      · exact deliver_calm _
  obtain ⟨d, b⟩ := finalize_batch (advance t time) _ c _ (if quietBlocked (advance t time) e
      then (advance t time, [], false) else stepCore (advance t time) c e).2.1
  refine ⟨?_, ?_⟩
  · show (finalize _ _ _ _ _).1.deferredSegments.length ≤ _
    rw [d]
    exact core.1
  · show (finalize _ _ _ _ _).1.batchPending = true → _
    rw [b]
    exact core.2.1

/-- With no saved TIME-WAIT TCB, queueing a result keeps its TCB. -/
theorem enqueue_tcb_clear (before : Engine) (result : Tcb × List Effect)
    (clear : before.previousTimeWait = none) : (enqueue before result).tcb = result.1 := by
  unfold enqueue
  dsimp only
  repeat' split
  all_goals first
    | (apply foldl_keeps (fun out : Engine => out.tcb = result.1)
       · intro out effect kept
         cases effect <;> exact kept
       · rfl)
    | simp_all

/-- Queueing the result of any event but an arrival keeps its TCB: only an
arrival takes SYN-RECEIVED back to LISTEN (`step_synReceived_nl`), so no
saved TIME-WAIT TCB is restored (RFC 9293 section 3.6). -/
theorem enqueue_tcb_step (e : Engine) (c : Choice) (time : Tick) (ev : Event)
    (notSeg : ∀ a iss, ev ≠ .segment a iss) :
    (enqueue e (step e.tcb c time ev)).tcb = (step e.tcb c time ev).1 := by
  rw [(ReceiveReach.enqueue_shape _ _).1]
  unfold ReceiveReach.restoredOf
  rw [ite_eq_right (fun ⟨s, l⟩ => step_synReceived_nl e.tcb c time ev notSeg s l)]

/-- The TCB `enqueue` installs: the result's, or, when a reused pair goes
back from SYN-RECEIVED to LISTEN, the saved TIME-WAIT TCB with its linger
restarted at the result's clock and nothing deferred (RFC 9293 section
3.6). -/
theorem enqueue_tcb_cases (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).tcb = result.1 ∨
      ∃ old, before.previousTimeWait = some old ∧ before.tcb.state = .synReceived ∧
        result.1.state = .listen ∧
        (enqueue before result).tcb =
          enterTimeWait { old with now := result.1.now, deferredSegments := [] } := by
  rw [(ReceiveReach.enqueue_shape _ _).1]
  unfold ReceiveReach.restoredOf
  split
  · rename_i h
    cases hs : ReceiveReach.savedOf before result with
    | none => exact Or.inl rfl
    | some old =>
      have prev : before.previousTimeWait = some old := by
        unfold ReceiveReach.savedOf at hs
        rw [ite_eq_right (fun w => by rw [h.1] at w; cases w.1)] at hs
        exact hs
      exact Or.inr ⟨old, prev, h.1, h.2, rfl⟩
  · exact Or.inl rfl

/-- Queueing a result defers no more than the result does, and keeps its
clock. -/
theorem enqueue_tcb_batch (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).tcb.deferredSegments.length ≤ result.1.deferredSegments.length ∧
      (enqueue before result).tcb.now = result.1.now := by
  rcases enqueue_tcb_cases before result with h | ⟨old, -, -, -, h⟩
  · rw [h]
    exact ⟨Nat.le_refl _, rfl⟩
  · rw [h]
    exact ⟨Nat.zero_le _, rfl⟩

/-- Sound for the engine's own work: a poll, send or delivery with room
for its result fits, whatever the queues held. Own work restores no saved
TIME-WAIT TCB (`enqueue_tcb_step`). -/
theorem work_fits (e : Engine) (c : Choice) (time : Tick) (ev : Event)
    (own : ev = .poll ∨ (∃ n, ev = .dispatch n) ∨ ev = .deliver)
    (room : e.WorkRoom engineReserve) : (enqueue e (step e.tcb c time ev)).Fits := by
  have bound := work_bound e.tcb c time ev own
  have lengths := enqueue_lengths e (step e.tcb c time ev)
  have ipLe := enqueue_ip_le e (step e.tcb c time ev)
  have caps := enqueue_capacity e (step e.tcb c time ev)
  have tcb := enqueue_tcb_step e c time ev (by
    intro a iss h
    rcases own with rfl | ⟨n, rfl⟩ | rfl <;> cases h)
  obtain ⟨d, b⟩ := step_own_calm e.tcb c time ev own
  obtain ⟨-, free⟩ := room
  unfold Engine.Free at free
  simp only [engineReserve] at bound free
  unfold Engine.Fits
  rw [tcb, lengths.2, caps.1, caps.2.1, caps.2.2]
  constructor
  · split <;> omega
  · omega

#print axioms room_blocked
#print axioms work_blocked
#print axioms drained_room
#print axioms finalize_counts
#print axioms work_bound
#print axioms work_fits

/-! ## The counting words (`Words.lean` has their bounds and growth) -/

/-- Each counting word below `bound`: cwnd, ssthresh, the duplicate-ACK
count, bytesAcked, the octets sent by limited transmit and its allowance,
the octets delivered, and the head entry's transmission count. -/
def Tcb.WordsBelow (bound : Nat) (t : Tcb) : Prop :=
  t.congestion.cwnd < bound ∧ t.congestion.ssthresh < bound ∧
    t.congestion.duplicateAcks < bound ∧ t.congestion.bytesAcked < bound ∧
    t.congestion.limitedSent < bound ∧ t.congestion.limitedAllowance < bound ∧
    t.delivered < bound ∧ ∀ x, t.outstanding.head? = some x → x.transmissions < bound

/-- The words at an event's start, and at any point of it before a
function grows one: far enough below `2^63` that one event's growth leaves
them fitting. -/
def Tcb.WordsNear (t : Tcb) : Prop := t.WordsBelow (2 ^ 62 + 2 ^ 50)

/-- The words fit: what a function that reads or adds to one once needs. -/
def Tcb.WordsFit (t : Tcb) : Prop := t.WordsBelow (2 ^ 63)

end TcpSpec
