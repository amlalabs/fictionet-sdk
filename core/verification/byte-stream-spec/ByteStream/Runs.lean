module

public import ByteStream.ReceiveBuffer
public import ByteStream.Credit
public import ByteStream.ServiceProgress

@[expose] public section

/-!
# Runs of the buffer and the credit window

What holds for every sequence of calls, whatever segments and counts the
peer sends.

The buffer:

* Memory: the number of slots never changes (`ReceiveBuffer.run_capacity`),
  so a buffer made with `capacity` slots holds at most `capacity` bytes
  whatever arrives.
* Refinement of the ordered byte stream: when every segment carries the
  stream's bytes, all the reader has taken over a run is the stream from
  where the reader started, in order, with nothing invented, repeated or
  skipped (`ReceiveBuffer.run_stream`).
* Progress: a buffer with a slot always has a byte to take or room for the
  next byte (`ReceiveBuffer.readable_or_window`). Taking frees room
  (`ReceiveBuffer.take_frees`), and the segment that carries the next byte
  of the stream and fits is stored under every choice and moves the frontier
  (`ReceiveBuffer.insert_next`).

The credit window:

* Memory: a window counted against by `charge` and `chargeTo` and opened by
  `grant` and `shift` never exceeds the maximum (`Credit.windowRun_bounded`).
  A limit raised only within a maximum, with every count checked, keeps
  `used ≤ limit ≤ max` (`Credit.limitRun_bounded`).
* Progress: an accepted grant of at least one octet leaves a window that was
  not negative able to send (`Credit.grant_releases`), and a raise past what
  was counted does the same (`Credit.raise_releases`).

The service already states its memory bound (`Service.Obligations.memory`),
its legal traces (`Service.Obligations.safety`) and that drains and flushes
end (`Service.Obligations.drain`, `Service.Obligations.flush`). Here: every
command and every arrival has a legal answer in every state
(`Service.submit_enabled`, `Service.receive_enabled`), and an aborted
connection offers `closed` (`Service.aborted_offers_closed`).
-/

namespace ByteStream

namespace ReceiveBuffer

variable {α : Type}

/-- One call on a buffer. -/
inductive Op (α : Type) where
  | insert (c : Choice) (s : OffsetData α)
  | take (n : Nat)

/-- The segment a call carries is the stream's bytes. -/
def Op.Sends (f : Nat → α) : Op α → Prop
  | .insert _ s => s.Agrees f
  | .take _ => True

section Runs

variable [DecidableEq α]

/-- The bytes handed to the reader and the buffer after one call. A refused
segment leaves the buffer as it was. -/
def step (b : ReceiveBuffer α) : Op α → List α × ReceiveBuffer α
  | .insert c s =>
    match b.insert c s with
    | .ok b' => ([], b')
    | .error _ => ([], b)
  | .take n => b.take n

/-- Everything handed to the reader, in order, and the buffer after a
sequence of calls. -/
def run (b : ReceiveBuffer α) : List (Op α) → List α × ReceiveBuffer α
  | [] => ([], b)
  | op :: ops => ((step b op).1 ++ (run (step b op).2 ops).1, (run (step b op).2 ops).2)

theorem step_insert (b : ReceiveBuffer α) (c : Choice) (s : OffsetData α) :
    step b (.insert c s) = ([], b) ∨ step b (.insert c s) = ([], b.store s) := by
  rcases b.insert_cases c s with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · left; simp [step, h]
  · left; simp [step, h]
  · right; simp [step, h]

/-- No call changes the number of slots. -/
theorem step_capacity (b : ReceiveBuffer α) (op : Op α) : (step b op).2.capacity = b.capacity := by
  cases op with
  | insert c s =>
    rcases step_insert b c s with h | h
    · rw [h]
    · rw [h]; exact capacity_store b s
  | take n => exact capacity_take b n

/-- Memory bound. Whatever segments arrive and however the reader takes, the
buffer keeps the slots it was made with. -/
theorem run_capacity (b : ReceiveBuffer α) (ops : List (Op α)) :
    (run b ops).2.capacity = b.capacity := by
  induction ops generalizing b with
  | nil => rfl
  | cons op ops ih =>
    show (run (step b op).2 ops).2.capacity = b.capacity
    rw [ih, step_capacity]

theorem run_empty_capacity (capacity base : Nat) (ops : List (Op α)) :
    (run (empty capacity base) ops).2.capacity = capacity := by
  rw [run_capacity, capacity_empty]

theorem step_agrees {f : Nat → α} {b : ReceiveBuffer α} (hb : Agrees f b) {op : Op α}
    (sends : op.Sends f) : Agrees f (step b op).2 := by
  cases op with
  | insert c s =>
    rcases step_insert b c s with h | h
    · rw [h]; exact hb
    · rw [h]; exact agrees_store hb sends
  | take n => exact agrees_take hb n

/-- One call hands the reader the stream's next bytes and moves `base` past
them. -/
theorem step_stream {f : Nat → α} {b : ReceiveBuffer α} (hb : Agrees f b) (op : Op α) :
    b.base ≤ (step b op).2.base ∧
      (step b op).1 = (List.range ((step b op).2.base - b.base)).map fun i => f (b.base + i) := by
  cases op with
  | insert c s =>
    rcases step_insert b c s with h | h
    · rw [h]; simp
    · rw [h]; simp [base_store]
  | take n =>
    refine ⟨by show b.base ≤ (b.take n).2.base; rw [base_take]; omega, ?_⟩
    show (b.take n).1 = (List.range ((b.take n).2.base - b.base)).map fun i => f (b.base + i)
    rw [take_stream hb, base_take]
    congr 2
    omega

/-- Refinement of the ordered byte stream. When every segment carries the
stream's bytes, everything the reader took over the run is the stream from
where the reader started up to where it is now, in order. -/
theorem run_stream {f : Nat → α} {b : ReceiveBuffer α} (hb : Agrees f b) (ops : List (Op α))
    (sends : ∀ op ∈ ops, op.Sends f) :
    b.base ≤ (run b ops).2.base ∧ Agrees f (run b ops).2 ∧
      (run b ops).1 = (List.range ((run b ops).2.base - b.base)).map fun i => f (b.base + i) := by
  induction ops generalizing b with
  | nil => exact ⟨Nat.le_refl _, hb, by simp [run]⟩
  | cons op ops ih =>
    have first := step_stream hb op
    have agrees := step_agrees hb (sends op (by simp))
    obtain ⟨later, agrees', rest⟩ := ih agrees (fun o m => sends o (by simp [m]))
    refine ⟨Nat.le_trans first.1 later, agrees', ?_⟩
    show (step b op).1 ++ (run (step b op).2 ops).1 =
      (List.range ((run (step b op).2 ops).2.base - b.base)).map fun i => f (b.base + i)
    rw [first.2, rest]
    have split : (run (step b op).2 ops).2.base - b.base =
        ((step b op).2.base - b.base) + ((run (step b op).2 ops).2.base - (step b op).2.base) := by
      omega
    rw [split, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    show f ((step b op).2.base + i) = f (b.base + ((step b op).2.base - b.base + i))
    congr 1
    omega

end Runs

/-! ## Progress -/

/-- A buffer with a slot has a byte to take or room for the next byte. -/
theorem readable_or_window (b : ReceiveBuffer α) (slots : 0 < b.capacity) :
    0 < b.readableLength ∨ 0 < b.window := by
  have := b.readableLength_le_capacity
  unfold window rightEdge frontier
  omega

/-- Taking a readable byte hands it over and moves the right edge: room for
new data. -/
theorem take_frees (b : ReceiveBuffer α) {n : Nat} (asked : 0 < n) (readable : 0 < b.readableLength) :
    0 < (b.take n).1.length ∧ b.rightEdge < (b.take n).2.rightEdge := by
  rw [length_take, rightEdge_take]
  omega

/-- The segment that carries the stream's next byte and fits is stored
under every choice, and the frontier moves to its end or past it. -/
theorem insert_next [DecidableEq α] (c : Choice) {f : Nat → α} {b : ReceiveBuffer α}
    {s : OffsetData α} (hb : Agrees f b) (hs : s.Agrees f) (start : s.offset ≤ b.frontier)
    (next : b.frontier < s.stop) (fits : s.stop ≤ b.rightEdge) :
    b.insert c s = .ok (b.store s) ∧ b.frontier < (b.store s).frontier := by
  have agrees : ¬ b.Conflicts s := by
    intro ⟨p, x, y, hx, hy, ne⟩
    exact ne ((hb p x hx).trans (hs p y hy).symm)
  have moved := b.frontier_store_of_start s start fits
  exact ⟨b.insert_fits c s fits agrees, by omega⟩

#print axioms run_capacity
#print axioms run_stream
#print axioms readable_or_window
#print axioms take_frees
#print axioms insert_next

end ReceiveBuffer

namespace Credit

/-- One change to a window kept as HTTP/2 and SSH keep it: octets counted,
an increment, or a change of the initial size. -/
inductive WindowOp where
  | charge (n : Nat)
  | chargeTo (stop : Nat)
  | grant (more : Nat)
  | shift (old new : Nat)

/-- The window after one change. A refused increment or shift leaves it as
it was; the caller ends the stream or the connection. -/
def windowStep (max : Nat) (w : Credit) : WindowOp → Credit
  | .charge n => w.charge n
  | .chargeTo stop => w.chargeTo stop
  | .grant more => (w.grant more max).getD w
  | .shift old new => (w.shift old new max).getD w

theorem windowStep_bounded (max : Nat) (w : Credit) (op : WindowOp) (h : w.available ≤ max) :
    (windowStep max w op).available ≤ max := by
  cases op with
  | charge n => rw [show windowStep max w (.charge n) = w.charge n from rfl, available_charge]; omega
  | chargeTo stop =>
    show (w.chargeTo stop).available ≤ max
    unfold available chargeTo at *
    simp only
    omega
  | grant more =>
    show ((w.grant more max).getD w).available ≤ max
    cases hg : w.grant more max with
    | none => exact h
    | some v => exact (available_grant w v more max hg).2
  | shift old new =>
    show ((w.shift old new max).getD w).available ≤ max
    cases hs : w.shift old new max with
    | none => exact h
    | some v => exact (available_shift w v old new max hs).2

/-- Memory bound for a window. Whatever is counted and whatever increments
and size changes the peer sends, the window never exceeds the maximum. RFC
9113 section 6.9.1; RFC 4254 section 5.2. -/
theorem windowRun_bounded (max : Nat) (w : Credit) (ops : List WindowOp) (h : w.available ≤ max) :
    (ops.foldl (windowStep max) w).available ≤ max := by
  induction ops generalizing w with
  | nil => exact h
  | cons op ops ih => exact ih _ (windowStep_bounded max w op h)

/-- One change to an account kept as QUIC keeps it: a stream counted up to
an offset, or a new limit. -/
inductive LimitOp where
  | chargeTo (stop : Nat)
  | raise (limit : Nat)

/-- The account after one change, or `none` when the count passes the limit
(RFC 9000 section 4.1: FLOW_CONTROL_ERROR) or the limit passes `max`. -/
def limitStep (max : Nat) (w : Credit) : LimitOp → Option Credit
  | .chargeTo stop => if (w.chargeTo stop).Violated then none else some (w.chargeTo stop)
  | .raise limit => if limit ≤ max then some (w.raise limit) else none

/-- What a checked account keeps. -/
def Within (max : Nat) (w : Credit) : Prop := (w.used : Int) ≤ w.limit ∧ w.limit ≤ max

theorem limitStep_within {max : Nat} {w v : Credit} {op : LimitOp} (h : Within max w)
    (step : limitStep max w op = some v) : Within max v := by
  cases op with
  | chargeTo stop =>
    simp only [limitStep] at step
    split at step
    · cases step
    · rename_i ok
      cases step
      unfold Violated at ok
      unfold Within chargeTo at *
      simp only at *
      omega
  | raise limit =>
    simp only [limitStep] at step
    split at step
    · cases step
      unfold Within raise at *
      simp only
      omega
    · cases step

/-- The account after a sequence of changes, or `none` once one is refused. -/
def limitRun (max : Nat) (w : Credit) : List LimitOp → Option Credit
  | [] => some w
  | op :: ops => (limitStep max w op).bind fun v => limitRun max v ops

/-- Memory bound for a checked account. While no change is refused, what is
counted stays within the limit and the limit within its maximum. RFC 9000
sections 4.1 and 16: limits are variable-length integers below 2^62. -/
theorem limitRun_bounded {max : Nat} {w v : Credit} (h : Within max w) (ops : List LimitOp)
    (run : limitRun max w ops = some v) : Within max v := by
  induction ops generalizing w with
  | nil => simp only [limitRun, Option.some.injEq] at run; exact run ▸ h
  | cons op ops ih =>
    simp only [limitRun] at run
    cases hs : limitStep max w op with
    | none => rw [hs] at run; cases run
    | some u =>
      rw [hs] at run
      exact ih (limitStep_within h hs) run

/-- Progress. An accepted increment of at least one octet lets a sender
whose window was not negative send again. -/
theorem grant_releases (w v : Credit) (more max : Nat) (h : w.grant more max = some v)
    (nonneg : 0 ≤ w.available) (positive : 0 < more) : v.Allows 1 := by
  rw [allows_iff, (available_grant w v more max h).1]
  omega

/-- A limit raised past what was counted lets the sender send again. -/
theorem raise_releases (w : Credit) (limit : Nat) (past : w.used < limit) :
    (w.raise limit).Allows 1 := by
  unfold Allows raise
  simp only
  omega

#print axioms windowRun_bounded
#print axioms limitRun_bounded
#print axioms grant_releases
#print axioms raise_releases

end Credit

namespace Service

/-- The owned endpoint returns an admission decision for every command. -/
theorem submit_enabled (cfg : Config) (s : State) (c : Command) :
    ∃ accepted, (call cfg s (.submit c)).1 = .submitted accepted := by
  cases c <;> cases closed : s.notices.closed <;> simp [call, plan, closed]

/-- Every arrival receives an explicit ownership decision. -/
theorem receive_enabled (cfg : Config) (s : State) (a : Arrival) :
    ∃ taken, (call cfg s (.receive a)).1 = .received taken := by
  simp only [call, plan]
  split
  · exact ⟨_, rfl⟩
  · cases a <;> exact ⟨_, rfl⟩

/-- After abort, higher priority failure notices are drained before Closed. -/
theorem aborted_offers_closed (cfg : Config) (s : State)
    (closing : s.notices.closing = true) (failed : s.send.failed = true)
    (live : s.notices.closed = false) (both : s.notices.failure = none)
    (recv : s.notices.readFailure = none) (send : s.notices.writeFailure = none) :
    (call cfg s .pull).1 = .event (some .closed) := by
  simp [call, plan, closing, failed, live, both, recv, send]

#print axioms submit_enabled
#print axioms receive_enabled
#print axioms aborted_offers_closed

end Service

end ByteStream
