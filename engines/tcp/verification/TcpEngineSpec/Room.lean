import TcpEngineSpec.Machine
import TcpEngineSpec.Capacity

/-!
The engine's room rule (owner decision 3, option A): the reserve the Rust
engine keeps free in its output queues, stated over the spec.

RFC 9293 section 3.9.2 leaves the queueing of requests toward IP to the
implementation, and RFC 1122 section 1.2.2 expects resource limits to be
handled without failure. The reserve is the engine's choice within that;
the protocol spec does not change.

An input is admitted with room for a step's timer polls and then for its
own result (`Engine.Room`). The engine's own work, one poll, send or
delivery, runs with room for its one result (`Engine.WorkRoom`), and stops
one margin before the machine limit (`Engine.WorkSpent`), so its own work
never spends the machine. These are the Rust `output_room`, `work_room`,
`Tcb::spent` and `Tcb::work_spent` (`engines/tcp/src/lib.rs`,
`src/control.rs`).

Here: the definitions, the constants the Rust uses (`engineReserve`), and
freedom from deadlock (`room_blocked`, `drained_room`). The count theorems
that make the constants sound (`effects_bound`, `work_bound`, `room_fits`,
`work_fits`, `clock_keeps_room`) are open: see HANDOFF.md.
-/

namespace TcpSpec

/-- The machine limit (decision 1): no clock, position or counter of a live
connection reaches it. The Rust `control::HORIZON = LIMIT - 4 * CYCLE`. -/
def horizon : Nat := 2 ^ 62 - 2 ^ 34

/-- A position or counter is at the limit: the machine takes no more input.
The receive position is the spec's plus `2^32`, as the Rust stores it. The
clock is not here: it stops below `horizon`. -/
def Engine.Spent (e : Engine) : Prop :=
  (horizon : Int) ≤ e.tcb.sndNext ∨ (horizon : Int) ≤ e.tcb.rcvNext + 2 ^ 32 ∨
    horizon ≤ e.tcb.delivered ∨ horizon ≤ e.tcb.congestion.cwnd ∨
    horizon ≤ e.tcb.congestion.duplicateAcks ∨ horizon ≤ e.tcb.probeInterval

/-- The engine's own work stops one margin before `Spent`: a sequence cycle
for positions and counts, and half the limit for `probeInterval`, which a
probe at most doubles. -/
def Engine.WorkSpent (e : Engine) : Prop :=
  ((horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.sndNext ∨
    ((horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.rcvNext + 2 ^ 32 ∨
    horizon - 2 ^ 32 ≤ e.tcb.delivered ∨ horizon - 2 ^ 32 ≤ e.tcb.congestion.cwnd ∨
    horizon - 2 ^ 32 ≤ e.tcb.congestion.duplicateAcks ∨ horizon / 2 ≤ e.tcb.probeInterval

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
  ¬ e.WorkSpent ∧ e.Free k.workIp k.workUser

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

/-- The engine's own work stops before input does: past the work margin,
not yet spent. -/
theorem Engine.Spent.workSpent {e : Engine} (spent : e.Spent) : e.WorkSpent := by
  unfold Engine.Spent Engine.WorkSpent horizon at *
  omega

/-- Free of deadlock, part 1: with no batch pending, no room for input
means an output a neighbor can pull. -/
theorem room_blocked (e : Engine) (sized : e.Sized engineReserve)
    (rest : e.tcb.batchPending = false ∧ e.tcb.deferredSegments = [])
    (full : ¬ e.Room engineReserve) : e.ipQueue ≠ [] ∨ e.userQueue ≠ [] := by
  by_contra both
  simp only [ne_eq, not_or, Decidable.not_not] at both
  apply full
  unfold Engine.Room Engine.Free
  unfold Engine.Sized at sized
  simp only [both.1, both.2, rest.2, List.length_nil]
  omega

/-- Free of deadlock, part 2: pulling every output restores room for
input. -/
theorem drained_room (e : Engine) (sized : e.Sized engineReserve)
    (rest : e.tcb.batchPending = false ∧ e.tcb.deferredSegments = []) :
    ({ e with ipQueue := [], userQueue := [] } : Engine).Room engineReserve := by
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

#print axioms room_blocked
#print axioms drained_room

end TcpSpec
