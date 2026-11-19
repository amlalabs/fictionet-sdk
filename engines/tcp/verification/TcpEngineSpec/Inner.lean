import TcpEngineSpec.Ready
import TcpEngineSpec.Carried
import TcpEngineSpec.SackFrame
import TcpEngineSpec.SegmentCount
import TcpEngineSpec.DuplicateAcks

/-!
# What a sub-function may assume of the spec TCB in the middle of an event

`Ready c t` is what a core reads at an event's start. A sub-function the
core calls (`receiveAck`, `receiveData`, `dispatch`, ...) starts from a TCB
the event has already changed, so its contract assumes `Inner c n t`
instead: the facts every spec sub-function keeps, and the event's slack.

The slack is `Tcb.Within n`: RCV.NXT and SND.NXT lie at most `n` sequence
cycles past `Engine.Spent`'s margin. A sub-function that moves a position
moves it by at most one cycle (`Moves`), so it goes from `Inner c n` to
`Inner c (n + 1)`; one that moves none stays at `Inner c n`. Up to six
cycles past the margin the positions still fit the engine's words
(`Inner.positions`) and the octets counted for the delayed ACK stay below
`2^62` (`Inner.counts`). An event's core starts at most two cycles past the
margin (`Within 1` before it, plus the clock's poll), which leaves four
moves inside one event; a composite sub-function with its own `Moves` lemma
(`receiveSynchronized_moves`, `receiveSegment_moves`) counts as one.

`dispatch` alone does not keep `Ready.stale`. The send invariant is also
absent: the unrestricted sub-function contracts do not all preserve it.
`InnerSide` gives a checked counterexample and the additional preservation
lemmas for the functions that do.

The duplicate ACK count has the same margin as the positions. Delivery
and congestion windows cannot share that bound under these contracts:
delivery can release more than a sequence cycle, and recovery can copy an
unbounded slow-start threshold into the congestion window.
`InnerWordsCounterexample` checks both starting states and resulting violations.
-/

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

/-- The most cycles past the margin an `Inner` TCB may be. -/
def innerSlack : Nat := 6

/-- What a sub-function may assume of the spec TCB it starts from, `n`
sequence cycles past the margin. -/
structure Inner (c : Choice) (n : Nat) (t : Tcb) : Prop where
  wf : t.Wf
  allowed : Allowed t c
  base : 0 ≤ t.rcvNext
  capacity : t.sendCapacity < 2 ^ 40
  peerWindow : t.sndWindow ≤ largestWindow
  within : t.Within n
  few : n ≤ innerSlack
  clock : t.now < horizon
  carried : t.Carried
  duplicateAcks : (t.congestion.duplicateAcks : Int) <
    ((horizon - 2 ^ 32 : Nat) : Int) + (n : Int) * 2 ^ 32

theorem Inner.segments {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    t.unackedSegments ≤ 2 := i.carried.2.2.2.1

theorem Inner.iss {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    t.IssBelow := i.carried.2.2.2.2.1

theorem Inner.sack {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    t.SackSafe := i.carried.2.2.2.2.2.1

theorem Inner.deferredMore {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    t.DeferredMore := i.carried.2.2.2.2.2.2

/-- The fields `Inner` reads that no sub-function of an event changes: the
clock (only `advance` moves it) and the timer slack (`Allowed`). -/
def Tcb.Frame (t u : Tcb) : Prop := u.now = t.now ∧ u.timerSlack = t.timerSlack

theorem Tcb.Frame.refl (t : Tcb) : t.Frame t := ⟨rfl, rfl⟩

theorem Tcb.Frame.trans {t u v : Tcb} (a : t.Frame u) (b : u.Frame v) : t.Frame v :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

/-! ## The positions and counts an `Inner` TCB gives -/

/-- Up to six cycles past the margin, the positions fit the engine's words. -/
theorem Positions.of_within {t : Tcb} {n : Nat} (wf : t.Wf) (w : t.Within n) (few : n ≤ innerSlack)
    (base : 0 ≤ t.rcvNext) (cap : t.sendCapacity < 2 ^ 40) (peer : t.sndWindow ≤ largestWindow) :
    Positions t := by
  unfold Tcb.Within at w
  rw [horizon_margin] at w
  unfold innerSlack at few
  have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
  obtain ⟨-, ⟨una, -, -⟩, ⟨scale, honored, -, -⟩, -⟩ := wf
  have lwN : largestWindow = 65535 * 2 ^ 14 := by norm_num [largestWindow]
  rw [lwN] at honored peer
  have peerI : (t.sndWindow : Int) ≤ 65535 * 2 ^ 14 := by exact_mod_cast peer
  have capI : (t.sendCapacity : Int) < 2 ^ 40 := by exact_mod_cast cap
  refine ⟨base, by omega, by omega, scale, cap, by omega, by omega, by rw [lwN]; exact peer⟩

theorem Inner.positions {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) : Positions t :=
  Positions.of_within i.wf i.within i.few i.base i.capacity i.peerWindow

/-- The octets counted for the delayed ACK are at most RCV.NXT, below
`2^62` up to six cycles past the margin. -/
theorem Inner.counts {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) : t.Counts := by
  refine ⟨?_, i.segments, i.carried.2.2.1⟩
  have w := i.within.2
  rw [horizon_margin] at w
  have few := i.few
  unfold innerSlack at few
  have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
  have := i.carried.2.1.1
  omega

theorem Inner.readable {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    readable t.state = true → t.peerFin = false :=
  i.carried.1.readable

theorem Inner.hist {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) : t.HistOk := i.sack.1

theorem Inner.sndPositions {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t)
    (holds : holdsSequence t.state = true) : 2 ^ 32 ≤ t.sndUna ∧ 2 ^ 32 ≤ t.sndNext :=
  ⟨i.iss.una holds, i.iss.nxt i.wf holds⟩

/-- More slack, up to the limit. -/
theorem Inner.mono {c : Choice} {n m : Nat} {t : Tcb} (i : Inner c n t) (le : n ≤ m)
    (few : m ≤ innerSlack) : Inner c m t := by
  have spread : (n : Int) * 2 ^ 32 ≤ (m : Int) * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  refine { i with within := i.within.mono le, few := few, duplicateAcks := ?_ }
  exact lt_of_lt_of_le i.duplicateAcks (Int.add_le_add_left spread _)

theorem Inner.up {c : Choice} {n m : Nat} {t : Tcb} (i : Inner c n t) (le : n ≤ m)
    (few : m ≤ innerSlack) : Inner c m t := i.mono le few

/-! ## Building `Inner` -/

/-- An engine below the machine limit has room in its duplicate ACK counter. -/
theorem Engine.duplicateAcks_of_live {e : Engine} (live : ¬ e.Spent) :
    e.tcb.congestion.duplicateAcks < horizon - 2 ^ 32 := by
  unfold Engine.Spent at live
  omega

/-- Build the contract after the clock using the counter margin carried
from the engine that admitted the event. -/
theorem Inner.of_mid_bounded {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} {n : Nat}
    (m : Mid P L c e) (p : Positions e.tcb) (clock : e.tcb.now < horizon) (near : e.tcb.Within n)
    (few : n ≤ innerSlack) (duplicates : (e.tcb.congestion.duplicateAcks : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) + (n : Int) * 2 ^ 32) : Inner c n e.tcb :=
  ⟨m.wf.1, m.allowed, p.base, p.sendCapacity, p.peerWindow, near, few, clock, m.carried,
    duplicates⟩

/-- `Inner` at an event's start, from the machine's invariants between the
parts of a step (`Mid`, which carries `Tcb.Carried`) and the spec facts the
step carries beside it. -/
theorem Inner.of_mid {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine} {n : Nat}
    (m : Mid P L c e) (p : Positions e.tcb) (clock : e.tcb.now < horizon) (near : e.tcb.Within n)
    (few : n ≤ innerSlack) (live : ¬ e.Spent) : Inner c n e.tcb := by
  have duplicate : (e.tcb.congestion.duplicateAcks : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) := by
    exact_mod_cast Engine.duplicateAcks_of_live live
  have spread : (0 : Int) ≤ (n : Int) * 2 ^ 32 := by positivity
  exact Inner.of_mid_bounded m p clock near few (by omega)

/-- `Inner` from `Ready`, the slack, and the inductive facts the machine carries. -/
theorem Inner.of_ready {c : Choice} {t : Tcb} {n : Nat} (r : Ready c t) (near : t.Within n)
    (few : n ≤ innerSlack) (carried : t.Carried) (duplicates : (t.congestion.duplicateAcks : Int) <
      ((horizon - 2 ^ 32 : Nat) : Int) + (n : Int) * 2 ^ 32) : Inner c n t :=
  ⟨r.wf, r.allowed, r.positions.base, r.positions.sendCapacity, r.positions.peerWindow, near, few,
    r.clock, carried, duplicates⟩

/-- A sub-function that keeps the positions and does not grow the duplicate
ACK count keeps `Inner` at the same slack. -/
theorem Inner.keep {c : Choice} {n : Nat} {t u : Tcb} (i : Inner c n t) (wf : u.Wf) (k : Kept t u)
    (frame : t.Frame u) (carried : u.Carried)
    (duplicates : u.congestion.duplicateAcks ≤ t.congestion.duplicateAcks) : Inner c n u := by
  obtain ⟨rcv, snd, wnd, cap⟩ := k
  refine ⟨wf, ?_, by rw [rcv]; exact i.base, by rw [cap]; exact i.capacity,
    by rw [wnd]; exact i.peerWindow, i.within.congr rcv snd, i.few, by rw [frame.1]; exact i.clock,
    carried, ?_⟩
  · intro d hd
    rw [frame.2]
    exact i.allowed d hd
  · exact lt_of_le_of_lt (by exact_mod_cast duplicates) i.duplicateAcks

/-- A sub-function that moves the positions by at most one cycle and adds
at most one duplicate ACK keeps `Inner` with one more cycle of slack. -/
theorem Inner.move {c : Choice} {n : Nat} {t u : Tcb} (i : Inner c n t) (room : n < innerSlack)
    (wf : u.Wf) (m : Moves t u) (frame : t.Frame u) (carried : u.Carried)
    (duplicates : u.congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1) :
    Inner c (n + 1) u := by
  have w := i.within
  unfold Tcb.Within at w
  rw [horizon_margin] at w
  have next : ((n + 1 : Nat) : Int) * 2 ^ 32 = (n : Int) * 2 ^ 32 + 2 ^ 32 := by
    push_cast; ring
  have spread : (0 : Int) ≤ (n : Int) * 2 ^ 32 := by positivity
  have lw : (largestWindow : Int) = 65535 * 2 ^ 14 := by norm_num [largestWindow]
  have rcv := m.rcv
  have snd := m.snd
  rw [lw] at rcv
  have rcvB : u.rcvNext ≤ t.rcvNext + 2 ^ 32 ∨ u.rcvNext ≤ 2 ^ 32 + 65535 * 2 ^ 14 + 1 := by
    rcases le_total (t.rcvNext + 2 ^ 32) (2 ^ 32 + 65535 * 2 ^ 14 + 1) with h | h
    · rw [max_eq_right h] at rcv; exact Or.inr rcv
    · rw [max_eq_left h] at rcv; exact Or.inl rcv
  have sndB : u.sndNext ≤ t.sndNext + 2 ^ 32 ∨ u.sndNext ≤ 2 ^ 33 := by
    rcases le_total (t.sndNext + 2 ^ 32) (2 ^ 33) with h | h
    · rw [max_eq_right h] at snd; exact Or.inr snd
    · rw [max_eq_left h] at snd; exact Or.inl snd
  have within : u.Within (n + 1) := by
    unfold Tcb.Within
    rw [horizon_margin, next]
    constructor
    · rcases sndB with h | h <;> omega
    · rcases rcvB with h | h <;> omega
  refine ⟨wf, ?_, m.base, by rw [m.sendCapacity]; exact i.capacity, m.sndWindow, within, room,
    by rw [frame.1]; exact i.clock, carried, ?_⟩
  · intro d hd
    rw [frame.2]
    exact i.allowed d hd
  · have bound := i.duplicateAcks
    have growth : (u.congestion.duplicateAcks : Int) ≤
        (t.congestion.duplicateAcks : Int) + 1 := by exact_mod_cast duplicates
    rw [next]
    omega

#print axioms Positions.of_within
#print axioms Inner.positions
#print axioms Inner.counts
#print axioms Inner.up
#print axioms Inner.of_mid
#print axioms Inner.of_ready
#print axioms Inner.keep
#print axioms Inner.move

end TcpSpec
