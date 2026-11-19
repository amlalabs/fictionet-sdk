import TcpEngineSpec.ShellClock

/-!
The positions the engine computes with in 64-bit words, and how one event
moves them (decision 1, machine limits; the Fable audit of 2026-11-18,
decisions D1 and D2). Everything here is about the spec state alone.

`Positions t` bounds RCV.NXT, SND.NXT, the send buffer, the honored
window, the window shift and SND.WND. The engine stores RCV.NXT plus `2^32`
(`RECEIVE_BASE`) and reads these as one premise between events.

An event moves the positions by `Moves` (`step_moves`, StepMoves.lean). The
machine admits work only short of `Engine.Spent`'s margin, but the first
input of a step runs after the clock's polls with the room read before them,
so it can start up to one event past the margin. `Tcb.Within n` counts the
events run since the last `Spent` test: the two positions `Spent` tests lie
at most `n` sequence cycles past its margin. `positions_step` keeps
`Positions` for up to three events past the margin; a step runs at most two
before the next test.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- The positions and sizes the engine computes with in 64-bit words, all
inside them. RCV.NXT is at or above the spec's 0 (the engine's
`RECEIVE_BASE`) and, stored plus `2^32`, below `2^63`; the honored window is
below `2^32` (`Tcb.WindowWf`'s `largestWindow`); the window shift is at most
14 (RFC 7323 section 2.3); the send buffer is below `2^40` (`valid`); SND.NXT
plus the send buffer and SND.UNA plus SND.WND fit a word; SND.WND is at most
the largest window a 16-bit field shifted by 14 announces (RFC 7323 section
2.3), which every event that sets it keeps (`Moves.sndWindow`). -/
structure Positions (t : Tcb) : Prop where
  base : 0 ≤ t.rcvNext
  rcvHigh : t.rcvNext + 2 ^ 32 < 2 ^ 63
  window : honoredWindow t < 2 ^ 32
  scale : t.receiveScale ≤ 14
  sendCapacity : t.sendCapacity < 2 ^ 40
  sendEnd : t.sndNext + (t.sendCapacity : Int) < 2 ^ 64
  sendWindow : t.sndUna + (t.sndWindow : Int) < 2 ^ 64
  peerWindow : t.sndWindow ≤ largestWindow

/-- Word bounds include the elementary facts used by event movement proofs. -/
instance {t : Tcb} : Coe (Positions t) (PositionLimits t) :=
  ⟨fun p => ⟨p.base, p.peerWindow⟩⟩

theorem horizon_margin : ((horizon - 2 ^ 32 : Nat) : Int) = 2 ^ 62 - 2 ^ 34 - 2 ^ 32 := by
  norm_num [horizon]

/-- A live engine is inside the margin. -/
theorem Engine.within_of_live {e : Engine} (live : ¬ e.Spent) : e.tcb.Within 0 := by
  unfold Engine.Spent at live
  unfold Tcb.Within
  simp only [Nat.cast_zero, zero_mul, add_zero]
  omega

theorem Tcb.Within.mono {t : Tcb} {n m : Nat} (w : t.Within n) (le : n ≤ m) : t.Within m := by
  unfold Tcb.Within at *
  have : (n : Int) * 2 ^ 32 ≤ (m : Int) * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  omega

/-- How far one event moves the positions `Positions` bounds, from `e` (the
TCB the event starts from) to `u` (the TCB after it):
- RCV.NXT moves at most one cycle (a window of text, below `largestWindow`
  by `Tcb.WindowWf`, and a FIN), or starts afresh from a peer's SYN (its
  wire sequence plus one, at most `2^32`) and then takes a window of text
  and a FIN (RFC 9293 sections 3.4, 3.10.7.2 to 3.10.7.4); it is never below
  the spec's 0;
- SND.NXT moves at most one cycle (a window of text, a SYN and a FIN; RFC
  9293 section 3.8.1), or starts afresh at an ISS plus one, the ISS in the
  engine's cycle `[2^32, 2^33)` (an OPEN, `startSyn`; `Event.IssInCycle`);
- SND.WND is at most `largestWindow` (a 16-bit window shifted by at most
  14, RFC 7323 section 2.3);
- the send buffer is a setting, unchanged. -/
structure Moves (e u : Tcb) : Prop where
  rcv : u.rcvNext ≤ max (e.rcvNext + 2 ^ 32) (2 ^ 32 + (largestWindow : Int) + 1)
  base : 0 ≤ u.rcvNext
  snd : u.sndNext ≤ max (e.sndNext + 2 ^ 32) (2 ^ 33)
  sndWindow : u.sndWindow ≤ largestWindow
  sendCapacity : u.sendCapacity = e.sendCapacity

/-- An event that leaves every position where it was moves none. -/
theorem Moves.same {e u : Tcb} (p : PositionLimits e) (rcv : u.rcvNext = e.rcvNext)
    (snd : u.sndNext = e.sndNext) (wnd : u.sndWindow = e.sndWindow)
    (cap : u.sendCapacity = e.sendCapacity) : Moves e u :=
  ⟨by rw [rcv]; omega, by rw [rcv]; exact p.base, by rw [snd]; omega,
    by rw [wnd]; exact p.peerWindow, cap⟩

/-- `Moves` reads only these four fields of the TCB after the event. -/
theorem Moves.congr {e u v : Tcb} (m : Moves e u) (rcv : v.rcvNext = u.rcvNext)
    (snd : v.sndNext = u.sndNext) (wnd : v.sndWindow = u.sndWindow)
    (cap : v.sendCapacity = u.sendCapacity) : Moves e v :=
  ⟨by rw [rcv]; exact m.rcv, by rw [rcv]; exact m.base, by rw [snd]; exact m.snd,
    by rw [wnd]; exact m.sndWindow, by rw [cap]; exact m.sendCapacity⟩

/-- `Moves` reads only these three fields of the TCB before the event. -/
theorem Moves.congr_left {e e' u : Tcb} (m : Moves e u) (rcv : e'.rcvNext = e.rcvNext)
    (snd : e'.sndNext = e.sndNext) (cap : e'.sendCapacity = e.sendCapacity) : Moves e' u :=
  ⟨by rw [rcv]; exact m.rcv, m.base, by rw [snd]; exact m.snd, m.sndWindow,
    by rw [cap]; exact m.sendCapacity⟩

/-- `Positions` reads only these fields; the honored window and the shift
come from `Tcb.Wf`. -/
theorem Positions.congr {t u : Tcb} (p : Positions t) (wf : u.Wf) (rcv : u.rcvNext = t.rcvNext)
    (snd : u.sndNext = t.sndNext) (una : u.sndUna = t.sndUna) (wnd : u.sndWindow = t.sndWindow)
    (cap : u.sendCapacity = t.sendCapacity) : Positions u := by
  obtain ⟨-, -, ⟨scale, honored, -, -⟩, -⟩ := wf
  have lw : largestWindow < 2 ^ 32 := by norm_num [largestWindow]
  exact ⟨by rw [rcv]; exact p.base, by rw [rcv]; exact p.rcvHigh, by omega, scale,
    by rw [cap]; exact p.sendCapacity, by rw [snd, cap]; exact p.sendEnd,
    by rw [una, wnd]; exact p.sendWindow, by rw [wnd]; exact p.peerWindow⟩

theorem PositionLimits.congr {t u : Tcb} (p : PositionLimits t) (_wf : u.Wf)
    (rcv : u.rcvNext = t.rcvNext) (_snd : u.sndNext = t.sndNext)
    (_una : u.sndUna = t.sndUna) (wnd : u.sndWindow = t.sndWindow)
    (_cap : u.sendCapacity = t.sendCapacity) : PositionLimits u :=
  ⟨by rw [rcv]; exact p.base, by rw [wnd]; exact p.peerWindow⟩

theorem Tcb.Within.congr {n : Nat} {t u : Tcb} (w : t.Within n) (rcv : u.rcvNext = t.rcvNext)
    (snd : u.sndNext = t.sndNext) : u.Within n := by
  unfold Tcb.Within at *
  rw [rcv, snd]
  exact w

/-- One event spends at most one sequence cycle of margin. -/
theorem Tcb.Within.move {n : Nat} {t u : Tcb} (w : t.Within n) (m : Moves t u) :
    u.Within (n + 1) := by
  unfold Tcb.Within at *
  rw [horizon_margin] at w ⊢
  have next : ((n + 1 : Nat) : Int) * 2 ^ 32 = (n : Int) * 2 ^ 32 + 2 ^ 32 := by
    push_cast; ring
  rw [next]
  have spread : (0 : Int) ≤ (n : Int) * 2 ^ 32 := by positivity
  have rcv := m.rcv
  have snd := m.snd
  norm_num [largestWindow] at rcv
  constructor
  · rcases le_total (t.sndNext + 2 ^ 32) (2 ^ 33) with h | h
    · rw [max_eq_right h] at snd; omega
    · rw [max_eq_left h] at snd; omega
  · rcases rcv with h | h <;> omega

/-- M1, the arithmetic half: at most two events past the margin, the
positions after one more event are inside the words, one cycle further. -/
theorem positions_step {t u : Tcb} {n : Nat} (near : t.Within n) (few : n ≤ 2)
    (p : Positions t) (wf : u.Wf) (m : Moves t u) : Positions u ∧ u.Within (n + 1) := by
  unfold Tcb.Within at *
  rw [horizon_margin] at near ⊢
  have spread : (n : Int) * 2 ^ 32 ≤ 2 * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
  have next : ((n + 1 : Nat) : Int) * 2 ^ 32 = (n : Int) * 2 ^ 32 + 2 ^ 32 := by
    push_cast; ring
  rw [next]
  obtain ⟨-, ⟨una, -, -⟩, ⟨scale, honored, -, -⟩, -⟩ := wf
  have lw : (largestWindow : Int) = 65535 * 2 ^ 14 := by norm_num [largestWindow]
  have lwN : largestWindow = 65535 * 2 ^ 14 := by norm_num [largestWindow]
  have cap := p.sendCapacity
  rw [← m.sendCapacity] at cap
  have rcv := m.rcv
  have snd := m.snd
  have wnd := m.sndWindow
  rw [lw] at rcv
  rw [lwN] at wnd honored
  have rcvB : u.rcvNext ≤ t.rcvNext + 2 ^ 32 ∨ u.rcvNext ≤ 2 ^ 32 + 65535 * 2 ^ 14 + 1 := by
    rcases le_total (t.rcvNext + 2 ^ 32) (2 ^ 32 + 65535 * 2 ^ 14 + 1) with h | h
    · rw [max_eq_right h] at rcv; exact Or.inr rcv
    · rw [max_eq_left h] at rcv; exact Or.inl rcv
  have sndB : u.sndNext ≤ t.sndNext + 2 ^ 32 ∨ u.sndNext ≤ 2 ^ 33 := by
    rcases le_total (t.sndNext + 2 ^ 32) (2 ^ 33) with h | h
    · rw [max_eq_right h] at snd; exact Or.inr snd
    · rw [max_eq_left h] at snd; exact Or.inl snd
  refine ⟨⟨m.base, ?_, by omega, scale, cap, ?_, ?_, by rw [lwN]; exact wnd⟩, ?_, ?_⟩
  · rcases rcvB with h | h <;> omega
  · rcases sndB with h | h <;> omega
  · rcases sndB with h | h <;> omega
  · rcases sndB with h | h <;> omega
  · rcases rcvB with h | h <;> omega

/-! ## What the finalizer keeps -/

/-- The finalizer moves no position: it records what the effects carry and
sets timers. -/
theorem finishEffects_positions (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.rcvNext = t.rcvNext ∧
      (finishEffects before t effects).1.sndNext = t.sndNext ∧
      (finishEffects before t effects).1.sndUna = t.sndUna ∧
      (finishEffects before t effects).1.sndWindow = t.sndWindow ∧
      (finishEffects before t effects).1.sendCapacity = t.sendCapacity := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.rcvNext = t.rcvNext ∧
    acc.1.sndNext = t.sndNext ∧ acc.1.sndUna = t.sndUna ∧ acc.1.sndWindow = t.sndWindow ∧
    acc.1.sendCapacity = t.sendCapacity)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem finalize_positions (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    (finalize before c refresh after effects).1.rcvNext = after.rcvNext ∧
      (finalize before c refresh after effects).1.sndNext = after.sndNext ∧
      (finalize before c refresh after effects).1.sndUna = after.sndUna ∧
      (finalize before c refresh after effects).1.sndWindow = after.sndWindow ∧
      (finalize before c refresh after effects).1.sendCapacity = after.sendCapacity := by
  unfold finalize
  dsimp only
  exact finishEffects_positions _ _ _

/-- `holdAcks` moves no position. -/
theorem holdAcks_positions (more : Bool) (r : Tcb × List Effect × Bool) :
    (holdAcks more r).1.rcvNext = r.1.rcvNext ∧ (holdAcks more r).1.sndNext = r.1.sndNext ∧
      (holdAcks more r).1.sndUna = r.1.sndUna ∧ (holdAcks more r).1.sndWindow = r.1.sndWindow ∧
      (holdAcks more r).1.sendCapacity = r.1.sendCapacity := by
  unfold holdAcks
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The end of a batch moves no position, so it needs no margin and
spends none. -/
theorem finishBatch_positions {t : Tcb} (c : Choice) {n : Nat} (wf : t.Wf) (p : Positions t) :
    Positions (step t c t.now .finishBatch).1 ∧
      (t.Within n → (step t c t.now .finishBatch).1.Within n) := by
  have core : (step t c t.now .finishBatch).1 =
      (finalize t c false (holdAcks false (t, [], false)).1 (holdAcks false (t, [], false)).2.1).1 := by
    unfold step
    rw [advance_self]
    rfl
  have fin := finalize_positions t c false (holdAcks false (t, [], false)).1
    (holdAcks false (t, [], false)).2.1
  have held := holdAcks_positions false (t, [], false)
  rw [← core] at fin
  have rcv := fin.1.trans held.1
  have snd := fin.2.1.trans held.2.1
  refine ⟨Positions.congr p (step_wf t c t.now .finishBatch wf) rcv snd (fin.2.2.1.trans held.2.2.1)
    (fin.2.2.2.1.trans held.2.2.2.1) (fin.2.2.2.2.trans held.2.2.2.2), fun w => w.congr rcv snd⟩

theorem finishBatch_within {t : Tcb} (c : Choice) (time : Tick) {n : Nat} (w : t.Within n) :
    (step t c time .finishBatch).1.Within n := by
  have fin := finalize_positions (advance t time) c false
    (holdAcks false (advance t time, [], false)).1
    (holdAcks false (advance t time, [], false)).2.1
  exact w.congr fin.1 fin.2.1

#print axioms Engine.within_of_live
#print axioms Tcb.Within.mono
#print axioms Moves.same
#print axioms positions_step
#print axioms finalize_positions
#print axioms finishBatch_positions

end TcpSpec
