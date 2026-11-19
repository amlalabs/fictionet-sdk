import TcpEngineRefines.Rel

/-! # M1: an event keeps `Positions`

`Rel.positions` holds between steps, and every public step theorem has to
give it back for the state after the step. Supervisor iteration 2, M1 and
decision 3; Astra 21:07 hint 1: the bound comes from the margin of the
engine the event starts from (`¬ Engine.Spent`), not from the old state's
`rcvHigh`, together with how far one event moves each position (`Moves`).
The step loops admit an input only short of `Spent` (`StepWith`'s room
`¬ s.Spent`, and `WorkRoom` for the engine's own work), so each event of a
step starts with that margin.

`Moves` is the per-event obligation, one fact per position the cores move:
- RCV.NXT moves at most one cycle (a window of text, below `largestWindow`
  by `Tcb.WindowWf`, and a FIN), or starts afresh from a peer's SYN (its
  wire sequence plus one, below `2^32 + 1`) and then takes a window of
  text and a FIN (RFC 9293 sections 3.4, 3.10.7.2 to 3.10.7.4); it is never
  below the spec's 0;
- SND.NXT moves at most one cycle (a send buffer below `2^40`, a SYN and a
  FIN; RFC 9293 section 3.8.1);
- SND.WND is at most `largestWindow` (a 16-bit window shifted by at most
  14, RFC 7323 section 2.3);
- the send buffer is a setting, unchanged.
The rest of `Positions` comes from the spec invariant `Tcb.Wf` of the
state after the event (the machine's `Inv`).
-/

namespace TcpEngineRefines

/-- How far one event moves the positions `Positions` bounds, from `e` (the
TCB the event starts from) to `u` (the TCB after it). -/
structure Moves (e u : TcpSpec.Tcb) : Prop where
  rcv : u.rcvNext ≤ max (e.rcvNext + 2 ^ 32) (2 ^ 32 + (TcpSpec.largestWindow : Int) + 1)
  base : 0 ≤ u.rcvNext
  snd : u.sndNext ≤ e.sndNext + 2 ^ 32
  sndWindow : u.sndWindow ≤ TcpSpec.largestWindow
  sendCapacity : u.sendCapacity = e.sendCapacity

/-- An event that leaves every position where it was moves none. -/
theorem Moves.same {e u : TcpSpec.Tcb} (p : Positions e) (rcv : u.rcvNext = e.rcvNext)
    (snd : u.sndNext = e.sndNext) (wnd : u.sndWindow = e.sndWindow)
    (cap : u.sendCapacity = e.sendCapacity) (wndBound : e.sndWindow ≤ TcpSpec.largestWindow) :
    Moves e u :=
  ⟨by rw [rcv]; omega, by rw [rcv]; exact p.base, by rw [snd]; omega, by rw [wnd]; exact wndBound,
    cap⟩

/-- M1: the positions after an event that starts short of the machine limit
(`¬ Spent`, the clause on RCV.NXT plus `2^32` gives `rcvHigh`, the clause
on SND.NXT gives `sendEnd` and `sendWindow`), moves them by `Moves`, and
ends in a state that meets the spec invariant `Tcb.Wf`. -/
theorem positions_after {e : TcpSpec.Engine} {u : TcpSpec.Tcb} (live : ¬ e.Spent)
    (p : Positions e.tcb) (wf : u.Wf) (m : Moves e.tcb u) : Positions u := by
  have rcvLive : ¬ (((TcpSpec.horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.rcvNext + 2 ^ 32) :=
    fun h => live (Or.inr (Or.inl h))
  have sndLive : ¬ (((TcpSpec.horizon - 2 ^ 32 : Nat) : Int) ≤ e.tcb.sndNext) :=
    fun h => live (Or.inl h)
  have hz : ((TcpSpec.horizon - 2 ^ 32 : Nat) : Int) = 2 ^ 62 - 2 ^ 34 - 2 ^ 32 := by
    norm_num [TcpSpec.horizon]
  rw [hz] at rcvLive sndLive
  have lw : (TcpSpec.largestWindow : Int) = 65535 * 2 ^ 14 := by norm_num [TcpSpec.largestWindow]
  have lwN : TcpSpec.largestWindow = 65535 * 2 ^ 14 := by norm_num [TcpSpec.largestWindow]
  obtain ⟨-, ⟨una, -, -⟩, ⟨scale, honored, -, -⟩, -⟩ := wf
  have cap := p.sendCapacity
  rw [← m.sendCapacity] at cap
  have rcv := m.rcv
  have wnd := m.sndWindow
  rw [lw] at rcv
  rw [lwN] at wnd honored
  have snd := m.snd
  refine ⟨m.base, ?_, by omega, scale, cap, by omega, by omega⟩
  rcases le_total (e.tcb.rcvNext + 2 ^ 32) (2 ^ 32 + 65535 * 2 ^ 14 + 1) with h | h
  · rw [max_eq_right h] at rcv; omega
  · rw [max_eq_left h] at rcv; omega

#print axioms Moves.same
#print axioms positions_after

end TcpEngineRefines
