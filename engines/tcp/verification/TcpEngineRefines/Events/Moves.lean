import TcpEngineRefines.PositionsKeep

/-! # How far fork D's events move the positions (`Moves`)

Fork A's `positions_after` (M1) needs, for each event, `Moves` from the TCB
the event starts from to the TCB after it. For the connection-state events
of fork D:

- `flush` (to any state) and so `reject`, `.reset` (`abort`), and the
  PENDING, APPLICATION, user-timeout and TIME-WAIT arms of `.poll` move no
  position: RCV.NXT, SND.NXT, SND.WND and the send buffer stay;
- `.close` moves SND.NXT by at most one, the FIN (`sendFin`);
- the ACK_DUE arm of `.poll` changes nothing.

`wnd` is the send window bound of the starting TCB, from its `Tcb.Wf`.
-/

namespace TcpEngineRefines

/-- `Moves` reads of the starting TCB only RCV.NXT, SND.NXT and the send
buffer. -/
theorem Moves.congr_left {e e' u : TcpSpec.Tcb} (m : Moves e' u) (r : e'.rcvNext = e.rcvNext)
    (s : e'.sndNext = e.sndNext) (c : e'.sendCapacity = e.sendCapacity) :
    Moves e u :=
  ⟨r ▸ m.rcv, m.base, s ▸ m.snd, m.sndWindow, c ▸ m.sendCapacity⟩

theorem moves_flush {t : TcpSpec.Tcb} (p : Positions t) (wnd : t.sndWindow ≤ TcpSpec.largestWindow)
    (st : TcpSpec.State) : Moves t (TcpSpec.flush t st) :=
  Moves.same p rfl rfl rfl rfl wnd

theorem moves_abort {t : TcpSpec.Tcb} (p : Positions t)
    (wnd : t.sndWindow ≤ TcpSpec.largestWindow) : Moves t (TcpSpec.abort t).1 := by
  unfold TcpSpec.abort
  split
  · exact Moves.same p rfl rfl rfl rfl wnd
  all_goals exact moves_flush p wnd _

/-- RFC 9293 sections 3.6 and 3.10.4: our FIN takes one sequence number. -/
theorem moves_sendFin {t : TcpSpec.Tcb} (p : Positions t)
    (wnd : t.sndWindow ≤ TcpSpec.largestWindow) : Moves t (TcpSpec.sendFin t).1 := by
  unfold TcpSpec.sendFin
  split
  · exact ⟨by have := p.base; dsimp only; omega, p.base, by dsimp only; omega, wnd, rfl⟩
  · exact Moves.same p rfl rfl rfl rfl wnd

theorem moves_close {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (p : Positions t)
    (wnd : t.sndWindow ≤ TcpSpec.largestWindow) : Moves t (TcpSpec.stepCore t c .close).1 := by
  have q : ∀ st q, Positions { t with closeQueued := q, state := st } := fun _ _ =>
    ⟨p.base, p.rcvHigh, p.window, p.scale, p.sendCapacity, p.sendEnd, p.sendWindow⟩
  simp only [TcpSpec.stepCore, TcpSpec.quiet]
  split <;> (try dsimp only) <;> first
    | exact Moves.same p rfl rfl rfl rfl wnd
    | exact Moves.congr_left (moves_sendFin (q t.state true) wnd) rfl rfl rfl
    | exact Moves.congr_left (moves_sendFin (q .finWaitOne true) wnd) rfl rfl rfl
    | (split <;> (try dsimp only)
       · exact Moves.same p rfl rfl rfl rfl wnd
       · exact Moves.congr_left (moves_sendFin (q t.state true) wnd) rfl rfl rfl)

#print axioms moves_flush
#print axioms moves_abort
#print axioms moves_sendFin
#print axioms moves_close

end TcpEngineRefines
