import TcpEngineSpec.Shell

/-!
The clock part of a step keeps the room it was promised (Fable's
completion plan, `clock_keeps_room`): each poll runs with room for its own
result and queues at most `workIp` and `workUser` outputs (`work_bound`), so
a step that read room for input before its polls still has room for that
input's result after them. Proved by induction on the polls left, for any
number of polls.
-/

namespace TcpSpec

/-- Each poll spends at most one work reserve, so `n` polls from `Free (ip +
n * workIp) (user + n * workUser)` leave `Free ip user`. A saved TIME-WAIT
TCB never appears, so each result is queued with its own TCB. -/
theorem clock_free {c : Choice} {n : Nat} {e e' : Engine} {target : Tick} {did : Bool}
    (clock : Clock engineReserve c n e target did e') (clear : e.previousTimeWait = none)
    (off : c.reopenTimeWait = false) {ip user : Nat}
    (free : e.Free (ip + n * engineReserve.workIp) (user + n * engineReserve.workUser)) :
    e'.Free ip user ∧ e'.previousTimeWait = none := by
  induction clock generalizing ip user with
  | @rest n s target _ =>
    refine ⟨?_, clear⟩
    apply Engine.Free.mono (e := s) free <;> exact Nat.le_add_right _ _
  | stall _ _ _ =>
    refine ⟨?_, clear⟩
    apply free.mono <;> exact Nat.le_add_right _ _
  | @service n s target d did s' _ _ room more ih =>
    have bound := work_bound s.tcb c target .poll (Or.inl rfl)
    have lengths := enqueue_lengths s (step s.tcb c target .poll)
    have ipLe := enqueue_ip_le s (step s.tcb c target .poll)
    have caps := enqueue_capacity s (step s.tcb c target .poll)
    have tcb := enqueue_tcb_clear s (step s.tcb c target .poll) clear
    have calm := step_own_calm s.tcb c target .poll (Or.inl rfl)
    apply ih (enqueue_noReopen s c target .poll clear off)
    unfold Engine.Free at free ⊢
    simp only [engineReserve] at bound free ⊢
    rw [tcb, lengths.2, caps.1, caps.2.1, caps.2.2]
    have d := calm.1
    omega
  | out =>
    refine ⟨?_, clear⟩
    simpa using free

/-- A step's polls leave room for an input that had room before them:
the first input of a step is taken with the room read before its clock
moved, and its result fits (`room_fits`). -/
theorem clock_keeps_room {c : Choice} {e e' : Engine} {target : Tick} {did : Bool}
    (clear : e.previousTimeWait = none) (off : c.reopenTimeWait = false)
    (room : e.Room engineReserve)
    (clock : Clock engineReserve c engineReserve.polls e target did e') :
    e'.Free engineReserve.ip engineReserve.user :=
  (clock_free clock clear off room).1

/-! ## The settle's sends advance -/

theorem advance_self (t : Tcb) : advance t t.now = t := by
  simp [advance]

theorem finishEffects_sndNext (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.sndNext = t.sndNext := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.sndNext = t.sndNext)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finalize_sndNext (before after : Tcb) (choice : Choice) (refresh : Bool)
    (effects : List Effect) :
    (finalize before choice refresh after effects).1.sndNext = after.sndNext := by
  unfold finalize
  exact finishEffects_sndNext _ _ _

theorem sendFin_sndNext (u : Tcb) :
    u.sndNext ≤ (sendFin u).1.sndNext ∧ (finReady u = true → u.sndNext < (sendFin u).1.sndNext) := by
  unfold sendFin
  split
  · dsimp only
    exact ⟨by omega, fun _ => by omega⟩
  · rename_i h
    exact ⟨le_refl _, fun f => absurd f h⟩

/-- A dispatch the engine's own count would make moves SND.NXT: by the text
it sends (`mayDispatch` needs a positive count), or by the FIN. -/
theorem dispatch_advances (t : Tcb) (c : Choice) (n : Nat)
    (would : finReady t = true ∨ (sending (restarted t c) = true ∧ mayDispatch (restarted t c) n)) :
    t.sndNext < (dispatch t c n).1.sndNext := by
  unfold dispatch
  dsimp only
  split
  · rename_i h
    have positive : n > 0 := h.2.1
    refine lt_of_lt_of_le ?_ (sendFin_sndNext _).1
    dsimp only
    omega
  · rename_i h
    rcases would with f | ⟨s, m⟩
    · exact (sendFin_sndNext t).2 f
    · exact absurd ⟨s, m⟩ h

/-- `would_advances`: when the engine's count would send and the
connection is not in quiet time, the dispatch step moves SND.NXT. So
`Sends` ends: each send moves SND.NXT, and needs a work place. -/
theorem would_advances (t : Tcb) (c : Choice) (would : ownWould t c)
    (loud : quietBlocked t (.dispatch (ownCount t c)) = false) :
    t.sndNext < (step t c t.now (.dispatch (ownCount t c))).1.sndNext := by
  have core : stepCore t c (.dispatch (ownCount t c)) = quiet (dispatch t c (ownCount t c)) := rfl
  simp only [step, advance_self, loud, Bool.false_eq_true, ↓reduceIte, core, quiet]
  rw [finalize_sndNext]
  exact dispatch_advances t c _ would

#print axioms clock_keeps_room
#print axioms would_advances

end TcpSpec
