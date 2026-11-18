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
    have caps := enqueue_capacity s (step s.tcb c target .poll)
    have tcb := enqueue_tcb_clear s (step s.tcb c target .poll) clear
    have calm := step_own_calm s.tcb c target .poll (Or.inl rfl)
    apply ih (enqueue_noReopen s c target .poll clear off)
    unfold Engine.Free at free ⊢
    simp only [engineReserve] at bound free ⊢
    rw [tcb, lengths.1, lengths.2, caps.1, caps.2.1, caps.2.2]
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

#print axioms clock_keeps_room

end TcpSpec
