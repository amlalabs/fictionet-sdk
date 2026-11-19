import TcpEngineRefines.Trunk

/-! # The timer board (`Tcb::set_deadline`)

The engine keeps one timer row per RFC 9293 timer (retransmission,
persist, keep-alive, TIME-WAIT, delayed ACK, the override timer, the
pending request and the application deadline) in core's timer table, and
every write of a deadline goes through `set_deadline`. `TcbRel` reads a
row through `row` (core's `specDeadline`).

`set_deadline_spec`: for a row of the table, `set_deadline` changes only
the table, keeps core's invariant, sets that row to the given deadline
and leaves every other row. The table has a slot for every row (eight
rows, eight slots), so arming never fails (`indexed_len_lt`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core
open TimersSpec

namespace TcpEngineRefines

/-- `set_deadline` writes row `k` and only row `k`. -/
theorem set_deadline_spec (tc : control.Tcb) (inv : TimersProofs.Inv tc.timers) (k : Usize)
    (hk : k.val < 8) (d : Option U64) :
    ∃ tt, control.Tcb.set_deadline tc k d = ok { tc with timers := tt } ∧ TimersProofs.Inv tt ∧
      ∀ r, TimersProofs.specDeadline tt r =
        if r = k.val then d.map (·.val) else TimersProofs.specDeadline tc.timers r := by
  obtain ⟨hg, t, hm⟩ := inv
  obtain ⟨cur, hcur, hcv⟩ := deadline_spec tc k
  unfold row at hcv
  cases d with
  | none =>
    cases cur with
    | none =>
      refine ⟨tc.timers, by unfold control.Tcb.set_deadline; rw [hcur, bind_ok]; simp [core.option.Option.is_some], ⟨hg, t, hm⟩, fun r => ?_⟩
      by_cases hr : r = k.val
      · subst hr; simpa using hcv.symm
      · simp [hr]
    | some x =>
      obtain ⟨s', hc, hg', hd', hl', hpres⟩ := TimersProofs.cancel_spec tc.timers hg k
      have hm' := TimersProofs.matches_cancel hm k.val hd' hl' hpres
      refine ⟨s', by unfold control.Tcb.set_deadline; rw [hcur, bind_ok]; simp [core.option.Option.is_some, hc], ⟨hg', _, hm'⟩, fun r => ?_⟩
      rw [← hm'.2.2.2 r, TimerTable.deadline_cancel hm.1, hm.2.2.2 r]
      simp
  | some at' =>
    by_cases same : cur = some at'
    · subst same
      refine ⟨tc.timers, by unfold control.Tcb.set_deadline; rw [hcur, bind_ok]; simp, ⟨hg, t, hm⟩, fun r => ?_⟩
      by_cases hr : r = k.val
      · subst hr; simpa using hcv.symm
      · simp [hr]
    · have h := TimersProofs.arm_spec tc.timers hg k at'
      have hN : k.val < (8#usize : Usize).val := hk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hN)] at h
      have hroom : TimersProofs.slotOf tc.timers k.val < tc.timers.len.val ∨
          tc.timers.len.val < (8#usize : Usize).val := by
        by_cases hin : TimersProofs.slotOf tc.timers k.val < tc.timers.len.val
        · exact .inl hin
        · exact .inr (TimersProofs.indexed_len_lt hg.1 hN hin)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hroom)] at h
      obtain ⟨s', harm, hg', hD', hl', hpres⟩ := h
      have harmed : (TimerTable.arm compare t k.val at'.val).2 = .armed := by
        cases ho : (TimerTable.arm compare t k.val at'.val).2 with
        | armed => rfl
        | full =>
          obtain ⟨hnone, hcap⟩ := (TimerTable.arm_full_iff k.val at'.val).mp ho
          rw [hm.2.2.2] at hnone
          unfold TimersProofs.specDeadline at hnone
          have hout : ¬ TimersProofs.slotOf tc.timers k.val < tc.timers.len.val :=
            fun h => by simp [h] at hnone; omega
          rw [hm.2.1, hm.2.2.1] at hcap
          rcases hroom with h1 | h1
          · exact absurd h1 hout
          · omega
      have hm' := TimersProofs.matches_arm hm hN harmed hD' hl' hpres
      have hrun : control.Tcb.set_deadline tc k (some at') = ok { tc with timers := s' } := by
        unfold control.Tcb.set_deadline
        rw [hcur, bind_ok]
        cases cur with
        | none => simp [harm]
        | some old =>
          have : old ≠ at' := fun h => same (by rw [h])
          simp [this, harm]
      refine ⟨s', hrun, ⟨hg', _, hm'⟩, fun r => ?_⟩
      rw [← hm'.2.2.2 r, TimerTable.deadline_arm hm.1 harmed, hm.2.2.2 r]
      simp

#print axioms set_deadline_spec

end TcpEngineRefines
