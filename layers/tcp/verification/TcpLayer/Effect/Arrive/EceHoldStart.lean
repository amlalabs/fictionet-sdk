import TcpLayer.Effect.Arrive.HoldForRto
import TcpLayer.Effect.Conn.SetRetransmit
import Library

/-! # The hold an ECN-Echo starts, after the ACK it came on

`Conn::accept_ack` runs `handle_ece` before it takes the ACK, and the RTT sample of the same ACK can
end a back-off (RFC 6298 section 5). When `handle_ece` reacted to the echo (it moved `reduced_until`)
and the hold stands, `accept_ack` therefore sets the end of the hold and the retransmission timer
once more, to one RTO after now, with the RTO after the sample. A hold that stood before is not cut
short (`holdEndFrom`).

`startEceHold before eceBlock row` is the row after that step; `before` is the ECN state ahead of
`handle_ece`. It writes only the timers and `ecn.hold_end`, so every other field of it is the field
of `row` by definition. `start_ece_hold_eq` says the step in the translated code gives this row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the step sets the timer: this ACK's ECN-Echo made `handle_ece` react, and the hold
stands. -/
def eceHoldStarts (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) : Bool :=
  (eceBlock && decide (row.incarnation.ecn.reduced_until ≠ before.reduced_until)) &&
    row.incarnation.ecn.timer_hold

/-- The timers after the step. -/
def eceHoldTimers (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) : conn.Timers :=
  if eceHoldStarts before eceBlock row then
    { row.incarnation.timers with
      retransmit := holdEndFrom before (rtoFromNow row),
      wake := wakeOf
        { row.incarnation.timers with retransmit := holdEndFrom before (rtoFromNow row) } }
  else row.incarnation.timers

/-- The end of the hold after the step. -/
def eceHoldEnd (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) : U64 :=
  if eceHoldStarts before eceBlock row then holdEndFrom before (rtoFromNow row)
  else row.incarnation.ecn.hold_end

/-- The row after the step. -/
def startEceHold (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation := { row.incarnation with
      timers := eceHoldTimers before eceBlock row,
      ecn := { row.incarnation.ecn with hold_end := eceHoldEnd before eceBlock row } } }

/-- Without a hold that this echo starts, the row is as it was. -/
theorem startEceHold_of_not {before : conn.EcnState} {eceBlock : Bool} {row : conn.Conn B E}
    (none_starts : eceHoldStarts before eceBlock row = false) :
    startEceHold before eceBlock row = row := by
  unfold startEceHold eceHoldTimers eceHoldEnd
  rw [none_starts]
  rfl

/-- The step of the translated `accept_ack` gives `startEceHold`. -/
theorem start_ece_hold_eq (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) :
    (if (eceBlock && (row.incarnation.ecn.reduced_until != before.reduced_until)) &&
        row.incarnation.ecn.timer_hold then do
      let (_, held) ← arrive.Conn.hold_for_rto iR iM eR eM row before
      conn.Conn.set_retransmit iR iM eR eM held held.incarnation.ecn.hold_end
    else ok row) = ok (startEceHold before eceBlock row) := by
  have condition : ((eceBlock && (row.incarnation.ecn.reduced_until != before.reduced_until)) &&
      row.incarnation.ecn.timer_hold) = eceHoldStarts before eceBlock row := by
    unfold eceHoldStarts
    congr 2
    by_cases kept : row.incarnation.ecn.reduced_until = before.reduced_until
    · simp [kept]
    · rw [bne_iff_ne.mpr kept, decide_eq_true kept]
  rw [condition]
  cases starts : eceHoldStarts before eceBlock row
  · rw [startEceHold_of_not starts]
    rfl
  · simp only [hold_for_rto_eq, bind_ok, uncurry_apply_pair, conn.Conn.set_retransmit_eq,
      startEceHold, eceHoldTimers, eceHoldEnd, starts, ↓reduceIte]

/-- An ACK without an ECN-Echo starts no hold. -/
theorem startEceHold_no_ece (before : conn.EcnState) (row : conn.Conn B E) :
    startEceHold before false row = row :=
  startEceHold_of_not (by simp [eceHoldStarts])

/-- An echo `handle_ece` did not react to starts no hold. -/
theorem startEceHold_of_kept {before : conn.EcnState} {eceBlock : Bool} {row : conn.Conn B E}
    (kept : row.incarnation.ecn.reduced_until = before.reduced_until) :
    startEceHold before eceBlock row = row :=
  startEceHold_of_not (by simp [eceHoldStarts, kept])

/-- Outside a hold the step does nothing. -/
theorem startEceHold_of_free {before : conn.EcnState} {eceBlock : Bool} {row : conn.Conn B E}
    (free : row.incarnation.ecn.timer_hold = false) :
    startEceHold before eceBlock row = row :=
  startEceHold_of_not (by simp [eceHoldStarts, free])

/-- The retransmission timer after the step: the end of the hold, or as it was. -/
theorem startEceHold_retransmit (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) :
    (startEceHold before eceBlock row).incarnation.timers.retransmit =
      if eceHoldStarts before eceBlock row then holdEndFrom before (rtoFromNow row)
      else row.incarnation.timers.retransmit := by
  unfold startEceHold eceHoldTimers
  cases eceHoldStarts before eceBlock row <;> rfl

/-- The end of the hold after the step. -/
theorem startEceHold_hold_end (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) :
    (startEceHold before eceBlock row).incarnation.ecn.hold_end =
      if eceHoldStarts before eceBlock row then holdEndFrom before (rtoFromNow row)
      else row.incarnation.ecn.hold_end := rfl

/-- After a reaction with the hold standing, the timer and the end of the hold are the same time,
at least one RTO after now. -/
theorem startEceHold_reacted {before : conn.EcnState} {row : conn.Conn B E}
    (moved : row.incarnation.ecn.reduced_until ≠ before.reduced_until)
    (held : row.incarnation.ecn.timer_hold = true) :
    (startEceHold before true row).incarnation.timers.retransmit =
        holdEndFrom before (rtoFromNow row) ∧
      (startEceHold before true row).incarnation.ecn.hold_end =
        holdEndFrom before (rtoFromNow row) := by
  have starts : eceHoldStarts before true row = true := by simp [eceHoldStarts, moved, held]
  rw [startEceHold_retransmit, startEceHold_hold_end, ite_eq_left starts]
  exact ⟨rfl, ite_eq_left starts⟩

/-- A timer at least one RTO after now stays so. -/
theorem startEceHold_from_now {before : conn.EcnState} {eceBlock : Bool} {row : conn.Conn B E}
    (late : (rtoFromNow row).val ≤ row.incarnation.timers.retransmit.val) :
    (rtoFromNow row).val ≤
      (startEceHold before eceBlock row).incarnation.timers.retransmit.val := by
  rw [startEceHold_retransmit]
  split
  · exact le_holdEndFrom _ _
  · exact late

/-- A run of the advance and the step after it, read back: the advance answered a row, and the
result is that row with the hold started. -/
theorem start_ece_hold_inv {before : conn.EcnState} {eceBlock : Bool}
    {advance : Result (conn.Conn B E)} {out : conn.Conn B E}
    (run : (do
      let row ← advance
      if (eceBlock && (row.incarnation.ecn.reduced_until != before.reduced_until)) &&
          row.incarnation.ecn.timer_hold then do
        let (_, held) ← arrive.Conn.hold_for_rto iR iM eR eM row before
        conn.Conn.set_retransmit iR iM eR eM held held.incarnation.ecn.hold_end
      else ok row) = ok out) :
    ∃ advanced, advance = ok advanced ∧ out = startEceHold before eceBlock advanced := by
  obtain ⟨advanced, ran, step⟩ := Library.bind_ok_inv run
  rw [start_ece_hold_eq] at step
  exact ⟨advanced, ran, (Library.ok_inj step).symm⟩

/-- The step inside the choice of `accept_ack` between the advance and the other cases, read back:
the choice without the step ran, and the result is its row, with the hold started after an advance. -/
theorem start_ece_hold_choice_inv {before : conn.EcnState} {eceBlock advances : Bool}
    {advance other : Result (conn.Conn B E)} {out : conn.Conn B E}
    (run : (if advances = true then do
        let row ← advance
        ok (startEceHold before eceBlock row)
      else other) = ok out) :
    ∃ stepped, (if advances = true then advance else other) = ok stepped ∧
      ((advances = true ∧ out = startEceHold before eceBlock stepped) ∨
        (advances = false ∧ out = stepped)) := by
  cases advances with
  | false => exact ⟨out, run, Or.inr ⟨rfl, rfl⟩⟩
  | true =>
    obtain ⟨stepped, ran, step⟩ := Library.bind_ok_inv run
    exact ⟨stepped, ran, Or.inl ⟨rfl, (Library.ok_inj step).symm⟩⟩

/-- The step moves no timer but the retransmission timer (and the wake time with it). -/
theorem eceHoldTimers_others (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) :
    (eceHoldTimers before eceBlock row).persist = row.incarnation.timers.persist ∧
      (eceHoldTimers before eceBlock row).ack = row.incarnation.timers.ack ∧
      (eceHoldTimers before eceBlock row).time_wait = row.incarnation.timers.time_wait ∧
      (eceHoldTimers before eceBlock row).idle = row.incarnation.timers.idle := by
  unfold eceHoldTimers
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The step sets the wake time to the first of the timers, or leaves the timers as they were. -/
theorem eceHoldTimers_wake (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) :
    (eceHoldTimers before eceBlock row).wake = wakeOf (eceHoldTimers before eceBlock row) ∨
      eceHoldTimers before eceBlock row = row.incarnation.timers := by
  unfold eceHoldTimers
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The step sets the timer and the end of the hold to the same time, or changes neither. -/
theorem startEceHold_cases (before : conn.EcnState) (eceBlock : Bool) (row : conn.Conn B E) :
    ((startEceHold before eceBlock row).incarnation.timers.retransmit =
          holdEndFrom before (rtoFromNow row) ∧
        (startEceHold before eceBlock row).incarnation.ecn.hold_end =
          holdEndFrom before (rtoFromNow row) ∧
        row.incarnation.ecn.timer_hold = true) ∨
      startEceHold before eceBlock row = row := by
  cases starts : eceHoldStarts before eceBlock row
  · exact Or.inr (startEceHold_of_not starts)
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [startEceHold_retransmit, starts]; rfl
    · rw [startEceHold_hold_end, starts]; rfl
    · simp only [eceHoldStarts, Bool.and_eq_true] at starts
      exact starts.2

/-- Where the end of a hold comes from after the step: it is as the advance left it, or the hold
stands and ends with the older hold or one RTO after now. -/
theorem startEceHold_hold_end_source (before : conn.EcnState) (eceBlock : Bool)
    (row : conn.Conn B E) :
    (startEceHold before eceBlock row).incarnation.ecn.hold_end = row.incarnation.ecn.hold_end ∨
      (row.incarnation.ecn.timer_hold = true ∧
        ((before.timer_hold = true ∧
            (startEceHold before eceBlock row).incarnation.ecn.hold_end = before.hold_end) ∨
          (startEceHold before eceBlock row).incarnation.ecn.hold_end = rtoFromNow row)) := by
  rcases startEceHold_cases before eceBlock row with ⟨-, set, stands⟩ | same
  · rcases holdEndFrom_cases before (rtoFromNow row) with own | ⟨held, older⟩
    · exact Or.inr ⟨stands, Or.inr (set.trans own)⟩
    · exact Or.inr ⟨stands, Or.inl ⟨held, set.trans older⟩⟩
  · exact Or.inl (by rw [same])

end TcpEffect
