import FictionetLayerTcp.Groups.arrive_Step
import Library

/-! # `Conn::after_ack`, the one place proofs read it

`Conn::after_ack self` handles state transitions after an acknowledgment moves
`SND.UNA` past a sent `FIN` (`FinAcked`, meaning `send.fin = Fin.Sent fin_at`
with `fin_at < send.una`):

- `unchanged`: either the `FIN` is not acknowledged yet or `state` is none of
  `FIN-WAIT-1`, `CLOSING`, `LAST-ACK` -> `(Step.Go, self)`.
- `fin_wait_1_idle_on`: `FIN` acknowledged in `FIN-WAIT-1` with `idle_on` true ->
  moves to `FIN-WAIT-2`, runs `arm_idle`, sets `changed := true`, and returns
  `Step.Go`.
- `fin_wait_1_idle_off`: `FIN` acknowledged in `FIN-WAIT-1` with `idle_on`
  false -> moves to `FIN-WAIT-2`, sets `changed := true`, and returns `Step.Go`.
- `closing`: `FIN` acknowledged in `CLOSING` -> enters `TIME-WAIT` at `self.now`
  and returns `Step.Go`.
- `last_ack`: `FIN` acknowledged in `LAST-ACK` -> marks a `Normal` close report
  pending, closes the row via `close_row`, and returns `Step.Drop`.

`after_ack_effect` states a run as `AfterAckRun`. This is the only file that
unfolds `arrive.Conn.after_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `self` has a sent `FIN` that `SND.UNA` has moved past. -/
def FinAcked (self : conn.Conn B E) : Prop :=
  ∃ fin_at, self.incarnation.send.fin = conn.Fin.Sent fin_at ∧
    fin_at < self.incarnation.send.una

/-- The row moved to `FIN-WAIT-2` before updating its idle timer and `changed`. -/
abbrev afterAckFinWait2 (self : conn.Conn B E) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        state := conn.State.FinWait2 } }

/-- What a run of `arrive.Conn.after_ack` produces. -/
inductive AfterAckRun (self : conn.Conn B E) : arrive.Step × conn.Conn B E → Prop
  /-- Local `FIN` is not acknowledged yet, or `state` has no transition on its
  acknowledgment: row unchanged, continue processing. -/
  | unchanged
      (not_ready : ¬ FinAcked self ∨
        (self.incarnation.state ≠ conn.State.FinWait1 ∧
         self.incarnation.state ≠ conn.State.Closing ∧
         self.incarnation.state ≠ conn.State.LastAck)) :
      AfterAckRun self (arrive.Step.Go, self)
  /-- `FIN` acknowledged in `FIN-WAIT-1` with idle timers on: moves to
  `FIN-WAIT-2`, arms the idle timer, marks `changed`, and continues. -/
  | fin_wait_1_idle_on {armed self1 : conn.Conn B E}
      (acked : FinAcked self)
      (is_fin_wait_1 : self.incarnation.state = conn.State.FinWait1)
      (fin_arm : alive.Conn.arm_fin_wait_2 iR iM eR eM (afterAckFinWait2 self) = ok armed)
      (idle_ok : alive.Conn.idle_on iR iM eR eM armed = ok true)
      (arm_ok : alive.Conn.arm_idle iR iM eR eM armed = ok self1) :
      AfterAckRun self (arrive.Step.Go, { self1 with changed := true })
  /-- `FIN` acknowledged in `FIN-WAIT-1` with idle timers off: moves to
  `FIN-WAIT-2`, marks `changed`, and continues. -/
  | fin_wait_1_idle_off {armed : conn.Conn B E}
      (acked : FinAcked self)
      (is_fin_wait_1 : self.incarnation.state = conn.State.FinWait1)
      (fin_arm : alive.Conn.arm_fin_wait_2 iR iM eR eM (afterAckFinWait2 self) = ok armed)
      (idle_ok : alive.Conn.idle_on iR iM eR eM armed = ok false) :
      AfterAckRun self (arrive.Step.Go, { armed with changed := true })
  /-- `FIN` acknowledged in `CLOSING`: enters `TIME-WAIT` at `self.now` and
  continues. -/
  | closing {self1 : conn.Conn B E}
      (acked : FinAcked self)
      (is_closing : self.incarnation.state = conn.State.Closing)
      (enter_ok : conn.Conn.enter_time_wait iR iM eR eM self self.now = ok self1) :
      AfterAckRun self (arrive.Step.Go, self1)
  /-- `FIN` acknowledged in `LAST-ACK`: marks a normal close report pending,
  closes the row, and drops it. -/
  | last_ack {self1 : conn.Conn B E}
      (acked : FinAcked self)
      (is_last_ack : self.incarnation.state = conn.State.LastAck)
      (close_ok : arrive.Conn.close_row iR iM eR eM
        { self with
          reports :=
            { self.reports with
              close := conn.CloseReport.Normal,
              pending := true } } = ok self1) :
      AfterAckRun self (arrive.Step.Drop, self1)

private def finAckedFlag (self : conn.Conn B E) : Bool :=
  match self.incarnation.send.fin with
  | conn.Fin.None => false
  | conn.Fin.Queued => false
  | conn.Fin.Sent fin_at => self.incarnation.send.una > fin_at

private theorem finAckedFlag_iff (self : conn.Conn B E) :
    finAckedFlag self = true ↔ FinAcked self := by
  unfold finAckedFlag FinAcked
  cases self.incarnation.send.fin with
  | None => simp
  | Queued => simp
  | Sent _ => simp [decide_eq_true_eq, gt_iff_lt]

private theorem finAckedFlag_false_iff (self : conn.Conn B E) :
    finAckedFlag self = false ↔ ¬ FinAcked self := by
  rw [Bool.eq_false_iff, ne_eq, finAckedFlag_iff]

private theorem after_ack_body (self : conn.Conn B E) :
    arrive.Conn.after_ack iR iM eR eM self =
      if finAckedFlag self then
        match self.incarnation.state with
        | conn.State.FinWait1 =>
          do
            let armed ← alive.Conn.arm_fin_wait_2 iR iM eR eM (afterAckFinWait2 self)
            let b ← alive.Conn.idle_on iR iM eR eM armed
            if b then
              let self1 ← alive.Conn.arm_idle iR iM eR eM armed
              ok (arrive.Step.Go, { self1 with changed := true })
            else
              ok (arrive.Step.Go, { armed with changed := true })
        | conn.State.Closing =>
          do
            let self1 ← conn.Conn.enter_time_wait iR iM eR eM self self.now
            ok (arrive.Step.Go, self1)
        | conn.State.LastAck =>
          do
            let self1 ← arrive.Conn.close_row iR iM eR eM
              { self with
                reports :=
                  { self.reports with
                    close := conn.CloseReport.Normal,
                    pending := true } }
            ok (arrive.Step.Drop, self1)
        | _ => ok (arrive.Step.Go, self)
      else ok (arrive.Step.Go, self) := by
  unfold arrive.Conn.after_ack
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (self.incarnation.send.fin, finAckedFlag self))).trans ?_
  · unfold finAckedFlag
    cases self.incarnation.send.fin <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  cases finAckedFlag self
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    cases hst : self.incarnation.state
    case FinWait1 => rfl
    all_goals
      simp only
      rw [← hst]

/-- Forward direction of `after_ack_effect`. -/
theorem after_ack_to_run {self : conn.Conn B E} {out : arrive.Step × conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM self = ok out) :
    AfterAckRun iR iM eR eM self out := by
  rw [after_ack_body] at h
  cases hflag : finAckedFlag self
  · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .unchanged (.inl ((finAckedFlag_false_iff self).mp hflag))
  · simp only [hflag, ↓reduceIte] at h
    have hack : FinAcked self := (finAckedFlag_iff self).mp hflag
    cases hst : self.incarnation.state with
    | Closed | Listen | SynSent | SynReceived | Established | FinWait2 | CloseWait | TimeWait =>
      simp only [hst] at h
      cases Library.ok_inj h
      exact .unchanged (.inr ⟨by simp [hst], by simp [hst], by simp [hst]⟩)
    | FinWait1 =>
      simp only [hst] at h
      obtain ⟨armed, fin_arm, h⟩ := Library.bind_ok_inv h
      obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .fin_wait_1_idle_off hack hst fin_arm hb
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨self1, harm, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        exact .fin_wait_1_idle_on hack hst fin_arm hb harm
    | Closing =>
      simp only [hst] at h
      obtain ⟨self1, henter, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .closing hack hst henter
    | LastAck =>
      simp only [hst] at h
      obtain ⟨self1, hclose, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .last_ack hack hst hclose

/-- Backward direction of `after_ack_effect`. -/
theorem after_ack_of_run {self : conn.Conn B E} {out : arrive.Step × conn.Conn B E}
    (run : AfterAckRun iR iM eR eM self out) :
    arrive.Conn.after_ack iR iM eR eM self = ok out := by
  rw [after_ack_body]
  cases run with
  | unchanged not_ready =>
    cases hflag : finAckedFlag self
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      have hack : FinAcked self := (finAckedFlag_iff self).mp hflag
      rcases not_ready with hnot | ⟨hfw1, hcl, hla⟩
      · exact absurd hack hnot
      · cases hst : self.incarnation.state with
        | FinWait1 => exact absurd hst hfw1
        | Closing => exact absurd hst hcl
        | LastAck => exact absurd hst hla
        | Closed | Listen | SynSent | SynReceived | Established | FinWait2 | CloseWait | TimeWait =>
          rfl
  | fin_wait_1_idle_on acked is_fin_wait_1 fin_arm idle_ok arm_ok =>
    have hflag : finAckedFlag self = true := (finAckedFlag_iff self).mpr acked
    simp only [hflag, ↓reduceIte, is_fin_wait_1, fin_arm, idle_ok, bind_ok, arm_ok]
  | fin_wait_1_idle_off acked is_fin_wait_1 fin_arm idle_ok =>
    have hflag : finAckedFlag self = true := (finAckedFlag_iff self).mpr acked
    simp only [hflag, ↓reduceIte, is_fin_wait_1, fin_arm, idle_ok, bind_ok, Bool.false_eq_true]
  | closing acked is_closing enter_ok =>
    have hflag : finAckedFlag self = true := (finAckedFlag_iff self).mpr acked
    simp only [hflag, ↓reduceIte, is_closing, enter_ok, bind_ok]
  | last_ack acked is_last_ack close_ok =>
    have hflag : finAckedFlag self = true := (finAckedFlag_iff self).mpr acked
    simp only [hflag, ↓reduceIte, is_last_ack, close_ok, bind_ok]

/-- `arrive.Conn.after_ack` succeeds with `out` iff `AfterAckRun` holds. -/
theorem after_ack_effect (self : conn.Conn B E) (out : arrive.Step × conn.Conn B E) :
    arrive.Conn.after_ack iR iM eR eM self = ok out ↔
      AfterAckRun iR iM eR eM self out :=
  ⟨after_ack_to_run iR iM eR eM, after_ack_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.after_ack` produces the same step and row. -/
theorem AfterAckRun.det {self : conn.Conn B E} {out1 out2 : arrive.Step × conn.Conn B E}
    (h1 : AfterAckRun iR iM eR eM self out1)
    (h2 : AfterAckRun iR iM eR eM self out2) : out1 = out2 :=
  Library.ok_inj ((after_ack_of_run iR iM eR eM h1).symm.trans
    (after_ack_of_run iR iM eR eM h2))

/-- When the local `FIN` is not acknowledged yet, `arrive.Conn.after_ack` leaves
`self` unchanged and returns `Step.Go`. -/
theorem after_ack_not_acked_eq {self : conn.Conn B E} (not_acked : ¬ FinAcked self) :
    arrive.Conn.after_ack iR iM eR eM self = ok (arrive.Step.Go, self) :=
  after_ack_of_run iR iM eR eM (.unchanged (.inl not_acked))

/-- Outside `FIN-WAIT-1`, `CLOSING`, and `LAST-ACK`, `arrive.Conn.after_ack`
leaves `self` unchanged and returns `Step.Go`. -/
theorem after_ack_other_state_eq {self : conn.Conn B E}
    (not_fw1 : self.incarnation.state ≠ conn.State.FinWait1)
    (not_closing : self.incarnation.state ≠ conn.State.Closing)
    (not_last_ack : self.incarnation.state ≠ conn.State.LastAck) :
    arrive.Conn.after_ack iR iM eR eM self = ok (arrive.Step.Go, self) :=
  after_ack_of_run iR iM eR eM (.unchanged (.inr ⟨not_fw1, not_closing, not_last_ack⟩))

/-- When the `FIN` is acknowledged in `FIN-WAIT-1` with idle timers on,
`arrive.Conn.after_ack` moves to `FIN-WAIT-2`, arms the idle timer, marks
`changed`, and returns `Step.Go`. -/
theorem after_ack_fin_wait_1_idle_on_eq {self armed self1 : conn.Conn B E}
    (acked : FinAcked self)
    (is_fin_wait_1 : self.incarnation.state = conn.State.FinWait1)
    (fin_arm : alive.Conn.arm_fin_wait_2 iR iM eR eM (afterAckFinWait2 self) = ok armed)
    (idle_ok : alive.Conn.idle_on iR iM eR eM armed = ok true)
    (arm_ok : alive.Conn.arm_idle iR iM eR eM armed = ok self1) :
    arrive.Conn.after_ack iR iM eR eM self = ok (arrive.Step.Go, { self1 with changed := true }) :=
  after_ack_of_run iR iM eR eM (.fin_wait_1_idle_on acked is_fin_wait_1 fin_arm idle_ok arm_ok)

/-- When the `FIN` is acknowledged in `FIN-WAIT-1` with idle timers off,
`arrive.Conn.after_ack` moves to `FIN-WAIT-2`, marks `changed`, and returns
`Step.Go`. -/
theorem after_ack_fin_wait_1_idle_off_eq {self armed : conn.Conn B E}
    (acked : FinAcked self)
    (is_fin_wait_1 : self.incarnation.state = conn.State.FinWait1)
    (fin_arm : alive.Conn.arm_fin_wait_2 iR iM eR eM (afterAckFinWait2 self) = ok armed)
    (idle_ok : alive.Conn.idle_on iR iM eR eM armed = ok false) :
    arrive.Conn.after_ack iR iM eR eM self =
      ok (arrive.Step.Go, { armed with changed := true }) :=
  after_ack_of_run iR iM eR eM (.fin_wait_1_idle_off acked is_fin_wait_1 fin_arm idle_ok)

/-- When the `FIN` is acknowledged in `CLOSING`, `arrive.Conn.after_ack` enters
`TIME-WAIT` at `self.now` and returns `Step.Go`. -/
theorem after_ack_closing_eq {self self1 : conn.Conn B E}
    (acked : FinAcked self)
    (is_closing : self.incarnation.state = conn.State.Closing)
    (enter_ok : conn.Conn.enter_time_wait iR iM eR eM self self.now = ok self1) :
    arrive.Conn.after_ack iR iM eR eM self = ok (arrive.Step.Go, self1) :=
  after_ack_of_run iR iM eR eM (.closing acked is_closing enter_ok)

/-- When the `FIN` is acknowledged in `LAST-ACK`, `arrive.Conn.after_ack` marks
a normal close report pending, closes the row, and returns `Step.Drop`. -/
theorem after_ack_last_ack_eq {self self1 : conn.Conn B E}
    (acked : FinAcked self)
    (is_last_ack : self.incarnation.state = conn.State.LastAck)
    (close_ok : arrive.Conn.close_row iR iM eR eM
      { self with
        reports :=
          { self.reports with
            close := conn.CloseReport.Normal,
            pending := true } } = ok self1) :
    arrive.Conn.after_ack iR iM eR eM self = ok (arrive.Step.Drop, self1) :=
  after_ack_of_run iR iM eR eM (.last_ack acked is_last_ack close_ok)

end TcpEffect
