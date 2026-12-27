import FictionetLayerTcp
import TcpLayer.Effect.Alive.OweKeepAlive

/-! # `Conn::keep_alive_due`, the one place proofs read it

The keep-alive timer ran out at `now`. On a synchronized row that may send
(ESTABLISHED, CLOSE-WAIT or FIN-WAIT-2) with nothing outstanding, FIN
included: if no user timeout is set and `probes_unanswered` reached
`keep_alive_probes`, `keep_alive_due` queues an active reset and deletes the
row, answering `true`; otherwise it delegates to `owe_keep_alive` (answering
`false`). Otherwise `owe_keep_alive` starts the timer again from `now`,
answering `false`.

`keep_alive_due_effect` states a run as `KeepAliveDueRun`, one constructor
per outcome; it is the only proof that unfolds `alive.Conn.keep_alive_due`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether keep-alive probes have reached the abort limit with no user timeout. -/
def KeepAliveAbortCond (row : conn.Conn B E) : Prop :=
  row.settings.user_timeout_ms = seq.FAR ∧
    row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val

/-- What a run of `keep_alive_due` on `row` at `now` answered. -/
inductive KeepAliveDueRun (row : conn.Conn B E) (now : U64) : Bool × conn.Conn B E → Prop
  /-- Too many unanswered keep-alives with no user timeout: queue active reset and delete. -/
  | abort {queued closed : conn.Conn B E}
      (eligible : KeepAliveEligible row.incarnation.state)
      (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
      (abort_cond : KeepAliveAbortCond row)
      (queue : user.Conn.queue_active_reset iR iM eR eM row = ok queued)
      (delete : alive.Conn.delete_timed_out iR iM eR eM queued .Aborted = ok closed) :
      KeepAliveDueRun row now (true, closed)
  /-- A keep-alive is owed; no ACK was waiting on its delay. -/
  | owed (eligible : KeepAliveEligible row.incarnation.state)
      (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
      (no_abort : ¬ KeepAliveAbortCond row)
      (no_delayed_ack : row.incarnation.timers.ack = seq.FAR) :
      KeepAliveDueRun row now (false, { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed })
  /-- A keep-alive is owed, and the ACK waiting on its delay is owed now. -/
  | owedAck {wake : U64} (eligible : KeepAliveEligible row.incarnation.state)
      (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
      (no_abort : ¬ KeepAliveAbortCond row)
      (delayed_ack : row.incarnation.timers.ack ≠ seq.FAR)
      (settle : conn.Timers.settle { row.incarnation.timers with ack := seq.FAR } =
        ok { row.incarnation.timers with ack := seq.FAR, wake := wake }) :
      KeepAliveDueRun row now (false, owedAckRow row wake)
  /-- No keep-alive now: the timer starts again from `now`. -/
  | restart (not_owed : ¬ (KeepAliveEligible row.incarnation.state ∧
        row.incarnation.send.max = row.incarnation.send.una)) :
      KeepAliveDueRun row now (false, { row with incarnation.keep_alive_from := now })

private theorem keepAliveAbort_iff (row : conn.Conn B E) :
    (decide (row.settings.user_timeout_ms = seq.FAR) &&
      decide (row.incarnation.probes_unanswered ≥ row.settings.keep_alive_probes)) = true ↔
      KeepAliveAbortCond row := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, KeepAliveAbortCond]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa [UScalar.le_equiv] using h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, by simpa [UScalar.le_equiv] using h2⟩⟩

private theorem keepAliveAbort_false {row : conn.Conn B E} (h : ¬ KeepAliveAbortCond row) :
    (decide (row.settings.user_timeout_ms = seq.FAR) &&
      decide (row.incarnation.probes_unanswered ≥ row.settings.keep_alive_probes)) = false :=
  Bool.eq_false_iff.mpr fun ht => h ((keepAliveAbort_iff row).mp ht)

theorem keep_alive_due_of_run {row : conn.Conn B E} {now : U64} {res : Bool × conn.Conn B E}
    (run : KeepAliveDueRun iR iM eR eM row now res) :
    alive.Conn.keep_alive_due iR iM eR eM row now = ok res := by
  rw [alive.Conn.keep_alive_due, keep_alive_eligible_eq, bind_ok]
  match run with
  | .abort eligible flight_empty abort_cond queue delete =>
    simp only [(keep_alive_eligible_iff row).mpr ⟨eligible, flight_empty⟩, Bool.true_and,
      (keepAliveAbort_iff row).mpr abort_cond, ↓reduceIte, queue, bind_ok, delete]
  | .owed eligible flight_empty no_abort no_delayed_ack =>
    simp only [(keep_alive_eligible_iff row).mpr ⟨eligible, flight_empty⟩, Bool.true_and,
      keepAliveAbort_false no_abort, Bool.false_eq_true, ↓reduceIte,
      owe_keep_alive_owed_eq iR iM eR eM row now eligible flight_empty no_delayed_ack, bind_ok]
  | .owedAck eligible flight_empty no_abort delayed_ack settle =>
    simp only [(keep_alive_eligible_iff row).mpr ⟨eligible, flight_empty⟩, Bool.true_and,
      keepAliveAbort_false no_abort, Bool.false_eq_true, ↓reduceIte,
      owe_keep_alive_owed_ack_eq iR iM eR eM row now eligible flight_empty delayed_ack settle, bind_ok]
  | .restart not_owed =>
    simp only [keep_alive_ineligible not_owed, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      owe_keep_alive_restart_eq iR iM eR eM row now not_owed, bind_ok]

theorem keep_alive_due_to_run {row : conn.Conn B E} {now : U64} {res : Bool × conn.Conn B E}
    (h : alive.Conn.keep_alive_due iR iM eR eM row now = ok res) :
    KeepAliveDueRun iR iM eR eM row now res := by
  by_cases owes : KeepAliveEligible row.incarnation.state ∧
      row.incarnation.send.max = row.incarnation.send.una
  · by_cases hab : KeepAliveAbortCond row
    · rw [alive.Conn.keep_alive_due, keep_alive_eligible_eq, bind_ok] at h
      simp only [(keep_alive_eligible_iff row).mpr owes, Bool.true_and,
        (keepAliveAbort_iff row).mpr hab, ↓reduceIte] at h
      obtain ⟨queued, hq, h⟩ := Library.bind_ok_inv h
      obtain ⟨closed, hd, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .abort owes.1 owes.2 hab hq hd
    · by_cases ack : row.incarnation.timers.ack = seq.FAR
      · have run : KeepAliveDueRun iR iM eR eM row now _ := .owed owes.1 owes.2 hab ack
        rw [keep_alive_due_of_run iR iM eR eM run, ok.injEq] at h
        exact h ▸ run
      · have run : KeepAliveDueRun iR iM eR eM row now _ :=
          .owedAck owes.1 owes.2 hab ack (settle_eq { row.incarnation.timers with ack := seq.FAR })
        rw [keep_alive_due_of_run iR iM eR eM run, ok.injEq] at h
        exact h ▸ run
  · have run : KeepAliveDueRun iR iM eR eM row now _ := .restart owes
    rw [keep_alive_due_of_run iR iM eR eM run, ok.injEq] at h
    exact h ▸ run

/-- The effect lemma of `Conn::keep_alive_due`. -/
theorem keep_alive_due_effect (row : conn.Conn B E) (now : U64) (res : Bool × conn.Conn B E) :
    alive.Conn.keep_alive_due iR iM eR eM row now = ok res ↔ KeepAliveDueRun iR iM eR eM row now res :=
  ⟨keep_alive_due_to_run iR iM eR eM, keep_alive_due_of_run iR iM eR eM⟩

/-- An eligible row with nothing outstanding, abort not reached, and no ACK
waiting on its delay owes a keep-alive. -/
theorem keep_alive_due_owed_eq (row : conn.Conn B E) (now : U64)
    (eligible : KeepAliveEligible row.incarnation.state)
    (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
    (no_abort : ¬ KeepAliveAbortCond row)
    (no_delayed_ack : row.incarnation.timers.ack = seq.FAR) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok (false, { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed }) :=
  keep_alive_due_of_run iR iM eR eM (.owed eligible flight_empty no_abort no_delayed_ack)

/-- An eligible row with nothing outstanding, abort not reached, and an ACK
waiting on its delay owes a keep-alive and the ACK now. -/
theorem keep_alive_due_owed_ack_eq (row : conn.Conn B E) (now : U64) {wake : U64}
    (eligible : KeepAliveEligible row.incarnation.state)
    (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
    (no_abort : ¬ KeepAliveAbortCond row)
    (delayed_ack : row.incarnation.timers.ack ≠ seq.FAR)
    (settle : conn.Timers.settle { row.incarnation.timers with ack := seq.FAR } =
      ok { row.incarnation.timers with ack := seq.FAR, wake := wake }) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok (false, owedAckRow row wake) :=
  keep_alive_due_of_run iR iM eR eM (.owedAck eligible flight_empty no_abort delayed_ack settle)

/-- Any other row starts its keep-alive timer again from `now`. -/
theorem keep_alive_due_restart_eq (row : conn.Conn B E) (now : U64)
    (not_owed : ¬ (KeepAliveEligible row.incarnation.state ∧
      row.incarnation.send.max = row.incarnation.send.una)) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok (false, { row with incarnation.keep_alive_from := now }) :=
  keep_alive_due_of_run iR iM eR eM (.restart not_owed)

/-- A run of `keep_alive_due` that keeps the connection open moves the delayed ACK only as `DelayedAck` says. -/
theorem KeepAliveDueRun.delayed_ack {row row' : conn.Conn B E} {now : U64}
    (run : KeepAliveDueRun iR iM eR eM row now (false, row')) : DelayedAck row row' := by
  match run with
  | .owed .. => exact .kept rfl rfl
  | .owedAck (eligible := eligible) (flight_empty := flight_empty)
      (delayed_ack := delayed_ack) .. =>
    exact .owedNow eligible flight_empty delayed_ack rfl rfl
  | .restart .. => exact .kept rfl rfl

end TcpEffect
