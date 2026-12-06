import FictionetLayerTcp

/-! # `Conn::keep_alive_due`, the one place proofs read it

The keep-alive timer ran out at `now`. On a synchronized row that may send
(ESTABLISHED, CLOSE-WAIT or FIN-WAIT-2) with nothing outstanding, FIN
included, a keep-alive is owed. Otherwise the timer starts again from `now`.

`keep_alive_due_effect` states a run as `KeepAliveDueRun`, one constructor
per outcome; it is the only proof that unfolds `alive.Conn.keep_alive_due`.
`keep_alive_due_owed_eq` and `keep_alive_due_restart_eq` are the two outcomes
as equations.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The states a keep-alive may be sent in: ESTABLISHED, CLOSE-WAIT and FIN-WAIT-2. -/
def KeepAliveEligible (st : conn.State) : Prop :=
  st = .Established ∨ st = .CloseWait ∨ st = .FinWait2

/-- What a run of `keep_alive_due` on `row` at `now` answered. -/
inductive KeepAliveDueRun (row : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- A keep-alive is owed. -/
  | owed (eligible : KeepAliveEligible row.incarnation.state)
      (flight_empty : row.incarnation.send.max = row.incarnation.send.una) :
      KeepAliveDueRun row now { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed }
  /-- No keep-alive now: the timer starts again from `now`. -/
  | restart (not_owed : ¬ (KeepAliveEligible row.incarnation.state ∧
        row.incarnation.send.max = row.incarnation.send.una)) :
      KeepAliveDueRun row now { row with incarnation.keep_alive_from := now }

theorem keep_alive_due_to_run {row row' : conn.Conn B E} {now : U64}
    (h : alive.Conn.keep_alive_due iR iM eR eM row now = ok row') :
    KeepAliveDueRun row now row' := by
  unfold alive.Conn.keep_alive_due at h
  by_cases flight : row.incarnation.send.max = row.incarnation.send.una
  · cases hst : row.incarnation.state <;> simp [hst, flight] at h <;> subst h <;> rw [← hst]
    case Established => exact .owed (Or.inl hst) flight
    case CloseWait => exact .owed (Or.inr (Or.inl hst)) flight
    case FinWait2 => exact .owed (Or.inr (Or.inr hst)) flight
    all_goals exact .restart (by simp [KeepAliveEligible, hst])
  · cases hst : row.incarnation.state <;> simp [hst, flight] at h <;> subst h <;> rw [← hst] <;>
      exact .restart (by simp [flight])

theorem keep_alive_due_of_run {row row' : conn.Conn B E} {now : U64}
    (run : KeepAliveDueRun row now row') :
    alive.Conn.keep_alive_due iR iM eR eM row now = ok row' := by
  unfold alive.Conn.keep_alive_due
  cases run with
  | owed eligible flight_empty =>
    rcases eligible with hst | hst | hst <;> simp [hst, flight_empty]
  | restart not_owed =>
    by_cases flight : row.incarnation.send.max = row.incarnation.send.una
    · cases hst : row.incarnation.state <;> simp [hst, flight, KeepAliveEligible] at not_owed ⊢
    · cases hst : row.incarnation.state <;> simp [hst, flight]

/-- The effect lemma of `Conn::keep_alive_due`. -/
theorem keep_alive_due_effect (row : conn.Conn B E) (now : U64) (row' : conn.Conn B E) :
    alive.Conn.keep_alive_due iR iM eR eM row now = ok row' ↔ KeepAliveDueRun row now row' :=
  ⟨keep_alive_due_to_run iR iM eR eM, keep_alive_due_of_run iR iM eR eM⟩

/-- An eligible row with nothing outstanding owes a keep-alive. -/
theorem keep_alive_due_owed_eq (row : conn.Conn B E) (now : U64)
    (eligible : KeepAliveEligible row.incarnation.state)
    (flight_empty : row.incarnation.send.max = row.incarnation.send.una) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } :=
  keep_alive_due_of_run iR iM eR eM (.owed eligible flight_empty)

/-- Any other row starts its keep-alive timer again from `now`. -/
theorem keep_alive_due_restart_eq (row : conn.Conn B E) (now : U64)
    (not_owed : ¬ (KeepAliveEligible row.incarnation.state ∧
      row.incarnation.send.max = row.incarnation.send.una)) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok { row with incarnation.keep_alive_from := now } :=
  keep_alive_due_of_run iR iM eR eM (.restart not_owed)

end TcpEffect
