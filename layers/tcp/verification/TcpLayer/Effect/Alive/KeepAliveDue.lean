import FictionetLayerTcp
import TcpLayer.Effect.Conn.TimersSettle

/-! # `Conn::keep_alive_due`, the one place proofs read it

The keep-alive timer ran out at `now`. On a synchronized row that may send
(ESTABLISHED, CLOSE-WAIT or FIN-WAIT-2) with nothing outstanding, FIN
included, a keep-alive is owed; a delayed ACK still waiting is then owed at
once (its timer is stopped and the wake time settled), so it goes first as a
normal ACK. Otherwise the timer starts again from `now`.

`keep_alive_due_effect` states a run as `KeepAliveDueRun`, one constructor
per outcome; it is the only proof that unfolds `alive.Conn.keep_alive_due`.
`keep_alive_due_owed_eq`, `keep_alive_due_owed_ack_eq` and
`keep_alive_due_restart_eq` are the three outcomes as equations.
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

/-- The row after a keep-alive came due with an ACK waiting on its delay: the
keep-alive is owed, the ACK is owed now, its delayed-ACK timer is stopped, and the
wake time is settled again to `wake`. -/
def owedAckRow (row : conn.Conn B E) (wake : U64) : conn.Conn B E :=
  { row with incarnation := { row.incarnation with
      keep_alive_owed := conn.KeepAlive.Owed, ack_owed := true,
      timers := { row.incarnation.timers with ack := seq.FAR, wake := wake } } }

/-- What a run of `keep_alive_due` on `row` at `now` answered. -/
inductive KeepAliveDueRun (row : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- A keep-alive is owed; no ACK was waiting on its delay. -/
  | owed (eligible : KeepAliveEligible row.incarnation.state)
      (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
      (no_delayed_ack : row.incarnation.timers.ack = seq.FAR) :
      KeepAliveDueRun row now { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed }
  /-- A keep-alive is owed, and the ACK waiting on its delay is owed now. -/
  | owedAck {wake : U64} (eligible : KeepAliveEligible row.incarnation.state)
      (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
      (delayed_ack : row.incarnation.timers.ack ≠ seq.FAR)
      (settle : conn.Timers.settle { row.incarnation.timers with ack := seq.FAR } =
        ok { row.incarnation.timers with ack := seq.FAR, wake := wake }) :
      KeepAliveDueRun row now (owedAckRow row wake)
  /-- No keep-alive now: the timer starts again from `now`. -/
  | restart (not_owed : ¬ (KeepAliveEligible row.incarnation.state ∧
        row.incarnation.send.max = row.incarnation.send.una)) :
      KeepAliveDueRun row now { row with incarnation.keep_alive_from := now }

/-- `KeepAliveDueRun` is deterministic. -/
theorem KeepAliveDueRun.det {row r1 r2 : conn.Conn B E} {now : U64}
    (h1 : KeepAliveDueRun row now r1) (h2 : KeepAliveDueRun row now r2) : r1 = r2 := by
  match h1, h2 with
  | .owed .., .owed .. => rfl
  | .owed (no_delayed_ack := hfar) .., .owedAck (delayed_ack := hne) ..
  | .owedAck (delayed_ack := hne) .., .owed (no_delayed_ack := hfar) .. =>
    exact absurd hfar hne
  | .owed (eligible := hel) (flight_empty := hfl) .., .restart (not_owed := hno)
  | .restart (not_owed := hno), .owed (eligible := hel) (flight_empty := hfl) ..
  | .owedAck (eligible := hel) (flight_empty := hfl) .., .restart (not_owed := hno)
  | .restart (not_owed := hno), .owedAck (eligible := hel) (flight_empty := hfl) .. =>
    exact absurd ⟨hel, hfl⟩ hno
  | .owedAck (settle := hs1) .., .owedAck (settle := hs2) .. =>
    rw [hs1, Result.ok.injEq] at hs2
    have hw := congrArg (·.wake) hs2
    subst hw
    rfl
  | .restart .., .restart .. => rfl

theorem keep_alive_due_of_run {row row' : conn.Conn B E} {now : U64}
    (run : KeepAliveDueRun row now row') :
    alive.Conn.keep_alive_due iR iM eR eM row now = ok row' := by
  unfold alive.Conn.keep_alive_due
  match run with
  | .owed (eligible := eligible) (flight_empty := flight_empty) (no_delayed_ack := no_delayed_ack) =>
    rcases eligible with hst | hst | hst <;> simp [hst, flight_empty, no_delayed_ack]
  | .owedAck (eligible := eligible) (flight_empty := flight_empty)
      (delayed_ack := delayed_ack) (settle := settle) =>
    rcases eligible with hst | hst | hst <;> simp [hst, flight_empty, delayed_ack, settle, owedAckRow]
  | .restart (not_owed := not_owed) =>
    by_cases flight : row.incarnation.send.max = row.incarnation.send.una
    · cases hst : row.incarnation.state <;> simp [hst, flight, KeepAliveEligible] at not_owed ⊢
    · cases hst : row.incarnation.state <;> simp [hst, flight]

theorem keep_alive_due_to_run {row row' : conn.Conn B E} {now : U64}
    (h : alive.Conn.keep_alive_due iR iM eR eM row now = ok row') :
    KeepAliveDueRun row now row' := by
  by_cases owes : KeepAliveEligible row.incarnation.state ∧
      row.incarnation.send.max = row.incarnation.send.una
  · by_cases ack : row.incarnation.timers.ack = seq.FAR
    · have run : KeepAliveDueRun row now _ := .owed owes.1 owes.2 ack
      rw [keep_alive_due_of_run iR iM eR eM run, ok.injEq] at h
      exact h ▸ run
    · have run : KeepAliveDueRun row now _ :=
        .owedAck owes.1 owes.2 ack (settle_eq { row.incarnation.timers with ack := seq.FAR })
      rw [keep_alive_due_of_run iR iM eR eM run, ok.injEq] at h
      exact h ▸ run
  · have run : KeepAliveDueRun row now _ := .restart owes
    rw [keep_alive_due_of_run iR iM eR eM run, ok.injEq] at h
    exact h ▸ run

/-- The effect lemma of `Conn::keep_alive_due`. -/
theorem keep_alive_due_effect (row : conn.Conn B E) (now : U64) (row' : conn.Conn B E) :
    alive.Conn.keep_alive_due iR iM eR eM row now = ok row' ↔ KeepAliveDueRun row now row' :=
  ⟨keep_alive_due_to_run iR iM eR eM, keep_alive_due_of_run iR iM eR eM⟩

/-- An eligible row with nothing outstanding and no ACK waiting on its delay
owes a keep-alive. -/
theorem keep_alive_due_owed_eq (row : conn.Conn B E) (now : U64)
    (eligible : KeepAliveEligible row.incarnation.state)
    (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
    (no_delayed_ack : row.incarnation.timers.ack = seq.FAR) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } :=
  keep_alive_due_of_run iR iM eR eM (.owed eligible flight_empty no_delayed_ack)

/-- An eligible row with nothing outstanding and an ACK waiting on its delay
owes a keep-alive and the ACK now. -/
theorem keep_alive_due_owed_ack_eq (row : conn.Conn B E) (now : U64) {wake : U64}
    (eligible : KeepAliveEligible row.incarnation.state)
    (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
    (delayed_ack : row.incarnation.timers.ack ≠ seq.FAR)
    (settle : conn.Timers.settle { row.incarnation.timers with ack := seq.FAR } =
      ok { row.incarnation.timers with ack := seq.FAR, wake := wake }) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok (owedAckRow row wake) :=
  keep_alive_due_of_run iR iM eR eM (.owedAck eligible flight_empty delayed_ack settle)

/-- Any other row starts its keep-alive timer again from `now`. -/
theorem keep_alive_due_restart_eq (row : conn.Conn B E) (now : U64)
    (not_owed : ¬ (KeepAliveEligible row.incarnation.state ∧
      row.incarnation.send.max = row.incarnation.send.una)) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok { row with incarnation.keep_alive_from := now } :=
  keep_alive_due_of_run iR iM eR eM (.restart not_owed)

/-- The delayed ACK of `row` as `row'` carries it after a run: as it was, or, on an
eligible row with nothing outstanding and an ACK waiting on its delay, owed now
with its timer stopped. -/
inductive DelayedAck (row row' : conn.Conn B E) : Prop
  /-- The ACK flag and the delayed-ACK timer are as they were. -/
  | kept (ack_owed : row'.incarnation.ack_owed = row.incarnation.ack_owed)
      (timer : row'.incarnation.timers.ack = row.incarnation.timers.ack)
  /-- The ACK waiting on its delay is owed now. -/
  | owedNow (eligible : KeepAliveEligible row.incarnation.state)
      (flight_empty : row.incarnation.send.max = row.incarnation.send.una)
      (delayed_ack : row.incarnation.timers.ack ≠ seq.FAR)
      (ack_owed : row'.incarnation.ack_owed = true)
      (timer : row'.incarnation.timers.ack = seq.FAR)

/-- A run of `keep_alive_due` moves the delayed ACK only as `DelayedAck` says. -/
theorem KeepAliveDueRun.delayed_ack {row row' : conn.Conn B E} {now : U64}
    (run : KeepAliveDueRun row now row') : DelayedAck row row' := by
  match run with
  | .owed .. => exact .kept rfl rfl
  | .owedAck (eligible := eligible) (flight_empty := flight_empty)
      (delayed_ack := delayed_ack) .. =>
    exact .owedNow eligible flight_empty delayed_ack rfl rfl
  | .restart .. => exact .kept rfl rfl

/-- `DelayedAck` carried to a later row that keeps the ACK flag and its timer. -/
theorem DelayedAck.trans_same {row mid row' : conn.Conn B E} (h : DelayedAck row mid)
    (ack_owed : row'.incarnation.ack_owed = mid.incarnation.ack_owed)
    (timer : row'.incarnation.timers.ack = mid.incarnation.timers.ack) : DelayedAck row row' := by
  match h with
  | .kept (ack_owed := a) (timer := t) => exact .kept (ack_owed.trans a) (timer.trans t)
  | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
      (ack_owed := a) (timer := t) =>
    exact .owedNow e f d (ack_owed.trans a) (timer.trans t)

/-- Two sequential steps that each keep or fire a delayed ACK compose into one. -/
theorem DelayedAck.trans {row mid row' : conn.Conn B E}
    (h1 : DelayedAck row mid) (h2 : DelayedAck mid row')
    (same_state : mid.incarnation.state = row.incarnation.state)
    (same_send : mid.incarnation.send = row.incarnation.send) :
    DelayedAck row row' := by
  match h1, h2 with
  | .kept (ack_owed := a1) (timer := t1), .kept (ack_owed := a2) (timer := t2) =>
    exact .kept (a2.trans a1) (t2.trans t1)
  | .kept (timer := t1) .., .owedNow (eligible := e2) (flight_empty := f2)
      (delayed_ack := d2) (ack_owed := a2) (timer := t2) =>
    exact .owedNow (same_state ▸ e2) (same_send ▸ f2) (t1 ▸ d2) a2 t2
  | .owedNow (eligible := e1) (flight_empty := f1) (delayed_ack := d1)
      (ack_owed := a1) (timer := t1), .kept (ack_owed := a2) (timer := t2) =>
    exact .owedNow e1 f1 d1 (a2.trans a1) (t2.trans t1)
  | .owedNow (timer := t1) .., .owedNow (delayed_ack := d2) .. =>
    exact absurd t1 d2

/-- On a row that owes no keep-alive now the delayed ACK is as it was. -/
theorem DelayedAck.kept_of {row row' : conn.Conn B E} (h : DelayedAck row row')
    (not_owed : ¬ (KeepAliveEligible row.incarnation.state ∧
      row.incarnation.send.max = row.incarnation.send.una)) :
    row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
      row'.incarnation.timers.ack = row.incarnation.timers.ack := by
  match h with
  | .kept (ack_owed := a) (timer := t) => exact ⟨a, t⟩
  | .owedNow (eligible := e) (flight_empty := f) .. => exact absurd ⟨e, f⟩ not_owed

/-- An ACK owed stays owed. -/
theorem DelayedAck.owed_mono {row row' : conn.Conn B E} (h : DelayedAck row row')
    (owed : row.incarnation.ack_owed = true) : row'.incarnation.ack_owed = true := by
  match h with
  | .kept (ack_owed := a) .. => exact a.trans owed
  | .owedNow (ack_owed := a) .. => exact a

/-- If `timers.ack` was armed and became `FAR`, the ACK is now owed. -/
theorem DelayedAck.owed_of_cleared {row row' : conn.Conn B E} (h : DelayedAck row row')
    (armed : row.incarnation.timers.ack ≠ seq.FAR)
    (cleared : row'.incarnation.timers.ack = seq.FAR) :
    row'.incarnation.ack_owed = true := by
  match h with
  | .kept (timer := t) .. => exact absurd (t.symm.trans cleared) armed
  | .owedNow (ack_owed := a) .. => exact a

/-- `timers.ack` is either unchanged or stopped at `FAR`. -/
theorem DelayedAck.timer_cases {row row' : conn.Conn B E} (h : DelayedAck row row') :
    row'.incarnation.timers.ack = seq.FAR ∨
      row'.incarnation.timers.ack = row.incarnation.timers.ack := by
  match h with
  | .kept (timer := t) .. => exact Or.inr t
  | .owedNow (timer := t) .. => exact Or.inl t

/-- If `ack_owed` is `true`, either it was already `true` or `timers.ack` was armed. -/
theorem DelayedAck.owed_origin {row row' : conn.Conn B E} (h : DelayedAck row row')
    (owed : row'.incarnation.ack_owed = true) :
    row.incarnation.ack_owed = true ∨ row.incarnation.timers.ack ≠ seq.FAR := by
  match h with
  | .kept (ack_owed := a) .. => exact Or.inl (a.symm.trans owed)
  | .owedNow (delayed_ack := d) .. => exact Or.inr d

end TcpEffect
