import FictionetLayerTcp
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Output.Probing

/-! # `Conn::owe_keep_alive`, the one place proofs read it

When a keep-alive probe is owed on a synchronized row that may send
(ESTABLISHED, CLOSE-WAIT or FIN-WAIT-2) with nothing outstanding, FIN included,
and no closed window to probe (`KeepAliveReady`):
`owe_keep_alive` sets `keep_alive_owed := Owed` (and if a delayed ACK was
waiting, owes it at once and stops the delayed-ACK timer). Otherwise it restarts
the keep-alive timer from `now`.

`owe_keep_alive_effect` states a run as `OweKeepAliveRun`, one constructor per
outcome; it is the only proof that unfolds `alive.Conn.owe_keep_alive`. -/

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

/-- The test the translation computes for `KeepAliveEligible`. -/
def eligibleFlag (st : conn.State) : Bool :=
  match st with
  | .Established | .CloseWait | .FinWait2 => true
  | _ => false

theorem eligibleFlag_iff (st : conn.State) : eligibleFlag st = true ↔ KeepAliveEligible st := by
  cases st <;> simp [eligibleFlag, KeepAliveEligible]

/-- The row may send a keep-alive: in one of those states, with nothing outstanding and no closed
window to probe. -/
def KeepAliveReady (row : conn.Conn B E) : Prop :=
  KeepAliveEligible row.incarnation.state ∧ row.incarnation.send.max = row.incarnation.send.una ∧
    probing row = false

/-- `KeepAliveReady` reads the state, SND and what `probing` reads. -/
theorem KeepAliveReady.congr {row row' : conn.Conn B E} (ready : KeepAliveReady row')
    (state : row'.incarnation.state = row.incarnation.state) (send : row'.incarnation.send = row.incarnation.send)
    (asks : probing row' = probing row) : KeepAliveReady row := by
  unfold KeepAliveReady
  rw [← state, ← send, ← asks]
  exact ready

/-- The answer of `keep_alive_eligible`. -/
def readyFlag (row : conn.Conn B E) : Bool :=
  (eligibleFlag row.incarnation.state && (row.incarnation.send.max = row.incarnation.send.una)) && !probing row

theorem keep_alive_eligible_eq (row : conn.Conn B E) :
    alive.Conn.keep_alive_eligible iR iM eR eM row = ok (readyFlag row) := by
  unfold alive.Conn.keep_alive_eligible readyFlag
  cases state : row.incarnation.state <;>
    simp only [eligibleFlag, bind_ok, uncurry_apply_pair, probing_eq, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [← state]
    change (if decide (row.incarnation.send.max = row.incarnation.send.una) = true then
      ok (decide ¬probing row = true) else ok false) = _
    cases decide (row.incarnation.send.max = row.incarnation.send.una) <;> cases probing row <;> rfl

theorem keep_alive_eligible_iff (row : conn.Conn B E) : readyFlag row = true ↔ KeepAliveReady row := by
  simp only [readyFlag, KeepAliveReady, Bool.and_eq_true, eligibleFlag_iff, decide_eq_true_eq,
    Bool.not_eq_true', and_assoc]

theorem keep_alive_ineligible {row : conn.Conn B E} (not_owed : ¬ KeepAliveReady row) :
    readyFlag row = false :=
  Bool.eq_false_iff.mpr fun ready => not_owed ((keep_alive_eligible_iff row).mp ready)

/-- The row after a keep-alive came due with an ACK waiting on its delay: the
keep-alive is owed, the ACK is owed now, its delayed-ACK timer is stopped, and the
wake time is settled again to `wake`. -/
def owedAckRow (row : conn.Conn B E) (wake : U64) : conn.Conn B E :=
  { row with incarnation := { row.incarnation with
      keep_alive_owed := conn.KeepAlive.Owed, ack_owed := true,
      timers := { row.incarnation.timers with ack := seq.FAR, wake := wake } } }

/-- What a run of `owe_keep_alive` on `row` at `now` answered. -/
inductive OweKeepAliveRun (row : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- A keep-alive is owed; no ACK was waiting on its delay. -/
  | owed (ready : KeepAliveReady row)
      (no_delayed_ack : row.incarnation.timers.ack = seq.FAR) :
      OweKeepAliveRun row now { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed }
  /-- A keep-alive is owed, and the ACK waiting on its delay is owed now. -/
  | owedAck {wake : U64} (ready : KeepAliveReady row)
      (delayed_ack : row.incarnation.timers.ack ≠ seq.FAR)
      (settle : conn.Timers.settle { row.incarnation.timers with ack := seq.FAR } =
        ok { row.incarnation.timers with ack := seq.FAR, wake := wake }) :
      OweKeepAliveRun row now (owedAckRow row wake)
  /-- No keep-alive now: the timer starts again from `now`. -/
  | restart (not_owed : ¬ KeepAliveReady row) :
      OweKeepAliveRun row now { row with incarnation.keep_alive_from := now }

theorem owe_keep_alive_of_run {row : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (run : OweKeepAliveRun row now out) :
    alive.Conn.owe_keep_alive iR iM eR eM row now = ok out := by
  rw [alive.Conn.owe_keep_alive, keep_alive_eligible_eq, bind_ok]
  match run with
  | .owed ready no_delayed_ack =>
    simp only [(keep_alive_eligible_iff row).mpr ready,
      no_delayed_ack, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  | .owedAck ready delayed_ack settle =>
    simp only [(keep_alive_eligible_iff row).mpr ready,
      bne_iff_ne, ne_eq, delayed_ack, not_false_eq_true, ↓reduceIte, settle, bind_ok, owedAckRow]
  | .restart not_owed =>
    simp only [keep_alive_ineligible not_owed, Bool.false_eq_true, ↓reduceIte]

theorem owe_keep_alive_to_run {row : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (h : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) :
    OweKeepAliveRun row now out := by
  by_cases owes : KeepAliveReady row
  · by_cases ack : row.incarnation.timers.ack = seq.FAR
    · have run : OweKeepAliveRun row now _ := .owed owes ack
      rw [owe_keep_alive_of_run iR iM eR eM run, ok.injEq] at h
      exact h ▸ run
    · have run : OweKeepAliveRun row now _ :=
        .owedAck owes ack (settle_eq { row.incarnation.timers with ack := seq.FAR })
      rw [owe_keep_alive_of_run iR iM eR eM run, ok.injEq] at h
      exact h ▸ run
  · have run : OweKeepAliveRun row now _ := .restart owes
    rw [owe_keep_alive_of_run iR iM eR eM run, ok.injEq] at h
    exact h ▸ run

/-- The effect lemma of `Conn::owe_keep_alive`. -/
theorem owe_keep_alive_effect (row : conn.Conn B E) (now : U64) (out : conn.Conn B E) :
    alive.Conn.owe_keep_alive iR iM eR eM row now = ok out ↔ OweKeepAliveRun row now out :=
  ⟨owe_keep_alive_to_run iR iM eR eM, owe_keep_alive_of_run iR iM eR eM⟩

/-- A row ready for a keep-alive and no ACK waiting on its delay owes a keep-alive. -/
theorem owe_keep_alive_owed_eq (row : conn.Conn B E) (now : U64)
    (ready : KeepAliveReady row)
    (no_delayed_ack : row.incarnation.timers.ack = seq.FAR) :
    alive.Conn.owe_keep_alive iR iM eR eM row now =
      ok { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } :=
  owe_keep_alive_of_run iR iM eR eM (.owed ready no_delayed_ack)

/-- A row ready for a keep-alive and an ACK waiting on its delay owes a keep-alive
and the ACK now. -/
theorem owe_keep_alive_owed_ack_eq (row : conn.Conn B E) (now : U64) {wake : U64}
    (ready : KeepAliveReady row)
    (delayed_ack : row.incarnation.timers.ack ≠ seq.FAR)
    (settle : conn.Timers.settle { row.incarnation.timers with ack := seq.FAR } =
      ok { row.incarnation.timers with ack := seq.FAR, wake := wake }) :
    alive.Conn.owe_keep_alive iR iM eR eM row now = ok (owedAckRow row wake) :=
  owe_keep_alive_of_run iR iM eR eM (.owedAck ready delayed_ack settle)

/-- Any other row starts its keep-alive timer again from `now`. -/
theorem owe_keep_alive_restart_eq (row : conn.Conn B E) (now : U64)
    (not_owed : ¬ KeepAliveReady row) :
    alive.Conn.owe_keep_alive iR iM eR eM row now =
      ok { row with incarnation.keep_alive_from := now } :=
  owe_keep_alive_of_run iR iM eR eM (.restart not_owed)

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

/-- A run of `owe_keep_alive` moves the delayed ACK only as `DelayedAck` says. -/
theorem OweKeepAliveRun.delayed_ack {row row' : conn.Conn B E} {now : U64}
    (run : OweKeepAliveRun row now row') : DelayedAck row row' := by
  match run with
  | .owed .. => exact .kept rfl rfl
  | .owedAck (ready := ready) (delayed_ack := delayed_ack) .. =>
    exact .owedNow ready.1 ready.2.1 delayed_ack rfl rfl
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
