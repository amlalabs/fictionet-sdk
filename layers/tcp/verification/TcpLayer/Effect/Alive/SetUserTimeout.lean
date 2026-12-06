import FictionetLayerTcp
import Library

/-! # `Conn::set_user_timeout`, the one place proofs read it

`set_user_timeout` starts idle tracking (`start_keeping`), clamps `timeout_ms`
(`clamp_idle_ms`), restarts `last_heard` and `outstanding_since` when the user
timeout was off, updates `settings.user_timeout_ms`, marks `owes` on any
non-CLOSED row, settles `idle` (`settle_idle`), and rearms the idle deadlines
(`arm_idle`).

`set_user_timeout_effect` states a run as `SetUserTimeoutRun`. It is the only
proof that unfolds `alive.Conn.set_user_timeout`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `settle_idle` gets inside `set_user_timeout` after `start_keeping`
and `clamp_idle_ms`. -/
def setUserTimeoutBeforeSettle (started : conn.Conn B E) (clamped : U64) : conn.Conn B E :=
  { started with
    incarnation :=
      { started.incarnation with
        last_heard :=
          if started.settings.user_timeout_ms = seq.FAR then started.now
          else started.incarnation.last_heard
        outstanding_since :=
          if started.settings.user_timeout_ms = seq.FAR then
            if started.incarnation.send.max > started.incarnation.send.una then
              started.incarnation.retrans.una_since
            else started.now
          else started.incarnation.outstanding_since }
    settings := { started.settings with user_timeout_ms := clamped }
    owes := match started.incarnation.state with | .Closed => started.owes | _ => true }

/-- What a run of `set_user_timeout` on `row` with `timeoutMs` answered. -/
inductive SetUserTimeoutRun (row : conn.Conn B E) (timeoutMs : U64) : conn.Conn B E → Prop
  | done {started settled row' : conn.Conn B E} {clamped : U64}
      (startKeeping : alive.Conn.start_keeping iR iM eR eM row = ok started)
      (clamp : alive.clamp_idle_ms timeoutMs = ok clamped)
      (settle : alive.Conn.settle_idle iR iM eR eM
        (setUserTimeoutBeforeSettle started clamped) = ok settled)
      (arm : alive.Conn.arm_idle iR iM eR eM settled = ok row') :
      SetUserTimeoutRun row timeoutMs row'

private def setUserTimeoutBody (row : conn.Conn B E) (timeoutMs : U64) : Result (conn.Conn B E) := do
  let started ← alive.Conn.start_keeping iR iM eR eM row
  let clamped ← alive.clamp_idle_ms timeoutMs
  let settled ← alive.Conn.settle_idle iR iM eR eM
    (setUserTimeoutBeforeSettle started clamped)
  alive.Conn.arm_idle iR iM eR eM settled

private theorem set_user_timeout_body (row : conn.Conn B E) (timeoutMs : U64) :
    alive.Conn.set_user_timeout iR iM eR eM row timeoutMs =
      setUserTimeoutBody iR iM eR eM row timeoutMs := by
  unfold alive.Conn.set_user_timeout setUserTimeoutBody
  congr 1
  funext started
  by_cases h1 : started.settings.user_timeout_ms = seq.FAR <;>
    by_cases h2 : started.incarnation.send.max > started.incarnation.send.una
  all_goals
    simp only [h1, h2, bind_ok, uncurry_apply_pair, ↓reduceIte]
    congr 1
    funext clamped
    cases hst : started.incarnation.state <;>
      simp only [setUserTimeoutBeforeSettle, h1, h2, hst, Bool.false_eq_true,
        ↓reduceIte, bind_ok, uncurry_apply_pair]

theorem set_user_timeout_to_run {row row' : conn.Conn B E} {timeoutMs : U64}
    (h : alive.Conn.set_user_timeout iR iM eR eM row timeoutMs = ok row') :
    SetUserTimeoutRun iR iM eR eM row timeoutMs row' := by
  rw [set_user_timeout_body] at h
  unfold setUserTimeoutBody at h
  obtain ⟨started, startKeeping, h⟩ := bind_ok_inv h
  obtain ⟨clamped, clamp, h⟩ := bind_ok_inv h
  obtain ⟨settled, settle, arm⟩ := bind_ok_inv h
  exact .done startKeeping clamp settle arm

theorem set_user_timeout_of_run {row row' : conn.Conn B E} {timeoutMs : U64}
    (run : SetUserTimeoutRun iR iM eR eM row timeoutMs row') :
    alive.Conn.set_user_timeout iR iM eR eM row timeoutMs = ok row' := by
  rw [set_user_timeout_body]
  unfold setUserTimeoutBody
  match run with
  | .done (startKeeping := startKeeping) (clamp := clamp) (settle := settle) (arm := arm) =>
    simp only [startKeeping, clamp, settle, arm, bind_ok]

/-- The effect lemma of `Conn::set_user_timeout`. -/
theorem set_user_timeout_effect (row : conn.Conn B E) (timeoutMs : U64) (row' : conn.Conn B E) :
    alive.Conn.set_user_timeout iR iM eR eM row timeoutMs = ok row' ↔
      SetUserTimeoutRun iR iM eR eM row timeoutMs row' :=
  ⟨set_user_timeout_to_run iR iM eR eM, set_user_timeout_of_run iR iM eR eM⟩

end TcpEffect
