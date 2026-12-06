import FictionetLayerTcp
import Library

/-! # `Conn::set_keep_alive`, the one place proofs read it

`set_keep_alive` starts idle tracking (`start_keeping`), clamps `interval_ms`
(`clamp_idle_ms`), resets `keep_alive_from` when keep-alives were off, clears
`probes_unanswered` when keep-alives were or become off, clears
`keep_alive_owed`, updates `settings.keep_alive_ms`, marks `owes` on any
non-CLOSED row, settles `idle` (`settle_idle`), and rearms the idle deadlines
(`arm_idle`).

`set_keep_alive_effect` states a run as `SetKeepAliveRun`. It is the only proof
that unfolds `alive.Conn.set_keep_alive`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `settle_idle` gets inside `set_keep_alive` after `start_keeping`
and `clamp_idle_ms`. -/
def setKeepAliveBeforeSettle (started : conn.Conn B E) (intervalMs clamped : U64) :
    conn.Conn B E :=
  { started with
    incarnation :=
      { started.incarnation with
        keep_alive_from :=
          if started.settings.keep_alive_ms = seq.FAR then started.now
          else started.incarnation.keep_alive_from
        probes_unanswered :=
          if started.settings.keep_alive_ms = seq.FAR ∨ intervalMs = seq.FAR then 0#u8
          else started.incarnation.probes_unanswered
        keep_alive_owed := .No }
    settings := { started.settings with keep_alive_ms := clamped }
    owes := match started.incarnation.state with | .Closed => started.owes | _ => true }

/-- What a run of `set_keep_alive` on `row` with `intervalMs` answered. -/
inductive SetKeepAliveRun (row : conn.Conn B E) (intervalMs : U64) : conn.Conn B E → Prop
  | done {started settled row' : conn.Conn B E} {clamped : U64}
      (startKeeping : alive.Conn.start_keeping iR iM eR eM row = ok started)
      (clamp : alive.clamp_idle_ms intervalMs = ok clamped)
      (settle : alive.Conn.settle_idle iR iM eR eM
        (setKeepAliveBeforeSettle started intervalMs clamped) = ok settled)
      (arm : alive.Conn.arm_idle iR iM eR eM settled = ok row') :
      SetKeepAliveRun row intervalMs row'

private def setKeepAliveBody (row : conn.Conn B E) (intervalMs : U64) : Result (conn.Conn B E) := do
  let started ← alive.Conn.start_keeping iR iM eR eM row
  let clamped ← alive.clamp_idle_ms intervalMs
  let settled ← alive.Conn.settle_idle iR iM eR eM
    (setKeepAliveBeforeSettle started intervalMs clamped)
  alive.Conn.arm_idle iR iM eR eM settled

private theorem set_keep_alive_body (row : conn.Conn B E) (intervalMs : U64) :
    alive.Conn.set_keep_alive iR iM eR eM row intervalMs =
      setKeepAliveBody iR iM eR eM row intervalMs := by
  unfold alive.Conn.set_keep_alive setKeepAliveBody
  congr 1
  funext started
  by_cases h1 : started.settings.keep_alive_ms = seq.FAR <;>
    by_cases h2 : intervalMs = seq.FAR
  all_goals
    simp only [h1, h2, bind_ok, ↓reduceIte]
    congr 1
    funext clamped
    cases hst : started.incarnation.state <;>
      simp only [setKeepAliveBeforeSettle, h1, h2, hst, or_true, or_false,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]

theorem set_keep_alive_to_run {row row' : conn.Conn B E} {intervalMs : U64}
    (h : alive.Conn.set_keep_alive iR iM eR eM row intervalMs = ok row') :
    SetKeepAliveRun iR iM eR eM row intervalMs row' := by
  rw [set_keep_alive_body] at h
  unfold setKeepAliveBody at h
  obtain ⟨started, startKeeping, h⟩ := bind_ok_inv h
  obtain ⟨clamped, clamp, h⟩ := bind_ok_inv h
  obtain ⟨settled, settle, arm⟩ := bind_ok_inv h
  exact .done startKeeping clamp settle arm

theorem set_keep_alive_of_run {row row' : conn.Conn B E} {intervalMs : U64}
    (run : SetKeepAliveRun iR iM eR eM row intervalMs row') :
    alive.Conn.set_keep_alive iR iM eR eM row intervalMs = ok row' := by
  rw [set_keep_alive_body]
  unfold setKeepAliveBody
  match run with
  | .done (startKeeping := startKeeping) (clamp := clamp) (settle := settle) (arm := arm) =>
    simp only [startKeeping, clamp, settle, arm, bind_ok]

/-- The effect lemma of `Conn::set_keep_alive`. -/
theorem set_keep_alive_effect (row : conn.Conn B E) (intervalMs : U64) (row' : conn.Conn B E) :
    alive.Conn.set_keep_alive iR iM eR eM row intervalMs = ok row' ↔
      SetKeepAliveRun iR iM eR eM row intervalMs row' :=
  ⟨set_keep_alive_to_run iR iM eR eM, set_keep_alive_of_run iR iM eR eM⟩

end TcpEffect
