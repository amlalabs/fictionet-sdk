import FictionetLayerTcp
import TcpLayer.Effect.Alive.ArmIdle

/-! # `Conn::start_idle`, the one place proofs read it

A new connection at the row's clock: heard now, no keep-alive owed or
unanswered, no zero-window probe answered, nothing outstanding since now
(`startedRow`), and the idle timer armed (`arm_idle`). `start_idle_eq` is the
only proof that unfolds `alive.Conn.start_idle`; `start_idle_arm` states it
over the whole result, for proofs that read `arm_idle` through another
lemma.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row started at its clock, before its idle timer is armed. -/
abbrev startedRow (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        keep_alive_owed := conn.KeepAlive.No,
        probes_unanswered := 0#u8,
        probe_answered := conn.Answered.No,
        last_heard := row.now,
        keep_alive_from := row.now,
        outstanding_since := row.now } }

/-- `start_idle` is `arm_idle` of the started row, failures included. -/
theorem start_idle_arm (row : conn.Conn B E) :
    alive.Conn.start_idle iR iM eR eM row = alive.Conn.arm_idle iR iM eR eM (startedRow row) := by
  unfold alive.Conn.start_idle startedRow; rfl

/-- The effect lemma of `Conn::start_idle`: the started row with its idle timer armed. -/
theorem start_idle_eq (row : conn.Conn B E) :
    alive.Conn.start_idle iR iM eR eM row = ok (armed (startedRow row)) := by
  rw [start_idle_arm]
  exact arm_idle_eq iR iM eR eM _

end TcpEffect
