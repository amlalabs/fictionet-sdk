import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Reached

/-! # Phase 4 (`TcpLayerTopTimersTickEarly`): `Conn::tick` when nothing is due

`output_tick_early_spec`: when neither the wake is reached nor TIME-WAIT is due,
`Conn::tick` (`layers/tcp/src/output.rs` `fn tick`) only moves the row clock to
`max row.now now`. Unlike `TcpLayerTopTimersTickRto.output_tick_spec` it asks nothing
of the row, so it also covers LISTEN and CLOSED rows.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersTickRow (time_wait_due_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersTickEarly

/-- `Conn::tick` is due: the wake is reached or TIME-WAIT is due. -/
def TickDue {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
    (row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true)))

theorem output_tick_early_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (hnd : ¬ TickDue row now) :
    output.Conn.tick bR bM eR eM row now =
      ok { row with now := if now > row.now then now else row.now } := by
  unfold output.Conn.tick
  have hi : (if now > row.now then (ok now : Result U64) else ok row.now) =
      ok (if now > row.now then now else row.now) := by
    split <;> rfl
  rw [hi, bind_ok]
  obtain ⟨b, hb, hiff⟩ := time_wait_due_spec bR bM eR eM
    { row with now := if now > row.now then now else row.now } now
  rw [hb, bind_ok, TcpLayerTier1.seq_reached_eq, bind_ok]
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (Or.inr (hiff.1 rfl)) hnd
  have hw : decide (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) = false :=
    decide_eq_false (fun h => hnd (Or.inl h))
  simp only [hbf, hw, Bool.false_eq_true, ↓reduceIte]

#print axioms output_tick_early_spec

end TcpLayerTopTimersTickEarly
