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
import TcpLayer.Effect.Output.Tick

/-! # Phase 4 (`TcpLayerTopTimersTickEarly`): `Conn::tick` when nothing is due

`output_tick_early_spec`: when no wake or closing deadline is due,
`Conn::tick` (`crates/layers/tcp/src/output.rs` `fn tick`) only moves the row clock to
`max row.now now`. Unlike `TcpLayerTopTimersTickRto.output_tick_spec` it asks nothing
of the row, so it also covers LISTEN and CLOSED rows.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersTickRow (time_wait_due_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersTickEarly

/-- A finite wake, a finite TIME-WAIT deadline, or a closing deadline at the last clock. -/
def TickDue {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
  (row.state = .TimeWait ∧ row.timers.time_wait.val ≤ now.val ∧
    row.timers.time_wait.val < seq.FAR.val) ∨
  (now = seq.FAR ∧ row.incarnation.tw_at_far = true)

/-- A settled wake includes the finite TIME-WAIT deadline. -/
theorem TickDue.trigger {B E : Type} {row : conn.Conn B E} {now : U64}
    (due : TickDue row now) (wake_le : row.timers.wake.val ≤ row.timers.time_wait.val) :
    (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
    (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
  rcases due with wake | ⟨_, clock, finite⟩ | far
  · exact Or.inl wake
  · exact Or.inl ⟨wake_le.trans clock, lt_of_le_of_lt wake_le finite⟩
  · exact Or.inr far

theorem output_tick_early_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (hnd : ¬ TickDue row now) :
    output.Conn.tick bR bM eR eM row now =
      ok { row with now := if now > row.now then now else row.now } := by
  obtain ⟨b, hb, hiff⟩ := time_wait_due_spec bR bM eR eM
    (TcpEffect.tickClocked row now) now
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true =>
      obtain ⟨state, finite | far⟩ := hiff.1 rfl
      · exact (hnd (Or.inr (Or.inl ⟨state, finite⟩))).elim
      · exact (hnd (Or.inr (Or.inr far))).elim
  rw [hbf] at hb
  have quiet : TcpEffect.tickWakeDue row now = false := by
    by_contra wake
    exact hnd ((TcpEffect.tickWakeDue_iff.mp (Bool.eq_true_of_ne_false wake)).imp
      id (fun far => Or.inr far))
  exact TcpEffect.tick_of_run bR bM eR eM (.quiet hb quiet)

#print axioms output_tick_early_spec

end TcpLayerTopTimersTickEarly
