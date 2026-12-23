import FictionetLayerTcp.Groups.tick_if_not_deferred
import FictionetLayerTcp.Groups.Tcp_offer
import TcpLayer.Effect.Seq.Reached

/-! # `tick_if_not_deferred`, the one place proofs read it

Ticks `row` at `now`, returning `(reports_pending, negative_advice_owed)`.
A row marked [`COLD_DEFERRED`] is ticked only when its user timeout is
reached (`TickRuns`), and else left as it is.

`tick_if_not_deferred_eq` is the only proof that unfolds
`fictionet_layer_tcp.tick_if_not_deferred`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `tick_if_not_deferred` ticks the row: nothing of it waits for the layer
below, or its user timeout is reached. -/
def TickRuns {B E : Type _} (row : conn.Conn B E) (now : Std.U64) : Prop :=
  (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
    (row.incarnation.user_timeout_at.val ≤ now.val ∧
      row.incarnation.user_timeout_at.val < seq.FAR.val)

instance {B E : Type _} (row : conn.Conn B E) (now : Std.U64) : Decidable (TickRuns row now) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- What `tick_if_not_deferred` does. -/
theorem tick_if_not_deferred_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (now : Std.U64) :
    fictionet_layer_tcp.tick_if_not_deferred coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row now =
      if TickRuns row now then do
        let row1 ←
          output.Conn.tick coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst row now
        ok ((row1.reports.pending, row1.incarnation.retrans.negative_advice_owed),
          row1)
      else ok ((false, false), row) := by
  have mask : ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true ↔
      ¬ (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [bne_iff_ne, ne_eq, not_iff_not]
    exact ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  unfold fictionet_layer_tcp.tick_if_not_deferred TickRuns
  simp only [lift, bind_ok, mask, TcpLayerTier1.seq_reached_eq]
  by_cases clear : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  · simp only [clear, not_true_eq_false, ↓reduceIte, true_or]
  · simp only [clear, not_false_eq_true, ↓reduceIte, false_or, decide_eq_true_eq]

end TcpEffect
