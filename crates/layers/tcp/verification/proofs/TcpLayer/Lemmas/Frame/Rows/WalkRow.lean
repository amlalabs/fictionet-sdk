import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # The row clauses across the deferred-bit walk (`TcpLayerTopFrameRows`)

`walkRow` changes only a row's `owes` and cold mask, so it keeps the row
clauses (`RowClauses.of_cold`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersDeferred
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopFrameRows

variable {M Bf Rn Rw Ow : Type}

/-- `walkRow` keeps the row clauses. -/
theorem _root_.TcpLayerTopInv.RowClauses.walkRow {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}
    (b : Bool) {row : conn.Conn Bf Rn} (h : RowClauses laws config key row) :
    RowClauses laws config key (walkRow b row) := by
  refine h.of_cold (walkRow_cold_mask_sound b row h.cold_mask_sound) ?_
  obtain ⟨o, c, heq⟩ := walkRow_eq b row
  rw [heq]
  rfl

end TcpLayerTopFrameRows
