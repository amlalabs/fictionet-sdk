import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil

/-! # The user timeout's deadline and the cold mask

`userTimeoutDeadline` reads one bit of the cold mask, the mark of a segment
the layer below put off, and only while something is outstanding.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- A new cold mask with the same put-off mark leaves the deadline. -/
theorem userTimeoutDeadline_mask {B E : Type} (row : conn.Conn B E) {mask : U8}
    (mark : mask.val &&& conn.COLD_DEFERRED.val = row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) :
    userTimeoutDeadline { row with incarnation.cold_mask := mask } = userTimeoutDeadline row := by
  have left : TcpEffect.resendLeft { row with incarnation.cold_mask := mask } = TcpEffect.resendLeft row :=
    TcpEffect.resendLeft_congr rfl rfl mark
  have passive : TcpEffect.halfOpenPassive { row with incarnation.cold_mask := mask } =
      TcpEffect.halfOpenPassive row := rfl
  have until_ : TcpEffect.resendUntil { row with incarnation.cold_mask := mask } = TcpEffect.resendUntil row :=
    TcpEffect.resendUntil_congr rfl rfl
  unfold userTimeoutDeadline
  rw [left, passive, until_]

/-- With nothing outstanding the deadline does not read the cold mask. -/
theorem userTimeoutDeadline_mask_of_no_flight {B E : Type} (row : conn.Conn B E) (mask : U8)
    (none : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val) :
    userTimeoutDeadline { row with incarnation.cold_mask := mask } = userTimeoutDeadline row := by
  unfold userTimeoutDeadline
  dsimp only [conn.Conn.send]
  simp only [none, ↓reduceIte]

end TcpLayerTopInv
