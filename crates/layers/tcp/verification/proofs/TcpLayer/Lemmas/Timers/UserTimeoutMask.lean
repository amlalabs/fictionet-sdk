import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil

/-! # The user timeout's deadline and the cold mask

`userTimeoutDeadline` reads one bit of the cold mask, the mark of a segment
the layer below put off, and only while a segment is waiting for delivery or acknowledgment.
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
  have waiting : TcpEffect.undelivered { row with incarnation.cold_mask := mask } =
      TcpEffect.undelivered row := rfl
  have since : TcpEffect.undeliveredSince { row with incarnation.cold_mask := mask } =
      TcpEffect.undeliveredSince row := rfl
  have probing : TcpEffect.probing { row with incarnation.cold_mask := mask } = TcpEffect.probing row := rfl
  rw [waiting, since, left, passive, until_, probing]
  rfl

/-- With nothing waiting for delivery or acknowledgment the deadline ignores the cold mask. -/
theorem userTimeoutDeadline_mask_of_nothing_waiting {B E : Type} (row : conn.Conn B E) (mask : U8)
    (none : TcpEffect.undelivered row = false) :
    userTimeoutDeadline { row with incarnation.cold_mask := mask } = userTimeoutDeadline row := by
  unfold userTimeoutDeadline
  have waiting : TcpEffect.undelivered { row with incarnation.cold_mask := mask } =
      TcpEffect.undelivered row := rfl
  have probing : TcpEffect.probing { row with incarnation.cold_mask := mask } = TcpEffect.probing row := rfl
  simp only [waiting, probing, none, Bool.false_eq_true, ↓reduceIte]
  rfl

end TcpLayerTopInv
