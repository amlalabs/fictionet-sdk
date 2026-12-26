import TcpLayer.Effect.Output.BackoffWaitingFirst

/-! # The deferral mark after `Conn::backoff_waiting_first` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A backoff keeps the deferral mark or clears it. -/
theorem backoffColdMask_deferred {B E : Type} (row : conn.Conn B E) :
    (backoffColdMask row &&& conn.COLD_DEFERRED) = (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) ∨
      (backoffColdMask row &&& conn.COLD_DEFERRED) = 0#u8 := by
  unfold backoffColdMask
  split
  · exact .inr (UScalar.eq_of_val_eq ((UScalar.val_and _ _).trans (cold_clear _)))
  · exact .inl rfl

end TcpEffect
