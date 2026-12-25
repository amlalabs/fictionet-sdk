import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict

/-! # When the retransmission timer of a row runs -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The timer runs while the row has octets in flight or its first segment was put off. -/
theorem RowRecovery.timer_runs (recovery : RowRecovery row inc) (four : HasFourTuple row.state)
    (ordered : row.send.una.val ≤ row.send.max.val)
    (waits : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) :
    (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
  by_cases flight : row.send.una.val < row.send.max.val
  · rw [(recovery.retrans_origin_sync four flight).1]; rfl
  · obtain ⟨_, _, _, _, position, _⟩ :=
      (recovery.handoff_sync four (UScalar.eq_of_val_eq (by omega))).1 (waits.resolve_left flight)
    rw [position]; rfl

end TcpLayerTopRowRecovery
