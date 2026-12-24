import TcpLayer.Inv.TopInv.OfFrame

/-! # A connection that the layer below put off at the host's clock -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The layer below put the open row of the connection `nm` off, at the host's clock. -/
def PutOff (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : Nat) : Prop :=
  s.clock = s.deferred_at ∧ ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state ≠ .Closed ∧
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

end TcpTop
