import TcpLayer.Inv.TopInv.OfFrame

/-! # What the layer below put off at the host's clock: a connection, or the first reset owed -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The layer below put the open row of the connection `nm` off, at the host's clock. -/
def PutOff (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : Nat) : Prop :=
  s.clock = s.deferred_at ∧ ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state ≠ .Closed ∧
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- The layer below put the first reset the host owes off, at the host's clock. -/
def ResetPutOff (s : Tcp M Bf Rn Rw Ow) : Prop :=
  s.clock = s.deferred_at ∧ (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8

end TcpTop
