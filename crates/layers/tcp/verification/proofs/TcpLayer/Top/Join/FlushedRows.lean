import TcpLayer.Lemmas.Tier1.RowsAfterFlush
import TcpLayer.Top.Join.RowsKept

/-! # The rows after their resets went to the host

Every row is the one it was, or it gave the reset it owed. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerFlushRowReset TcpLayerTier1

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

theorem RowsRel.of_resetsTaken (taken : ResetsTaken mem before after) :
    RowsRel mem (fun _ old row => row = old ∨ row = flushed old) before after := by
  refine ⟨fun i row ⟨n, counted, inside, read⟩ => ?_, fun i old ⟨n, counted, inside, read⟩ => ?_, taken.count⟩ <;>
    rcases taken.row i with same | ⟨c, prior, next⟩
  · exact ⟨row, ⟨n, taken.count.symm.trans counted, inside, same.symm.trans read⟩, .inl rfl⟩
  · cases Library.ok_inj (next.symm.trans read)
    exact ⟨c, ⟨n, taken.count.symm.trans counted, inside, prior⟩, .inr rfl⟩
  · exact ⟨old, ⟨n, taken.count.trans counted, inside, same.trans read⟩, .inl rfl⟩
  · cases Library.ok_inj (prior.symm.trans read)
    exact ⟨_, ⟨n, taken.count.trans counted, inside, next⟩, .inr rfl⟩

end TcpLayerTopJoin
