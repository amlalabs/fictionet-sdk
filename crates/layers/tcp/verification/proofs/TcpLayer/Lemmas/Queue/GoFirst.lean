import StorageLaws
import TcpLayer.Effect.Tcp.OwedGoFirst
import TcpLayer.Inv.TopInv.OwedRing
import TcpLayer.Inv.TopInv.TaggedList

/-! # The replies marked when a connection opens -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}

/-- Of the first `n` replies in the queue, those between `ends` are marked. -/
def GoFirst (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (n : Nat) : Prop :=
  ∀ ⦃places k item⦄, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places → k < n →
    ringAt places s.owed_start.val k = some item → item.ends = ends → item.goes_first = true

/-- When a connection opens, everything owed between its two sockets is marked. -/
theorem GoFirst.of_opening (laws : TcpStorageLaws mem) (ring : OwedRing (owedLaw laws) t)
    (marked : Tcp.owed_go_first mem s ends = ok t) : GoFirst mem t ends t.owed_len.val := by
  intro _ _ _ read
  cases Library.ok_inj (((owedLaw laws).as_ref _).symm.trans read)
  exact TcpEffect.owed_go_first_marked (owedLaw laws) marked ring.start_lt ring.len_le

end TcpLayerTopInv
