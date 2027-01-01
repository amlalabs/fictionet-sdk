import TcpWork.Calls.TcpClearDeferred
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unblocked
import StackWork.Tcp.Bounds

/-! # The work of `unblocked`, bounded

With deferred marks, every row's mark is cleared: one walk over the `n`
rows (`Tcp.clear_deferred.work`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem tcp_unblocked_bounded (mem : memory.Memory M Bf Rn Rw Ow)
    (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) {n : Usize} (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem self) (unblockedBound n.val) := by
  unfold fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked unblockedBound
  bound_done

end StackWork.Tcp
