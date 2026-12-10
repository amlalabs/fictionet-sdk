import TcpWork.Calls.TcpPullReportAt
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_e7db5decdd5b5ae8
import StackWork.Tcp.Bounds

/-! # The work of `pull`, bounded

With a report owed, the clock is stepped and the `n` rows walked for it
(`Tcp.pull_report_at.work`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem tcp_pull_bounded (mem : memory.Memory M Bf Rn Rw Ow)
    (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem self now) (pullBound n.val) := by
  unfold fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull pullBound
  bound_done

end StackWork.Tcp
