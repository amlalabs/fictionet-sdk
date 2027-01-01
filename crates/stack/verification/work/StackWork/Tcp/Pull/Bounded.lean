import TcpWork.Calls.TcpPullReportAt
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_762c20a9d01ab500
import StackWork.Tcp.Bounds

/-! # The work of `pull`, bounded

With a row deferred the clock is stepped, which keeps the rows (`Tcp.step_clock_rows`). With a report owed, the clock
is stepped and the `n` rows walked for it (`Tcp.pull_report_at.work`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem tcp_pull_bounded (mem : memory.Memory M Bf Rn Rw Ow)
    (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull mem self now) (pullBound n.val) := by
  have kept : ∀ e (s1 : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) c,
      (fictionet_layer_tcp.Counted.Tcp.step_clock mem self now).run = ok ((e, s1), c) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n := fun e s1 c ran =>
    (fictionet_layer_tcp.Counted.Tcp.step_clock_rows mem self now e s1 c ran).symm ▸ hn
  unfold fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull pullBound
  simp only [c_bind_ite, c_bind_assoc]
  bound_done

end StackWork.Tcp
