import FictionetLayerTcpCounted.Tcp_flush_resets_first_loop
import TcpWork.Loops.TcpFlushResetsFirstLoop

/-! # The work of `Tcp.flush_resets_first`

The row count read and one scan of the `n` rows, the reset of each looked at and moved to the queue. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.Tcp.flush_resets_first {n : Std.Usize}
  (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
