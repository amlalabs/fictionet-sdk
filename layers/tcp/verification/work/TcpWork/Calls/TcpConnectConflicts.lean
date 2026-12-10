import FictionetLayerTcpCounted.Tcp_connect_conflicts_loop
import TcpWork.Loops.TcpConnectConflictsLoop

/-! # The work of `Tcp.connect_conflicts`

The row count read and one scan of the `n` rows, each compared with the
ends. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.Tcp.connect_conflicts {n : Std.Usize}
  (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
