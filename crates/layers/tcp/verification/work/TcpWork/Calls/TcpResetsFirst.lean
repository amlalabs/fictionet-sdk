import FictionetLayerTcpCounted.Tcp_resets_first_loop
import TcpWork.Loops.TcpResetsFirstLoop

/-! # The work of `Tcp.resets_first`

The row count read and one scan of the `n` rows, the reset of each looked at. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.Tcp.resets_first {n : Std.Usize}
  (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
