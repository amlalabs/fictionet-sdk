import FictionetLayerTcpCounted.memory_reset_rows_loop
import TcpWork.Loops.MemoryResetRowsLoop

/-! # The work of `memory.reset_rows`

The row count read and every one of the `n` rows reset in place. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.memory.reset_rows {n : Std.Usize}
  (hc : fictionet_corelayerRowsRConnInst.count rows = ok n)
