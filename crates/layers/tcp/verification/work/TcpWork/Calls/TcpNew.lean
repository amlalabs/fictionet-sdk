import FictionetLayerTcpCounted.memory_Config
import TcpWork.Calls.MemoryBuffersFit
import TcpWork.Calls.MemoryResetRows
import FictionetLayerTcpCounted.Tcp_new

/-! # The work of `Tcp.new`

The configuration checked, the arenas checked (one scan of the `n` rows,
`memory.buffers_fit`) and every row reset (a second scan,
`memory.reset_rows`). -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.Tcp.new {n : Std.Usize}
  (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows =
    ok n)
