import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.TcpConnectConflicts
import TcpWork.Calls.TcpOwedMatchesEnds
import TcpWork.Calls.UserConnOpenActiveOnDevice

/-! # The work of `Tcp.host_open_active`

The row read, one scan of the `n` rows for a connection with the same ends
(`Tcp.connect_conflicts`), one scan of the owed ring's `O` places for a
reset owed to them (`Tcp.owed_matches_ends`), and the open
(`user.Conn.open_active_on_device`). -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.Tcp.host_open_active {n : Std.Usize} {O : Nat}
  (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
  (hO : ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok p →
    p.length ≤ O)
