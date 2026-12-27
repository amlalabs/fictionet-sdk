import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.TcpHostOpenActive
import TcpWork.Calls.TcpHostSet
import TcpWork.Keeps.TcpStepClock
import FictionetLayerTcpCounted.Tcp_host_call
import FictionetLayerTcpCounted.Tcp_host_open_active

/-! # The work of `Tcp.host_call`

The host's clock stepped (`Tcp.step_clock`, which keeps the rows and the
owed ring), then one request: an active open at the device MTU
(`Tcp.host_open_active`: a scan of the `n` rows and of the owed ring's `O`
places), a setting (`Tcp.host_set`), or one of the requests whose work is a
numeral. The premises read the rows and the owed ring of the state
`step_clock` gives; `Tcp.step_clock.keeps` gives them from the state's own. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.Tcp.host_call {n : Std.Usize} {O : Nat}
  (hc : ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock memoryMemoryInst self now).run = ok ((now1, self1), c) →
    memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok n)
  (hO : ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock memoryMemoryInst self now).run = ok ((now1, self1), c) →
    ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self1.owed = ok p →
      p.length ≤ O)
