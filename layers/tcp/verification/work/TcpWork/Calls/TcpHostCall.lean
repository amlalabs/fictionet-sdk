import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.TcpHostCallWithMtu

/-! # The work of `Tcp.host_call`

One step and `Tcp.host_call_with_mtu` at the device MTU (`self.device_mtu`). -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_tcp.Counted.Tcp.host_call {n : Std.Usize} {O : Nat}
  (hc : ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock memoryMemoryInst self now).run = ok ((now1, self1), c) →
    memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok n)
  (hO : ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock memoryMemoryInst self now).run = ok ((now1, self1), c) →
    ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self1.owed = ok p →
      p.length ≤ O)
