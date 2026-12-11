import TcpWork.Calls.TcpHostCallWithMtu
import StackWork.Tcp.Bounds
import StackWork.Tcp.Facts.StepClock

/-! # The work of `host_call_with_mtu`

One request of the host API with the device's MTU: the clock stepped, then
the request; an active open scans the `n` rows and the owed ring's `O`
places. `n` is the rows' `count`, `O` the owed ring's places. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem tcp_host_call_with_mtu_work (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (call : fictionet_interface_streams.tcp.TcpHostCall) (mtu : U32) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.host_call_with_mtu mem s now call mtu)
      (hostCallBound n.val ((owedLaw laws).view s.owed).length) :=
  (fictionet_layer_tcp.Counted.Tcp.host_call_with_mtu.work mem s now call mtu
    (O := ((owedLaw laws).view s.owed).length) (step_clock_count hn)
    (step_clock_owed laws)).mono (by unfold hostCallBound; bound_le)

end StackWork.Tcp
