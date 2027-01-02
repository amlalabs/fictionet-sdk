import TcpWork.Calls.TcpHostCall
import StackWork.Tcp.Bounds
import StackWork.Tcp.Facts.StepClock

/-! # The work of `host_call`, bounded

One request of the host API: the clock stepped, then the request; an active
open scans the `n` rows and the owed ring's `O` places. `n` is the rows'
`count`, `O` the owed ring's places. The run's `ok` is `StackWork.Tcp.HostCall`'s. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem tcp_host_call_bounded (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (call : fictionet_interface_streams.tcp.TcpHostCall) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.host_call mem s now call)
      (hostCallBound n.val ((owedLaw laws).view s.owed).length) :=
  (fictionet_layer_tcp.Counted.Tcp.host_call.work mem laws s now call
    (O := ((owedLaw laws).view s.owed).length) (step_clock_count hn)
    (step_clock_owed laws)).mono (by unfold hostCallBound; bound_le)

end StackWork.Tcp
