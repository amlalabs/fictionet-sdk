import FictionetLayerTcpCounted.ISS_PER_MS
import TcpWork.Core.EndpointsIsnHash

/-! # Work of `isn`

One step, the four-tuple's addresses and its ISN hash. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem isn.work (key : Array Std.U8 32#usize) (ends : conn.Ends) (now : Std.U64) :
    Bounded (isn key ends now) 309 := by
  unfold isn
  bound_done

end fictionet_layer_tcp.Counted
