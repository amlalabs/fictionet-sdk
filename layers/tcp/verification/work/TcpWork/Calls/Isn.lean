import FictionetLayerTcpCounted.ISS_PER_MS
import TcpWork.Core.EndpointsIsnHash

/-! # Work of `isn`

One step, the four-tuple's addresses and its ISN hash. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The work of an ISN hash (`fictionet_core.Counted.endpoints.isn_hash.work`). -/
abbrev isnHashWork : Nat :=
  2 + fictionet_core.Counted.siphash.fold_key.cost +
    fictionet_core.Counted.siphash.siphash24_2blocks.cost +
    fictionet_core.Counted.siphash.siphash24_5blocks.cost +
    2 * (1 + 5 * fictionet_core.Counted.endpoints.put_address_loop0.body.cost +
      17 * fictionet_core.Counted.endpoints.put_address_loop1.body.cost) +
    2 * fictionet_core.Counted.endpoints.put_port.cost +
    (fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
      fictionet_core.Counted.siphash.finalize.cost + 1 +
      41 * fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
      41 * fictionet_core.Counted.siphash.siphash24_loop1.body.cost)

theorem isn.work (key : Array Std.U8 32#usize) (ends : conn.Ends) (now : Std.U64) :
    Bounded (isn key ends now) (1 + addresses_of.cost + isnHashWork) := by
  unfold isn
  bound_done

end fictionet_layer_tcp.Counted
