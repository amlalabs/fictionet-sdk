import TcpWork.Core.EndpointsEndpoint4tupleHash

/-! # Work of `endpoints.isn_hash`

One step and the hash of the four-tuple. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_core.Counted

theorem endpoints.isn_hash.work (key : Array Std.U8 32#usize) («local» : addresses.Address)
    (local_port : Std.U16) (remote : addresses.Address) (remote_port : Std.U16) :
    Bounded (endpoints.isn_hash key «local» local_port remote remote_port)
      (2 + siphash.fold_key.cost + siphash.siphash24_2blocks.cost +
        siphash.siphash24_5blocks.cost +
        2 * (1 + 5 * endpoints.put_address_loop0.body.cost +
          17 * endpoints.put_address_loop1.body.cost) + 2 * endpoints.put_port.cost +
        (siphash.init.cost + siphash.compress.cost + siphash.finalize.cost + 1 +
          41 * siphash.siphash24_loop0.body.cost + 41 * siphash.siphash24_loop1.body.cost)) := by
  unfold endpoints.isn_hash
  bound_done

end fictionet_core.Counted
