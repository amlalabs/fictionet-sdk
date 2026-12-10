import FictionetCoreCounted.siphash_key_word
import TcpWork.Core.SiphashSiphash24
import TcpWork.Core.EndpointsPutAddress

/-! # Work of `endpoints.endpoint_4tuple_hash`

The key folded and one SipHash: over two or five fixed blocks for two
addresses of one family, or over the message of at most 40 octets the
mixed families are written into. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_core.Counted

theorem endpoints.endpoint_4tuple_hash.work (key : Array Std.U8 32#usize) (domain : Std.U8)
    («local» : addresses.Address) (local_port : Std.U16) (remote : addresses.Address)
    (remote_port : Std.U16) :
    Bounded (endpoints.endpoint_4tuple_hash key domain «local» local_port remote remote_port)
      (1 + siphash.fold_key.cost + siphash.siphash24_2blocks.cost +
        siphash.siphash24_5blocks.cost +
        2 * (1 + 5 * endpoints.put_address_loop0.body.cost +
          17 * endpoints.put_address_loop1.body.cost) + 2 * endpoints.put_port.cost +
        (siphash.init.cost + siphash.compress.cost + siphash.finalize.cost + 1 +
          41 * siphash.siphash24_loop0.body.cost + 41 * siphash.siphash24_loop1.body.cost)) := by
  unfold endpoints.endpoint_4tuple_hash
  bound_walk_split
  bound_prep
  all_goals keep_arith
  all_goals scalar_tac

end fictionet_core.Counted
