import TcpWork.Core.EndpointsPutAddressLoop0
import TcpWork.Core.EndpointsPutAddressLoop1

/-! # Work of `endpoints.put_address`

One step and the walk over the address's four or sixteen octets. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_core.Counted

theorem endpoints.put_address.work (out : Array Std.U8 40#usize) («at» : Std.Usize)
    (address : addresses.Address) :
    Bounded (endpoints.put_address out «at» address)
      (1 + 5 * endpoints.put_address_loop0.body.cost +
        17 * endpoints.put_address_loop1.body.cost) := by
  unfold endpoints.put_address
  bound_done_split

end fictionet_core.Counted
