/-! # Five-way `min`, two arguments swapped

`settle` states the wake time as `min retransmit (min ack (min time_wait (min
persist idle)))`; some readers state it with `ack` and `persist` swapped.
`min5_perm` turns one order into the other. -/

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

theorem min5_perm (a b c d e : Nat) :
    min a (min b (min c (min d e))) = min a (min d (min c (min b e))) := by
  omega

end TcpLayerTopTimersRowEmitResidual
