module

public import FictionetCore.Groups.rtt_Tcp
public import FictionetCore.Groups.rtt_Tcp_impl_rto
import all FictionetCore.Groups.rtt_Tcp_impl_rto

@[expose] public section

/-! # `rtt::Tcp::rto`, the one place proofs read it

`Tcp::rto` answers the estimator's retransmission timeout, the `rto` field.

`rto_eq` states the call. It is the only proof that unfolds
`rtt.Tcp.impl.rto`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Rtt

theorem rto_eq (t : rtt.Tcp) : rtt.Tcp.impl.rto t = ok t.rto := by
  unfold rtt.Tcp.impl.rto
  rfl

end CoreEffect.Rtt
