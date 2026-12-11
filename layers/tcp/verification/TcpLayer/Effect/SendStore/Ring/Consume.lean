import TcpLayer.Effect.Ring.Consume

/-! # `ring::Ring::consume` keeps the ring's storage -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.ring.Ring.consume» {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {self : ring.Ring B} {count : Usize} {r : ring.Ring B}
    (h : ring.Ring.consume iR iM self count = ok r) : r.storage = self.storage := by
  cases (TcpEffect.consume_effect iR iM self count r).mp h <;> rfl

end TcpSendStore
