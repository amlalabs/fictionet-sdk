import TcpLayer.Effect.Ring.Clear
import Library

/-! # `ring::Ring::clear` keeps the ring's storage -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.ring.Ring.clear» {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {self r : ring.Ring B}
    (h : ring.Ring.clear iR iM self = ok r) : r.storage = self.storage := by
  rw [TcpEffect.ring_clear_eq] at h
  cases Library.ok_inj h
  rfl

end TcpSendStore
