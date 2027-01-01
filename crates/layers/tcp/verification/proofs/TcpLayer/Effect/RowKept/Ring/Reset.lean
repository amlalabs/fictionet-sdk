import TcpLayer.Effect.Ring.Reset
import Library

/-! # `ring::Ring::reset` keeps the ring's storage -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.ring.Ring.reset» {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {self r : ring.Ring B}
    (h : ring.Ring.reset iR iM self = ok r) : r.storage = self.storage := by
  obtain ⟨_, -, rfl⟩ := TcpEffect.ring_reset_run h
  rfl

end TcpRowKept
