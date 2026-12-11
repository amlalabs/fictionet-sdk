import TcpLayer.Effect.Ring.Extend
import Library

/-! # `ring::Ring::extend` keeps the ring's storage -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.ring.Ring.extend» {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {self : ring.Ring B} {count : Usize} {r : ring.Ring B}
    (h : ring.Ring.extend iR iM self count = ok r) : r.storage = self.storage := by
  rw [TcpEffect.extend_eq] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  rfl

end TcpSendStore
