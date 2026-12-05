import FictionetEngineDhcp

/-! # `request::JOINED_BYTES`, the one place proofs read it

`request::JOINED_BYTES`: the size of the joined-value arena.

Form: a constant. `JOINED_BYTES_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem JOINED_BYTES_eq : server.request.JOINED_BYTES = 196521#usize := by
  unfold server.request.JOINED_BYTES
  rfl

theorem JOINED_BYTES_val : server.request.JOINED_BYTES.val = 196521 := by
  rw [JOINED_BYTES_eq]
  rfl

end DhcpServerEffect
