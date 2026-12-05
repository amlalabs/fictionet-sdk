import FictionetEngineDhcp

/-! # `server::KEY_BYTES_MAX`, the one place proofs read it

`KEY_BYTES_MAX`: the longest client key the server keeps, 255 octets.

Form: a constant. `KEY_BYTES_MAX_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem KEY_BYTES_MAX_eq : server.KEY_BYTES_MAX = 255#usize := by
  unfold server.KEY_BYTES_MAX
  rfl

theorem KEY_BYTES_MAX_val : server.KEY_BYTES_MAX.val = 255 := by
  rw [KEY_BYTES_MAX_eq]
  rfl

end DhcpServerEffect
