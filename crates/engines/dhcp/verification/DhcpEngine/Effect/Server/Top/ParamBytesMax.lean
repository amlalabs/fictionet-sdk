import FictionetEngineDhcp

/-! # `server::PARAM_BYTES_MAX`, the one place proofs read it

`PARAM_BYTES_MAX`: the most octets of parameter values a binding records.

Form: a constant. `PARAM_BYTES_MAX_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem PARAM_BYTES_MAX_eq : server.PARAM_BYTES_MAX = 308#usize := by
  unfold server.PARAM_BYTES_MAX
  rfl

theorem PARAM_BYTES_MAX_val : server.PARAM_BYTES_MAX.val = 308 := by
  rw [PARAM_BYTES_MAX_eq]
  rfl

end DhcpServerEffect
