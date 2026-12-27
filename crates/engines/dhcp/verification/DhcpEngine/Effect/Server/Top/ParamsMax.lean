import FictionetEngineDhcp

/-! # `server::PARAMS_MAX`, the one place proofs read it

`PARAMS_MAX`: the most parameters a binding records.

Form: a constant. `PARAMS_MAX_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem PARAMS_MAX_eq : server.PARAMS_MAX = 154#usize := by
  unfold server.PARAMS_MAX
  rfl

theorem PARAMS_MAX_val : server.PARAMS_MAX.val = 154 := by
  rw [PARAMS_MAX_eq]
  rfl

end DhcpServerEffect
