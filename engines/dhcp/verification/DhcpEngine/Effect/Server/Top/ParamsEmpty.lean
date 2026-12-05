import FictionetEngineDhcp

/-! # `Params::EMPTY`, the one place proofs read it

`Params::EMPTY`: the parameters of a binding that recorded none.

Form: a constant. `Params_EMPTY_count` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem Params_EMPTY_count : server.Params.EMPTY.count.val = 0 := by
  unfold server.Params.EMPTY
  rfl

end DhcpServerEffect
