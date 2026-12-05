import FictionetEngineDhcp.Groups.fallback_row_loop
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.FallbackRow

/-! # `first_mask`, the one place proofs read it

Form: not yet the method's form: `first_mask_of_empty` reads only the call on empty rows.

The subnet mask among the configured defaults, if one is there. With no
defaults there is none (`first_mask_of_empty`), the only proof that unfolds
`first_mask`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- With no default rows there is no default mask. -/
theorem first_mask_of_empty (fb : Slice Parameter) (hlen : Slice.len fb = 0#usize) :
    first_mask fb = ok none := by
  unfold first_mask
  rw [fallback_row_of_empty fb hlen, bind_ok, hlen]
  simp

end DhcpEffect
