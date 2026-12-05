import FictionetEngineDhcp.Groups.fallback_row_loop
import DhcpEngine.Effect.Result

/-! # `fallback_row`, the one place proofs read it

Form: not yet the method's form: `fallback_row_of_empty` reads only the call on empty rows.

The row of the configured defaults that holds a code, or the row count when
none does. With no defaults it is row 0 (`fallback_row_of_empty`), the only
proof that unfolds `fallback_row` and its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- With no default rows, `fallback_row` answers 0, the row count. -/
theorem fallback_row_of_empty (fb : Slice Parameter) (hlen : Slice.len fb = 0#usize) (code : U8) :
    fallback_row fb code = ok 0#usize := by
  unfold fallback_row
  rw [hlen]
  unfold fallback_row_loop
  simp

end DhcpEffect
