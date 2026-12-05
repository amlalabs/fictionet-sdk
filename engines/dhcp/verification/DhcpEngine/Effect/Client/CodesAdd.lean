import FictionetEngineDhcp.Groups.Codes
import DhcpEngine.Effect.Result

/-! # `Codes::add`, the one place proofs read it

Form: not yet the method's form: `codes_add_ok` states only that the call answers.

`add` sets a code's bit; it always answers (`codes_add_ok`). `codes_add_ok`
is the only proof that unfolds `Codes.add`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- `Codes::add` answers for every code. -/
theorem codes_add_ok (r : Codes) (code : U8) : ∃ r', Codes.add r code = ok r' := by
  have h : Codes.add r code ⦃ fun _ => True ⦄ := by
    unfold Codes.add
    step*
  obtain ⟨v, hv, -⟩ := ok_of_spec h
  exact ⟨v, hv⟩

end DhcpEffect
