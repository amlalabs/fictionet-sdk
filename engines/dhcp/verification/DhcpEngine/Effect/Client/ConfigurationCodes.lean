import FictionetEngineDhcp.Groups.values_configuration_code
import DhcpEngine.Effect.Result

/-! # `configuration_codes`, the one place proofs read it

Form: not yet the method's form: `configuration_codes_of_empty` reads only the call on empty rows.

Whether every default row names a code the client may configure. No rows
pass (`configuration_codes_of_empty`), the only proof that unfolds
`configuration_codes` and its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- No default rows pass the check. -/
theorem configuration_codes_of_empty (ps : Slice Parameter) (hlen : Slice.len ps = 0#usize) :
    configuration_codes ps = ok true := by
  unfold configuration_codes configuration_codes_loop
  simp [hlen]

end DhcpEffect
